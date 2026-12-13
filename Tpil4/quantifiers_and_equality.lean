open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r :=
  fun ⟨_, hr⟩ => hr
example (a : α) : r → (∃ x : α, r) :=
  fun hr : r => ⟨a, hr⟩ 
example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
  Iff.intro
    (fun ⟨w, pw, hr⟩ =>
      And.intro ⟨w, pw⟩ hr)
    (fun h : (∃ x, p x) ∧ r =>
      have ⟨_, hp⟩ : ∃ x, p x := And.left h
      have hr : r := And.right h
      ⟨_, hp, hr⟩)
example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  Iff.intro
    (fun ⟨w, hw⟩ =>
      Or.elim hw
        (fun hpw : p w =>
          have hwpw : ∃ x, p x := ⟨w, hpw⟩
          Or.intro_left (∃ x, q x) hwpw)
        (fun hqw : q w =>
          have hwqw : ∃ x, q x := ⟨w, hqw⟩
          Or.intro_right (∃ x, p x) hwqw))
    (fun h => Or.elim h
      (fun ⟨w, hpw⟩ =>
        Exists.intro w (Or.intro_left (q w) hpw))
      (fun ⟨w, hqw⟩ =>
        Exists.intro w (Or.intro_right (p w) hqw)))

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := 
  Iff.intro
    (fun h : ∀ x, p x =>
     fun hna : ∃ y, ¬ p y =>
     Exists.elim hna
      (fun w : α =>
       fun hnb : ¬ p w =>
        have hb : p w := h w
        absurd hb hnb))
    (fun h : ¬ (∃ x, ¬ p x) =>
      fun w : α =>
      Or.elim (em (p w))
        (fun hpw : p w => hpw)
        (fun hnpw : ¬ p w =>
          absurd ⟨w, hnpw⟩ h))
example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) :=
  Iff.intro
    (fun h : ∃ x, p x =>
     let ⟨w, hpw⟩ := h
     fun ha : ∀ x, ¬ p x =>
       have hnpw : ¬ p w := ha w
       absurd hpw hnpw)
    (fun hn : ¬ (∀ x, ¬ p x) =>
      byContradiction fun hne =>
        hn (fun x hpx => absurd ⟨x, hpx⟩ hne))        
example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := 
  Iff.intro
    (fun h =>
      fun w : α =>
        Or.elim (em (p w))
          (fun hpw : p w => absurd ⟨w, hpw⟩ h)
          (fun hnpw : ¬ p w => hnpw))
    (fun h =>
      fun hexpx : ∃ x, p x => 
      Exists.elim hexpx
        (fun w : α =>
          fun hpw : p w =>
            (h w) hpw))
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := 
  Iff.intro
    (fun hn =>
      byContradiction 
        (fun hne =>
          hn fun x =>
            byContradiction 
              (fun hx =>
                hne ⟨x, hx⟩)))
    (fun ⟨w, hw⟩ => fun h => hw (h w))

example : (∀ x, p x → r) ↔ (∃ x, p x) → r :=
  Iff.intro
    (fun h =>
      fun he : ∃ x, p x =>
        let ⟨ w, hw ⟩ := he
        h w hw)
    (fun he =>
      fun w : α =>
        fun hw : p w =>
          he ⟨ w, hw ⟩)
          
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r :=
  Iff.intro
    (fun he =>
      let ⟨ w, hw ⟩ := he
      Or.elim (em (p w))
        (fun hpw => fun _ => hw hpw)
        (fun hnpw => fun hapx : ∀ x, p x => absurd (hapx w) hnpw))
    (fun ha =>
      byContradiction
        (fun hne =>
          hne ⟨ a, fun _ => 
            ha (fun x => 
              byContradiction
                (fun hnpx : ¬ p x =>
                  hne ⟨ x, fun hpx => absurd hpx hnpx⟩))⟩))
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) :=
  Iff.intro
    (fun he =>
      match he with
        | ⟨ w, hw ⟩ => fun hr => ⟨ w, hw hr ⟩)
    (fun hre =>
        Or.elim (em r)
        (fun hr => 
          let ⟨ a, hpa ⟩ := hre hr
          ⟨ a, fun _ => hpa ⟩ )
        (fun hnr => ⟨ a, fun hr => absurd hr hnr ⟩ ))
