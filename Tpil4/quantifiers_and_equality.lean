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

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := sorry
example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := sorry
example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := sorry
example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := sorry

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry
