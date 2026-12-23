import Canon.Lemmas.Crystal.Basic
import Mathlib.Tactic.Abel

/-!
# Subcrystals and tensor products of abstract crystals

* `AbstractCrystal.restrict`: the crystal structure that a subset of a crystal inherits.
* `AbstractCrystal.tensor`: Kashiwara's tensor product of two crystals.

The lemmas of this file check the axioms of a crystal for these two structures.
-/

namespace AbstractCrystal

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B B₁ B₂ : Type*}

open Classical in
/-- An element of `B ∪ {0}` that is cut down to a subset `S` is the element `b'` of `S` exactly
when it was `b'` before. -/
theorem bind_mem_eq_some_iff {S : Set B} (o : Option B) (b' : S) :
    (o.bind fun c => if hc : c ∈ S then some (⟨c, hc⟩ : S) else none) = some b' ↔
      o = some b'.1 := by
  constructor
  · intro hb
    obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.1 hb
    by_cases hS : c ∈ S
    · rw [dif_pos hS, Option.some.injEq] at hcb
      rw [hc, ← hcb]
    · rw [dif_neg hS] at hcb
      exact absurd hcb (by simp)
  · intro hb
    exact Option.bind_eq_some_iff.2 ⟨b'.1, hb, by rw [dif_pos b'.2]⟩

open Classical in
/-- The crystal structure induced on a subset `S` of a crystal: the maps `wt`, `ε_i` and `φ_i`
are restricted to `S`, and `ẽ_i b`, `f̃_i b` keep their value when it lies in `S` and become `0`
when it does not.

See more: standard textbooks
Convention: `S` may be any subset, stable under the operators or not; the induced `ẽ_i b` and `f̃_i b` are `0` (`none`) exactly when `ẽ_i b`, `f̃_i b` are `0` in `C` or lie outside `S`. -/
noncomputable def restrict (C : AbstractCrystal α h B) (S : Set B) : AbstractCrystal α h S where
  wt b := C.wt b
  ε i b := C.ε i b
  φ i b := C.φ i b
  e i b := (C.e i b).bind fun b' => if hb : b' ∈ S then some ⟨b', hb⟩ else none
  f i b := (C.f i b).bind fun b' => if hb : b' ∈ S then some ⟨b', hb⟩ else none
  φ_eq_ε_add i b := C.φ_eq_ε_add i b
  wt_of_e i b b' hb := C.wt_of_e i b b' ((bind_mem_eq_some_iff _ b').1 hb)
  ε_of_e i b b' hb := C.ε_of_e i b b' ((bind_mem_eq_some_iff _ b').1 hb)
  φ_of_e i b b' hb := C.φ_of_e i b b' ((bind_mem_eq_some_iff _ b').1 hb)
  wt_of_f i b b' hb := C.wt_of_f i b b' ((bind_mem_eq_some_iff _ b').1 hb)
  ε_of_f i b b' hb := C.ε_of_f i b b' ((bind_mem_eq_some_iff _ b').1 hb)
  φ_of_f i b b' hb := C.φ_of_f i b b' ((bind_mem_eq_some_iff _ b').1 hb)
  f_eq_some_iff i b b' :=
    (bind_mem_eq_some_iff _ b').trans
      ((C.f_eq_some_iff i b b').trans (bind_mem_eq_some_iff _ b).symm)
  e_eq_none_of_φ i b hb := by rw [C.e_eq_none_of_φ i b hb]; rfl
  f_eq_none_of_φ i b hb := by rw [C.f_eq_none_of_φ i b hb]; rfl

section Tensor

variable (C₁ : AbstractCrystal α h B₁) (C₂ : AbstractCrystal α h B₂)

/-- Axiom (C1) for the tensor product. -/
theorem tensor_φ_eq_ε_add (i : I) (b : B₁ × B₂) :
    max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ)) =
      max (C₁.ε i b.1) (C₂.ε i b.2 + ((-h i (C₁.wt b.1) : ℤ) : WithBot ℤ)) +
        ((h i (C₁.wt b.1 + C₂.wt b.2) : ℤ) : WithBot ℤ) := by
  rw [C₁.φ_eq_ε_add, C₂.φ_eq_ε_add, map_add]
  generalize C₁.ε i b.1 = x, C₂.ε i b.2 = y, h i (C₁.wt b.1) = m, h i (C₂.wt b.2) = n
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    simp <;> norm_cast <;> omega

/-- The weight of `ẽ_i (b₁ ⊗ b₂)`. -/
theorem tensor_wt_of_e (i : I) (b b' : B₁ × B₂)
    (hb : (if C₂.ε i b.2 ≤ C₁.φ i b.1 then (C₁.e i b.1).map fun c => (c, b.2)
      else (C₂.e i b.2).map fun c => (b.1, c)) = some b') :
    C₁.wt b'.1 + C₂.wt b'.2 = C₁.wt b.1 + C₂.wt b.2 + α i := by
  split_ifs at hb with hle
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [C₁.wt_of_e i b.1 c hc]; abel
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [C₂.wt_of_e i b.2 c hc]; abel

/-- The value of `ε_i` at `ẽ_i (b₁ ⊗ b₂)`. -/
theorem tensor_ε_of_e (i : I) (b b' : B₁ × B₂)
    (hb : (if C₂.ε i b.2 ≤ C₁.φ i b.1 then (C₁.e i b.1).map fun c => (c, b.2)
      else (C₂.e i b.2).map fun c => (b.1, c)) = some b') :
    max (C₁.ε i b'.1) (C₂.ε i b'.2 + ((-h i (C₁.wt b'.1) : ℤ) : WithBot ℤ)) + 1 =
      max (C₁.ε i b.1) (C₂.ε i b.2 + ((-h i (C₁.wt b.1) : ℤ) : WithBot ℤ)) := by
  split_ifs at hb with hle
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₁.exists_int_of_e hc
    rw [h3] at hle
    simp only [h1, h2, h5]
    revert hle
    generalize C₂.ε i b.2 = y, h i (C₁.wt b.1) = m
    intro hle
    induction y using WithBot.recBotCoe with
    | bot => simp at hle ⊢; norm_cast; omega
    | coe y => norm_cast at hle ⊢; omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₂.exists_int_of_e hc
    rw [h1, C₁.φ_eq_ε_add] at hle
    simp only [h1, h2]
    revert hle
    generalize C₁.ε i b.1 = x, h i (C₁.wt b.1) = m
    intro hle
    induction x using WithBot.recBotCoe with
    | bot => simp at hle ⊢; norm_cast; omega
    | coe x => norm_cast at hle ⊢; omega

/-- The value of `φ_i` at `ẽ_i (b₁ ⊗ b₂)`. -/
theorem tensor_φ_of_e (i : I) (b b' : B₁ × B₂)
    (hb : (if C₂.ε i b.2 ≤ C₁.φ i b.1 then (C₁.e i b.1).map fun c => (c, b.2)
      else (C₂.e i b.2).map fun c => (b.1, c)) = some b') :
    max (C₂.φ i b'.2) (C₁.φ i b'.1 + ((h i (C₂.wt b'.2) : ℤ) : WithBot ℤ)) =
      max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ)) + 1 := by
  split_ifs at hb with hle
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₁.exists_int_of_e hc
    rw [h3] at hle
    simp only [h3, h4, C₂.φ_eq_ε_add]
    revert hle
    generalize C₂.ε i b.2 = y, h i (C₁.wt b.1) = m, h i (C₂.wt b.2) = n
    intro hle
    induction y using WithBot.recBotCoe with
    | bot => simp at hle ⊢; norm_cast; omega
    | coe y => norm_cast at hle ⊢; omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₂.exists_int_of_e hc
    rw [h1, C₁.φ_eq_ε_add] at hle
    simp only [h3, h4, h5, C₁.φ_eq_ε_add]
    revert hle
    generalize C₁.ε i b.1 = x, h i (C₁.wt b.1) = m, h i (C₂.wt b.2) = n
    intro hle
    induction x using WithBot.recBotCoe with
    | bot => simp at hle ⊢
    | coe x => norm_cast at hle ⊢; omega

/-- The weight of `f̃_i (b₁ ⊗ b₂)`. -/
theorem tensor_wt_of_f (i : I) (b b' : B₁ × B₂)
    (hb : (if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
      else (C₂.f i b.2).map fun c => (b.1, c)) = some b') :
    C₁.wt b'.1 + C₂.wt b'.2 = C₁.wt b.1 + C₂.wt b.2 - α i := by
  split_ifs at hb with hle
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [C₁.wt_of_f i b.1 c hc]; abel
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [C₂.wt_of_f i b.2 c hc]; abel

/-- The value of `ε_i` at `f̃_i (b₁ ⊗ b₂)`. -/
theorem tensor_ε_of_f (i : I) (b b' : B₁ × B₂)
    (hb : (if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
      else (C₂.f i b.2).map fun c => (b.1, c)) = some b') :
    max (C₁.ε i b'.1) (C₂.ε i b'.2 + ((-h i (C₁.wt b'.1) : ℤ) : WithBot ℤ)) =
      max (C₁.ε i b.1) (C₂.ε i b.2 + ((-h i (C₁.wt b.1) : ℤ) : WithBot ℤ)) + 1 := by
  split_ifs at hb with hle
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₁.exists_int_of_f hc
    rw [h3] at hle
    simp only [h1, h2, h5]
    revert hle
    generalize C₂.ε i b.2 = y, h i (C₁.wt b.1) = m
    intro hle
    induction y using WithBot.recBotCoe with
    | bot => simp at hle ⊢
    | coe y => norm_cast at hle ⊢; omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₂.exists_int_of_f hc
    rw [h1, C₁.φ_eq_ε_add] at hle
    simp only [h1, h2]
    revert hle
    generalize C₁.ε i b.1 = x, h i (C₁.wt b.1) = m
    intro hle
    induction x using WithBot.recBotCoe with
    | bot => simp at hle ⊢; norm_cast; omega
    | coe x => norm_cast at hle ⊢; omega

/-- The value of `φ_i` at `f̃_i (b₁ ⊗ b₂)`. -/
theorem tensor_φ_of_f (i : I) (b b' : B₁ × B₂)
    (hb : (if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
      else (C₂.f i b.2).map fun c => (b.1, c)) = some b') :
    max (C₂.φ i b'.2) (C₁.φ i b'.1 + ((h i (C₂.wt b'.2) : ℤ) : WithBot ℤ)) + 1 =
      max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ)) := by
  split_ifs at hb with hle
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₁.exists_int_of_f hc
    rw [h3] at hle
    simp only [h3, h4, C₂.φ_eq_ε_add]
    revert hle
    generalize C₂.ε i b.2 = y, h i (C₁.wt b.1) = m, h i (C₂.wt b.2) = n
    intro hle
    induction y using WithBot.recBotCoe with
    | bot => simp at hle ⊢; norm_cast; omega
    | coe y => norm_cast at hle ⊢; omega
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₂.exists_int_of_f hc
    rw [h1, C₁.φ_eq_ε_add] at hle
    simp only [h3, h4, h5, C₁.φ_eq_ε_add]
    revert hle
    generalize C₁.ε i b.1 = x, h i (C₁.wt b.1) = m, h i (C₂.wt b.2) = n
    intro hle
    induction x using WithBot.recBotCoe with
    | bot => simp at hle ⊢; norm_cast; omega
    | coe x => norm_cast at hle ⊢; omega

/-- Axiom (C4) for the tensor product: `f̃_i (b₁ ⊗ b₂) = b₁' ⊗ b₂'` exactly when
`ẽ_i (b₁' ⊗ b₂') = b₁ ⊗ b₂`. -/
theorem tensor_f_eq_some_iff (i : I) (b b' : B₁ × B₂) :
    (if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
      else (C₂.f i b.2).map fun c => (b.1, c)) = some b' ↔
      (if C₂.ε i b'.2 ≤ C₁.φ i b'.1 then (C₁.e i b'.1).map fun c => (c, b'.2)
      else (C₂.e i b'.2).map fun c => (b'.1, c)) = some b := by
  constructor
  · intro hb
    split_ifs at hb with hlt
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₁.exists_int_of_f hc
      have hle : C₂.ε i b.2 ≤ C₁.φ i c := by
        rw [h3] at hlt
        rw [h4]
        revert hlt
        generalize C₂.ε i b.2 = y
        intro hlt
        induction y using WithBot.recBotCoe with
        | bot => exact bot_le
        | coe y => rw [WithBot.coe_lt_coe] at hlt; rw [WithBot.coe_le_coe]; omega
      rw [if_pos hle, (C₁.f_eq_some_iff i b.1 c).1 hc]
      rfl
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₂.exists_int_of_f hc
      have hle : ¬C₂.ε i c ≤ C₁.φ i b.1 := by
        rw [h1] at hlt
        rw [h2]
        revert hlt
        generalize C₁.φ i b.1 = x
        intro hlt
        induction x using WithBot.recBotCoe with
        | bot => simp
        | coe x => rw [WithBot.coe_lt_coe] at hlt; rw [WithBot.coe_le_coe]; omega
      rw [if_neg hle, (C₂.f_eq_some_iff i b.2 c).1 hc]
      rfl
  · intro hb
    split_ifs at hb with hle
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₁.exists_int_of_e hc
      have hlt : C₂.ε i b'.2 < C₁.φ i c := by
        rw [h3] at hle
        rw [h4]
        revert hle
        generalize C₂.ε i b'.2 = y
        intro hle
        induction y using WithBot.recBotCoe with
        | bot => exact WithBot.bot_lt_coe _
        | coe y => rw [WithBot.coe_le_coe] at hle; rw [WithBot.coe_lt_coe]; omega
      rw [if_pos hlt, (C₁.f_eq_some_iff i c b'.1).2 hc]
      rfl
    · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := C₂.exists_int_of_e hc
      have hlt : ¬C₂.ε i c < C₁.φ i b'.1 := by
        rw [h1] at hle
        rw [h2]
        revert hle
        generalize C₁.φ i b'.1 = x
        intro hle
        induction x using WithBot.recBotCoe with
        | bot => simp
        | coe x => rw [WithBot.coe_le_coe] at hle; rw [WithBot.coe_lt_coe]; omega
      rw [if_neg hlt, (C₂.f_eq_some_iff i c b'.2).2 hc]
      rfl

/-- Axiom (C5) for the tensor product, for `ẽ_i`. -/
theorem tensor_e_eq_none_of_φ (i : I) (b : B₁ × B₂)
    (hb : max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ)) =
      ⊥) :
    (if C₂.ε i b.2 ≤ C₁.φ i b.1 then (C₁.e i b.1).map fun c => (c, b.2)
      else (C₂.e i b.2).map fun c => (b.1, c)) = none := by
  obtain ⟨h2, h1⟩ := max_eq_bot.1 hb
  have h1' : C₁.φ i b.1 = ⊥ := by simpa using h1
  have h2' : C₂.ε i b.2 = ⊥ := C₂.φ_eq_bot_iff.1 h2
  rw [h2', if_pos bot_le, C₁.e_eq_none_of_φ i b.1 h1']
  rfl

/-- Axiom (C5) for the tensor product, for `f̃_i`. -/
theorem tensor_f_eq_none_of_φ (i : I) (b : B₁ × B₂)
    (hb : max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ)) =
      ⊥) :
    (if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
      else (C₂.f i b.2).map fun c => (b.1, c)) = none := by
  obtain ⟨h2, h1⟩ := max_eq_bot.1 hb
  have h1' : C₁.φ i b.1 = ⊥ := by simpa using h1
  rw [h1', if_neg not_lt_bot, C₂.f_eq_none_of_φ i b.2 h2]
  rfl

end Tensor

/-- The tensor product `B₁ ⊗ B₂` of two crystals, on the set of pairs `(b₁, b₂)`, which stand
for `b₁ ⊗ b₂`:

* `wt (b₁ ⊗ b₂) = wt b₁ + wt b₂`;
* `ε_i(b₁ ⊗ b₂) = max (ε_i(b₁)) (ε_i(b₂) - ⟨h_i, wt b₁⟩)`;
* `φ_i(b₁ ⊗ b₂) = max (φ_i(b₂)) (φ_i(b₁) + ⟨h_i, wt b₂⟩)`;
* `ẽ_i (b₁ ⊗ b₂)` is `ẽ_i b₁ ⊗ b₂` if `φ_i(b₁) ≥ ε_i(b₂)`, and `b₁ ⊗ ẽ_i b₂` otherwise;
* `f̃_i (b₁ ⊗ b₂)` is `f̃_i b₁ ⊗ b₂` if `φ_i(b₁) > ε_i(b₂)`, and `b₁ ⊗ f̃_i b₂` otherwise;

where a tensor with a factor `0` is `0`.

See more: kashiwara-saito-geometric-crystal p.6, kashiwara-saito-geometric-crystal p.7, lauda-vazirani-crystals p.23
Convention: Kashiwara's order of the factors, as in both sources. -/
def tensor (C₁ : AbstractCrystal α h B₁) (C₂ : AbstractCrystal α h B₂) :
    AbstractCrystal α h (B₁ × B₂) where
  wt b := C₁.wt b.1 + C₂.wt b.2
  ε i b := max (C₁.ε i b.1) (C₂.ε i b.2 + ((-h i (C₁.wt b.1) : ℤ) : WithBot ℤ))
  φ i b := max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ))
  e i b :=
    if C₂.ε i b.2 ≤ C₁.φ i b.1 then (C₁.e i b.1).map fun c => (c, b.2)
    else (C₂.e i b.2).map fun c => (b.1, c)
  f i b :=
    if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
    else (C₂.f i b.2).map fun c => (b.1, c)
  φ_eq_ε_add := tensor_φ_eq_ε_add C₁ C₂
  wt_of_e := tensor_wt_of_e C₁ C₂
  ε_of_e := tensor_ε_of_e C₁ C₂
  φ_of_e := tensor_φ_of_e C₁ C₂
  wt_of_f := tensor_wt_of_f C₁ C₂
  ε_of_f := tensor_ε_of_f C₁ C₂
  φ_of_f := tensor_φ_of_f C₁ C₂
  f_eq_some_iff := tensor_f_eq_some_iff C₁ C₂
  e_eq_none_of_φ := tensor_e_eq_none_of_φ C₁ C₂
  f_eq_none_of_φ := tensor_f_eq_none_of_φ C₁ C₂

end AbstractCrystal
