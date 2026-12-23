/-
Shifted Poisson algebras: solutions of the master equation and Lie algebras.
-/
import Canon.FieldTheory.P0Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Shifted Poisson algebras

Two facts that fix the laws of a P₀ algebra and their signs.  An element `a` of degree zero with
`2 d a + {a, a} = 0` changes the differential: `d + {a, ·}` is a differential for the same product
and bracket.  And a module put in degree `-1`, with the constants in degree zero and no products,
is a P₀ algebra for a bilinear operation exactly when the operation is a Lie bracket.

## Main results

* `Checks.ShiftedPoisson.twist`: a solution of the master equation changes the differential.
* `Checks.ShiftedPoisson.isP0AlgebraOn_shifted_iff`: without products they are Lie algebras.
-/

namespace Checks.ShiftedPoisson

section Twist

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {S : ℤ → Set V} {one : V}
  {mul : V → V → V} {d : V → V} {br : V → V → V}

/-- The product is additive in the second factor. -/
theorem mul_add' (h : IsCommDGAlgebraOn R S one mul d) {p q : ℤ} {a b b' : V} (ha : a ∈ S p)
    (hb : b ∈ S q) (hb' : b' ∈ S q) : mul a (b + b') = mul a b + mul a b' := by
  rw [h.mul_comm p q a ha _ (h.add_mem q b hb b' hb'), h.add_mul q p b hb b' hb' a ha, smul_add,
    ← h.mul_comm p q a ha b hb, ← h.mul_comm p q a ha b' hb']

/-- The bracket is additive in the second argument. -/
theorem br_add (h : IsP0AlgebraOn R S one mul d br) {p q : ℤ} {a b b' : V} (ha : a ∈ S p)
    (hb : b ∈ S q) (hb' : b' ∈ S q) : br a (b + b') = br a b + br a b' := by
  rw [h.br_comm p q a ha _ (h.add_mem q b hb b' hb'), h.add_br q p b hb b' hb' a ha, smul_add,
    neg_add, ← h.br_comm p q a ha b hb, ← h.br_comm p q a ha b' hb']

/-- The bracket commutes with scalars in the second argument. -/
theorem br_smul (h : IsP0AlgebraOn R S one mul d br) {p q : ℤ} (c : R) {a b : V} (ha : a ∈ S p)
    (hb : b ∈ S q) : br a (c • b) = c • br a b := by
  rw [h.br_comm p q a ha _ (h.smul_mem q c b hb), h.smul_br q p c b hb a ha, smul_comm,
    ← smul_neg, ← h.br_comm p q a ha b hb]

/-- **A solution of the master equation changes the differential.** -/
theorem twist [IsAddTorsionFree V] (h : IsP0AlgebraOn R S one mul d br) {a : V} (ha : a ∈ S 0)
    (hM : 2 • d a + br a a = 0) :
    IsP0AlgebraOn R S one mul (fun x => d x + br a x) br where
  __ := h
  d_mem p b hb := h.add_mem _ _ (h.d_mem p b hb) _ (by simpa using h.br_mem 0 p a ha b hb)
  d_add p b hb c hc := by
    rw [h.d_add p b hb c hc, br_add h ha hb hc]
    abel
  d_smul p r b hb := by rw [h.d_smul p r b hb, br_smul h r ha hb, smul_add]
  d_d p b hb := by
    have hda : d a ∈ S 1 := by simpa using h.d_mem 0 a ha
    have haa : br a a ∈ S 1 := by simpa using h.br_mem 0 0 a ha a ha
    have hab : br a b ∈ S (p + 1) := by simpa using h.br_mem 0 p a ha b hb
    have h1 := h.d_br 0 p a ha b hb
    have h2 := h.jacobi 0 0 p a ha a ha b hb
    have h0 : br (0 : V) b = 0 := by
      simpa using h.smul_br 0 p (0 : R) a ha b hb
    have h3 : br (d a) b + br (d a) b + br (br a a) b = 0 := by
      rw [← h.add_br 1 p _ hda _ hda b hb,
        ← h.add_br 1 p _ (h.add_mem 1 _ hda _ hda) _ haa b hb, ← two_nsmul, hM, h0]
    simp only [zero_add, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul] at h1 h2
    rw [h.d_add _ _ (h.d_mem p b hb) _ hab, h.d_d p b hb, h1, br_add h ha (h.d_mem p b hb) hab]
    have h4 : br a (br a b) + br a (br a b) = br (br a a) b := by
      nth_rw 1 [h2]
      abel
    refine nsmul_right_injective two_ne_zero ?_
    simp only [smul_zero, two_nsmul]
    refine Eq.trans ?_ h3
    rw [← h4]
    abel
  d_mul p q b hb c hc := by
    have hab : br a b ∈ S (p + 1) := by simpa using h.br_mem 0 p a ha b hb
    have hac : br a c ∈ S (q + 1) := by simpa using h.br_mem 0 q a ha c hc
    have h1 := h.br_mul 0 p q a ha b hb c hc
    rw [zero_add, one_mul] at h1
    rw [h.d_mul p q b hb c hc, h1, h.add_mul _ q _ (h.d_mem p b hb) _ hab c hc,
      mul_add' h.toIsCommDGAlgebraOn hb (h.d_mem q c hc) hac, smul_add]
    abel
  d_br p q b hb c hc := by
    have hab : br a b ∈ S (p + 1) := by simpa using h.br_mem 0 p a ha b hb
    have hac : br a c ∈ S (q + 1) := by simpa using h.br_mem 0 q a ha c hc
    have h1 := h.jacobi 0 p q a ha b hb c hc
    rw [zero_add, one_mul] at h1
    rw [h.d_br p q b hb c hc, h1, h.add_br _ q _ (h.d_mem p b hb) _ hab c hc,
      br_add h hb (h.d_mem q c hc) hac, smul_add]
    abel

end Twist

section Lie

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- The piece of degree `p` of the constants in degree zero and a module in degree `-1`. -/
def shiftedPiece (R W : Type*) [CommRing R] [AddCommGroup W] (p : ℤ) : Set (R × W) :=
  {v | (p ≠ 0 → v.1 = 0) ∧ (p ≠ -1 → v.2 = 0)}

/-- The product for which the module has square zero. -/
def squareZeroMul (a b : R × W) : R × W := (a.1 * b.1, a.1 • b.2 + b.1 • a.2)

omit [Module R W] in
/-- An element of a piece is a constant, an element of the module or zero. -/
theorem shiftedPiece_cases {p : ℤ} {a : R × W} (h : a ∈ shiftedPiece R W p) :
    (p = 0 ∧ a = (a.1, 0)) ∨ (p = -1 ∧ a = (0, a.2)) ∨ a = 0 := by
  by_cases h0 : p = 0
  · exact .inl ⟨h0, Prod.ext rfl (h.2 (by omega))⟩
  by_cases h1 : p = -1
  · exact .inr (.inl ⟨h1, Prod.ext (h.1 h0) rfl⟩)
  exact .inr (.inr (Prod.ext (h.1 h0) (h.2 h1)))

/-- **Shifted Poisson brackets without products are Lie brackets.** -/
theorem isP0AlgebraOn_shifted_iff (B : W →ₗ[R] W →ₗ[R] W) :
    IsP0AlgebraOn R (shiftedPiece R W) (1, 0) squareZeroMul (fun _ => 0)
        (fun a b => (0, B a.2 b.2)) ↔
      (∀ x y, B x y = -B y x) ∧ ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z) := by
  constructor
  · intro h
    have hm : ∀ x : W, ((0 : R), x) ∈ shiftedPiece R W (-1) := fun x => by simp [shiftedPiece]
    refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · simpa using congrArg Prod.snd (h.br_comm (-1) (-1) _ (hm x) _ (hm y))
    · simpa using congrArg Prod.snd (h.jacobi (-1) (-1) (-1) _ (hm x) _ (hm y) _ (hm z))
  · rintro ⟨hB, hJ⟩
    exact
      { zero_mem := fun p => by simp [shiftedPiece]
        add_mem := fun p a ha b hb =>
          ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
        smul_mem := fun p c a ha => ⟨fun h => by simp [ha.1 h], fun h => by simp [ha.2 h]⟩
        one_mem := by simp [shiftedPiece]
        mul_mem := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [shiftedPiece, squareZeroMul])
        d_mem := fun p a _ => by simp [shiftedPiece]
        add_mul := fun p q a _ a' _ b _ => by
          ext1
          · simp [squareZeroMul, add_mul]
          · simp only [squareZeroMul, Prod.fst_add, Prod.snd_add]
            module
        smul_mul := fun p q c a _ b _ => by
          ext1
          · simp [squareZeroMul, mul_assoc]
          · simp only [squareZeroMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            module
        one_mul := fun p a _ => by simp [squareZeroMul]
        mul_assoc := fun p q r a _ b _ c _ => by
          ext1
          · simp [squareZeroMul, mul_assoc]
          · simp only [squareZeroMul]
            module
        mul_comm := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [squareZeroMul, mul_comm])
        d_add := fun _ _ _ _ _ => (add_zero 0).symm
        d_smul := fun _ c _ _ => (smul_zero c).symm
        d_d := fun _ _ _ => rfl
        d_mul := fun p q a _ b _ => by simp [squareZeroMul, Prod.ext_iff]
        br_mem := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [shiftedPiece])
        add_br := fun p q a _ a' _ b _ => by simp
        smul_br := fun p q c a _ b _ => by simp
        br_comm := fun p q a ha b hb => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              (rw [ea, eb]; simp [hB a.2 b.2])
        br_mul := fun p q r a ha b hb c hc => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              rcases shiftedPiece_cases hc with ⟨rfl, ec⟩ | ⟨rfl, ec⟩ | ec <;>
                (rw [ea, eb, ec]; simp [squareZeroMul])
        jacobi := fun p q r a ha b hb c hc => by
          rcases shiftedPiece_cases ha with ⟨rfl, ea⟩ | ⟨rfl, ea⟩ | ea <;>
            rcases shiftedPiece_cases hb with ⟨rfl, eb⟩ | ⟨rfl, eb⟩ | eb <;>
              rcases shiftedPiece_cases hc with ⟨rfl, ec⟩ | ⟨rfl, ec⟩ | ec <;>
                (rw [ea, eb, ec]; simp [hJ a.2 b.2 c.2])
        d_br := fun p q a _ b _ => by simp [Prod.ext_iff] }

end Lie

end Checks.ShiftedPoisson
