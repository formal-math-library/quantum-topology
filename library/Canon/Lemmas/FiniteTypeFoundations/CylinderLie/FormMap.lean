/-
The classes of forms as linear maps of Drinfeld–Kohno elements.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidClasses

/-!
# The classes of forms as linear maps

Let braids of depth `k` have forms in a filtered monoid, unique modulo the step `k + 1`, of a
depth at least that of the braid, and multiplied modulo the step `k + 1` when the braids are.
Then the rational class of the form of a braid is a linear map of the class of the braid in the
Drinfeld–Kohno Lie algebra.

## Main results

* `CylinderLie.exists_formMap`: the linear map.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open ChordDiagram Braid

variable {M : Type*} [Monoid M] (T : CongruenceFiltration M)

/-- Congruent elements have one class. -/
theorem rationalClass_eq_of_rel (k : ℕ+) {x y : M} (hx : T.rel k x 1) (hy : T.rel k y 1)
    (h : T.rel ((k : ℕ) + 1) x y) : rationalPieceClass T k x hx = rationalPieceClass T k y hy := by
  simp only [rationalPieceClass, pieceClass]
  congr 3
  exact Subtype.ext (CongruenceFiltration.Aux.unitsMk_eq_iff.mpr h)

/-- The class of a product is the sum of the classes. -/
theorem rationalClass_mul_eq_add (k : ℕ+) {x y : M} (hx : T.rel k x 1) (hy : T.rel k y 1)
    (hxy : T.rel k (x * y) 1) :
    rationalPieceClass T k (x * y) hxy = rationalPieceClass T k x hx +
        rationalPieceClass T k y hy := by
  have h : pieceClass T k (x * y) hxy = pieceClass T k x hx + pieceClass T k y hy := by
    simp only [pieceClass, ← map_add, ← ofMul_mul]
    congr 2
    exact Subtype.ext (map_mul (T.unitsMk k) x y)
  simp only [rationalPieceClass, h]
  exact TensorProduct.tmul_add _ _ _

/-- The class of an element congruent to the unit at the next step vanishes. -/
theorem rationalClass_eq_zero (k : ℕ+) {x : M} (hx : T.rel k x 1)
    (h : T.rel ((k : ℕ) + 1) x 1) : rationalPieceClass T k x hx = 0 := by
  have h1 : T.rel k ((1 : M) * 1) 1 := by rw [one_mul]; exact (T.rel k).refl 1
  have e := rationalClass_mul_eq_add T k (x := 1) (y := 1) ((T.rel k).refl 1)
    ((T.rel k).refl 1) h1
  simp only [one_mul] at e
  rw [rationalClass_eq_of_rel T k hx ((T.rel k).refl 1) h]
  simpa using e

/-- **The linear map of forms.** -/
theorem exists_formMap {m : ℕ} (k : ℕ+) (Form : ↥(PureBraidGroup m) → M → Prop)
    (hex : ∀ p ∈ pureLCS m k, ∃ u, Form p u)
    (huniq : ∀ p ∈ pureLCS m k, ∀ u u', Form p u → Form p u' → T.rel ((k : ℕ) + 1) u u')
    (hdeep : ∀ a : ℕ, (k : ℕ) ≤ a → a ≤ (k : ℕ) + 1 → ∀ p ∈ pureLCS m a, ∀ u, Form p u →
      T.rel a u 1)
    (hmul : ∀ p ∈ pureLCS m k, ∀ q ∈ pureLCS m k, ∀ u v w,
      Form p u → Form q v → Form (p * q) w → T.rel ((k : ℕ) + 1) w (u * v)) :
    ∃ φ : DrinfeldKohnoLieAlgebra ℚ m →ₗ[ℚ] RationalAssociatedGraded T,
      ∀ p ∈ pureLCS m k, ∀ u (hu : T.rel k u 1), Form p u →
        φ (infinitesimalClass ℚ k p) = rationalPieceClass T k u hu := by
  classical
  let f : ↥(PureBraidGroup m) → RationalAssociatedGraded T := fun p =>
    if h : ∃ u, Form p u ∧ T.rel k u 1 then
      rationalPieceClass T k h.choose h.choose_spec.2 else 0
  have hform : ∀ p ∈ pureLCS m k, ∃ u, Form p u ∧ T.rel k u 1 := by
    intro p hp
    obtain ⟨u, hu⟩ := hex p hp
    exact ⟨u, hu, hdeep k le_rfl (Nat.le_succ _) p hp u hu⟩
  have hf : ∀ p ∈ pureLCS m k, ∀ u (hu : T.rel k u 1), Form p u →
      f p = rationalPieceClass T k u hu := by
    intro p hp u hu hF
    simp only [f, dif_pos (hform p hp)]
    exact rationalClass_eq_of_rel T k _ hu (huniq p hp _ _ (hform p hp).choose_spec.1 hF)
  have hadd : ∀ p ∈ pureLCS m k, ∀ q ∈ pureLCS m k, f (p * q) = f p + f q := by
    intro p hp q hq
    obtain ⟨u, hu, hu1⟩ := hform p hp
    obtain ⟨v, hv, hv1⟩ := hform q hq
    obtain ⟨w, hw, hw1⟩ := hform _ (mul_mem hp hq)
    have huv : T.rel k (u * v) 1 := by simpa using (T.rel k).mul hu1 hv1
    rw [hf p hp u hu1 hu, hf q hq v hv1 hv, hf _ (mul_mem hp hq) w hw1 hw,
      ← rationalClass_mul_eq_add T k hu1 hv1 huv]
    exact rationalClass_eq_of_rel T k hw1 huv (hmul p hp q hq u v w hu hv hw)
  have hnext : ∀ p ∈ pureLCS m ((k : ℕ) + 1), f p = 0 := by
    intro p hp
    have hpk : p ∈ pureLCS m k := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _) hp
    obtain ⟨u, hu, hu1⟩ := hform p hpk
    rw [hf p hpk u hu1 hu]
    exact rationalClass_eq_zero T k hu1 (hdeep _ (Nat.le_succ _) le_rfl p hp u hu)
  obtain ⟨φ, hφ⟩ := DeepBraid.exists_linearMap_infinitesimalClass (F := ℚ) f hadd hnext
  exact ⟨φ, fun p hp u hu hF => (hφ p hp).trans (hf p hp u hu hF)⟩

end FiniteTypeFoundations.CylinderLie
