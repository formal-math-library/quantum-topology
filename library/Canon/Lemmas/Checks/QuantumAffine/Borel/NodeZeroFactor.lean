import Canon.Lemmas.QuantumAffine.Borel.NodeZero
import Canon.Lemmas.QuantumAffine.CategoryO.Coproduct
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# The factor of the generator of the node `0`

The generator `e_0` of the Borel algebra is determined up to a nonzero factor. The definitions of
tensor products and twists speak of all of Beck's brackets; here it is shown that any nonzero
multiple of one bracket gives the same notions.

## Main results

* `Checks.QuantumAffine.Borel.isTensorProduct_iff_smul`
* `Checks.QuantumAffine.Borel.isGradingTwist_iff_smul`
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.CategoryO TensorProduct
open PiTensorProduct (tprod)
open scoped ModuleCat

namespace Checks.QuantumAffine.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The formula of the coproduct for an element and its nonzero multiples. -/
theorem smul_tprod_eq_iff {n : ℕ} {M : Fin n → ModuleCat.{0} (borel C q)}
    {T : ModuleCat.{0} (borel C q)} (φ : (⨂[ℂ] r, M r) ≃ₗ[ℂ] T) (v : (r : Fin n) → M r)
    (k a : borel C q) {c : ℂ} (hc : c ≠ 0) :
    ((c • a) • φ (tprod ℂ v) = ∑ r, φ (tprod ℂ fun t =>
        if t < r then k • v t else if t = r then (c • a) • v t else v t)) ↔
      a • φ (tprod ℂ v) = ∑ r, φ (tprod ℂ fun t =>
        if t < r then k • v t else if t = r then a • v t else v t) := by
  have hr : ∀ r, φ (tprod ℂ fun t =>
      if t < r then k • v t else if t = r then (c • a) • v t else v t) = c • φ (tprod ℂ fun t =>
      if t < r then k • v t else if t = r then a • v t else v t) := fun r => by
    set w : (r : Fin n) → M r := fun t =>
      if t < r then k • v t else if t = r then a • v t else v t
    rw [← map_smul, ← Function.update_eq_self r w, ← MultilinearMap.map_update_smul]
    congr 2
    funext t
    obtain rfl | ht := eq_or_ne t r
    · simp [w]
    · simp [w, ht]
  rw [Finset.sum_congr rfl fun r _ => hr r, ← Finset.smul_sum, smul_assoc, smul_right_inj hc]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {l : List I} {j : I} (h : IsHighestRootPath C l j) {c : ℂ} (hc : c ≠ 0)
include hC hind hq h hc

/-- Every bracket is a nonzero multiple of every nonzero multiple of a given one. -/
theorem exists_eZeroBorel_eq_smul {l' : List I} {j' : I} (h' : IsHighestRootPath C l' j') :
    ∃ b : ℂ, b ≠ 0 ∧ eZeroBorel (q := q) h' = b • c • eZeroBorel h :=
  let ⟨b, hb, he, _⟩ := exists_toLoop_eq_smul hC hind hq h h'
  ⟨b * c⁻¹, mul_ne_zero hb (inv_ne_zero hc), by
    rw [smul_smul, inv_mul_cancel_right₀ hc]
    exact Subtype.ext he⟩

/-- **Tensor products** by any one choice of the generator `e_0`. -/
theorem isTensorProduct_iff_smul {n : ℕ} (M : Fin n → ModuleCat.{0} (borel C q))
    (T : ModuleCat.{0} (borel C q)) : Borel.IsTensorProduct C q M T ↔
      ∃ φ : (⨂[ℂ] r, M r) ≃ₗ[ℂ] T, ∀ v : (r : Fin n) → M r,
        (∀ s i, Borel.k C q s i • φ (tprod ℂ v) = φ (tprod ℂ fun r => Borel.k C q s i • v r)) ∧
        (∀ i, Borel.e C q i • φ (tprod ℂ v) = ∑ r, φ (tprod ℂ fun t =>
          if t < r then Borel.k C q 1 i • v t else if t = r then Borel.e C q i • v t else v t)) ∧
        (c • eZeroBorel (q := q) h) • φ (tprod ℂ v) = ∑ r, φ (tprod ℂ fun t =>
          if t < r then Borel.kZero C q 1 • v t
          else if t = r then (c • eZeroBorel (q := q) h) • v t else v t) := by
  refine exists_congr fun φ => forall_congr' fun v => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h0 => (smul_tprod_eq_iff φ v _ _ hc).2 (h0 l j h),
      fun h0 l' j' h' => ?_⟩
  obtain ⟨b, hb, he⟩ := exists_eZeroBorel_eq_smul hC hind hq h hc h'
  have h1 := (smul_tprod_eq_iff φ v _ _ hb).2 h0
  rw [← he] at h1
  exact h1

/-- **Twists** by any one choice of the generator `e_0`. -/
theorem isGradingTwist_iff_smul (a : ℂˣ) (M N : ModuleCat.{0} (borel C q)) :
    Borel.IsGradingTwist C q a M N ↔ ∃ φ : M ≃ₗ[ℂ] N, ∀ v : M,
      (∀ s i, φ (Borel.k C q s i • v) = Borel.k C q s i • φ v) ∧
      (∀ i, φ (Borel.e C q i • v) = Borel.e C q i • φ v) ∧
      (a : ℂ) • φ ((c • eZeroBorel (q := q) h) • v) = (c • eZeroBorel (q := q) h) • φ v := by
  have hs : ∀ (φ : M ≃ₗ[ℂ] N) (v : M) (e : borel C q) {b : ℂ}, b ≠ 0 →
      ((a : ℂ) • φ ((b • e) • v) = (b • e) • φ v ↔ (a : ℂ) • φ (e • v) = e • φ v) :=
    fun φ v e b hb => by
      rw [smul_assoc, smul_assoc, map_smul, smul_comm, smul_right_inj hb]
  refine exists_congr fun φ => forall_congr' fun v => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h0 => (hs φ v _ hc).2 (h0 l j h), fun h0 l' j' h' => ?_⟩
  obtain ⟨b, hb, he⟩ := exists_eZeroBorel_eq_smul hC hind hq h hc h'
  have h1 := (hs φ v _ hb).2 h0
  rw [← he] at h1
  exact h1

end Checks.QuantumAffine.Borel
