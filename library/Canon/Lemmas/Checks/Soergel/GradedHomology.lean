/-
The homology of a complex whose terms are direct sums.
-/
import Canon.Lemmas.Checks.Soergel.GradedSubquotient
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of a graded complex

If the terms of a cochain complex of modules are direct sums and its differential respects them,
then its homology is the direct sum of the homologies of the summands.

## Main definitions

* `Checks.Hochschild.directSumEquivHomology`.
-/

open CategoryTheory DirectSum

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] (K : CochainComplex (ModuleCat.{0} k) ℤ)

/-- The homology of a cochain complex of modules as a quotient of a kernel. -/
def homologyEquiv {i j l : ℤ} (hi : i + 1 = j) (hl : j + 1 = l) :
    K.homology j ≃ₗ[k] LinearMap.ker (K.d j l).hom ⧸
      (LinearMap.range (K.d i j).hom).submoduleOf (LinearMap.ker (K.d j l).hom) :=
  (K.homologyIsoSc' i j l (by simp [← hi]) (by simpa using hl) ≪≫
    (K.sc' i j l).moduleCatHomologyIso).toLinearEquiv.trans
      (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _))

variable {K} {V : ℤ → ℤ → Type} [∀ a b, AddCommGroup (V a b)] [∀ a b, Module k (V a b)]
  (δ : ∀ a b b' : ℤ, b + 1 = b' → V a b →ₗ[k] V a b') (E : ∀ b, (⨁ a, V a b) ≃ₗ[k] K.X b)

/-- The homology, in degree `b`, of one summand of the complex. -/
abbrev SummandHomology (a b : ℤ) : Type :=
  LinearMap.ker (δ a b (b + 1) rfl) ⧸
    (LinearMap.range (δ a (b - 1) b (sub_add_cancel b 1))).submoduleOf
      (LinearMap.ker (δ a b (b + 1) rfl))

/-- On sums of elements of the summands the differential is the sum of the differentials of the
summands. -/
theorem d_apply_eq
    (h : ∀ a b b' hb v, K.d b b' (E b (lof k ℤ _ a v)) = E b' (lof k ℤ _ a (δ a b b' hb v)))
    {b b' : ℤ} (hb : b + 1 = b') (y : ⨁ a, V a b) :
    K.d b b' (E b y) = E b' (lmap (fun a => δ a b b' hb) y) := by
  have : (K.d b b').hom ∘ₗ (E b).toLinearMap =
      (E b').toLinearMap ∘ₗ lmap fun a => δ a b b' hb :=
    linearMap_ext k fun a => LinearMap.ext fun v => by simpa using h a b b' hb v
  exact LinearMap.congr_fun this y

/-- The map from the homology of a summand to the homology of the complex. -/
def summandInclusion
    (h : ∀ a b b' hb v, K.d b b' (E b (lof k ℤ _ a v)) = E b' (lof k ℤ _ a (δ a b b' hb v)))
    (b a : ℤ) : SummandHomology δ a b →ₗ[k] LinearMap.ker (K.d b (b + 1)).hom ⧸
      (LinearMap.range (K.d (b - 1) b).hom).submoduleOf (LinearMap.ker (K.d b (b + 1)).hom) :=
  subquotientMap ((E b).toLinearMap ∘ₗ lof k ℤ (fun a => V a b) a)
    (fun v hv => (h a b (b + 1) rfl v).trans (by rw [LinearMap.mem_ker.1 hv, map_zero, map_zero]))
    (by
      rintro _ ⟨v, rfl⟩
      exact ⟨E (b - 1) (lof k ℤ _ a v), h a (b - 1) b (sub_add_cancel b 1) v⟩)

/-- The homologies of the summands together are the homology of the complex. -/
theorem bijective_toModule_summandInclusion
    (h : ∀ a b b' hb v, K.d b b' (E b (lof k ℤ _ a v)) = E b' (lof k ℤ _ a (δ a b b' hb v)))
    (b : ℤ) : Function.Bijective (toModule k ℤ _ (summandInclusion δ E h b)) := by
  classical
  refine bijective_toModule_subquotientMap _ _ _
    (fun a => component k ℤ _ a ∘ₗ (E b).symm.toLinearMap) (fun a w hw => ?_) ?_ (fun w _ => ?_)
    (fun a v _ => ?_) (fun a a' ha v _ => ?_)
  · have hy := d_apply_eq δ E h rfl ((E b).symm w)
    rw [LinearEquiv.apply_symm_apply] at hy
    have h0 := (E (b + 1)).map_eq_zero_iff.1 (hy.symm.trans hw)
    exact congrArg (component k ℤ _ a) h0
  · rintro a _ ⟨w, rfl⟩
    have hy := d_apply_eq δ E h (sub_add_cancel b 1) ((E (b - 1)).symm w)
    rw [LinearEquiv.apply_symm_apply] at hy
    refine ⟨(E (b - 1)).symm w a, ?_⟩
    exact (congrArg (component k ℤ _ a) ((E b).symm_apply_eq.2 hy)).symm
  · refine ⟨DFinsupp.support ((E b).symm w), ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_sum]
    rw [← LinearEquiv.eq_symm_apply]
    exact DirectSum.sum_support_of _
  · simp [component.lof_self]
  · simp [component.of, Ne.symm ha]

/-- The homology of a complex whose terms are direct sums, with a compatible differential, is the
direct sum of the homologies of the summands. -/
def directSumEquivHomology
    (h : ∀ a b b' hb v, K.d b b' (E b (lof k ℤ _ a v)) = E b' (lof k ℤ _ a (δ a b b' hb v)))
    (b : ℤ) : (⨁ a, SummandHomology δ a b) ≃ₗ[k] K.homology b :=
  (LinearEquiv.ofBijective _ (bijective_toModule_summandInclusion δ E h b)).trans
    (homologyEquiv K (sub_add_cancel b 1) rfl).symm

end Checks.Hochschild
