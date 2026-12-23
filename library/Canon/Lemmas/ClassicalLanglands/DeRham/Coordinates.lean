import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The de Rham differential in a commuting frame

Let `e` be a family of commuting elements of a Lie–Rinehart ring `L` over `A` and `N` a module
with a flat connection. On tuples from `e` the de Rham differential is the alternating sum of the
covariant derivatives of the values. When `e` is a basis, forms are their families of values on
increasing tuples, so the de Rham complex is the Koszul complex of the operators `⁅e i, ·⁆`.

## Main results

* `ClassicalLanglands.DeRhamForm.diff_apply_comp`: the formula.
* `ClassicalLanglands.DeRhamForm.formCoords`: forms in coordinates.
-/

universe u v w

noncomputable section

open Set.powersetCard

namespace ClassicalLanglands.DeRhamForm

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] {ι : Type*} (e : ι → L) (he : ∀ i j, ⁅e i, e j⁆ = 0)

include he in
/-- Along a commuting family the Lie derivative differentiates the values. -/
theorem lieDeriv_apply_comp : ∀ (p : ℕ) (i : ι) (θ : L [⋀^Fin p]→ₗ[A] N) (t : Fin p → ι),
    lieDeriv p (e i) θ (e ∘ t) = ⁅e i, θ (e ∘ t)⁆
  | 0, i, θ, t => by
    rw [Subsingleton.elim (e ∘ t) ![]]
    exact lieDeriv_zero_apply _ _
  | p + 1, i, θ, t => by
    have h := DFunLike.congr_fun (curryLeft_lieDeriv p (e i) (e (t 0)) θ) (e ∘ Fin.tail t)
    rw [he, map_zero, sub_zero, lieDeriv_apply_comp p] at h
    have ht : (Fin.cons (e (t 0)) (e ∘ Fin.tail t) : Fin (p + 1) → L) = e ∘ t := by
      rw [← Fin.comp_cons, Fin.cons_self_tail]
    simpa [Matrix.vecCons, ht] using h

include he in
/-- The de Rham differential on tuples from a commuting family. -/
theorem diff_apply_comp : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N) (t : Fin (p + 1) → ι),
    diff p θ (e ∘ t) =
      ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) • ⁅e (t j), θ (e ∘ t ∘ j.succAbove)⁆
  | 0, θ, t => by
    have h := DFunLike.congr_fun (curryLeft_diff_zero (e (t 0)) θ) (e ∘ Fin.tail t)
    have ht : (Fin.cons (e (t 0)) (e ∘ Fin.tail t) : Fin 1 → L) = e ∘ t := by
      rw [← Fin.comp_cons, Fin.cons_self_tail]
    rw [lieDeriv_apply_comp e he] at h
    rw [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, ht] at h
    rw [h, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, Subsingleton.elim (e ∘ Fin.tail t)
      (e ∘ t ∘ Fin.succAbove (0 : Fin 1))]
  | p + 1, θ, t => by
    have h := DFunLike.congr_fun (curryLeft_diff p (e (t 0)) θ) (e ∘ Fin.tail t)
    have ht : (Fin.cons (e (t 0)) (e ∘ Fin.tail t) : Fin (p + 2) → L) = e ∘ t := by
      rw [← Fin.comp_cons, Fin.cons_self_tail]
    rw [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, ht, AlternatingMap.sub_apply,
      lieDeriv_apply_comp e he, diff_apply_comp p] at h
    conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (by rw [Fin.succAbove_zero]; rfl) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, AlternatingMap.curryLeft_apply_apply]
    have hj : (Fin.cons (e (t 0)) (e ∘ Fin.tail t ∘ j.succAbove) : Fin (p + 1) → L) =
        e ∘ t ∘ j.succ.succAbove := by
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · simp [Fin.tail]
    rw [Matrix.vecCons, hj]
    rfl

/-- Forms as families of values on the increasing tuples of a basis. -/
def formCoords {I : Type*} [LinearOrder I] (b : Module.Basis I A L) (p : ℕ) :
    (L [⋀^Fin p]→ₗ[A] N) ≃ₗ[A] (Set.powersetCard I p → N) :=
  exteriorPower.alternatingMapLinearEquiv.trans ((b.exteriorPower p).constr A).symm

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
/-- A coordinate of a form is its value on the increasing tuple. -/
@[simp]
theorem formCoords_apply {I : Type*} [LinearOrder I] (b : Module.Basis I A L) (p : ℕ)
    (θ : L [⋀^Fin p]→ₗ[A] N) (s : Set.powersetCard I p) :
    formCoords b p θ s = θ (b ∘ ofFinEmbEquiv.symm s) := by
  change ((b.exteriorPower p).constr A).symm _ s = _
  rw [Module.Basis.constr_symm_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

end ClassicalLanglands.DeRhamForm

end
