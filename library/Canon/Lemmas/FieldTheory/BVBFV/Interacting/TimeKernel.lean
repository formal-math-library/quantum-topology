/-
Collapsing fields that depend polynomially on a parameter.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential

/-!
# Collapsing fields in the time

A collapsing field whose coefficients are series with polynomials in the time is a linear
operator on families of functionals.  At every time it is the collapsing field of the values of
the coefficients, its commutator with the derivative is the collapsing field of the derivatives,
and it has no term of order zero when no coefficient has one.

## Main definitions

* `BVBFV.collapseFieldLinear`: the operator of a collapsing field, as a linear map.

## Main results

* `BVBFV.evalTime_collapseField`: the operator at one time.
* `BVBFV.timeDeriv_collapseField`: its commutator with the derivative.

This file contains lemmas and auxiliary definitions only.
-/

universe u w

noncomputable section

namespace BVBFV

open Polynomial

variable {W : GradedSpace.{u}}

/-- The coefficients of a combination, mapped. -/
def mapKernel {R R' : Type*} (φ : R → R') (κ : List W.Point → List (R × List W.Point))
    (S : List W.Point) : List (R' × List W.Point) :=
  (κ S).map fun c => (φ c.1, c.2)

/-- The operator of a collapsing field, as a linear map. -/
def collapseFieldLinear {R : Type w} [CommRing R] (κ : List W.Point → List (R × List W.Point)) :
    (List W.Point → R) →ₗ[R] (List W.Point → R) where
  toFun := collapseField κ
  map_add' f g := funext fun l => by
    simp only [collapseField, Pi.add_apply, listKernelValue_add, splitSum_add]
  map_smul' a f := funext fun l => by
    simp only [collapseField, Pi.smul_apply, smul_eq_mul, listKernelValue_const_mul,
      splitSum_const_mul, RingHom.id_apply]

/-- An additive map of the values goes inside a sum over divisions, the signs being integers. -/
theorem map_splitSum {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+ R')
    (Φ : List W.Point → List W.Point → R) (l : List W.Point) :
    φ (splitSum Φ l) = splitSum (fun S T => φ (Φ S T)) l := by
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih =>
    simp only [splitSum_cons, map_add, ih, koszulSign, ← zsmul_eq_mul, map_zsmul]

/-- A homomorphism of the values maps the operator to that of the mapped coefficients. -/
theorem map_collapseField {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (κ : List W.Point → List (R × List W.Point)) (f : List W.Point → R) :
    φ ∘ collapseField κ f = collapseField (mapKernel φ κ) (φ ∘ f) := by
  funext l
  refine (map_splitSum φ.toAddMonoidHom _ l).trans (splitSum_congr fun S T _ => ?_)
  simp [listKernelValue, mapKernel, map_list_sum, List.map_map, Function.comp_def]

variable {A : Type w} [CommRing A] (κ : List W.Point → List (PowerSeries A[X] × List W.Point))

/-- **The operator at the time `c`** has the values of the coefficients at `c`. -/
theorem evalTime_collapseField (c : A) (G : List W.Point → PowerSeries A[X]) :
    evalTime c ∘ collapseFieldLinear κ G =
      collapseField (mapKernel (evalTime c) κ) (evalTime c ∘ G) :=
  map_collapseField (evalTime c) κ G

/-- **The commutator with the derivative** is the operator of the derivatives. -/
theorem timeDeriv_collapseField (G : List W.Point → PowerSeries A[X]) :
    timeDeriv ∘ collapseFieldLinear κ G - collapseFieldLinear κ (timeDeriv ∘ G) =
      collapseFieldLinear (mapKernel timeDeriv κ) G := by
  rw [sub_eq_iff_eq_add]
  funext l
  simp only [Function.comp_apply, Pi.add_apply, collapseFieldLinear, LinearMap.coe_mk,
    AddHom.coe_mk, collapseField]
  rw [map_splitSum, ← splitSum_add]
  refine splitSum_congr fun S T _ => ?_
  simp [listKernelValue, mapKernel, map_list_sum, timeDeriv_mul, List.sum_map_add, List.map_map,
    Function.comp_def]

/-- Coefficients without a term of order zero give an operator without one. -/
theorem constantCoeff_collapseField (h : ∀ S, ∀ c ∈ κ S, PowerSeries.constantCoeff c.1 = 0)
    (G : List W.Point → PowerSeries A[X]) (l : List W.Point) :
    PowerSeries.constantCoeff (collapseFieldLinear κ G l) = 0 := by
  simp only [collapseFieldLinear, LinearMap.coe_mk, AddHom.coe_mk, collapseField]
  refine (map_splitSum (R := PowerSeries A[X]) (R' := A[X])
    (PowerSeries.constantCoeff (R := A[X])).toAddMonoidHom _ l).trans ?_
  refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
  show PowerSeries.constantCoeff (listKernelValue (κ S) _) = 0
  rw [listKernelValue, map_list_sum, List.map_map]
  exact List.sum_eq_zero fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    simp [h S c hc]

end BVBFV
