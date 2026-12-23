/-
The weight of a loop of two bent cylinders.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Monoidal
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# The weight of a loop of two bent cylinders

Where a cylinder with both ends outgoing meets one with both ends incoming, the classes that
extend over either side are those with equal restrictions to the two copies of the surface, on
which the intersection form is zero.  So the Maslov index of the gluing vanishes.

## Main results

* `LinearMap.BilinForm.maslovIndexB_eq_zero_of_le`
* `BordismB.maslovIndexB_bentCylinder_loop`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set Function

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The index vanishes when the first and the third subspace lie in one on which the form is
zero. -/
theorem maslovIndexB_eq_zero_of_le (B : LinearMap.BilinForm ℝ V) {L₁ L L₃ R : Submodule ℝ V}
    (hR : ∀ a ∈ R, ∀ b ∈ R, B a b = 0) (h₁ : L₁ ≤ R) (h₃ : L₃ ≤ R) :
    B.maslovIndexB L₁ L L₃ = 0 := by
  have h0 : maslovForm B L₁ L L₃ = 0 := by
    ext x
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := x
    have hx' : x₁ ∈ L₁ ∧ x₂ ∈ L ∧ x₁ + x₂ ∈ L₃ := by
      simpa [maslovDomain, Submodule.mem_prod, and_assoc] using hx
    have hz := h₃ hx'.2.2
    have := hR x₂ (by simpa using R.sub_mem hz (h₁ hx'.1)) (x₁ + x₂) hz
    simpa [maslovForm] using this
  have hneg : -(0 : QuadraticForm ℝ (maslovDomain L₁ L L₃)) = 0 := by
    ext x
    simp
  have h1 : sigNeg (0 : QuadraticForm ℝ (maslovDomain L₁ L L₃)) =
      sigPos (0 : QuadraticForm ℝ (maslovDomain L₁ L L₃)) := by
    rw [← sigPos_neg, hneg]
  rw [maslovIndexB, h0, h1, sub_self]

end LinearMap.BilinForm

namespace BordismB

open ClosedOrientedManifold

/-- **The index of the loop of two bent cylinders is zero.** -/
theorem maslovIndexB_bentCylinder_loop (S : ExtendedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (S.sum S.reverse).surface.carrier ℝ 1)}
    (hβ : (S.sum S.reverse).surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.maslovIndexB
      ((cylinder S.surface).bendIn.pushLagrangian ExtendedSurface.empty.lagrangian)
      (S.sum S.reverse).lagrangian
      (((cylinder S.surface).bendOut.relabelIn (sumComm S.surface S.surface.reverse)
        (preserves_sumComm S.surface S.surface.reverse)).pullLagrangian
          ExtendedSurface.empty.lagrangian) = 0 := by
  obtain ⟨β₀, hβ₀, hL, -⟩ := ExtendedSurface.empty.surface.isLagrangian_of_isEmpty ⊤
  have hzero : ∀ x y, β₀ x y = 0 := fun x y => hL x Submodule.mem_top y Submodule.mem_top
  have hcomp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z)) (v : singularCohomologyB ℝ Z ℝ 1),
      singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 g v) =
        singularCohomologyB.map ℝ ℝ 1 (g.comp f) v := fun f g v =>
    (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 g f) v).symm
  let W := (cylinder S.surface).bendIn
  let ι : C((S.sum S.reverse).surface.carrier, (cylinder S.surface).carrier) := W.outEnd
  refine LinearMap.BilinForm.maslovIndexB_eq_zero_of_le β
    (R := LinearMap.range (singularCohomologyB.map ℝ ℝ 1 ι)) ?_
    LinearMap.map_le_range ?_
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    exact (intersectionForm_map_outEnd (k := 1) W hβ₀ hβ c d).trans (hzero _ _)
  · rintro _ ⟨c, -, rfl⟩
    let ι' : C((S.sum S.reverse).surface.carrier, (cylinder S.surface).carrier) :=
      ((cylinder S.surface).bendOut.relabelIn (sumComm S.surface S.surface.reverse)
        (preserves_sumComm S.surface S.surface.reverse)).inEnd
    refine ⟨c, (bijective_prod_map_sumInl_map_sumInr S.surface S.surface.reverse).1
      (Prod.ext ?_ ?_)⟩
    · refine (hcomp _ ι c).trans (Eq.trans ?_ (hcomp _ ι' c).symm)
      exact (LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd S.surface ℝ ℝ 1) c).symm
    · refine (hcomp _ ι c).trans (Eq.trans ?_ (hcomp _ ι' c).symm)
      exact LinearMap.congr_fun (map_inEnd_cylinder_eq_map_outEnd S.surface ℝ ℝ 1) c

end BordismB

end
