/-
Change of coefficients of the series of Jacobi diagrams on the circle.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.BaseChange
import Canon.Jacobi.Algebra
import Canon.RingTheory.GradedCompletion

/-!
# Series of Jacobi diagrams on the circle under a change of coefficients

A homomorphism of rings, such as the inclusion of `ℝ` in `ℂ`, reads a series of Jacobi diagrams
on the circle with coefficients in the one ring as a series with coefficients in the other.

## Main definitions

* `StatementNotions.circleSeriesBaseChange φ`: the semilinear map of the completed spaces `A(S¹)`.
-/

noncomputable section

namespace StatementNotions

open Jacobi

variable {R S : Type*} [CommRing R] [CommRing S] [Invertible (2 : R)] [Invertible (2 : S)]
  (φ : R →+* S)

/-- The change of coefficients carries the part of degree `d` into that of degree `d`. -/
theorem baseChange_circle_mem_degreePart {d : ℕ} {x : ClosedSpace R}
    (hx : x ∈ TangleSpace.degreePart R (fun _ : Unit => SiteKind.circle) d) :
    SkeinStructure.LoopExpansion.baseChange φ (fun _ : Unit => SiteKind.circle) x ∈
      TangleSpace.degreePart S (fun _ : Unit => SiteKind.circle) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [SkeinStructure.LoopExpansion.baseChange_of]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- The change of coefficients `Â(S¹; R) → Â(S¹; S)` of series of Jacobi diagrams on the circle
along a homomorphism of rings `φ`: in every degree a combination of diagrams goes to the
combination of the same diagrams with the images of the coefficients.  This rule determines it
(`StatementNotions.circleSeriesBaseChange_eq_iff`).  For the inclusion of the real numbers in the
complex numbers it reads a real series as a complex one.

See more: standard textbooks -/
def circleSeriesBaseChange :
    GradedCompletion (TangleSpace.degreePart R (fun _ : Unit => SiteKind.circle)) →ₛₗ[φ]
      GradedCompletion (TangleSpace.degreePart S (fun _ : Unit => SiteKind.circle)) where
  toFun x :=
    ⟨PowerSeries.mk fun d => SkeinStructure.LoopExpansion.baseChange φ
        (fun _ : Unit => SiteKind.circle) (GradedCompletion.component _ d x), fun d => by
      rw [PowerSeries.coeff_mk]
      exact baseChange_circle_mem_degreePart φ (x.2 d)⟩
  map_add' x y := Subtype.ext <| PowerSeries.ext fun d => by
    rw [Subalgebra.coe_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, map_add, map_add]
  map_smul' r x := Subtype.ext <| PowerSeries.ext fun d => by
    rw [Subalgebra.coe_smul, PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      map_smul, map_smulₛₗ]

end StatementNotions

end
