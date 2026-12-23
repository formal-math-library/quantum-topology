/-
The 3-sphere with a ribbon graph as a closed decorated cobordism, and its invariant `Z`.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The 3-sphere as a closed decorated cobordism

The 3-sphere, charted over the half-space, is the bordism `BordismB.sphere 2` from the empty
surface to itself.  A closed ribbon diagram `Λ` of the cube, with colours homogeneous of degree
`0` and one of them projective, draws in it a ribbon graph; with the zero class and a weight `n`
this is a closed decorated cobordism, and its invariant `Z` is `δ ^ n · η · F'(Λ)`: the first
Betti number of the 3-sphere vanishes and the invariant `N` of the graph is the renormalised
invariant `F'` of `Λ`.

## Main definitions

* `CGP.DecoratedCobordism.sphere Λ hdeg hΛ n`: the 3-sphere with the graph drawn by `Λ`, the
  zero class and the weight `n`.

## Main results

* `AlgebraicTopology.bettiNumber_one_of_simplyConnectedSpace`: the first Betti number of a
  simply connected space is `0`.
* `CGP.DecoratedCobordism.isValue_sphere`: `Z(S³, Λ, 0, n) = δ ^ n · η · F'(Λ)`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

noncomputable section

universe u

/-- The first Betti number of a simply connected space is `0`. -/
theorem AlgebraicTopology.bettiNumber_one_of_simplyConnectedSpace (X : Type u)
    [TopologicalSpace X] [SimplyConnectedSpace X] : bettiNumber 1 X = 0 :=
  haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := X)
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
  bettiNumber_eq_zero_of_subsingleton 1 X

/-- The sphere of dimension `m + 2`, as a bordism, is simply connected. -/
instance BordismB.simplyConnectedSpace_sphere_carrier (m : ℕ) :
    SimplyConnectedSpace (BordismB.sphere (m + 1)).carrier :=
  haveI := EuclideanSpace.simplyConnectedSpace_sphere (n := m + 1 + 1) (by omega)
  inferInstanceAs (SimplyConnectedSpace (Manifold.OverHalfSpace (m + 1 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1 + 1))) 1)))

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

/-- The 3-sphere with the ribbon graph drawn by a closed ribbon diagram `Λ` of the cube, the zero
class and the weight `n`, as a closed decorated cobordism from the empty decorated surface to
itself.  The colours of `Λ` are homogeneous of degree `0` and one of them is projective. -/
def sphere (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  ofClosed (BordismB.sphere 2) (halfSpaceSphereDrawing Λ) hdeg
    (fun x => by
      obtain ⟨ρ, hρ⟩ := hΛ
      exact ⟨ρ, 1 / 2, ⟨by norm_num, by norm_num⟩,
        by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, hρ⟩) n

/-- The invariant `Z` of the 3-sphere with the graph drawn by a closed diagram `Λ`, the zero
class and the weight `n`, for `r` not divisible by `4`: if `x` is a value of the renormalised
invariant `F'` on `Λ`, then `δ ^ n · η · x` is a value of `Z`. -/
theorem isValue_sphere (h4 : ¬ 4 ∣ r)
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n : ℤ) {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) :
    (sphere Λ hdeg hΛ n).IsValue ((lambda r * deltaPlus r) ^ n * (eta r * x)) := by
  have hc : IsCompatible r ((halfSpaceSphereGraph Λ).mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop) 0 :=
    isCompatible_zero_mapDiffeomorph (halfSpaceSphereDrawing Λ) hdeg _ _
  have hv : IsTripleValue ((halfSpaceSphereGraph Λ).mapDiffeomorph
      (Manifold.diffeomorphOpensTop (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier ∞)
      (BordismB.sphere 2).orientation.preserves_diffeomorphOpensTop) 0 x :=
    Or.inl (isSurgeryValue_zero_of_emptyTube h4 hc
      ((isSurgeryPresentation_halfSpaceSphereGraph Λ (fun i : Fin 0 => i.elim0)).comp_diffeomorph _ _) hΛ hx)
  have h := isValue_ofClosed hx.1 h4 (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r)
    (BordismB.sphere 2) (halfSpaceSphereDrawing Λ) hdeg
    (fun x => by
      obtain ⟨ρ, hρ⟩ := hΛ
      exact ⟨ρ, 1 / 2, ⟨by norm_num, by norm_num⟩,
        by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, hρ⟩) n
    (v := x) hv
  have e : (lambda r * deltaPlus r) ^ n * (eta r * x) = (lambda r * deltaPlus r) ^ n *
      (eta r * lambda r ^ (bettiNumber 1 (BordismB.sphere 2).carrier).toNat * x) := by
    rw [bettiNumber_one_of_simplyConnectedSpace, map_zero, pow_zero, mul_one]
  rw [e]
  exact h

end DecoratedCobordism

end CGP
