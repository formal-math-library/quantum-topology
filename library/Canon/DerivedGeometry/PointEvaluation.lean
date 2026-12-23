import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.DGPointRing
import Canon.DerivedGeometry.SimplicialAlgebras
import Canon.Lemmas.DerivedGeometry.PointRingFunctor

/-!
# Evaluation at points with values in ordinary algebras

A map `a` in the homotopy category of points of a prestack, from the point under a dg point `w`
to a point `σ` over the constant simplicial algebra of an algebra `K`, gives on `π₀` a map from
`H₀` of the dg algebra of `w` to `K`: evaluation at `σ`.

## Main definitions

* `DerivedGeometry.Prestack.dgPoints.IsEvaluationAlong a θ`: `θ` is evaluation along `a`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {K : CommAlgCat.{u} k}

/-- The component of an element of `K` in the ring of a point over the constant simplicial
algebra of `K`. -/
def constantComponent {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))) (c : K) :
    pointRing (animatedAlgebras.piZero k) Y.proj σ :=
  cast (congrArg (fun z => ((nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) z) :
      CommAlgCat.{u} k) : Type u)) hσ.symm)
    (π₀.mk (X := (((simplicialPoints k).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)).obj
      (op ⟨1⟩)).obj) (fun _ => c))

/-- `θ` is *evaluation along* the map `a` from the point of the dg point `w` to `σ`: the point
`σ` lies over the constant simplicial algebra of `K`, and the map of `a` on `π₀` takes the
component of a cycle to the constant at the value of `θ` on its class.

So `θ` is the map from `H₀` to `K` that `a` induces on `π₀`.  If `w` is a chart `Spec A ⟶ Y`, then
`a` is a point of `Spec A` with values in `K` that lies over the point `σ` of `Y`, and `θ` takes a
function on `Spec A` to its value there.

See more: standard textbooks
Convention: θ is the map from H₀ to K that a induces on π₀; a is a map of the homotopy category of the points of Y, on which the rings π₀ of the points are a functor; σ lies over K as a constant simplicial algebra. -/
def dgPoints.IsEvaluationAlong [Algebra ℚ k] {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {σ : Y.points _⦋0⦌} (a : SSet.hoObj w.1.1 ⟶ SSet.hoObj σ)
    (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K) : Prop :=
  ∃ hσ, ∀ x, ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map a).hom
      (dgPoints.cycleComponent w x) =
    constantComponent (σ := σ) (K := K) hσ (θ (toZeroHomology _ x))

end DerivedGeometry.Prestack

end
