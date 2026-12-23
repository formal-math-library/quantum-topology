import Canon.Lemmas.ComplementaryLemmas.EtaleAction.RationalDegreeZero
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RepresentationTheory.Intertwining

/-!
# The cohomology of geometrically connected schemes in degree zero

## Main definitions

* `ComplementaryLemmas.EtaleAction.connectedEquiv`: for a geometrically connected scheme `X` over `K` the
  group `Gal(K̄/K)` acts trivially on `H⁰(X_{K̄}, ℚ_ℓ) = ℚ_ℓ`.
-/

open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [GeometricallyConnected f]

instance : ConnectedSpace (geometricBaseChange f) :=
  GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)

/-- For a geometrically connected scheme `X` over `K` the group `Gal(K̄/K)` acts trivially on
`H⁰(X_{K̄}, ℚ_ℓ) = ℚ_ℓ`. -/
def connectedEquiv (ℓ : ℕ) [Fact ℓ.Prime] : (galoisRep f ℓ 0).Equiv
    (.trivial ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ℚ_[ℓ]) :=
  let := uniqueOfSubsingleton (Classical.arbitrary (ConnectedComponents (geometricBaseChange f)))
  .mk ((functionsEquiv _ ℓ).trans (LinearEquiv.funUnique _ ℚ_[ℓ] ℚ_[ℓ])) fun σ ↦
    LinearMap.ext fun h ↦ (functionsEquiv_ellAdicMap ℓ (geometricBaseChangeMap f σ) h _).trans
      (congrArg (functionsEquiv _ ℓ h) (Subsingleton.elim _ _))

end ComplementaryLemmas.EtaleAction
