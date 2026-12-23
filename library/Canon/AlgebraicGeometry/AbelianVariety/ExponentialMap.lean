import Canon.NumberTheory.EllipticCurve.Endomorphism
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The exponential map of a complex group scheme

The exponential map of a commutative group scheme `G` over `ℂ` is the homomorphism from its tangent
space at `0` to `G(ℂ)` whose differential at `0` is the identity.

## Main definitions

* `AlgebraicGeometry.pointValue P f`: the value of a regular function at an `R`-point.
* `AlgebraicGeometry.IsExponentialMap d e`: the exponential map.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj

namespace AlgebraicGeometry

open Classical in
/-- The value in `R` of a regular function `f` on an open set at an `R`-point `P` of a scheme, and
`0` if `P` does not lie in this open set.
See more: clay-harmonic-analysis-trace-formula, p. 319, prose.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
def pointValue {X : Scheme.{0}} {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X) {U : X.Opens}
    (f : Γ(X, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h f) else 0

/-- A homomorphism `e : V → G(ℂ)` is the exponential map of a commutative group scheme `G` over `ℂ`,
where `d` identifies `V` with the tangent space of `G` at `0`, if its differential at `0` is `d`:
for `f` regular near `0` the function `v ↦ f(e v)` has at `0` the derivative `v ↦ (d v)(f)`, the
coefficient of `ε` in the value of `f` at the `ℂ[ε]`-point `d v`. For the constant function `1` on
an open set this says that `e v` lies in it when `v` is small.
See more: clay-harmonic-analysis-trace-formula, p. 319, prose.
Catalogue: nt-con-exponential-uniformization-of-an-abelian-variety. -/
def IsExponentialMap {G : Over (Spec (.of ℂ))} [GrpObj G] [IsCommMonObj G] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (d : V → tangentSpace G)
    (e : V →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ G)) : Prop :=
  ∀ ⦃U : G.left.Opens⦄ (f : Γ(G.left, U)), ⊤ ≤ η[G].left ⁻¹ᵁ U →
    ∃ D : V →L[ℂ] ℂ, (∀ v, D v = (pointValue (d v).1.left f).snd) ∧
      HasFDerivAt (fun v => pointValue (e v).toMul.left f) D 0

end AlgebraicGeometry
