import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.LinePoint
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.TwoConnections

/-!
# Tests of the factorization algebra of an affine D-scheme

* For a D-scheme over the affine line, the points of the factorization space over a point of the
  line are the points of the scheme.
* The factorization space of `X` itself is the Ran space.
* On the same scheme, two connections can give different factorization spaces.
-/

namespace ComplementaryLemmas.ArcPoint

universe u

open CategoryTheory Opposite Polynomial AlgebraicGeometry AlgebraicGeometry.Prestack
open HorizontalSection

variable {k : Type u} [CommRing k]

/-- Over a point `b : S → X` of the line, the points of the factorization space of `Spec A` are the
maps `S → Spec A` over `b`. -/
theorem existsUnique_point [Algebra ℚ k] {A : Type u} [CommRing A] [Algebra k[X] A] [Algebra k A]
    [IsScalarTower k k[X] A] (c : FlatConnection k k[X] A)
    {S : AffineOver (Spec (CommRingCat.of k))} (b : functionsOn S) (φ : A →+* functionsOn S)
    (hφ : ∀ p, φ (algebraMap k[X] A p) = aeval b p) :
    ∃! t : c.fact.space.obj (op S), ∃ h : c.fact.toRan.app _ t = ranLinePoint b,
      value t b h = φ :=
  existsUnique_fact_value c b φ hφ

/-- The factorization space of `X` is the Ran space of `X`. -/
theorem bijective_toRan {R : Type u} [CommRing R] [Algebra k R] (c : FlatConnection k R R)
    (S : (AffineOver (Spec (CommRingCat.of k)))ᵒᵖ) : Function.Bijective (c.fact.toRan.app S) := by
  have h (θ) (a : R) : AlgHom.id R R (c θ a) = θ (AlgHom.id R R a) :=
    (c.apply_lie a θ).symm
  exact ⟨fun t t' e => Agree.eq (fun _ _ _ => Subsingleton.elim _ _) e, fun x =>
    ⟨ofHorizontal (AlgHom.id R R) h x, rfl⟩⟩

end ComplementaryLemmas.ArcPoint

namespace ComplementaryLemmas

open CategoryTheory Polynomial AlgebraicGeometry HorizontalSection

/-- Two connections on the affine plane over the line give factorization spaces that are not
isomorphic over the Ran space. -/
theorem exists_fact_not_iso : ∃ c₀ c₁ : FlatConnection ℚ ℚ[X] ℚ[X][X],
    ∀ e : c₀.fact.space ≅ c₁.fact.space, e.hom ≫ c₁.fact.toRan ≠ c₀.fact.toRan :=
  ⟨lineConnection (fibreDerivation 0) (fibreDerivation_C 0),
    lineConnection (fibreDerivation X) (fibreDerivation_C X),
    ArcPoint.hom_comp_toRan_ne (by rw [lineConnection_derivative, fibreDerivation_X])
      (by rw [lineConnection_derivative, fibreDerivation_X])⟩

end ComplementaryLemmas
