import Canon.ClassicalLanglands.WeilPairing.Statements
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Scalar
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.Twist

/-!
# The determinant of cohomology and the Weil pairing: proof

The five properties of `D(E)` for vector bundles on `X × S`, proved over two affine charts of the
curve.

## Main statements

* `AlgebraicGeometry.detCohomology_weilPairing_proved`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry.DetCohomology Scheme.Modules

/-- The determinant of cohomology of vector bundles on `X × S` is a line bundle, commutes with
base change, is multiplicative, satisfies duality and the formula for twists by a line bundle.

Route: the source asserts the five properties, proving none; all are proved on a cover of the
curve by two affine charts with inverse coordinates. The line bundle and its base change are
`isInvertible_detCohomology_curve` and `existsUnique_isDetBaseChange_curve`, from resolutions of
the two-term complex of the charts. Multiplicativity is `exists_isNaturalMultiplicativity`, from
resolutions adapted to a short exact sequence. For (1.7), `exists_isNaturalDuality` pairs the
two-term complexes by the residue of the canonical form. For (1.8), in place of the reduction to
filtrations by line bundles, `exists_isTwistScalar` compares the two sides in resolutions by the
ratio of maps given by sections of a high twist of the line bundle, made independent of the
sections by a polynomial of unit content, and `exists_isNaturalTwist_of_scalar` glues. -/
theorem detCohomology_weilPairing_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] :
    (∀ (S : Over (Spec (.of k))) (E : (Limits.pullback f S.hom).Modules), E.IsVectorBundle →
      IsInvertible (detCohomology f S E)) ∧
    (∀ (S S' : Over (Spec (.of k))) (φ : S' ⟶ S) (E : (Limits.pullback f S.hom).Modules),
      E.IsVectorBundle → ∃! β : (pullback φ.left).obj (detCohomology f S E) ≅ detCohomology f S'
          ((pullback (Limits.pullback.lift (Limits.pullback.fst f S'.hom)
            (Limits.pullback.snd f S'.hom ≫ φ.left)
            (by rw [Category.assoc, Over.w φ]; exact Limits.pullback.condition))).obj E),
        IsDetBaseChange φ E β.hom) ∧
    (∃ μ, IsNaturalMultiplicativity f μ) ∧
    (∃ ν, IsNaturalDuality f (Scheme.canonicalBundle f) ν) ∧
    (∃ τ, IsNaturalTwist f τ) :=
  ⟨fun _ _ hE => isInvertible_detCohomology_curve hE,
    fun _ _ φ _ hE => existsUnique_isDetBaseChange_curve hE φ,
    exists_isNaturalMultiplicativity f, exists_isNaturalDuality f,
    exists_isNaturalTwist_of_scalar (exists_isTwistScalar f).choose_spec⟩

end AlgebraicGeometry
