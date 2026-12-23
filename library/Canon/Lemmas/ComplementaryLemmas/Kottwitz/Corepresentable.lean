import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf

/-!
# Group functors with a universal point
-/

open CategoryTheory

namespace ComplementaryLemmas.Kottwitz

/-- A group functor with a universal point is an affine group. -/
theorem isCorepresentable_of_universalPoint {k : Type} [CommRing k]
    {Γ : CommAlgCat.{0} k ⥤ GrpCat.{0}} {A : Type} [CommRing A] [Algebra k A]
    (U : CommAlgCat.UniversalPoint Γ A) : (Γ ⋙ forget GrpCat).IsCorepresentable :=
  (show (Γ ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k A) from
    { homEquiv := Equiv.ofBijective _ (U.bijective _)
      homEquiv_comp := fun g f => congrArg (fun φ => φ.hom U.point)
        (Γ.map_comp f g) }).isCorepresentable

end ComplementaryLemmas.Kottwitz
