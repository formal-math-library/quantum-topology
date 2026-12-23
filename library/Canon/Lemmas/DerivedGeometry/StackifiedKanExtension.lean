import Canon.DerivedGeometry.ClassicalAmong.KanExtension
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# The stackified left Kan extension as a composite

The derived stack that a prestack on ordinary algebras generates is the sheafification of its left
Kan extension to animated algebras.

See more: Gaitsgory and Rozenblyum, *A Study in Derived Algebraic Geometry*, volume I, Chapter 2,
2.6.1.

## Main results

* `DerivedGeometry.isStackifiedKanExtension_comp_iff`: the two descriptions agree.
-/

universe u

open CategoryTheory SSet

namespace DerivedGeometry

/-- **The stackified left Kan extension is the sheafification of the left Kan extension**: if `κ`
exhibits the prestack `P` as the left Kan extension of `X` to animated algebras, then a map `ξ` from
`P` to `Y` after `κ` exhibits `Y` as the stackified left Kan extension of `X` exactly when `ξ`
exhibits `Y` as the derived stack that `P` generates. -/
theorem isStackifiedKanExtension_comp_iff {k : Type u} [CommRing k]
    {X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1})} (hX : leftFibrations X.hom)
    {P Y : Over (animatedAlgebras k)}
    {κ : X ⟶ (Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).obj P}
    (hκ : IsUniversalMapTo ⊤ (((Over.mapPullbackAdj _).homEquiv X P).symm κ)) (ξ : P ⟶ Y) :
    IsStackifiedKanExtension (κ ≫ (Over.pullback _).map ξ) ↔ IsUniversalMapTo IsDerivedStack ξ := by
  rw [IsStackifiedKanExtension, Adjunction.homEquiv_naturality_right_symm]
  exact (and_iff_right hX).trans (and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun Z => forall₂_congr fun hZ _ =>
      ⟨fun h => (hκ.2.2 Z hZ trivial).of_comp_left h, (hκ.2.2 Z hZ trivial).comp⟩)

end DerivedGeometry
