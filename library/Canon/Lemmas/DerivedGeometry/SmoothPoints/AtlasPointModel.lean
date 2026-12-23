import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.Lemmas.DerivedGeometry.SmoothPoints.QuasiSmooth

/-!
# Dg models of atlas points

When a map of prestacks `χ : W ⟶ Y` and a point `w` of `W` over the animated algebra of a
semifree algebra `A` are given, the image of `w` is the point of a dg point of `Y` with algebra
`A`.  So a stack with an atlas by the images of one such point, with `A` quasi-smooth, is
quasi-smooth.

## Main results

* `DerivedGeometry.Prestack.exists_quasiSmooth_dgPoint_of_hom`
* `DerivedGeometry.Prestack.isQuasiSmoothStack_of_atlas_hom`
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open InfinityCat (IsEquivalence IsInvertibleEdge)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **The image of a point with a quasi-smooth algebra has a quasi-smooth dg model.** -/
theorem exists_quasiSmooth_dgPoint_of_hom {W : Prestack k} (χ : W ⟶ Y) (w : W.points _⦋0⦌)
    {A : (semifreeAlgebras k).Obj} (hA : DG.IsQuasiSmoothAlgebra A)
    (hw : W.proj.app _ w = (toAnimated k).app _ (algebraVertex A)) :
    ∃ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (j : Edge ((dgPoints.point Y).app _ z) ((Hom.points χ).app _ w)), IsInvertibleEdge j ∧
        DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ z)) :=
  ⟨⟨((Hom.points χ).app _ w, algebraVertex A),
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj χ) (op ⦋0⦌)) w :
        Y.proj.app _ ((Hom.points χ).app _ w) = W.proj.app _ w).trans hw⟩,
    Edge.id _, InfinityCat.isInvertibleEdge_id _, hA⟩

/-- **A stack is quasi-smooth when the image of a point with a quasi-smooth algebra is an
atlas.** -/
theorem isQuasiSmoothStack_of_atlas_hom [Algebra ℚ k] [IsNoetherianRing k]
    (hT : IsEquivalence (toAnimated k)) (hY : IsArtinStack Y)
    (hlaft : IsLocallyAlmostOfFiniteType Y) {W : Prestack k} (χ : W ⟶ Y) (w : W.points _⦋0⦌)
    {A : (semifreeAlgebras k).Obj} (hA : DG.IsQuasiSmoothAlgebra A)
    (hw : W.proj.app _ w = (toAnimated k).app _ (algebraVertex A))
    (hatlas : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => (Hom.points χ).app _ w) :
    IsQuasiSmoothStack Y :=
  isQuasiSmoothStack_of_atlas hT hY hlaft hatlas fun _ =>
    exists_quasiSmooth_dgPoint_of_hom χ w hA hw

end DerivedGeometry.Prestack

end
