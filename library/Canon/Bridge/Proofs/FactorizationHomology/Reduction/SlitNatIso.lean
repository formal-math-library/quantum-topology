/-
Natural isomorphisms of cocones on the discs of the punctured plane, from one slit.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitIso

/-!
# Natural isomorphisms from one slit

Let two families of cocones on the unions of discs of the plane without its origin depend
functorially on an object.  A natural isomorphism of their legs at one slit which agrees, at every
object, with its half turn on the two half planes is that of a natural isomorphism of the families,
and natural transformations of the families which agree at one slit are equal.

* `FactorizationHomology.Bridge.DiskFunctor.PathCocone.legFunctor`: the leg as a functor of the
  cocone.
* `FactorizationHomology.Bridge.exists_natIso_of_slit`.
-/

universe uE vE uJ vJ w

open CategoryTheory
open scoped Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface DiskFunctor DiskFunctor.SliceCocone

/-- The leg at a map, as a functor of the cocone. -/
@[simps]
def DiskFunctor.PathCocone.legFunctor {C : Type*} [Category C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
    {F : DiskFunctor hC P} {M : C} {E : Type uE} [Category.{vE} E] (D : {D : C // P D})
    (f : D.1 ⟶ M) : F.PathCocone M E ⥤ (F.obj D ⥤ E) where
  obj G := G.cocone.leg D f
  map m := m.hom.app D f

variable {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  {E : Type uE} [Category.{vE} E] {J : Type uJ} [Category.{vJ} J]
  {G G' : J ⥤ F.PathCocone puncturedPlane.{w + 1} E}

/-- A natural isomorphism at one slit which agrees with its half turn on the two half planes is
that of a natural isomorphism of cocones. -/
theorem exists_natIso_of_slit
    (ζ : G ⋙ PathCocone.legFunctor planeDisks (slitHom 0) ≅
      G' ⋙ PathCocone.legFunctor planeDisks (slitHom 0))
    (hpair : ∀ (j : J) (U : {D : Surface.{w + 1} false // D.IsDiskUnion false})
      (u v : U.1 ⟶ Surface.plane false) (h : U.1 ⟶ puncturedPlane.{w + 1})
      (hu : u ≫ slitHom 0 = h) (hv : v ≫ slitHom π = h),
      crossPush (G.obj j).cocone (G'.obj j).cocone u (ζ.app j) hu =
        crossPush (G.obj j).cocone (G'.obj j).cocone v
          (((G.obj j).moveIso planeDisks (slitPath 0 π)).symm ≪≫ ζ.app j ≪≫
            (G'.obj j).moveIso planeDisks (slitPath 0 π)) hv) :
    ∃ e : G ≅ G', Functor.isoWhiskerRight e (PathCocone.legFunctor planeDisks (slitHom 0)) = ζ := by
  choose e he using fun j => exists_iso_of_slit (ζ.app j) (hpair j)
  have hh : ∀ j, (e j).hom.hom.app planeDisks (slitHom 0) = ζ.hom.app j := fun j =>
    congrArg Iso.hom (he j)
  refine ⟨NatIso.ofComponents e fun {i j} g => hom_ext_of_slit ?_, Iso.ext (NatTrans.ext
    (funext hh))⟩
  rw [PathCocone.comp_app, PathCocone.comp_app, hh, hh]
  exact ζ.hom.naturality g

end FactorizationHomology.Bridge

end
