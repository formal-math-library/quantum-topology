import Canon.HigherFusion.FusionTwo.Classification.Parity
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The spectrum of a symmetric tensor category

The spectrum `Spec E` of a symmetric linear monoidal category is the groupoid of linear symmetric
monoidal functors `E ⥤ sVect`, with the action of `Bℤ/2` by postcomposition, in which the
non-trivial element is the parity automorphism of `sVect`.  A braided linear functor `E ⥤ F`
restricts spectra, `Spec F ⟶ Spec E`.

## Main definitions

* `HigherFusion.SuperFiberFunctor k E`: linear symmetric monoidal functors `E ⥤ sVect`.
* `HigherFusion.spec k E`: the superspace `Spec E`.
* `HigherFusion.SuperFiberFunctor.restrict`, `HigherFusion.specMap`: restriction along a functor.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory

namespace HigherFusion

open TensorCat

variable (k : Type w) [Field k]

/-- A linear symmetric monoidal functor from `E` to super vector spaces, bundled: an object of
the groupoid `Spec E`.

See more: dhjnppry-classification-fusion-2 p.8
See more: dhjnppry-classification-fusion-2 p.43
Convention: a symmetric monoidal functor is a braided strong monoidal functor. -/
structure SuperFiberFunctor (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] where
  /-- The functor. -/
  functor : E ⥤ (SuperVec k).1
  /-- It is braided monoidal. -/
  [braided : functor.Braided]
  /-- It is linear. -/
  linear : functor.Additive ∧ functor.Linear k

namespace SuperFiberFunctor

variable {k} {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

instance instBraided (F : SuperFiberFunctor k E) : F.functor.Braided := F.braided

/-- A morphism of the groupoid `Spec E`: a monoidal natural isomorphism.

See more: dhjnppry-classification-fusion-2 p.43
See more: dhjnppry-classification-fusion-2 p.8 -/
@[ext]
structure Hom (F G : SuperFiberFunctor k E) where
  /-- The natural isomorphism. -/
  iso : F.functor ≅ G.functor
  /-- It is monoidal. -/
  [isMonoidal : NatTrans.IsMonoidal iso.hom]

instance groupoid : Groupoid (SuperFiberFunctor k E) where
  Hom := Hom
  id F := { iso := Iso.refl F.functor, isMonoidal := by dsimp; infer_instance }
  comp f g := { iso := f.iso ≪≫ g.iso,
                isMonoidal := by have := f.isMonoidal; have := g.isMonoidal; dsimp; infer_instance }
  id_comp f := Hom.ext (Iso.refl_trans _)
  comp_id f := Hom.ext (Iso.trans_refl _)
  assoc f g h := Hom.ext (Iso.trans_assoc _ _ _)
  inv f := { iso := f.iso.symm, isMonoidal := by have := f.isMonoidal; dsimp; infer_instance }
  inv_comp f := Hom.ext (Iso.symm_self_id _)
  comp_inv f := Hom.ext (Iso.self_symm_id _)

/-- Postcomposition with the parity automorphism of super vector spaces. -/
def parityAction : IdInvolution (SuperFiberFunctor k E) where
  app F :=
    { iso := (Functor.rightUnitor F.functor).symm ≪≫
        Functor.isoWhiskerLeft F.functor (parity k).natIso ≪≫ Functor.rightUnitor F.functor
      isMonoidal := by
        dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
        infer_instance }
  naturality {F G} f := Hom.ext (Iso.ext (NatTrans.ext (funext fun e => by
    change f.iso.hom.app e ≫ 𝟙 _ ≫ (parity k).toIdInvolution.app _ ≫ 𝟙 _ =
      (𝟙 _ ≫ (parity k).toIdInvolution.app _ ≫ 𝟙 _) ≫ f.iso.hom.app e
    simp [(parity k).toIdInvolution.naturality (f.iso.hom.app e)])))
  square F := Hom.ext (Iso.ext (NatTrans.ext (funext fun e => by
    change (𝟙 _ ≫ (parity k).toIdInvolution.app _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ (parity k).toIdInvolution.app _ ≫ 𝟙 _ = 𝟙 _
    simp [(parity k).toIdInvolution.square])))

variable {E' : Type u'} [Category.{v'} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] (π : E ⥤ E') [π.Braided] [π.Additive] [π.Linear k]

/-- Precomposition with a braided linear functor `π : E ⥤ E'`, as a functor from the spectrum of
`E'` to that of `E`.

See more: dhjnppry-classification-fusion-2 p.43
See more: dhjnppry-classification-fusion-2 p.9 -/
def restrict : SuperFiberFunctor k E' ⥤ SuperFiberFunctor k E where
  obj F :=
    { functor := π ⋙ F.functor
      linear := by
        have := F.linear.1
        have := F.linear.2
        exact ⟨inferInstance, inferInstance⟩ }
  map f :=
    { iso := Functor.isoWhiskerLeft π f.iso
      isMonoidal := by have := f.isMonoidal; dsimp; infer_instance }
  map_id _ := Hom.ext (Iso.ext rfl)
  map_comp _ _ := Hom.ext (Iso.ext rfl)

/-- Restriction commutes with the actions by parity. -/
theorem restrict_parityAction (F : SuperFiberFunctor k E') :
    (restrict π).map (parityAction.app F) = parityAction.app ((restrict π).obj F) :=
  Hom.ext (Iso.ext (NatTrans.ext (funext fun _ => rfl)))

end SuperFiberFunctor

variable (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The superspace `Spec E` of a symmetric tensor category `E`: the classifying space of the
groupoid of linear symmetric monoidal functors `E ⥤ sVect` and monoidal isomorphisms, with
`Aut^br(sVect) = Bℤ/2` acting by postcomposition.

See more: dhjnppry-classification-fusion-2 p.8
See more: dhjnppry-classification-fusion-2 p.43
Convention: a space is a simplicial set, here the nerve of the groupoid; defined for any braided linear monoidal category, it is the source's for a symmetric multifusion one over an algebraically closed field of characteristic zero. -/
noncomputable def spec : Superspace :=
  (SuperFiberFunctor.parityAction : IdInvolution (SuperFiberFunctor k E)).superspace

variable {k E} {E' : Type u} [Category.{v} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] (π : E ⥤ E') [π.Braided] [π.Additive] [π.Linear k]

/-- The map of superspaces `Spec E' ⟶ Spec E` induced by a braided linear functor.

See more: dhjnppry-classification-fusion-2 p.43
See more: dhjnppry-classification-fusion-2 p.9 -/
noncomputable def specMap : spec k E' ⟶ spec k E :=
  IdInvolution.superspaceMap (SuperFiberFunctor.restrict π)
    (SuperFiberFunctor.restrict_parityAction π)

end HigherFusion
