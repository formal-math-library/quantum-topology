import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Mathlib.CategoryTheory.Limits.Shapes.Images

open CategoryTheory Limits

namespace CategoryTheory

namespace NatTrans

variable {C E : Type*} [Category* C] [Category* E] [HasImages E] [HasImageMaps E] {F G : C ⥤ E}

/-- The pointwise image of a natural transformation `α : F ⟶ G`: the functor sending `X` to the
image `image (α.app X)` of its component, and `f : X ⟶ Y` to the map induced on images by the
naturality square of `α` at `f`. Applied to the comparison morphism `ᵖj_! ⟶ ᵖj_*` it is BBD's
`ᵖj_{!*}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 1.4.22.
Catalogue: rt-def-intermediate-extension-2. -/
noncomputable def pointwiseImage (α : F ⟶ G) : C ⥤ E where
  obj X := image (α.app X)
  map {X Y} f := image.map (Arrow.homMk' (F.map f) (G.map f) (α.naturality f))
  map_id X := by
    rw [← cancel_mono (image.ι (α.app X))]
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, CategoryTheory.Functor.map_id,
      image.map_homMk'_ι, Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f f' := by
    rw [← cancel_mono (image.ι (α.app Z))]
    simp only [Functor.map_comp, Category.assoc, image.map_homMk'_ι]
    rw [reassoc_of% (image.map_homMk'_ι (α.naturality f))]

@[simp] lemma pointwiseImage_obj (α : F ⟶ G) (X : C) :
    (pointwiseImage α).obj X = image (α.app X) := rfl

@[simp] lemma pointwiseImage_map (α : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    (pointwiseImage α).map f =
      image.map (Arrow.homMk' (F.map f) (G.map f) (α.naturality f)) := rfl

/-- The epimorphic part `F ⟶ pointwiseImage α` of the image factorisation of `α`, with
component `factorThruImage (α.app X)`; for `α = (ᵖj_! ⟶ ᵖj_*)` it is `ᵖj_!B ⟶ ᵖj_{!*}B` of
(1.4.22.1).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 1.4.22.
Catalogue: rt-def-intermediate-extension-2. -/
noncomputable def toPointwiseImage (α : F ⟶ G) : F ⟶ pointwiseImage α where
  app X := factorThruImage (α.app X)
  naturality {X Y} f := (cancel_mono (image.ι (α.app Y))).1 (by
    simp only [NatTrans.pointwiseImage_obj, Category.assoc, image.fac, NatTrans.naturality,
      NatTrans.pointwiseImage_map, image.map_homMk'_ι, image.fac_assoc])

/-- The monomorphic part `pointwiseImage α ⟶ G` of the image factorisation of `α`, with
component `image.ι (α.app X)`; for `α = (ᵖj_! ⟶ ᵖj_*)` it is `ᵖj_{!*}B ⟶ ᵖj_*B` of
(1.4.22.1).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 1.4.22.
Catalogue: rt-def-intermediate-extension-2. -/
noncomputable def pointwiseImageι (α : F ⟶ G) : pointwiseImage α ⟶ G where
  app X := image.ι (α.app X)
  naturality {X Y} f := by
    simp only [NatTrans.pointwiseImage_obj, NatTrans.pointwiseImage_map, image.map_homMk'_ι]

@[simp] lemma toPointwiseImage_app (α : F ⟶ G) (X : C) :
    (toPointwiseImage α).app X = factorThruImage (α.app X) := rfl

@[simp] lemma pointwiseImageι_app (α : F ⟶ G) (X : C) :
    (pointwiseImageι α).app X = image.ι (α.app X) := rfl

end NatTrans

namespace Triangulated

namespace Recollement

variable {DF D DU : Type*} [Category* DF] [Category* D] [Category* DU] [Preadditive DF]
  [Preadditive D] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D] [Pretriangulated DU] [IsTriangulated D]
  (R : Recollement DF D DU) {tU : TStructure DU} {tF : TStructure DF}

/-- The intermediate extension functor `ᵖj_{!*} : C_U ⥤ C` (prolongement intermédiaire) of a
recollement `R`, for a t-structure `tU` on `D_U` with heart `C_U` and the glued t-structure `g`
on `D` with heart `C`: it sends `B` to the image, formed in `C`, of the perverse comparison
morphism (1.4.21.3) `ᵖj_!B ⟶ ᵖj_*B`, so that the canonical morphism (1.4.6.2) `j_!B ⟶ j_*B`
factors as `j_!B ⟶ ᵖj_!B ⟶ ᵖj_{!*}B ⟶ ᵖj_*B ⟶ j_*B` (1.4.22.1). Images in `C` are hypotheses
(the heart is abelian by BBD 1.3.6, not yet in Mathlib).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Définition 1.4.22.
Catalogue: rt-def-intermediate-extension-2. -/
noncomputable def pIntermediateExtension (g : R.GluedTStructure tU tF)
    [HasImages g.t.heart.FullSubcategory] [HasImageMaps g.t.heart.FullSubcategory] :
    tU.heart.FullSubcategory ⥤ g.t.heart.FullSubcategory :=
  NatTrans.pointwiseImage (R.pHeartCanonicalMap g)

end Recollement

end Triangulated

end CategoryTheory
