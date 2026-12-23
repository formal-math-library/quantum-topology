import Canon.Topology.Category.TopCommRingCat.Limits
import Canon.AlgebraicGeometry.Adic.StructurePresheaf
import Mathlib.CategoryTheory.Sites.CompatiblePlus
import Mathlib.CategoryTheory.Sites.CompatibleSheafification
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.Geometry.RingedSpace.SheafedSpace

universe v u

namespace IndSheafify

open CategoryTheory Limits Opposite

variable {C : Type u} [Category.{v} C] [HasLimits C]
variable {S : Type v} [SmallCategory S] (J : GrothendieckTopology S)

/-- The sheafification `J.sheafify P` (the plus construction applied twice) of a presheaf `P`
with values in ind-objects of a category with limits is a sheaf. The check runs through the
inclusion of `Ind C` into presheaves of types on `C` and evaluation at each object, which
preserve the limits and filtered colimits of the construction, so that the values become the
sheafification of presheaves of types.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem isSheaf_sheafify (P : Sᵒᵖ ⥤ Ind C) : Presheaf.IsSheaf J (J.sheafify P) := by
  rw [Presheaf.isSheaf_iff_isLimit]
  intro X R hR
  refine ⟨isLimitOfReflects (Ind.inclusion C) ?_⟩
  apply evaluationJointlyReflectsLimits
  intro c
  let G : Ind C ⥤ Type v := Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj c
  have e : J.plusObj (J.plusObj P) ⋙ G ≅ J.plusObj (J.plusObj (P ⋙ G)) :=
    J.plusCompIso G (J.plusObj P) ≪≫ (J.plusFunctor (Type v)).mapIso (J.plusCompIso G P)
  have hG : Presheaf.IsSheaf J (J.plusObj (J.plusObj P) ⋙ G) :=
    (Presheaf.isSheaf_of_iso_iff e).2 (GrothendieckTopology.Plus.isSheaf_plus_plus J (P ⋙ G))
  rw [Presheaf.isSheaf_iff_isLimit] at hG
  exact (hG R hR).some

/-- The sheafification of a presheaf with values in ind-objects of a category with limits, as a
sheaf: `J.sheafify P` with `isSheaf_sheafify`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def sheafifySheaf (P : Sᵒᵖ ⥤ Ind C) : Sheaf J (Ind C) :=
  ⟨J.sheafify P, isSheaf_sheafify J P⟩

open TopologicalSpace in
/-- On a topological space, the sheafification in ind-objects keeps the stalks: for a presheaf
`P` with values in `Ind C` and a point `x`, the map `P ⟶ J.sheafify P` induces an isomorphism of
stalks `colim_{x ∈ U} P(U) ⟶ colim_{x ∈ U} (J.sheafify P)(U)` (colimits over the open
neighbourhoods of `x`, which are filtered). As for `isSheaf_sheafify`, the check runs through
`Ind C ⥤ (Cᵒᵖ ⥤ Type)` and evaluation, where it is the case of presheaves of types.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem isIso_stalk_toSheafify {X : TopCat.{v}} (P : TopCat.Presheaf (Ind C) X) (x : X) :
    IsIso (colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
      ((Opens.grothendieckTopology X).toSheafify P))) := by
  let J := Opens.grothendieckTopology X
  let F := (OpenNhds.inclusion x).op ⋙ P
  let F' := (OpenNhds.inclusion x).op ⋙ J.sheafify P
  let f : colimit F ⟶ colimit F' :=
    colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op (J.toSheafify P))
  change IsIso f
  suffices h : IsIso ((Ind.inclusion C).map f) from isIso_of_reflects_iso f (Ind.inclusion C)
  rw [NatTrans.isIso_iff_isIso_app]
  intro c
  let G : Ind C ⥤ Type v := Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj c
  change IsIso (G.map f)
  have sq0 : (preservesColimitIso G F).inv ≫ G.map f =
      colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
        (Functor.whiskerRight (J.toSheafify P) G)) ≫ (preservesColimitIso G F').inv := by
    apply colimit.hom_ext
    intro j
    dsimp only [f]
    rw [ι_preservesColimitIso_inv_assoc, ← G.map_comp, ι_colimMap, G.map_comp, ι_colimMap_assoc]
    rw [show colimit.ι ((OpenNhds.inclusion x).op ⋙ J.sheafify P ⋙ G) j ≫
      (preservesColimitIso G F').inv = G.map (colimit.ι F' j) from ι_preservesColimitIso_inv G F' j]
    rfl
  have sq : G.map f = (preservesColimitIso G F).hom ≫
      colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
        (Functor.whiskerRight (J.toSheafify P) G)) ≫ (preservesColimitIso G F').inv := by
    rw [← sq0, Iso.hom_inv_id_assoc]
  have hT : IsIso ((TopCat.Presheaf.stalkFunctor (Type v) x).map (J.toSheafify (P ⋙ G))) := by
    have h1 := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type v) (P ⋙ G)
    have h2 := toSheafify_plusPlusIsoSheafify_hom J (Type v) (P ⋙ G)
    rw [← h2, Functor.map_comp] at h1
    exact IsIso.of_isIso_comp_right _
      ((TopCat.Presheaf.stalkFunctor (Type v) x).map (plusPlusIsoSheafify J (Type v) (P ⋙ G)).hom)
  have e := J.whiskerRight_toSheafify_sheafifyCompIso_hom G P
  have hW : IsIso (colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
      (Functor.whiskerRight (J.toSheafify P) G))) := by
    have h3 : colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
        (Functor.whiskerRight (J.toSheafify P) G)) ≫
        colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op (J.sheafifyCompIso G P).hom) =
        (TopCat.Presheaf.stalkFunctor (Type v) x).map (J.toSheafify (P ⋙ G)) := by
      change _ = colim.map (Functor.whiskerLeft (OpenNhds.inclusion x).op (J.toSheafify (P ⋙ G)))
      rw [← e, Functor.whiskerLeft_comp, colim.map_comp]
      rfl
    have hT' : IsIso (colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
        (Functor.whiskerRight (J.toSheafify P) G)) ≫
        colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op (J.sheafifyCompIso G P).hom)) := by
      rw [h3]
      exact hT
    exact IsIso.of_isIso_comp_right _
      (colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op (J.sheafifyCompIso G P).hom))
  rw [sq]
  infer_instance

end IndSheafify

namespace Spa

open CategoryTheory Opposite TopologicalSpace

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The structure presheaf `𝒪_X` of `X = Spa(A, A⁺)`, with its values viewed as
ind-topological rings (each `𝒪_X(W)` as the constant ind-object).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def indPresheaf (P : HuberPair A) :
    TopCat.Presheaf (Ind TopCommRingCat.{u}) (TopCat.of (Spa P)) :=
  structurePresheaf P ⋙ Ind.yoneda

/-- `𝒪_X^ind` on `X = Spa(A, A⁺)`, for any Huber pair: the sheafification of the presheaf `𝒪_X`
(`indPresheaf`), taken as a sheaf with values in `Ind TopCommRingCat`. Its map from `𝒪_X` is
Mathlib's `toSheafify`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def indStructureSheaf (P : HuberPair A) :
    TopCat.Sheaf (Ind TopCommRingCat.{u}) (TopCat.of (Spa P)) :=
  IndSheafify.sheafifySheaf _ (indPresheaf P)

/-- When `𝒪_X` is already a sheaf (a sheafy pair), the map `𝒪_X ⟶ 𝒪_X^ind` is an isomorphism:
`𝒪_X^ind(W)` is then `𝒪_X(W)` as a constant ind-topological ring.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem isIso_toSheafify_indPresheaf (P : HuberPair A) (h : (structurePresheaf P).IsSheaf) :
    IsIso ((Opens.grothendieckTopology (TopCat.of (Spa P))).toSheafify (indPresheaf P)) :=
  GrothendieckTopology.isIso_toSheafify _ (Presheaf.isSheaf_comp_of_isSheaf _ _ Ind.yoneda h)

/-- The ind-topologically ringed space `(X, 𝒪_X^ind)` of `X = Spa(A, A⁺)`, the usual
topological space with the sheafification of `𝒪_X` in ind-topological rings. The valuations of
`Spa^ind(A, A⁺)` are not part of this datum.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def indSheafedSpace (P : HuberPair A) :
    AlgebraicGeometry.SheafedSpace.{u + 1, u, u} (Ind TopCommRingCat.{u}) where
  carrier := TopCat.of (Spa P)
  presheaf := (indStructureSheaf P).obj
  IsSheaf := (indStructureSheaf P).property

end Spa
