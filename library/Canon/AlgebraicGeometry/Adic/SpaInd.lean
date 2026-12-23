import Canon.AlgebraicGeometry.Adic.IndStructureSheaf
import Canon.AlgebraicGeometry.Adic.AdicSpace.Meet
import Canon.AlgebraicGeometry.FarguesFontaine.Basic
import Canon.AlgebraicGeometry.Adic.IndValuedSpace

universe u

namespace IndSheafify

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

variable {X : TopCat.{u}} (F : TopCat.Presheaf TopCommRingCat.{u} X)

/-- For a point `x`, a valuation `v` on the stalk `F_x` of the underlying presheaf of rings, and a
topological ring `B`: the cocone, over the open neighbourhoods `V` of `x`, that sends a map
`B → F(V)` (a map of ind-objects from the constant ind-object `B`) to the pullback of `v` along
`B → F(V) → F_x`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def stalkCocone (x : X)
    (v : ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (B : TopCommRingCat.{u}) :
    Cocone (((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda) ⋙
      (Ind.inclusion TopCommRingCat.{u} ⋙ (evaluation _ (Type u)).obj (op B))) where
  pt := ValuativeRel B
  ι :=
    { app V := TypeCat.ofHom fun e => ValuativeRel.comap (A := B)
        ((forget₂ TopCommRingCat CommRingCat).map
            ((Ind.yonedaCompInclusion.hom.app (F.obj (op V.unop.1))).app (op B) e) ≫
          TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) V.unop.1 x V.unop.2).hom
        v
      naturality V W i := by
        refine ConcreteCategory.hom_ext _ _ fun e => ?_
        have h := ConcreteCategory.congr_hom (congr_app (Ind.yonedaCompInclusion.hom.naturality
          (F.map ((OpenNhds.inclusion x).map i.unop).op)) (op B)) e
        have hg := TopCat.Presheaf.germ_res (F ⋙ forget₂ TopCommRingCat CommRingCat)
          ((OpenNhds.inclusion x).map i.unop) x W.unop.2
        simp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
          Functor.const_obj_obj, Functor.const_obj_map, evaluation_obj_map, evaluation_obj_obj,
          NatTrans.comp_app, types_comp_apply, TypeCat.ofHom_apply,
          Category.comp_id] at h ⊢
        erw [h]
        congr 2
        erw [Functor.map_comp, Category.assoc]
        exact congrArg _ hg }

/-- Reading `stalkCocone` on a map `e : B → F(V)`: `|a|_e ≤ |b|_e` iff `|e(a)(x)| ≤ |e(b)(x)|`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem stalkCocone_vle (x : X)
    (v : ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (B : TopCommRingCat.{u}) (V : (OpenNhds x)ᵒᵖ)
    (e : ((Ind.inclusion TopCommRingCat.{u}).obj
      (((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda).obj V)).obj
      (op B)) (a b : B) :
    ((stalkCocone F x v B).ι.app V e).vle a b ↔
      v.vle (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) V.unop.1 x V.unop.2
          ((show B ⟶ F.obj (op V.unop.1) from
            (Ind.yonedaCompInclusion.hom.app (F.obj (op V.unop.1))).app (op B) e) a))
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) V.unop.1 x V.unop.2
          ((show B ⟶ F.obj (op V.unop.1) from
            (Ind.yonedaCompInclusion.hom.app (F.obj (op V.unop.1))).app (op B) e) b)) :=
  Iff.rfl

/-- The valuation on `B` attached to a map from `B` into the stalk `⸣lim⸣_{x ∈ V} F(V)` of
ind-topological rings: the map factors through some `F(V)` and `v` is pulled back along
`B → F(V) → F_x` (the colimit's descent of `stalkCocone`).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
@[instance_reducible]
noncomputable def stalkRel (x : X)
    (v : ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (B : TopCommRingCat.{u})
    (s : ((Ind.inclusion TopCommRingCat.{u}).obj
      (colimit ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda))).obj (op B)) : ValuativeRel B :=
  (isColimitOfPreserves (Ind.inclusion TopCommRingCat.{u} ⋙ (evaluation _ (Type u)).obj (op B))
    (colimit.isColimit _)).desc (stalkCocone F x v B) s

/-- On a map `B → F(V)`, `stalkRel` is the pullback of `v` along `B → F(V) → F_x`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem stalkRel_ι (x : X)
    (v : ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (B : TopCommRingCat.{u}) (V : (OpenNhds x)ᵒᵖ)
    (e : ((Ind.inclusion TopCommRingCat.{u}).obj
      (((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda).obj V)).obj
      (op B)) :
    stalkRel F x v B (((Ind.inclusion _).map
        (colimit.ι ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda) V)).app (op B) e) =
      (stalkCocone F x v B).ι.app V e :=
  ConcreteCategory.congr_hom ((isColimitOfPreserves (Ind.inclusion TopCommRingCat.{u} ⋙
    (evaluation _ (Type u)).obj (op B)) (colimit.isColimit _)).fac (stalkCocone F x v B) V) e

/-- Every map from `B` into the stalk `⸣lim⸣_{x ∈ V} F(V)` comes from some `F(V)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem exists_stage (x : X) (B : TopCommRingCat.{u})
    (s : ((Ind.inclusion TopCommRingCat.{u}).obj
      (colimit ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda))).obj (op B)) :
    ∃ (V : (OpenNhds x)ᵒᵖ)
      (e : ((Ind.inclusion TopCommRingCat.{u}).obj
      (((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda).obj V)).obj
        (op B)),
      ((Ind.inclusion _).map
        (colimit.ι ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda) V)).app (op B) e = s :=
  Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    (Ind.inclusion TopCommRingCat.{u} ⋙ (evaluation _ (Type u)).obj (op B))
    (colimit.isColimit _)) s

/-- `stalkRel` is compatible with precomposition by a map `g : B' → B` of topological rings.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem stalkRel_map (x : X)
    (v : ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    {B B' : TopCommRingCat.{u}} (g : B' ⟶ B)
    (s : ((Ind.inclusion TopCommRingCat.{u}).obj
      (colimit ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda))).obj (op B)) (a b : B') :
    (stalkRel F x v B' (((Ind.inclusion _).obj
        (colimit ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda))).map g.op s)).vle a b ↔
      (stalkRel F x v B s).vle (g a) (g b) := by
  obtain ⟨V, e, rfl⟩ := exists_stage F x B s
  have hs := (NatTrans.naturality_apply ((Ind.inclusion TopCommRingCat.{u}).map
    (colimit.ι ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda) V)) g.op e).symm
  rw [hs, stalkRel_ι, stalkRel_ι, stalkCocone_vle, stalkCocone_vle]
  have h := ConcreteCategory.congr_hom
    ((Ind.yonedaCompInclusion.hom.app (F.obj (op V.unop.1))).naturality g.op) e
  erw [h]
  rfl

/-- See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def germToStalk (x : X) (U : Opens X) (hx : x ∈ U) :
    ((Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)).obj (op U) ⟶
      colimit ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda) :=
  haveI := isIso_stalk_toSheafify (F ⋙ Ind.yoneda) x
  colimit.ι ((OpenNhds.inclusion x).op ⋙
      (Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)) (op (⟨U, hx⟩ : OpenNhds x)) ≫
    inv (colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
      ((Opens.grothendieckTopology X).toSheafify (F ⋙ Ind.yoneda))))

/-- `germToStalk` commutes with restriction.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem germToStalk_res (x : X) {U V : Opens X} (i : V ⟶ U) (hx : x ∈ V) :
    ((Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)).map i.op ≫
      germToStalk F x V hx = germToStalk F x U (i.le hx) := by
  unfold germToStalk
  refine (Category.assoc _ _ _).symm.trans ?_
  congr 1
  exact colimit.w ((OpenNhds.inclusion x).op ⋙
      (Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda))
    (show op (⟨U, i.le hx⟩ : OpenNhds x) ⟶ op (⟨V, hx⟩ : OpenNhds x) from i.op)

/-- `germToStalk` after the map `F(U) → 𝒪^ind(U)` is the germ of `F`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem toSheafify_germToStalk (x : X) (U : Opens X) (hx : x ∈ U) :
    ((Opens.grothendieckTopology X).toSheafify (F ⋙ Ind.yoneda)).app (op U) ≫
      germToStalk F x U hx =
    colimit.ι ((OpenNhds.inclusion x).op ⋙ F ⋙ Ind.yoneda) (op (⟨U, hx⟩ : OpenNhds x)) := by
  have := isIso_stalk_toSheafify (F ⋙ Ind.yoneda) x
  unfold germToStalk
  refine (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2 ?_)
  exact (ι_colimMap (Functor.whiskerLeft (OpenNhds.inclusion x).op
      ((Opens.grothendieckTopology X).toSheafify (F ⋙ Ind.yoneda)))
      (op (⟨U, hx⟩ : OpenNhds x))).symm

variable {F}

/-- For `x ∈ U`, the valuation `|·(x)|` on the ind-topological ring `𝒪^ind(U)`, where `𝒪^ind` is
the sheafification of `F` in ind-topological rings: a map `φ : B → 𝒪^ind(U)` from a topological
ring gives, through the stalk `⸣lim⸣_{x ∈ V} F(V)`, a continuous map `B → F(V)` for some `V ∋ x`,
and `|·|_φ` is `v x` pulled back along `B → F(V) → F_x`. The continuity hypothesis `hv` is that
of the valuations of the objects of `(V)`: `{a ∈ F(U) | |a(x)| < |b(x)|}` is open.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def indValuation
    (v : ∀ x : X, ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (hv : ∀ (x : X) (U : Opens X) (hx : x ∈ U) (b : F.obj (op U)),
      IsOpen {a : F.obj (op U) | ¬ (v x).vle
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx b)
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx a)})
    (x : X) (U : Opens X) (hx : x ∈ U) :
    IndContinuousValuation (((Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)).obj
      (op U)) where
  rel B φ := stalkRel F x (v x) B (((Ind.inclusion _).map (germToStalk F x U hx)).app (op B) φ)
  isContinuous B φ := by
    obtain ⟨V, e, he⟩ := exists_stage F x B
      (((Ind.inclusion _).map (germToStalk F x U hx)).app (op B) φ)
    rw [← he, stalkRel_ι]
    intro b
    let g : B ⟶ F.obj (op V.unop.1) :=
      (Ind.yonedaCompInclusion.hom.app (F.obj (op V.unop.1))).app (op B) e
    exact (hv x V.unop.1 V.unop.2 (g b)).preimage g.2
  vle_map_iff g φ a b := by
    rw [← stalkRel_map F x (v x) g]
    refine Iff.of_eq ?_
    congr 2
    exact NatTrans.naturality_apply ((Ind.inclusion _).map (germToStalk F x U hx)) g.op φ

/-- The valuations `indValuation` are compatible with restriction: `|·(x)|` on `𝒪^ind(V)`,
pulled back to `𝒪^ind(U)` for `x ∈ V ⊆ U`, is `|·(x)|` on `𝒪^ind(U)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indValuation_map
    (v : ∀ x : X, ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (hv : ∀ (x : X) (U : Opens X) (hx : x ∈ U) (b : F.obj (op U)),
      IsOpen {a : F.obj (op U) | ¬ (v x).vle
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx b)
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx a)})
    (x : X) {U V : Opens X} (i : V ⟶ U) (hx : x ∈ V) :
    (indValuation v hv x V hx).comap
        (((Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)).map i.op) =
      indValuation v hv x U (i.le hx) := by
  ext B φ : 3
  change stalkRel F x (v x) B (((Ind.inclusion _).map (germToStalk F x V hx)).app (op B)
    (((Ind.inclusion _).map
      (((Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)).map i.op)).app (op B) φ)) =
    stalkRel F x (v x) B (((Ind.inclusion _).map (germToStalk F x U (i.le hx))).app (op B) φ)
  rw [← germToStalk_res F x i hx, Functor.map_comp, NatTrans.comp_app, types_comp_apply]

/-- On a section of `F` itself, the valuation `|·(x)|` of `𝒪^ind(U)` is that of the stalk `F_x`:
for `e : B → F(U)` and `φ` its image in `𝒪^ind(U)`, `|a|_φ ≤ |b|_φ ↔ |e(a)(x)| ≤ |e(b)(x)|`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indValuation_toSheafify_vle
    (v : ∀ x : X, ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (hv : ∀ (x : X) (U : Opens X) (hx : x ∈ U) (b : F.obj (op U)),
      IsOpen {a : F.obj (op U) | ¬ (v x).vle
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx b)
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx a)})
    (x : X) (U : Opens X) (hx : x ∈ U) (B : TopCommRingCat.{u}) (e : B ⟶ F.obj (op U))
    (a b : B) :
    ((indValuation v hv x U hx).rel B (((Ind.inclusion _).map
        (((Opens.grothendieckTopology X).toSheafify (F ⋙ Ind.yoneda)).app (op U))).app (op B)
        ((Ind.yonedaCompInclusion.inv.app (F.obj (op U))).app (op B) e))).vle a b ↔
      (v x).vle (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx (e a))
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx (e b)) := by
  change (stalkRel F x (v x) B (((Ind.inclusion _).map (germToStalk F x U hx)).app (op B)
    (((Ind.inclusion _).map
        (((Opens.grothendieckTopology X).toSheafify (F ⋙ Ind.yoneda)).app (op U))).app (op B)
        ((Ind.yonedaCompInclusion.inv.app (F.obj (op U))).app (op B) e)))).vle a b ↔ _
  rw [← types_comp_apply (((Ind.inclusion _).map _).app (op B)), ← NatTrans.comp_app,
    ← Functor.map_comp, toSheafify_germToStalk]
  erw [stalkRel_ι F x (v x) B (op (⟨U, hx⟩ : OpenNhds x))]
  refine (stalkCocone_vle F x (v x) B _ _ a b).trans ?_
  have h := ConcreteCategory.congr_hom
    (congr_app (Ind.yonedaCompInclusion.inv_hom_id_app (F.obj (op U))) (op B)) e
  erw [h]
  rfl

variable (F)

/-- The object of `(V)_ind` attached to a presheaf `F` of topological rings with continuous
valuations `v x` on its stalks: the space `X`, the sheafification of `F` in ind-topological rings,
and the valuations `indValuation`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def indValuedSpace
    (v : ∀ x : X, ValuativeRel
      (TopCat.Presheaf.stalk (C := CommRingCat) (F ⋙ forget₂ TopCommRingCat CommRingCat) x))
    (hv : ∀ (x : X) (U : Opens X) (hx : x ∈ U) (b : F.obj (op U)),
      IsOpen {a : F.obj (op U) | ¬ (v x).vle
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx b)
        (TopCat.Presheaf.germ (F ⋙ forget₂ TopCommRingCat CommRingCat) U x hx a)}) :
    IndValuedTopRingedSpace.{u} where
  carrier := X
  presheaf := (Opens.grothendieckTopology X).sheafify (F ⋙ Ind.yoneda)
  IsSheaf := isSheaf_sheafify _ _
  valuation x U hx := indValuation v hv x U hx
  valuation_map x _ _ i hx := indValuation_map v hv x i hx

end IndSheafify

namespace Spa

open CategoryTheory Opposite TopologicalSpace

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- `Spa^ind(A, A⁺) ∈ (V)_ind` for any Huber pair `(A, A⁺)`: the triple `(X, 𝒪_X^ind, (|·(x)|)_x)`
with `X = Spa(A, A⁺)` the usual topological space, `𝒪_X^ind` the sheafification of the presheaf
`𝒪_X` of topological rings (`Spa.indStructureSheaf`), and the valuations
those of `Spa(A, A⁺)`: `|·(x)|` on the stalk `𝒪_{X,x}` is the library's
`StalkValuation.stalkValuation` (the point `x`, through its continuous extension to `A⟨T/s⟩` for
`x ∈ U(T/s)`), carried to `𝒪_X^ind` by `IndSheafify.indValuation`. No completeness or sheafiness
hypothesis on `(A, A⁺)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def spaInd (P : HuberPair A) : AlgebraicGeometry.IndValuedTopRingedSpace.{u} :=
  IndSheafify.indValuedSpace (structurePresheaf P)
    (fun x => StalkValuation.stalkValuation x ((StalkValuation.road P).axioms x))
    (StalkValuation.road P).isOpen_vlt

/-- The ind-topologically ringed space underlying `Spa^ind(A, A⁺)` is `Spa.indSheafedSpace`,
`(X, 𝒪_X^ind)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem spaInd_toSheafedSpace (P : HuberPair A) :
    (spaInd P).toSheafedSpace = indSheafedSpace P :=
  rfl

end Spa
