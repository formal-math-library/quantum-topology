import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Canon.AlgebraicGeometry.EtaleCohomology.FundamentalGroup
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Group.Shrink
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u u'

open CategoryTheory Limits Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {A : Type u'} [Category.{u} A]

/-- The morphisms `F|V ⟶ G|V` of the restrictions to `X_et/V` (a type in universe `u + 1`).
Original citation: Milne, Lectures on Étale Cohomology, Lemma 14.21.
See more: Stacks Project, Tag 04TT; Bergsaker, Homotopy theory of presheaves of Γ-spaces,
arXiv:0805.1529.
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
abbrev etaleHomRestrict (F G : Sheaf X.smallEtaleTopology A) (V : X.Etale) : Type (u + 1) :=
  (Over.forget V).op ⋙ F.obj ⟶ (Over.forget V).op ⋙ G.obj

set_option backward.isDefEq.respectTransparency.types false in
/-- `Hom(F|V, G|V)` is `u`-small: by `restrictHomEquivHom` it is the hom set of the restrictions
to the cover-dense, essentially small category of affine étale `V`-schemes.
Original citation: Milne, Lectures on Étale Cohomology, Lemma 14.21.
See more: Stacks Project, Tag 04TT.
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
instance small_etaleHomRestrict (F G : Sheaf X.smallEtaleTopology A) (V : X.Etale) :
    Small.{u} (etaleHomRestrict F G V) := by
  let ι := CostructuredArrow.toOver (AffineEtale.Spec X) V
  have : ι.IsCoverDense (X.smallEtaleTopology.over V) := ⟨fun U => by
    rw [GrothendieckTopology.mem_over_iff]
    refine X.smallEtaleTopology.superset_covering ?_
      ((AffineEtale.Spec X).is_cover_of_isCoverDense X.smallEtaleTopology U.left)
    rintro W f ⟨⟨Z, a, b, fac⟩⟩
    exact ⟨ι.obj (CostructuredArrow.mk (b ≫ U.hom)), Over.homMk b, a,
      Presieve.in_coverByImage ι _, fac.symm⟩⟩
  have : LocallySmall.{u} ((CostructuredArrow (AffineEtale.Spec X) V)ᵒᵖ ⥤ A) :=
    locallySmall_of_faithful
      (equivSmallModel.{u} (CostructuredArrow (AffineEtale.Spec X) V)ᵒᵖ).congrLeft.functor
  exact small_of_injective
    (Functor.IsCoverDense.restrictHomEquivHom (G := ι) (ℱ' := G.over V)).symm.injective

section Preadditive

variable [Preadditive A]

set_option backward.isDefEq.respectTransparency.types false in
/-- The *sheaf Hom* `Hom(F, G) : V ↦ Hom(F|V, G|V)`, a sheaf of abelian groups on `X_et` (values
shrunk to universe `u`; its sheaf property is Mathlib's `Presheaf.IsSheaf.hom`).
Original citation: Milne, Lectures on Étale Cohomology, Lemma 14.21.
See more: Stacks Project, Tag 04TT; Bergsaker, Homotopy theory of presheaves of Γ-spaces,
arXiv:0805.1529.
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
noncomputable def etaleSheafHom (F G : Sheaf X.smallEtaleTopology A) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨{ obj V := AddCommGrpCat.of (Shrink.{u} (etaleHomRestrict F G V.unop))
     map {V W} f := AddCommGrpCat.ofHom
       ((Shrink.addEquiv (α := etaleHomRestrict F G W.unop)).symm.toAddMonoidHom.comp
        ((((Functor.whiskeringLeft _ _ A).obj (Over.map f.unop).op).mapAddHom).comp
          (Shrink.addEquiv (α := etaleHomRestrict F G V.unop)).toAddMonoidHom))
     map_id V := AddCommGrpCat.ext fun φ =>
       (equivShrink (etaleHomRestrict F G V.unop)).eq_symm_apply.1
         (ConcreteCategory.congr_hom ((presheafHom F.obj G.obj).map_id V)
           ((equivShrink (etaleHomRestrict F G V.unop)).symm φ))
     map_comp {V W Z} f g := AddCommGrpCat.ext fun φ =>
       congrArg (equivShrink (etaleHomRestrict F G Z.unop)) ((ConcreteCategory.congr_hom
         ((presheafHom F.obj G.obj).map_comp f g)
           ((equivShrink (etaleHomRestrict F G V.unop)).symm φ)).trans
         (congrArg (((presheafHom F.obj G.obj).map g).hom)
           ((equivShrink (etaleHomRestrict F G W.unop)).symm_apply_apply _).symm)) },
    Presheaf.isSheaf_of_isSheaf_comp _ _ AddCommGrpCat.uliftFunctor.{u + 1}
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget AddCommGrpCat.{u + 1})).2
        ((Presheaf.isSheaf_of_iso_iff (P' := presheafHom F.obj G.obj)
          (NatIso.ofComponents (fun V => (Equiv.ulift.trans
            (equivShrink (etaleHomRestrict F G V.unop)).symm).toIso)
            fun {V W} _ => by
              ext x; exact (equivShrink (etaleHomRestrict F G W.unop)).symm_apply_apply _)).2
          (G.2.hom F.obj)))⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The *sheaf Hom* `Hom(F, G) : V ↦ Hom(F|V, G|V)`, a sheaf of abelian groups on `X_et` (values
shrunk to universe `u`; its sheaf property is Mathlib's `Presheaf.IsSheaf.hom`).
Original citation: Milne, Lectures on Étale Cohomology, Lemma 14.21.
See more: Stacks Project, Tag 04TT; Bergsaker, Homotopy theory of presheaves of Γ-spaces,
arXiv:0805.1529.
Catalogue: nt-con-sheaf-hom-internal-hom-of-sheaves. -/
noncomputable def etaleSheafHomFunctor (F₀ : Sheaf X.smallEtaleTopology A) :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} where
  obj G := etaleSheafHom F₀ G
  map {G G'} g := ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        ((Shrink.addEquiv (α := etaleHomRestrict F₀ G' V.unop)).symm.toAddMonoidHom.comp
          ((Preadditive.rightComp _ (Functor.whiskerLeft (Over.forget V.unop).op g.1)).comp
            (Shrink.addEquiv (α := etaleHomRestrict F₀ G V.unop)).toAddMonoidHom))
      naturality {V W} f := AddCommGrpCat.ext fun φ =>
        congrArg (equivShrink (etaleHomRestrict F₀ G' W.unop))
          ((congrArg (· ≫ Functor.whiskerLeft (Over.forget W.unop).op g.1)
            ((equivShrink (etaleHomRestrict F₀ G W.unop)).symm_apply_apply _)).trans
          (congrArg (((presheafHom F₀.obj G'.obj).map f).hom)
            ((equivShrink (etaleHomRestrict F₀ G' V.unop)).symm_apply_apply
              ((equivShrink (etaleHomRestrict F₀ G V.unop)).symm φ ≫
                Functor.whiskerLeft (Over.forget V.unop).op g.1)).symm)) }
  map_id G := by
    ext V φ
    exact (equivShrink (etaleHomRestrict F₀ G V.unop)).eq_symm_apply.1
      (Category.comp_id ((equivShrink (etaleHomRestrict F₀ G V.unop)).symm φ))
  map_comp {G G' G''} g₁ g₂ := by
    ext V φ
    exact congrArg (equivShrink (etaleHomRestrict F₀ G'' V.unop))
      ((Category.assoc ((equivShrink (etaleHomRestrict F₀ G V.unop)).symm φ)
        (Functor.whiskerLeft (Over.forget V.unop).op g₁.hom)
        (Functor.whiskerLeft (Over.forget V.unop).op g₂.hom)).symm.trans
        (congrArg (· ≫ Functor.whiskerLeft (Over.forget V.unop).op g₂.hom)
          ((equivShrink (etaleHomRestrict F₀ G' V.unop)).symm_apply_apply _).symm))

/-- `G ↦ Hom(F₀, G)` is additive.
Original citation: Milne, Lectures on Étale Cohomology, Lemma 14.21.
See more: Stacks Project, Tag 04TT.
Catalogue: nt-con-local-ext-sheaves. -/
instance (F₀ : Sheaf X.smallEtaleTopology A) :
    (etaleSheafHomFunctor F₀).Additive where
  map_add {G G' g₁ g₂} := by
    ext V φ
    exact congrArg (equivShrink (etaleHomRestrict F₀ G' V.unop))
      ((Preadditive.comp_add _ _ _ ((equivShrink (etaleHomRestrict F₀ G V.unop)).symm φ)
        (Functor.whiskerLeft (Over.forget V.unop).op g₁.hom)
        (Functor.whiskerLeft (Over.forget V.unop).op g₂.hom)).trans (congrArg₂ (· + ·)
        ((equivShrink (etaleHomRestrict F₀ G' V.unop)).symm_apply_apply _).symm
        ((equivShrink (etaleHomRestrict F₀ G' V.unop)).symm_apply_apply _).symm))

end Preadditive

/-- The *local Ext sheaves* `Ext^r(F₀, -)`: the right derived functors of `G ↦ Hom(F₀, G)`,
computed in `Sh(X_et, A)` (for Milne, `A` = `ℤ/nℤ`-modules).
Original citation: Milne, Lectures on Étale Cohomology, Lemma 14.21.
See more: Stacks Project, Tag 04TT.
Catalogue: nt-con-local-ext-sheaves. -/
noncomputable def etaleLocalExt [Abelian A] [HasSheafify X.smallEtaleTopology A]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology A)]
    (F₀ : Sheaf X.smallEtaleTopology A) (r : ℕ) :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleSheafHomFunctor F₀).rightDerived r

variable (X) in
/-- The *structure sheaf* `O_{X_et} : U ↦ Γ(U, 𝒪_U)` of the small étale site.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tags 03P4 and 04HS.
Catalogue: nt-def-structure-sheaf-of-the-small-tale-site. -/
def etaleStructurePresheaf : X.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ

/-- The sections `Hom_{𝒪_U}(φ^*N, φ^*M)` of Mathlib's `presheafHom N M` over an étale
`φ : U → X` form an abelian group (the morphisms of `𝒪_U`-modules).
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tag 03DU.
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
noncomputable abbrev Modules.instAddCommGroupEtalePresheafObj (N M : X.Modules)
    (U : X.Etaleᵒᵖ) : AddCommGroup (((Etale.forget X).op ⋙
      (Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom N M).obj U) :=
  inferInstanceAs (AddCommGroup ((Modules.pullback U.unop.hom).obj N ⟶
    (Modules.pullback U.unop.hom).obj M))

attribute [local instance] Modules.instAddCommGroupEtalePresheafObj

set_option backward.isDefEq.respectTransparency.types false in
/-- The presheaf of abelian groups `M_et : (φ : U → X) ↦ Γ(U, φ^*M) = Hom_{𝒪_U}(φ^*𝒪_X, φ^*M)`
on `X_et`, for any `𝒪_X`-module `M`; restriction (Mathlib's `presheafHom`) is additive, and the
composite with `forget` is `presheafHom` itself.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tag 03DU.
Catalogue: nt-con-pullback-of-a-coherent-sheaf-to-the-tale-site. -/
noncomputable def Modules.etalePresheaf (M : X.Modules) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Functor.Faithful.div ((Etale.forget X).op ⋙ (Modules.pseudofunctor.comp
      Bicategory.Adj.forget₁).presheafHom (SheafOfModules.unit X.ringCatSheaf : X.Modules) M)
    (CategoryTheory.forget AddCommGrpCat.{u})
    (fun U => AddCommGrpCat.of (((Etale.forget X).op ⋙ (Modules.pseudofunctor.comp
      Bicategory.Adj.forget₁).presheafHom (SheafOfModules.unit X.ringCatSheaf : X.Modules)
        M).obj U))
    (fun _ => rfl)
    (fun {U V} f => AddCommGrpCat.ofHom
      { toFun := ((Etale.forget X).op ⋙ (Modules.pseudofunctor.comp
          Bicategory.Adj.forget₁).presheafHom (SheafOfModules.unit X.ringCatSheaf : X.Modules)
            M).map f
        map_zero' := by
          change _ ≫ (Modules.pullback f.unop.left).map 0 ≫ _ = 0
          rw [Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
        map_add' a b := by
          change _ ≫ (Modules.pullback f.unop.left).map (a + b) ≫ _ = _
          exact (congrArg (fun t => _ ≫ t ≫ _)
            (Functor.map_add (F := Modules.pullback f.unop.left) (f := a) (g := b))).trans
              (by rw [Preadditive.add_comp, Preadditive.comp_add]; rfl) })
    HEq.rfl

section BaseChange

variable {S T X' : Scheme.{u}} {π : X ⟶ S} {f : T ⟶ S} {π' : X' ⟶ T} {f' : X' ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
/-- For `f' ≫ π = π' ≫ f`, `(U ×_S X) ×_X X' ≅ (U ×_S T) ×_T X'` naturally in `U ∈ S_et`.
Original citation: Milne, Lectures on Étale Cohomology, §20.
See more: Stacks Project, Tag 0F6X.
Catalogue: nt-con-base-change-morphism. -/
noncomputable def etaleBaseChangeIso (w : f' ≫ π = π' ≫ f) :
    π.etaleBaseChange ⋙ f'.etaleBaseChange ≅ f.etaleBaseChange ⋙ π'.etaleBaseChange :=
  (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f' π).symm ≪≫
    MorphismProperty.Over.pullbackCongr w ≪≫
      MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) π' f

/-- The presheaf base change map `f'(π_* P) → π'_*(f'' P)` (`'` the inverse image presheaf), the
mate under `lan ⊣ precomposition` of the unit `P → f'_* f'' P` and `etaleBaseChangeIso`.
Original citation: Milne, Lectures on Étale Cohomology, §20.
See more: Stacks Project, Tag 0F6X, prose before Remark 45.3; Shulman, Comparing composites of left
and right derived functors, arXiv:0706.2868; Lurie, Higher Topos Theory, arXiv:math/0608040.
Catalogue: nt-con-base-change-morphism. -/
noncomputable def etalePresheafBaseChange (w : f' ≫ π = π' ≫ f)
    [∀ P : S.Etaleᵒᵖ ⥤ A, f.etaleBaseChange.op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ A, f'.etaleBaseChange.op.HasLeftKanExtension P] (P : X.Etaleᵒᵖ ⥤ A) :
    (f.etaleInverseImagePresheaf A).obj ((π.etaleDirectImage A).obj P) ⟶
      (π'.etaleDirectImage A).obj ((f'.etaleInverseImagePresheaf A).obj P) :=
  ((f.etaleBaseChange.op.lanAdjunction A).homEquiv _ _).symm
    (Functor.whiskerLeft π.etaleBaseChange.op (f'.etaleBaseChange.op.lanUnit.app P) ≫
      Functor.whiskerRight (NatTrans.op (etaleBaseChangeIso w).inv) _)

end BaseChange

variable (X) in
/-- The *étale fundamental groupoid*: objects the geometric points `x̄` of `X`, paths `x̄ ⟶ ȳ` the
isomorphisms of fibre functors `F_x̄ ≅ F_ȳ` on `FEt_X`; its vertex groups are the `π₁(X, x̄)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 30.
See more: Stacks Project, Tag 03VD.
Catalogue: nt-def-fundamental-groupoid. -/
abbrev EtaleFundamentalGroupoid : Type (u + 1) :=
  InducedCategory (Core (X.FiniteEtale ⥤ Type u))
    (fun x : X.GeometricPoint => Core.mk (FiniteEtale.fiberFunctor x))

/-- `f : U → S` is an *elementary fibration*: `f = h ∘ j` for `U -j→ Y ←i- Z` and `h : Y → S`, where
(a) `j` is an open immersion with dense image in every fibre of `h`, and `i` is a closed immersion
whose image is the complement of `j(U)`; (b) `h` is projective and smooth of relative dimension `1`
with geometrically irreducible fibres; (c) `h ∘ i` is finite étale with nonempty fibres. So `f` is a
family of projective curves, less a nonempty finite set of points of each.

One version of the definition asks for `Y = i(Z) ∪ j(U)` and does not say that `i(Z)` and `j(U)` are disjoint. They are
here, as in SGA 4, XI, 3.1. Otherwise `j` could be the identity of a projective curve.
Original citation: Milne, Lectures on Étale Cohomology, Definition 21.7.
See more: Achinger, Wild ramification and K(π,1) spaces, arXiv:1701.03197, §1, before (1.2.2).
Catalogue: nt-def-elementary-fibration. -/
def Hom.IsElementaryFibration {U S : Scheme.{u}} (f : U ⟶ S) : Prop :=
  ∃ (Y Z : Scheme.{u}) (j : U ⟶ Y) (i : Z ⟶ Y) (h : Y ⟶ S), f = j ≫ h ∧
    IsOpenImmersion j ∧ IsClosedImmersion i ∧
    (∀ s : S, h.base ⁻¹' {s} ⊆ closure (Set.range j.base ∩ h.base ⁻¹' {s})) ∧
    IsCompl (Set.range i.base) (Set.range j.base) ∧
    SmoothOfRelativeDimension 1 h ∧ GeometricallyIrreducible h ∧
    (∃ (n : ℕ) (ι : Y ⟶ pullback (terminal.from S) (terminal.from
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))),
      IsClosedImmersion ι ∧ ι ≫ pullback.fst _ _ = h) ∧
    IsFinite (i ≫ h) ∧ Etale (i ≫ h) ∧ Function.Surjective (i ≫ h).base

end AlgebraicGeometry.Scheme
