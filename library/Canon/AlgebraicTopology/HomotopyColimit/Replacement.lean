import Canon.AlgebraicTopology.HomotopyColimit.SimplicialReplacement
import Canon.CategoryTheory.Limits.Final
import Canon.CategoryTheory.Comma.Final
import Canon.CategoryTheory.Functor.KanExtension.Basic
import Canon.CategoryTheory.Functor.Restriction
import Canon.CategoryTheory.Localization.Saturated
import Canon.AlgebraicTopology.HomotopyColimit.Coherent
import Canon.AlgebraicTopology.ModelCategory.Quillen
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

universe u

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {I : Type u} [SmallCategory I] {J : Type u} [SmallCategory J]

/-- The map of alternative simplicial replacements `srep'(α*X) → srep'(X)` induced by
`α : I ⥤ J`: the summand `(α*X)(i₀) = X(α i₀)` of a chain `[i₀ → ⋯ → iₙ]` goes identically to
the summand of `[α i₀ → ⋯ → α iₙ]`; it defines the maps `(u_f)_*` of `Q'X`.
See more: Dugger, A primer on homotopy colimits, Remark 9.12, unnumbered.
Catalogue: ht-con-the-diagram-q-x. -/
noncomputable def simplicialReplacement'Map (α : I ⥤ J) (X : J ⥤ TopCat.{u}) :
    (α ⋙ X).simplicialReplacement' ⟶ X.simplicialReplacement' where
  app n := Limits.Sigma.desc fun σ ↦ Limits.Sigma.ι
    (fun τ : ComposableArrows J n.unop.len ↦ X.obj (τ.obj 0)) (σ ⋙ α)
  naturality n m θ := Limits.Sigma.hom_ext _ _ fun σ ↦ by
    have h {Z W : TopCat.{u}} {β : Type u} (f : β → TopCat.{u}) [HasCoproduct f] (b : β)
      (M : Z ⟶ f b) (p : ∀ b, f b ⟶ W) :
      (M ≫ Limits.Sigma.ι f b) ≫ Limits.Sigma.desc p = M ≫ p b := by
      rw [Category.assoc, Limits.Sigma.ι_desc]
    erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc_assoc, h, Limits.Sigma.ι_desc]
    rfl

/-- Dugger's alternate homotopy colimit `hocolim' X = |srep'(X)|`, the realization of the
simplicial space `[n] ↦ ⊔_{i₀ → ⋯ → iₙ} X(i₀)`: formula (4.14) for `hocolim` with `B(i↓I)` in
place of `B(i↓I)ᵒᵖ`.
See more: Dugger, A primer on homotopy colimits, Remark 9.12.
Catalogue: ht-con-the-alternate-homotopy-colimit-formula-hocolim-x. -/
noncomputable def hocolim' (X : I ⥤ TopCat.{u}) : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj X.simplicialReplacement'

/-- The diagram `QX : I ⥤ Top`, `(QX)_i = hocolim_{(I↓i)} u_i^*X = |srep(u_i^*X)|` with
`u_i = Over.forget i`; for `f : i ⟶ j` the map `(QX)_i → (QX)_j` is `φ_{u_f}`, induced by
`u_f = Over.map f` (postcomposition with `f`), using `u_f ⋙ u_j = u_i`.

See more: standard textbooks
Convention: `hocolim` of a diagram is the realization of its simplicial replacement, and the functor laws are proved; the maps `X_i → (QX)_i → X_i` are `Functor.overHocolimToSelf` and, in the tests, its section at the terminal object.
See more: Dugger, A primer on homotopy colimits, §9.2.
Catalogue: ht-con-the-diagram-qx. -/
noncomputable def overHocolim (X : I ⥤ TopCat.{u}) : I ⥤ TopCat.{u} where
  obj i := SimplicialObject.geometricRealization.obj (Over.forget i ⋙ X).topSimplicialReplacement
  map {i j} f := hocolimMap (Over.map f) (Over.forget j ⋙ X)
  map_id i := by
    refine (congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun n ↦
      Limits.Sigma.hom_ext _ _ fun σ ↦ ?_))).trans (SimplicialObject.geometricRealization.map_id _)
    erw [Limits.Sigma.ι_desc, NatTrans.id_app, Category.comp_id]
    have e : σ ⋙ (Over.map (𝟙 i)).op = σ := by rw [Over.mapId_eq]; rfl
    rw [← Limits.Sigma.eqToHom_comp_ι _ e]
    exact Category.id_comp _
  map_comp {i j k} f g := by
    refine (congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun n ↦
      Limits.Sigma.hom_ext _ _ fun σ ↦ ?_))).trans
      (SimplicialObject.geometricRealization.map_comp _ _)
    erw [NatTrans.comp_app, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
    have e : σ ⋙ (Over.map (f ≫ g)).op = (σ ⋙ (Over.map f).op) ⋙ (Over.map g).op := by
      rw [Over.mapComp_eq]; rfl
    rw [← Limits.Sigma.eqToHom_comp_ι _ e]
    exact Category.id_comp _

/-- `hocolim → colim` is natural in the index category: `φ_α` followed by it is it followed by
`colim α*D → colim D`. -/
theorem hocolimMap_comp_hocolimToColimit (α : I ⥤ J) (D : J ⥤ TopCat.{u}) :
    hocolimMap α D ≫ D.hocolimToColimit = (α ⋙ D).hocolimToColimit ≫ colimit.pre D α := by
  have hι (S : SimplicialObject TopCat.{u}) (n : SimplexCategory)
      {Z : TopCat.{u}} (h : coequalizer (S.δ (n := 0) 0) (S.δ 1) ⟶ Z) :
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj S) n ≫
        S.realizationToCoequalizer ≫ h = CartesianMonoidalCategory.fst _ _ ≫
          S.map (SimplexCategory.const (SimplexCategory.mk 0) n 0).op ≫
            coequalizer.π _ _ ≫ h :=
    coend.ι_desc_assoc _ _ _ _
  have hm {S S' : SimplicialObject TopCat.{u}} (φ : S ⟶ S') (n : SimplexCategory)
      {Z : TopCat.{u}} (h : SimplicialObject.geometricRealization.obj S' ⟶ Z) :
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj S) n ≫
        SimplicialObject.geometricRealization.map φ ≫ h =
          MonoidalCategory.whiskerRight (φ.app (Opposite.op n))
            (SimplexCategory.toTop.obj n) ≫
            coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj S') n ≫ h :=
    coend.ι_map_assoc _ _ _
  refine coend.hom_ext fun n ↦ ?_
  dsimp only [hocolimMap, hocolimToColimit]
  rw [Category.assoc]
  erw [hm, hι, hι]
  erw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
    ← (simplicialReplacementMap α D).naturality_assoc]
  congr 2
  dsimp only [simplicialReplacementToColimit, simplicialReplacementMap]
  erw [coequalizer.π_desc, coequalizer.π_desc_assoc]
  refine Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
  erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc,
    colimit.ι_pre]
  rfl

/-- The augmentation `QX ⟶ X`: at `i` the composite
`(QX)_i = hocolim_{(I↓i)} u_i^*X → colim_{(I↓i)} u_i^*X → X_i` of `hocolim → colim`
(`Functor.hocolimToColimit`) with the map induced by the cocone `[k, k → i] ↦ X(k → i)`,
natural in `i`.
See more: Dugger, A primer on homotopy colimits, §9.2.
Catalogue: ht-con-the-diagram-qx. -/
noncomputable def overHocolimToSelf (X : I ⥤ TopCat.{u}) : X.overHocolim ⟶ X where
  app i := (Over.forget i ⋙ X).hocolimToColimit ≫
    colimit.desc _ (X.mapCocone (Over.forgetCocone i))
  naturality {i j} f := by
    erw [reassoc_of% (hocolimMap_comp_hocolimToColimit (Over.map f) (Over.forget j ⋙ X))]
    have h : colimit.pre (Over.forget j ⋙ X) (Over.map f) ≫
        colimit.desc _ (X.mapCocone (Over.forgetCocone j)) =
          colimit.desc (Over.forget i ⋙ X) (X.mapCocone (Over.forgetCocone i)) ≫ X.map f :=
      colimit.hom_ext fun k ↦ by
        erw [colimit.ι_pre_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
        exact X.map_comp _ _
    erw [h]
    exact (Category.assoc _ _ _).symm

/-- The diagram `Q'X : I ⥤ Top`, `(Q'X)_i = hocolim'_{(I↓i)} u_i^*X = |srep'(u_i^*X)|`; for
`f : i ⟶ j` the map `(Q'X)_i → (Q'X)_j` is induced by `u_f = Over.map f` on `srep'`.
See more: Dugger, A primer on homotopy colimits, Remark 9.12, unnumbered.
Catalogue: ht-con-the-diagram-q-x. -/
noncomputable def overHocolim' (X : I ⥤ TopCat.{u}) : I ⥤ TopCat.{u} where
  obj i := SimplicialObject.geometricRealization.obj (Over.forget i ⋙ X).simplicialReplacement'
  map {i j} f := SimplicialObject.geometricRealization.map
    (simplicialReplacement'Map (Over.map f) (Over.forget j ⋙ X))
  map_id i := by
    refine (congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun n ↦
      Limits.Sigma.hom_ext _ _ fun σ ↦ ?_))).trans (SimplicialObject.geometricRealization.map_id _)
    erw [Limits.Sigma.ι_desc, NatTrans.id_app, Category.comp_id]
    have e : σ ⋙ Over.map (𝟙 i) = σ := by rw [Over.mapId_eq]; rfl
    rw [← Limits.Sigma.eqToHom_comp_ι _ e]
    exact Category.id_comp _
  map_comp {i j k} f g := by
    refine (congrArg SimplicialObject.geometricRealization.map (NatTrans.ext (funext fun n ↦
      Limits.Sigma.hom_ext _ _ fun σ ↦ ?_))).trans
      (SimplicialObject.geometricRealization.map_comp _ _)
    erw [NatTrans.comp_app, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
    have e : σ ⋙ Over.map (f ≫ g) = (σ ⋙ Over.map f) ⋙ Over.map g := by
      rw [Over.mapComp_eq]; rfl
    rw [← Limits.Sigma.eqToHom_comp_ι _ e]
    exact Category.id_comp _

/-- The augmentation `Q'X ⟶ X`: at `i` the realization of the map of simplicial spaces
`srep'(u_i^*X) → const X_i` that is `X(k₀ → i)` on the summand `X(k₀)` of a chain
`σ = [k₀ → ⋯ → kₙ]` of `(I↓i)`, written on `srep'(u_i^*X)_n × Δⁿ` through the projection (the
realization of `const X_i` collapsed to `X_i`); natural in `i`.
See more: Dugger, A primer on homotopy colimits, Remark 9.12, unnumbered.
Catalogue: ht-con-the-diagram-q-x. -/
noncomputable def overHocolim'ToSelf (X : I ⥤ TopCat.{u}) : X.overHocolim' ⟶ X where
  app i := coend.desc (F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (Over.forget i ⋙ X).simplicialReplacement')
    (fun n ↦ CartesianMonoidalCategory.fst _ _ ≫
      Limits.Sigma.desc fun σ : ComposableArrows (Over i) n.len ↦ X.map (σ.obj 0).hom)
    fun m n θ ↦ by
      dsimp [SimplexCategory.realizationBifunctor]
      erw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      congr 1
      refine Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
      erw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
      dsimp
      simp only [Category.id_comp, ← X.map_comp, Over.w]
  naturality {i j} f := by
    refine coend.hom_ext fun n ↦ ?_
    erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    erw [Category.assoc]
    congr 1
    refine Limits.Sigma.hom_ext _ _ fun σ ↦ ?_
    erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    exact X.map_comp _ _

/-- The relative homotopy colimit (homotopy left Kan extension) `hocolim_{I→J} A` of
`A : I ⥤ Top` along `α : I ⥤ J`: the relative colimit `colim_{I→J}` of the replacement `QA`,
`(hocolim_{I→J} A)_j = colim_{(α↓j)} QA`, Mathlib's pointwise left Kan extension of `QA`.
See more: Dugger, A primer on homotopy colimits, §10.1, unnumbered.
Catalogue: ht-con-homotopy-left-kan-extension. -/
noncomputable def relativeHocolim (α : I ⥤ J) (A : I ⥤ TopCat.{u}) : J ⥤ TopCat.{u} :=
  α.pointwiseLeftKanExtension A.overHocolim

end CategoryTheory.Functor
