import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar
import Canon.CategoryTheory.Limits.FunctorTensorProduct

universe w v u₁ v₁ u₂ v₂ u₃

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

variable {V : Type u₁} [Category.{v₁} V] {M : Type u₂} [Category.{v₂} M]
  {J : Type w} [SmallCategory J] {J' : Type u₃} [Category.{w} J']

/-- The two-sided bar construction `B_•(α, J, X)` of a functor `α : J → J'` and a diagram
`X : J → M`, a simplicial object of `J'`-diagrams. Its `k`-simplices at `j'` are
`⋁_{i₀ → ⋯ → iₖ} J'(α iₖ, j')₊ ∧ X(i₀)`, i.e. `F^{J'}_{α iₖ} ∧ X(i₀)` summed over the chains, with
`R` the tensoring by discrete simplicial sets. The last face uses
`J'(α iₖ, j') → J'(α i_{k-1}, j')`, the first the action on `X`, the inner ones composition in `J`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-two-sided-bar-construction-5. -/
noncomputable def SimplicialObject.kanExtensionBar [HasCoproducts.{w} M] (R : SSet.{w} ⥤ M ⥤ M)
    (α : J ⥤ J') (X : J ⥤ M) : SimplicialObject (J' ⥤ M) :=
  Functor.flip (((yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj α.op ⋙
      (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type w))).prod'
    ((Functor.const J').obj X)) ⋙ SimplicialObject.twoSidedBarFunctor R)

/-- The diagram `([m], [n]) ↦ R(Δⁿ, B_m(G, J, X))` whose coend is the homotopy coend.
See more: Schwede, Symmetric spectra, p. 435, unnumbered (prose, 'Homotopy coends').
Catalogue: ht-con-homotopy-coend. -/
noncomputable def Limits.homotopyCoendDiagram [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M)
    (R : SSet.{v} ⥤ M ⥤ M) (G : Jᵒᵖ ⥤ V) (X : J ⥤ M) :
    SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M :=
  SimplicialObject.twoSidedBar T G X ⋙ R.flip ⋙
    (Functor.whiskeringLeft SimplexCategory SSet.{v} M).obj SSet.stdSimplex

/-- The homotopy coend `G ∧^h_J X = |B_•(G, J, X)| = ∫^n R(Δⁿ, B_n(G, J, X))` of `G : Jᵒᵖ → V` and
`X : J → M`, where `B_k(G, J, X) = ⋁_{i₀ → ⋯ → iₖ} G(iₖ) ∧ X(i₀)` with `∧ = T`, realized by the
tensoring `R` of `M` over simplicial sets. For `T = R` it is Riehl's
`SimplicialObject.twoSidedBarRealization R SSet.stdSimplex G X`, definitionally.
See more: Schwede, Symmetric spectra, p. 435, unnumbered (prose, 'Homotopy coends').
Catalogue: ht-con-homotopy-coend. -/
noncomputable def Limits.homotopyCoend [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M)
    (R : SSet.{v} ⥤ M ⥤ M) (G : Jᵒᵖ ⥤ V) (X : J ⥤ M) [HasCoend (homotopyCoendDiagram T R G X)] :
    M :=
  coend (homotopyCoendDiagram T R G X)

/-- The augmentation `B_•(G, J, X) → G ∧_J X` to the ordinary coend (`functorTensorProduct T G X`):
on the summand `i₀ → ⋯ → iₖ` it is `G(iₖ) ∧ X(i₀) → G(i₀) ∧ X(i₀) → G ∧_J X`.
See more: Schwede, Symmetric spectra, p. 435, unnumbered (prose, 'Homotopy coends').
Catalogue: ht-con-homotopy-coend. -/
noncomputable def SimplicialObject.twoSidedBarAugmentation [HasCoproducts.{w} M]
    (T : V ⥤ M ⥤ M) (G : Jᵒᵖ ⥤ V) (X : J ⥤ M) [HasCoend (functorTensorProductDiagram T G X)] :
    twoSidedBar T G X ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (coend (functorTensorProductDiagram T G X)) where
  app n := Limits.Sigma.desc (f := fun d : ComposableArrows J n.unop.len ↦
      (G.prod X ⋙ Functor.uncurry.obj T).obj (op (d.obj (Fin.last _)), d.obj 0)) fun d ↦
    (T.map (G.map (d.map (homOfLE (Fin.zero_le (Fin.last _)))).op)).app (X.obj (d.obj 0)) ≫
      coend.ι (functorTensorProductDiagram T G X) (d.obj 0)
  naturality n m θ := Limits.Sigma.hom_ext _ _ fun d ↦ by
    have key : ∀ {x y z w : J} (b : x ⟶ y) (c : y ⟶ z) (a : z ⟶ w),
        ((functorTensorProductDiagram T G X).map a.op).app x ≫
          ((functorTensorProductDiagram T G X).obj (op z)).map b ≫
          ((functorTensorProductDiagram T G X).map c.op).app y ≫
            coend.ι (functorTensorProductDiagram T G X) y =
        ((functorTensorProductDiagram T G X).map (b ≫ c ≫ a).op).app x ≫
          coend.ι (functorTensorProductDiagram T G X) x := fun b c a ↦ by
      rw [NatTrans.naturality_assoc, ← coend.condition (functorTensorProductDiagram T G X) b]
      simp only [op_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    dsimp only [twoSidedBar, Functor.const_obj_map]
    erw [Category.comp_id, Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc,
      Limits.Sigma.ι_desc]
    simp only [Functor.comp_map, Functor.prod_map, Functor.uncurry_obj_map, Category.assoc]
    refine (key (d.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))
      (d.map (homOfLE (θ.unop.toOrderHom.monotone (Fin.zero_le (Fin.last _)))))
      (d.map (homOfLE (Fin.le_last _)))).trans ?_
    rw [← d.map_comp, ← d.map_comp]
    rfl

/-- The comparison map `G ∧^h_J X → G ∧_J X` from the homotopy coend to the ordinary coend: on
`R(Δⁿ, B_n)` it collapses `Δⁿ` to `Δ⁰` along the terminal map, identifies `R(Δ⁰, −)` with the
identity by the unit `η` of the tensoring (Schwede: `|Δⁿ|₊ ∧ Y → S⁰ ∧ Y = Y`), then augments.
See more: Schwede, Symmetric spectra, p. 435, unnumbered (prose, 'Homotopy coends').
Catalogue: ht-con-homotopy-coend. -/
noncomputable def Limits.homotopyCoendToCoend [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M)
    (R : SSet.{v} ⥤ M ⥤ M) (η : R.obj Δ[0] ≅ 𝟭 M) (G : Jᵒᵖ ⥤ V)
    (X : J ⥤ M) [HasCoend (homotopyCoendDiagram T R G X)]
    [HasCoend (functorTensorProductDiagram T G X)] :
    homotopyCoend T R G X ⟶ coend (functorTensorProductDiagram T G X) :=
  coend.desc (fun j ↦ (R.map (SSet.stdSimplex.isTerminalObj₀.from _)).app _ ≫ η.hom.app _ ≫
      (SimplicialObject.twoSidedBarAugmentation T G X).app (op j)) fun i j g ↦ by
    change (R.obj _).map ((SimplicialObject.twoSidedBar T G X).map g.op) ≫ _ =
      (R.map _).app _ ≫ _
    have e := (SimplicialObject.twoSidedBarAugmentation T G X).naturality g.op
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at e
    erw [(R.map _).naturality_assoc, η.hom.naturality_assoc]
    erw [Functor.id_map, e]
    erw [← NatTrans.comp_app_assoc (R.map _) (R.map _), ← R.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)
        (SSet.stdSimplex.isTerminalObj₀.from _)]

/-- The homotopy left Kan extension `α_*^h X = |B_•(α, J, X)|` of `X : J → M` along `α : J → J'`,
realized levelwise in `J'` by the tensoring `R`: at `j'` it is the homotopy coend
`J'(α −, j')₊ ∧^h_J X`. It is built from the weights `j' ↦ J'(α −, j')` through
`SimplicialObject.twoSidedBarFunctor`, the same formula as `SimplicialObject.kanExtensionBar`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-homotopy-left-kan-extension-2. -/
noncomputable def Functor.hoLan [HasCoproducts.{w} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (R : SSet.{w} ⥤ M ⥤ M)
    (α : J ⥤ J') (X : J ⥤ M) : J' ⥤ M :=
  ((yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj α.op ⋙
      (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type w))).prod'
    ((Functor.const J').obj X)) ⋙ SimplicialObject.twoSidedBarFunctor R ⋙
    (Functor.whiskeringRight _ _ _).obj
      (R.flip ⋙ (Functor.whiskeringLeft SimplexCategory SSet.{w} M).obj SSet.stdSimplex) ⋙
    coendFunctor SimplexCategory M

/-- The natural comparison `α_*^h X → α_* X` from the homotopy left Kan extension to the ordinary
one in its coend form `j' ↦ J'(α −, j')₊ ∧_J X = ∫^i R(J'(α i, j'), X(i))`: at `j'` it is
`Limits.homotopyCoendToCoend` for the weight `J'(α −, j')` (definitionally), collapsing by the
unit `η`.
See more: Schwede, Symmetric spectra, p. 434, unnumbered (prose, 'Homotopy Kan extensions').
Catalogue: ht-con-homotopy-left-kan-extension-2. -/
noncomputable def Functor.hoLanToLan [HasCoproducts.{w} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] [∀ H : Jᵒᵖ ⥤ J ⥤ M, HasCoend H]
    (R : SSet.{w} ⥤ M ⥤ M) (η : R.obj Δ[0] ≅ 𝟭 M) (α : J ⥤ J') (X : J ⥤ M) :
    Functor.hoLan R α X ⟶ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj α.op ⋙
      (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type w)) ⋙
      (Functor.whiskeringRight _ _ _).obj (R ⋙ (Functor.whiskeringLeft J M M).obj X) ⋙
      coendFunctor J M where
  app j' := coend.desc (fun n ↦ (R.map (SSet.stdSimplex.isTerminalObj₀.from _)).app _ ≫
      η.hom.app _ ≫ (SimplicialObject.twoSidedBarAugmentation R
        (α.op ⋙ yoneda.obj j' ⋙ SimplicialObject.const _) X).app (op n)) fun i j g ↦ by
    change (R.obj _).map ((SimplicialObject.twoSidedBar R
      (α.op ⋙ yoneda.obj j' ⋙ SimplicialObject.const _) X).map g.op) ≫ _ = (R.map _).app _ ≫ _
    have e := (SimplicialObject.twoSidedBarAugmentation R
      (α.op ⋙ yoneda.obj j' ⋙ SimplicialObject.const _) X).naturality g.op
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at e
    erw [(R.map _).naturality_assoc, η.hom.naturality_assoc]
    erw [Functor.id_map, e]
    erw [← NatTrans.comp_app_assoc (R.map _) (R.map _), ← R.map_comp,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)
        (SSet.stdSimplex.isTerminalObj₀.from _)]
    rfl
  naturality j' j'' f := coend.hom_ext fun n ↦ by
    simp only [Functor.hoLan, Functor.comp_map, coendFunctor]
    erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
    show (R.obj _).map _ ≫ _ = _
    erw [(R.map _).naturality_assoc, η.hom.naturality_assoc]
    rw [Functor.id_map]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) (Limits.Sigma.hom_ext _ _ fun d ↦ ?_)
    change _ ≫ (SimplicialObject.twoSidedBarMap R _ (𝟙 X)).app (op n) ≫ _ = _
    dsimp only [SimplicialObject.twoSidedBarMap, SimplicialObject.twoSidedBarAugmentation]
    erw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    erw [coend.ι_map]
    simp only [Functor.whiskerRight_app, Functor.uncurry_obj_map, NatTrans.prod_app_fst,
      NatTrans.prod_app_snd, NatTrans.id_app]
    erw [Functor.map_id, Category.comp_id, ← NatTrans.comp_app_assoc, ← R.map_comp,
      ← NatTrans.comp_app_assoc, ← R.map_comp]
    congr 3
    exact (NatTrans.naturality _ _).symm

/-- The homotopy colimit `hocolim_J X = α_*^h X` of `X : J → M`, for `α : J → ∗` the functor to
the one-object, one-morphism category: `|B_•(∗, J, X)|`, with `B_k = ⋁_{i₀ → ⋯ → iₖ} X(i₀)`.
See more: Schwede, Symmetric spectra, p. 435, unnumbered (prose, 'Homotopy colimits').
Catalogue: ht-con-homotopy-colimit. -/
noncomputable def Functor.barHocolim [HasCoproducts.{w} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (R : SSet.{w} ⥤ M ⥤ M)
    (X : J ⥤ M) : M :=
  (Functor.hoLan R ((Functor.const J).obj (⟨⟨⟩⟩ : Discrete PUnit.{w + 1})) X).obj ⟨⟨⟩⟩

/-- The bar resolution `X^♭ = Id_*^h X` of a functor `X : J ⥤ M`, its homotopy left Kan
extension along the identity: `(X^♭)_j = J(−, j)₊ ∧^h_J X`. It is Riehl's bar resolution
`B(J, J, X)`, the value at `X` of `SimplicialObject.barResolution R`, of which this is an alias;
it agrees with `Functor.hoLan R (𝟭 J) X` definitionally.
See more: Schwede, Symmetric spectra, p. 436, unnumbered (prose, 'Bar resolutions').
Catalogue: ht-con-bar-resolution. -/
noncomputable abbrev Functor.hoBarResolution [HasCoproducts.{w} M]
    [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H] (R : SSet.{w} ⥤ M ⥤ M)
    (X : J ⥤ M) : J ⥤ M :=
  (SimplicialObject.barResolution R).obj X

end CategoryTheory
