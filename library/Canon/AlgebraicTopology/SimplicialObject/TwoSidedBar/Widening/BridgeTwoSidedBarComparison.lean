import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar

universe w u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.SimplicialObject

variable {V : Type u₁} [Category.{v₁} V] {M : Type u₂} [Category.{v₂} M]
  {D : Type w} [SmallCategory D]

/-- The coprojection `G a ⊗ F a ⟶ G ⊗_D F` of the coend (its source written as `T(G a, F a)`). -/
noncomputable def tensorProductι (T : V ⥤ M ⥤ M) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    [HasCoend (functorTensorProductDiagram T G F)] (a : D) :
    (T.obj (G.obj (op a))).obj (F.obj a) ⟶ functorTensorProduct T G F :=
  coend.ι (functorTensorProductDiagram T G F) a

/-- The coend relation of `G ⊗_D F` at `f : a ⟶ b`. -/
theorem tensorProductι_condition (T : V ⥤ M ⥤ M) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    [HasCoend (functorTensorProductDiagram T G F)] {a b : D} (f : a ⟶ b) :
    (T.map (G.map f.op)).app (F.obj a) ≫ tensorProductι T G F a =
      (T.obj (G.obj (op b))).map (F.map f) ≫ tensorProductι T G F b :=
  coend.condition (functorTensorProductDiagram T G F) f

/-- The augmentation `B_n(G, D, F) ⟶ G ⊗_D F`: on the summand `d⃗` it is `G(d₀ → dₙ) ⊗ F d₀`
followed by the coprojection of `G d₀ ⊗ F d₀` into the coend. -/
noncomputable def twoSidedBarToTensorApp [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M) (G : Dᵒᵖ ⥤ V)
    (F : D ⥤ M) [HasCoend (functorTensorProductDiagram T G F)] (n : SimplexCategoryᵒᵖ) :
    (twoSidedBar T G F).obj n ⟶ functorTensorProduct T G F :=
  Limits.Sigma.desc fun d ↦
    (T.map (G.map (d.map (homOfLE (Fin.zero_le _))).op)).app (F.obj (d.obj 0)) ≫
      tensorProductι T G F (d.obj 0)

/-- Sliding `f : a ⟶ b` across the coend `G ⊗_D F`. -/
theorem twoSidedBarToTensor_slide (T : V ⥤ M ⥤ M) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    [HasCoend (functorTensorProductDiagram T G F)] {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    (T.map (G.map (f ≫ g).op)).app (F.obj a) ≫ tensorProductι T G F a =
      (T.map (G.map g.op)).app (F.obj a) ≫ (T.obj (G.obj (op b))).map (F.map f) ≫
        tensorProductι T G F b := by
  rw [op_comp, G.map_comp, T.map_comp, NatTrans.comp_app, Category.assoc,
    tensorProductι_condition]

/-- The augmentation is a cocone over `B_•(G, D, F)`. -/
@[reassoc]
theorem twoSidedBar_map_toTensorApp [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M) (G : Dᵒᵖ ⥤ V)
    (F : D ⥤ M) [HasCoend (functorTensorProductDiagram T G F)] {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) :
    (twoSidedBar T G F).map θ ≫ twoSidedBarToTensorApp T G F m =
      twoSidedBarToTensorApp T G F n :=
  Limits.Sigma.hom_ext _ _ fun d ↦ by
    dsimp only [twoSidedBar, twoSidedBarToTensorApp]
    rw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.prod_obj, Functor.prod_map,
      Functor.uncurry_obj_obj, Functor.uncurry_obj_map, Category.assoc]
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← T.map_comp, ← G.map_comp,
      ← op_comp, ← twoSidedBarToTensor_slide, ← d.map_comp, ← d.map_comp]
    exact congrArg (fun u ↦ (T.map (G.map (d.map u).op)).app (F.obj (d.obj 0)) ≫
      tensorProductι T G F (d.obj 0)) (Subsingleton.elim _ _)

/-- Given `e : T(∗, −) ≅ 𝟭`, the map `∗ ⊗_{Δᵒᵖ} B_•(G, D, F) ⟶ G ⊗_D F` induced by the
augmentation cocone. -/
noncomputable def twoSidedBarToTensor [HasCoproducts.{w} M] [HasTerminal V] (T : V ⥤ M ⥤ M)
    (G : Dᵒᵖ ⥤ V) (F : D ⥤ M) (e : T.obj (⊤_ V) ≅ 𝟭 M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj
      ((Functor.const SimplexCategory).obj (⊤_ V)))]
    [HasCoend (functorTensorProductDiagram T G F)] :
    twoSidedBarRealization T ((Functor.const SimplexCategory).obj (⊤_ V)) G F ⟶
      functorTensorProduct T G F :=
  coend.desc (fun j ↦ e.hom.app _ ≫ twoSidedBarToTensorApp T G F (op j)) fun i j g ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, Functor.flip_obj_map, Functor.flip_map_app,
      Functor.whiskeringLeft_obj_obj, Functor.whiskeringLeft_obj_map, Functor.const_obj_obj,
      Functor.const_obj_map, Functor.whiskerLeft_app, Functor.map_id, NatTrans.id_app]
    rw [e.hom.naturality_assoc, Functor.id_map, twoSidedBar_map_toTensorApp]
    exact (Category.id_comp _).symm

/-- `∗ ⊗_{Δᵒᵖ} B_•(G, D, F) ⟶ G ⊗_D F` is an epimorphism: the summand `G d ⊗ F d` of the coend
is hit from the `0`-simplex summand `d`. -/
theorem twoSidedBarToTensor_epi [HasCoproducts.{w} M] [HasTerminal V] (T : V ⥤ M ⥤ M)
    (G : Dᵒᵖ ⥤ V) (F : D ⥤ M) (e : T.obj (⊤_ V) ≅ 𝟭 M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj
      ((Functor.const SimplexCategory).obj (⊤_ V)))]
    [HasCoend (functorTensorProductDiagram T G F)] :
    Epi (twoSidedBarToTensor T G F e) := by
  refine ⟨fun {Z} a b hab ↦ coend.hom_ext fun d ↦ ?_⟩
  have h0 : twoSidedBarToTensorApp T G F (op ⦋0⦌) =
      e.inv.app _ ≫ coend.ι (twoSidedBar T G F ⋙ T.flip ⋙
        (Functor.whiskeringLeft SimplexCategory V M).obj
          ((Functor.const SimplexCategory).obj (⊤_ V))) ⦋0⦌ ≫ twoSidedBarToTensor T G F e := by
    rw [twoSidedBarToTensor, coend.ι_desc, Iso.inv_hom_id_app_assoc]
  have h1 : coend.ι (functorTensorProductDiagram T G F) d =
      Limits.Sigma.ι _ (ComposableArrows.mk₀ d) ≫ twoSidedBarToTensorApp T G F (op ⦋0⦌) := by
    have hm : (ComposableArrows.mk₀ d).map (homOfLE (Fin.zero_le (Fin.last 0))) = 𝟙 d := rfl
    rw [twoSidedBarToTensorApp, Limits.Sigma.ι_desc, hm]
    have hT : (T.map (G.map (𝟙 d).op)).app (F.obj d) = 𝟙 _ := by simp
    exact (Category.id_comp (tensorProductι T G F d)).symm.trans
      (congrArg (· ≫ tensorProductι T G F d) hT.symm)
  have key : twoSidedBarToTensorApp T G F (op ⦋0⦌) ≫ a =
      twoSidedBarToTensorApp T G F (op ⦋0⦌) ≫ b := by
    rw [h0]
    exact (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans
      ((congrArg _ hab).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _).symm)
  rw [h1]
  exact (Category.assoc _ _ _).trans ((congrArg _ key).trans (Category.assoc _ _ _).symm)

/-- The comparison `Δ' ⊗_{Δᵒᵖ} B_• ⟶ G ⊗_D F`, given
`e : T(∗, −) ≅ 𝟭`: the comparison to the conical colimit followed by `twoSidedBarToTensor`. -/
noncomputable def twoSidedBarComparisonToTensor [HasCoproducts.{w} M] [HasTerminal V]
    (T : V ⥤ M ⥤ M) (Δ' : CosimplicialObject V) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    (e : T.obj (⊤_ V) ≅ 𝟭 M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj Δ')]
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj
      ((Functor.const SimplexCategory).obj (⊤_ V)))]
    [HasCoend (functorTensorProductDiagram T G F)] :
    twoSidedBarRealization T Δ' G F ⟶ functorTensorProduct T G F :=
  twoSidedBarComparison T Δ' G F ≫ twoSidedBarToTensor T G F e

/-- On the summand `n`, the comparison to `G ⊗_D F` is `T(Δ'ⁿ → ∗, B_n)`, then `e`, then the
augmentation. -/
theorem ι_twoSidedBarComparisonToTensor [HasCoproducts.{w} M] [HasTerminal V]
    (T : V ⥤ M ⥤ M) (Δ' : CosimplicialObject V) (G : Dᵒᵖ ⥤ V) (F : D ⥤ M)
    (e : T.obj (⊤_ V) ≅ 𝟭 M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj Δ')]
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj
      ((Functor.const SimplexCategory).obj (⊤_ V)))]
    [HasCoend (functorTensorProductDiagram T G F)] (j : SimplexCategory) :
    coend.ι (twoSidedBar T G F ⋙ T.flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj Δ') j ≫
        twoSidedBarComparisonToTensor T Δ' G F e =
      (T.map (terminal.from (Δ'.obj j))).app ((twoSidedBar T G F).obj (op j)) ≫
        e.hom.app _ ≫ twoSidedBarToTensorApp T G F (op j) := by
  simp only [twoSidedBarComparisonToTensor, twoSidedBarComparison, twoSidedBarToTensor]
  erw [coend.ι_map_assoc, coend.ι_desc]
  rfl

/-- At the Yoneda weight `Δ• : Δ ⥤ sSet` the source of the comparison is the bar construction
`B(G, D, F) = Δ• ⊗_{Δᵒᵖ} B_•(G, D, F)`. -/
theorem twoSidedBarRealization_stdSimplex [HasCoproducts.{w} M] (T : SSet.{v₁} ⥤ M ⥤ M)
    (G : Dᵒᵖ ⥤ SSet.{v₁}) (F : D ⥤ M)
    [HasCoend (twoSidedBar T G F ⋙ T.flip ⋙
      (Functor.whiskeringLeft SimplexCategory SSet.{v₁} M).obj SSet.stdSimplex)] :
    twoSidedBarRealization T SSet.stdSimplex G F = barConstruction T G F :=
  rfl

end CategoryTheory.SimplicialObject
