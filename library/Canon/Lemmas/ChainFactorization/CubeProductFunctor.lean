import Canon.ChainFactorization.CubeProduct

/-!
# Functoriality of products with families of cubes

Products of an interval map with an embedding, and of a morphism of grids with a morphism of
families, respect identities and composites and are continuous in the second factor.

## Main results

* `ChainFactorization.prodPiece_comp`, `ChainFactorization.continuous_prodPiece`.
* `ChainFactorization.prodHom_id`, `ChainFactorization.prodHom_comp`,
  `ChainFactorization.continuous_prodHom`, `ChainFactorization.index_prodHom`.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology

noncomputable section

namespace ChainFactorization

variable {d : ℕ}

/-- A product with a rectilinear embedding is rectilinear. -/
theorem isRect_prodPiece (σ : RectMap 1) {P Q : Piece d} (e : Emb1 P Q) (he : e.IsRect) :
    (prodPiece σ e he).IsRect := by
  match P, Q, e, he with
  | Sum.inl _, Sum.inl _, e, he => exact isRect_consEmb σ e he
  | Sum.inl _, Sum.inr _, _, he => exact he.elim
  | Sum.inr _, _, _, he => exact he.elim

/-- The product with the identities is the identity. -/
theorem prodPiece_id {P : Piece d} (he : (Emb1.id P).IsRect) :
    prodPiece RectMap.one (Emb1.id P) he = Emb1.id _ := by
  match P, he with
  | Sum.inr _, he => exact he.elim
  | Sum.inl k, he =>
    refine Emb1.eq_of_isRect_of_map_eq (isRect_consEmb _ _ he) (IsRectPair.id k) ?_
    refine ContinuousMap.ext fun p => ?_
    have h : ∀ y : Cube d, (Emb1.id (Sum.inl k : Piece d)).map (p.1, y) =
        (p.1, RectMap.one.apply y) := fun y => by
      rw [RectMap.apply_one]
      rfl
    obtain ⟨h₁, h₂⟩ := rectCoeffs_eq _ he h
    have hp : rectPart _ he p.1 = RectMap.one := Subtype.ext h₂
    change (rectTarget (Emb1.id (Sum.inl k : Piece d)) p.1,
      (consRect RectMap.one (rectPart _ he p.1)).apply p.2) = p
    rw [h₁, hp, consRect_one, RectMap.apply_one]
    rfl

/-- The product of composites is the composite of the products. -/
theorem prodPiece_comp (σ σ' : RectMap 1) {P Q R : Piece d} (e : Emb1 P Q) (e' : Emb1 Q R)
    (he : e.IsRect) (he' : e'.IsRect) (h : (e'.comp e).IsRect) :
    prodPiece (σ'.comp σ) (e'.comp e) h = (prodPiece σ' e' he').comp (prodPiece σ e he) := by
  match P, Q, R, e, e', he, he', h with
  | Sum.inr _, _, _, _, _, he, _, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, _, _, he, _, _ => exact he.elim
  | Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, he', _ => exact he'.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, e, e', he, he', h =>
    refine Emb1.eq_of_isRect_of_map_eq (isRect_consEmb _ _ h)
      (IsRectPair.comp (isRect_consEmb σ e he) (isRect_consEmb σ' e' he')) ?_
    refine ContinuousMap.ext fun p => ?_
    have hc : ∀ y : Cube d, (e'.comp e).map (p.1, y) = (rectTarget e' (rectTarget e p.1),
        ((rectPart e' he' (rectTarget e p.1)).comp (rectPart e he p.1)).apply y) := fun y => by
      exact ((congrArg e'.map (map_eq_rectPart e he _ _)).trans
        (map_eq_rectPart e' he' _ _)).trans (Prod.ext rfl (RectMap.apply_comp ..).symm)
    obtain ⟨h₁, h₂⟩ := rectCoeffs_eq _ h hc
    have hp : rectPart _ h p.1 = _ := Subtype.ext h₂
    change (rectTarget (e'.comp e) p.1, (consRect (σ'.comp σ) (rectPart _ h p.1)).apply p.2) =
      (consEmb σ' e' he').map ((consEmb σ e he).map p)
    rw [h₁, hp, consRect_comp, RectMap.apply_comp]
    rfl

/-- The product depends continuously on a rectilinear embedding. -/
theorem continuous_prodPiece (σ : RectMap 1) (P Q : Piece d) :
    Continuous fun e : {e : Emb1 P Q // e.IsRect} => prodPiece σ e.1 e.2 := by
  match P, Q with
  | Sum.inr _, _ => exact continuous_iff_continuousAt.2 fun e => e.2.elim
  | Sum.inl _, Sum.inr _ => exact continuous_iff_continuousAt.2 fun e => e.2.elim
  | Sum.inl _, Sum.inl _ =>
    refine continuous_ofRectData
      (T := {e : Emb1 (Sum.inl _ : Piece d) (Sum.inl _) // e.IsRect})
      (fun e c => rectTarget e.1 c) (fun e c => consRect σ (rectPart e.1 e.2 c))
      (fun c => (continuous_rectTarget c).comp continuous_subtype_val)
      (fun c => (continuous_consRect σ).comp (continuous_rectPart c)) fun e => ?_
    exact injective_consRect σ e.1 e.2

/-! ### Products of families -/

variable {g g' g'' : CubeGrid.{w} 1} {X Y Z : FrFam.{w} d}

/-- The embedding of a product morphism is defined where its index map is. -/
theorem prodData_ne_none {γ : g ⟶ g'} {f : X ⟶ Y} (hf : FrFam.Hom.IsRectilinear f)
    {z : Fin (DeltaN.numCells g.shape * X.card)} {z' : Fin (DeltaN.numCells g'.shape * Y.card)}
    (h : prodIndex γ f z = some z') : prodData g g' f hf z z' ≠ none := by
  exact fun h' => Option.some_ne_none _
    ((prodData_eq g g' hf (prodIndex_eq_some h).2).symm.trans h')

/-- The index map of a product morphism is the smash product of the index maps. -/
theorem index_prodHom (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) :
    (FrFam.indexFunctor (d + 1)).map (prodHom γ f hf) = prodIndex γ f :=
  funext fun _ => FrFam.Slot.index_ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y) _ _
    fun _ h => prodData_ne_none hf h

/-- A product morphism is rectilinear. -/
theorem isRectilinear_prodHom (γ : g ⟶ g') (f : X ⟶ Y) (hf : FrFam.Hom.IsRectilinear f) :
    FrFam.Hom.IsRectilinear (prodHom γ f hf) := fun z => by
  change FrFam.Slot.IsRect (FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y)
    (prodIndex γ f z) (prodData g g' f hf z))
  rcases hz : prodIndex γ f z with _ | z'
  · exact trivial
  · have he := prodData_eq g g' hf (prodIndex_eq_some hz).2
    exact (congrArg FrFam.Slot.IsRect
      (FrFam.Slot.ofOption_some_of_eq_some (Y := prodFam (DeltaN.numCells g'.shape) Y) he)).mpr
      (isRect_prodPiece _ _ _)

/-- The product of identities is the identity. -/
theorem prodHom_id (g : CubeGrid.{w} 1) (X : FrFam.{w} d)
    (hf : FrFam.Hom.IsRectilinear (𝟙 X)) : prodHom (𝟙 g) (𝟙 X) hf = 𝟙 _ :=
  Subtype.ext (funext fun z => by
    have hi : prodIndex (𝟙 g) (𝟙 X) z = some z := by
      unfold prodIndex
      rw [Grid.cells.map_id, (FrFam.indexFunctor d).map_id]
      exact congrFun (FinPtd.smash.map_id
        ((Grid.cells.obj g, (FrFam.indexFunctor d).obj X) : FinPtd.{w} × FinPtd.{w})) z
    change FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g.shape) X)
      (prodIndex (𝟙 g) (𝟙 X) z) _ = Sum.inr ⟨z, Emb1.id _⟩
    rw [hi]
    refine FrFam.Slot.ofOption_some_of_eq_some ?_
    have hb := (prodIndex_eq_some hi).2
    refine (prodData_eq g g hf hb).trans (congrArg some ?_)
    have he : slotEmb ((𝟙 X : X ⟶ X).1 (finProdFinEquiv.symm z).2) hb = Emb1.id _ :=
      slotEmb_eq hb rfl
    have hσ : gridRel g g (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).1 = RectMap.one :=
      RectMap.rel_self (g.cellLo_lt_cellHi _)
    simp only [hσ, he]
    exact prodPiece_id _)

/-- The product of composites is the composite of the products. -/
theorem prodHom_comp (γ : g ⟶ g') (γ' : g' ⟶ g'') (f : X ⟶ Y) (f' : Y ⟶ Z)
    (hf : FrFam.Hom.IsRectilinear f) (hf' : FrFam.Hom.IsRectilinear f')
    (hff : FrFam.Hom.IsRectilinear (f ≫ f')) :
    prodHom (γ ≫ γ') (f ≫ f') hff = prodHom γ f hf ≫ prodHom γ' f' hf' :=
  Subtype.ext (funext fun z => by
    have hi : prodIndex (γ ≫ γ') (f ≫ f') z =
        (prodIndex γ f z).bind (prodIndex γ' f') := by
      unfold prodIndex
      rw [Grid.cells.map_comp, (FrFam.indexFunctor d).map_comp]
      exact congrFun (FinPtd.smash.map_comp
        ((Grid.cells.map γ, (FrFam.indexFunctor d).map f) :
          (Grid.cells.obj g, (FrFam.indexFunctor d).obj X) ⟶
            (Grid.cells.obj g', (FrFam.indexFunctor d).obj Y))
        ((Grid.cells.map γ', (FrFam.indexFunctor d).map f') :
          (Grid.cells.obj g', (FrFam.indexFunctor d).obj Y) ⟶
            (Grid.cells.obj g'', (FrFam.indexFunctor d).obj Z))) z
    change FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g''.shape) Z)
        (prodIndex (γ ≫ γ') (f ≫ f') z) _ =
      FrFam.Slot.comp (Y := prodFam (DeltaN.numCells g'.shape) Y)
        (Z := prodFam (DeltaN.numCells g''.shape) Z)
        (fun z' => FrFam.Slot.ofOption (prodIndex γ' f' z') (prodData g' g'' f' hf' z'))
        (FrFam.Slot.ofOption (prodIndex γ f z) (prodData g g' f hf z))
    rw [hi]
    refine (FrFam.Slot.comp_ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y)
      (Z := prodFam (DeltaN.numCells g''.shape) Z) _ _ _ _ _ (fun z' z'' h₁ h₂ => ?_)
      (fun z' h₁ _ => prodData_ne_none hf h₁)).symm
    obtain ⟨ha₁, hb₁⟩ := prodIndex_eq_some h₁
    obtain ⟨ha₂, hb₂⟩ := prodIndex_eq_some h₂
    have hs : (f ≫ f').1 (finProdFinEquiv.symm z).2 =
        Sum.inr ⟨(finProdFinEquiv.symm z'').2, (slotEmb _ hb₂).comp (slotEmb _ hb₁)⟩ := by
      exact ((FrFam.comp_val f f' _).trans
        (congrArg (FrFam.Slot.comp f'.1) (eq_slotEmb _ hb₁))).trans
        (FrFam.Slot.comp_inr_inr _ _ _ (eq_slotEmb _ hb₂))
    have hb : ((f ≫ f').1 (finProdFinEquiv.symm z).2).index =
        some (finProdFinEquiv.symm z'').2 := by
      rw [hs]
      rfl
    refine Eq.trans ?_ (((congrArg₂
        (fun a b => Option.bind a fun u => Option.map (fun v => Emb1.comp v u) b)
      (prodData_eq g g' hf hb₁) (prodData_eq g' g'' hf' hb₂))).symm)
    refine (prodData_eq g g'' hff hb).trans (congrArg some ?_)
    have hσ : gridRel g g'' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z'').1 =
        (gridRel g' g'' (finProdFinEquiv.symm z').1 (finProdFinEquiv.symm z'').1).comp
          (gridRel g g' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z').1) :=
      RectMap.rel_comp (CubeGrid.rel_cond γ ha₁) (CubeGrid.rel_cond γ' ha₂)
    simp only [hσ, slotEmb_eq hb hs]
    exact prodPiece_comp _ _ _ _ _ _ _)

/-- The product with a fixed morphism of grids is continuous in the rectilinear morphism. -/
theorem continuous_prodHom (γ : g ⟶ g') :
    Continuous fun f : {f : X ⟶ Y // FrFam.Hom.IsRectilinear f} => prodHom γ f.1 f.2 := by
  refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
  rw [continuous_iff_continuousAt]
  intro f₀
  have hopen : IsOpen {f : {f : X ⟶ Y // FrFam.Hom.IsRectilinear f} |
      FrFam.Hom.index f.1 = FrFam.Hom.index f₀.1} :=
    ((FrFam.isLocallyConstant_hom_index X Y).isOpen_fiber _).preimage continuous_subtype_val
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds rfl)
  rw [continuousOn_iff_continuous_domRestrict]
  rcases hz : prodIndex γ f₀.1 z with _ | z'
  · refine (continuous_const (y := (Sum.inl PUnit.unit :
      FrFam.Slot ((prodFam (DeltaN.numCells g.shape) X).piece z)
        (prodFam (DeltaN.numCells g'.shape) Y)))).congr fun f => ?_
    have hi : prodIndex γ f.1.1 z = none := by
      rw [← hz]
      exact congrArg (fun α : Fin X.card → Option (Fin Y.card) =>
        FinPtd.smash.map ((Grid.cells.map γ, α) :
          (Grid.cells.obj g, (FrFam.indexFunctor d).obj X) ⟶
            (Grid.cells.obj g', (FrFam.indexFunctor d).obj Y)) z) f.2
    change _ = FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y)
      (prodIndex γ f.1.1 z) _
    rw [hi]
    rfl
  · have hb : ∀ f : {f : {f : X ⟶ Y // FrFam.Hom.IsRectilinear f} //
        FrFam.Hom.index f.1 = FrFam.Hom.index f₀.1},
        (f.1.1.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2 :=
      fun f => (congrFun f.2 _).trans (prodIndex_eq_some hz).2
    have he : Continuous fun f : {f : {f : X ⟶ Y // FrFam.Hom.IsRectilinear f} //
        FrFam.Hom.index f.1 = FrFam.Hom.index f₀.1} =>
        (⟨slotEmb _ (hb f), isRect_slotEmb (f.1.2 _) (hb f)⟩ :
          {e : Emb1 (X.piece (finProdFinEquiv.symm z).2)
            (Y.piece (finProdFinEquiv.symm z').2) // e.IsRect}) := by
      refine Continuous.subtype_mk ?_ _
      refine ((IsEmbedding.inr (X := PUnit)).comp (IsEmbedding.sigmaMk
        (σ := fun j : Fin Y.card => Emb1 (X.piece (finProdFinEquiv.symm z).2) (Y.piece j))
        (i := (finProdFinEquiv.symm z').2))).isInducing.continuous_iff.2 ?_
      have hv : Continuous fun f : {f : X ⟶ Y // FrFam.Hom.IsRectilinear f} =>
          f.1.1 (finProdFinEquiv.symm z).2 :=
        ((continuous_apply _).comp continuous_subtype_val).comp continuous_subtype_val
      exact (hv.comp continuous_subtype_val).congr fun f => eq_slotEmb _ (hb f)
    refine (continuous_inr.comp ((continuous_sigmaMk (i := z')).comp
      ((continuous_prodPiece (gridRel g g' (finProdFinEquiv.symm z).1
        (finProdFinEquiv.symm z').1) _ _).comp he))).congr fun f => ?_
    have hi : prodIndex γ f.1.1 z = some z' := by
      rw [← hz]
      exact congrArg (fun α : Fin X.card → Option (Fin Y.card) =>
        FinPtd.smash.map ((Grid.cells.map γ, α) :
          (Grid.cells.obj g, (FrFam.indexFunctor d).obj X) ⟶
            (Grid.cells.obj g', (FrFam.indexFunctor d).obj Y)) z) f.2
    change _ = FrFam.Slot.ofOption (Y := prodFam (DeltaN.numCells g'.shape) Y)
      (prodIndex γ f.1.1 z) (prodData g g' f.1.1 f.1.2 z)
    rw [hi]
    exact (FrFam.Slot.ofOption_some_of_eq_some (Y := prodFam (DeltaN.numCells g'.shape) Y)
      (prodData_eq g g' f.1.2 (hb f))).symm

end ChainFactorization
