import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridSplit
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.Powers
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.DeligneCentreProjection

/-!
# The cubes of a grid are products of intervals with cubes of one dimension less

The family of the boxes of a grid in the `(d + 1)`-cube is the product of the intervals of its
first direction with the family of the boxes of the other directions.

## Main results

* `FieldTheoryResults.DefectTriple.gridSplitMap_toCubeFamilies_gridProduct`.
* `FieldTheoryResults.DefectTriple.gridSplitMap_cells`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

variable (d) in
/-- Products of intervals of grids with the boxes of grids. -/
def prodCubes : CubeGrid.{u} 1 × CubeGrid.{u} d ⥤ FrFam.{u} (d + 1) where
  obj p := prodFam (DeltaN.numCells p.1.shape) (CubeGrid.cubes p.2)
  map f := prodHom f.1 ((CubeGrid.toCubes d).map f.2) (CubeGrid.isRectilinear_cubesMap f.2)
  map_id p := by
    refine Eq.trans ?_ (prodHom_id p.1 (CubeGrid.cubes p.2)
      ((CubeGrid.toCubes d).map_id p.2 ▸ CubeGrid.isRectilinear_cubesMap (𝟙 p.2)))
    congr 1
    exact (CubeGrid.toCubes d).map_id p.2
  map_comp f g := by
    refine Eq.trans ?_ (prodHom_comp f.1 g.1 ((CubeGrid.toCubes d).map f.2)
      ((CubeGrid.toCubes d).map g.2) (CubeGrid.isRectilinear_cubesMap f.2)
      (CubeGrid.isRectilinear_cubesMap g.2)
      ((CubeGrid.toCubes d).map_comp f.2 g.2 ▸ CubeGrid.isRectilinear_cubesMap (f.2 ≫ g.2)))
    congr 1
    exact (CubeGrid.toCubes d).map_comp f.2 g.2

/-- The family of `N` single cubes. -/
abbrev singles (n N : ℕ) : FrFam.{u} n :=
  ⟨⟨N⟩, fun _ => Sum.inl 1⟩

/-- Morphisms of families of single cubes with the same data up to renumbering are conjugate by
the renumbering. -/
theorem eq_conj_of_renumber {n N M N' M' : ℕ} (hN : N = N') (hM : M = M')
    (F : singles.{u} n N ⟶ singles n M) (G : singles.{u} n N' ⟶ singles n M')
    (α : Fin N → Option (Fin M)) (β : Fin N' → Option (Fin M'))
    (ρ : Fin N → Fin M → RectMap n) (τ : Fin N' → Fin M' → RectMap n)
    (hF : ∀ z, F.1 z = FrFam.Slot.ofOption (Y := singles.{u} n M) (α z)
      fun j => some (Emb1.ofRect (ρ z j)))
    (hG : ∀ z, G.1 z = FrFam.Slot.ofOption (Y := singles.{u} n M') (β z)
      fun j => some (Emb1.ofRect (τ z j)))
    (hαβ : ∀ z, β (Fin.cast hN z) = (α z).map (Fin.cast hM))
    (hρ : ∀ z j, α z = some j → ρ z j = τ (Fin.cast hN z) (Fin.cast hM j)) :
    F = eqToHom (congrArg (singles n) hN) ≫ G ≫ eqToHom (congrArg (singles n) hM.symm) := by
  subst hN hM
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Subtype.ext (funext fun z => ?_)
  have h : β z = α z := (hαβ z).trans (by cases α z <;> rfl)
  rw [hF, hG, h]
  cases hz : α z with
  | none => rfl
  | some j =>
    exact congrArg (fun r => FrFam.Slot.ofOption (Y := singles.{u} n M) (some j)
      fun _ => some (Emb1.ofRect r)) (hρ z j hz)

/-- Slots given by one index and the same embedding there are equal. -/
theorem ofOption_congr {n : ℕ} {P : Piece n} {Y : FrFam.{u} n} (o : Option (Fin Y.card))
    {e e' : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))} (h : ∀ j, o = some j → e j = e' j) :
    FrFam.Slot.ofOption o e = FrFam.Slot.ofOption o e' := by
  rcases o with _ | j
  · rfl
  · change (e j).elim _ _ = (e' j).elim _ _
    rw [h j rfl]

/-- Products with equal embeddings are equal. -/
theorem prodPiece_congr (σ : RectMap 1) {P Q : Piece d} {e e' : Emb1 P Q} (h : e = e')
    (he : e.IsRect) (he' : e'.IsRect) : prodPiece σ e he = prodPiece σ e' he' := by
  subst h
  rfl

/-- The product of an interval map with a single rectilinear cube. -/
theorem prodPiece_ofRect (σ : RectMap 1) (ρ : RectMap d) :
    prodPiece σ (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) = Emb1.ofRect (consRect σ ρ) := by
  refine Emb1.eq_of_isRect_of_map_eq (isRect_consEmb _ _ _) (Emb1.isRect_ofRect _)
    (ContinuousMap.ext fun p => ?_)
  obtain ⟨h₁, h₂⟩ := rectCoeffs_eq (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) (c := p.1) (c' := p.1)
    (ρ := ρ) fun _ => rfl
  have hp : rectPart (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) p.1 = ρ := Subtype.ext h₂
  change (rectTarget (Emb1.ofRect ρ) p.1, (consRect σ
    (rectPart (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) p.1)).apply p.2) = _
  rw [h₁, hp]
  rfl

/-- The map describing a box in a box is the product of those in the first and in the other
directions. -/
theorem rel_split {g g' : CubeGrid.{u} (d + 1)} (f : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {i' : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map f i = some i') :
    RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i') =
      consRect (gridRel (headGrid g) (headGrid g') (cellPair g i).1 (cellPair g' i').1)
        (RectMap.rel ((tailGrid g).cellLo (cellPair g i).2) ((tailGrid g).cellHi (cellPair g i).2)
          ((tailGrid g').cellLo (cellPair g' i').2) ((tailGrid g').cellHi (cellPair g' i').2)) := by
  obtain ⟨h₁, h₂⟩ := (cells_map_eq_some_iff f i i').1 h
  have c := CubeGrid.rel_cond f h
  have c₁ := CubeGrid.rel_cond (g := headGrid g) (g' := headGrid g') ((splitGrid d).map f).1 h₁
  have c₂ := CubeGrid.rel_cond (g := tailGrid g) (g' := tailGrid g') ((splitGrid d).map f).2 h₂
  refine RectMap.ext (funext fun k => ?_) (funext fun k => ?_)
  · cases k using Fin.cases with
    | zero =>
      refine (RectMap.rel_scale c 0).trans (Eq.symm ((RectMap.rel_scale c₁ 0).trans ?_))
      simp only [(cellLo_head g i 0).1, (cellLo_head g i 0).2, (cellLo_head g' i' 0).1,
        (cellLo_head g' i' 0).2]
    | succ k =>
      refine (RectMap.rel_scale c k.succ).trans (Eq.symm ((RectMap.rel_scale c₂ k).trans ?_))
      simp only [(cellLo_tail g i k).1, (cellLo_tail g i k).2, (cellLo_tail g' i' k).1,
        (cellLo_tail g' i' k).2]
  · cases k using Fin.cases with
    | zero =>
      refine (RectMap.rel_shift c 0).trans (Eq.symm ((RectMap.rel_shift c₁ 0).trans ?_))
      simp only [(cellLo_head g i 0).1, (cellLo_head g i 0).2, (cellLo_head g' i' 0).1,
        (cellLo_head g' i' 0).2]
    | succ k =>
      refine (RectMap.rel_shift c k.succ).trans (Eq.symm ((RectMap.rel_shift c₂ k).trans ?_))
      simp only [(cellLo_tail g i k).1, (cellLo_tail g i k).2, (cellLo_tail g' i' k).1,
        (cellLo_tail g' i' k).2]

/-- The cells of a morphism of grids through the smash product of those of its components. -/
theorem prodIndex_split {g g' : CubeGrid.{u} (d + 1)} (f : g ⟶ g')
    (i : Fin (DeltaN.numCells g.shape)) :
    prodIndex ((splitGrid d).map f).1 ((CubeGrid.toCubes d).map ((splitGrid d).map f).2)
        (Fin.cast (numCells_split g) i) =
      (Grid.cells.map f i).map (Fin.cast (numCells_split g')) := by
  let γ : headGrid g ⟶ headGrid g' := ((splitGrid d).map f).1
  let δ : tailGrid g ⟶ tailGrid g' := ((splitGrid d).map f).2
  have hidx : ∀ a, ((CubeGrid.toCubes d).map δ).1 a =
      FrFam.Slot.ofOption (Y := CubeGrid.cubes (tailGrid g')) (Grid.cells.map δ a)
        fun b => some (CubeGrid.boxEmb (tailGrid g) (tailGrid g') a b) := fun _ => rfl
  have hi : (((CubeGrid.toCubes d).map δ).1 (cellPair g i).2).index =
      Grid.cells.map δ (cellPair g i).2 :=
    (congrArg FrFam.Slot.index (hidx _)).trans
      (FrFam.Slot.index_ofOption _ _ fun _ _ => Option.some_ne_none _)
  change (Grid.cells.map γ (cellPair g i).1).bind (fun x =>
    (((CubeGrid.toCubes d).map δ).1 (cellPair g i).2).index.map fun y => finProdFinEquiv (x, y)) = _
  rw [hi]
  cases h : Grid.cells.map f i with
  | some i' =>
    obtain ⟨h₁, h₂⟩ := (cells_map_eq_some_iff f i i').1 h
    exact (congrArg₂ (fun (a : Option (Fin _)) (b : Option (Fin _)) =>
        a.bind fun x => b.map fun y => finProdFinEquiv (x, y))
      (h₁ : Grid.cells.map γ (cellPair g i).1 = _) (h₂ : Grid.cells.map δ (cellPair g i).2 = _)).trans
      (congrArg some (finProdFinEquiv.apply_symm_apply (Fin.cast (numCells_split g') i')))
  | none =>
    cases h₁ : Grid.cells.map γ (cellPair g i).1 with
    | none => rfl
    | some a =>
      cases h₂ : Grid.cells.map δ (cellPair g i).2 with
      | none => rfl
      | some b =>
        have e := Equiv.apply_symm_apply (cellPair g') (a, b)
        exact absurd ((cells_map_eq_some_iff f i ((cellPair g').symm (a, b))).2
          ⟨h₁.trans (congrArg some (congrArg Prod.fst e).symm),
            h₂.trans (congrArg some (congrArg Prod.snd e).symm)⟩) (by rw [h]; exact nofun)

/-- Splitting a grid and taking products gives its family of boxes. -/
theorem splitGrid_prodCubes : splitGrid.{u} d ⋙ prodCubes d = CubeGrid.toCubes (d + 1) := by
  refine (CategoryTheory.Functor.ext
    (fun g => congrArg (singles (d + 1)) (numCells_split g)) fun g g' f => ?_).symm
  let γ : headGrid g ⟶ headGrid g' := ((splitGrid d).map f).1
  let δ : tailGrid g ⟶ tailGrid g' := ((splitGrid d).map f).2
  refine eq_conj_of_renumber (numCells_split g) (numCells_split g') _ _
    (Grid.cells.map f) (prodIndex γ ((CubeGrid.toCubes d).map δ))
    (fun i i' => RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i'))
    (fun z z' => consRect
      (gridRel (headGrid g) (headGrid g') (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z').1)
      (RectMap.rel ((tailGrid g).cellLo (finProdFinEquiv.symm z).2)
        ((tailGrid g).cellHi (finProdFinEquiv.symm z).2)
        ((tailGrid g').cellLo (finProdFinEquiv.symm z').2)
        ((tailGrid g').cellHi (finProdFinEquiv.symm z').2)))
    (fun _ => rfl) (fun z => ?_) (prodIndex_split f) fun i i' h => rel_split f h
  refine ofOption_congr _ fun z' hz => ?_
  have hb : (((CubeGrid.toCubes d).map δ).1 (finProdFinEquiv.symm z).2).index =
      some (finProdFinEquiv.symm z').2 := (prodIndex_eq_some hz).2
  refine (prodData_eq _ _ _ hb).trans (congrArg some ?_)
  have hb' : Grid.cells.map δ (finProdFinEquiv.symm z).2 = some (finProdFinEquiv.symm z').2 := by
    refine Eq.trans ?_ hb
    exact (FrFam.Slot.index_ofOption (Y := CubeGrid.cubes (tailGrid g'))
      (Grid.cells.map δ (finProdFinEquiv.symm z).2)
      (fun b => some (CubeGrid.boxEmb (tailGrid g) (tailGrid g') (finProdFinEquiv.symm z).2 b))
      fun _ _ => Option.some_ne_none _).symm
  have he : slotEmb (((CubeGrid.toCubes d).map δ).1 (finProdFinEquiv.symm z).2) hb =
      CubeGrid.boxEmb (tailGrid g) (tailGrid g') (finProdFinEquiv.symm z).2
        (finProdFinEquiv.symm z').2 := by
    refine slotEmb_eq hb ?_
    refine (congrArg (fun o => FrFam.Slot.ofOption (Y := CubeGrid.cubes (tailGrid g')) o
      fun b => some (CubeGrid.boxEmb (tailGrid g) (tailGrid g') (finProdFinEquiv.symm z).2 b))
      hb').trans ?_
    exact FrFam.Slot.ofOption_some_of_eq_some rfl
  exact (prodPiece_congr _ he _ (Emb1.isRect_ofRect _)).trans (prodPiece_ofRect _ _)

/-- The product of grids with the boxes of grids is given by the products of families. -/
theorem toCubeFamilies_gridProduct :
    (nerve (CubeGrid.{u} 1) ◁ CubeGrid.toCubeFamilies d) ≫ gridProduct d ≫
        (cubeFamilies (d + 1)).ι =
      (nerveProdIso (CubeGrid.{u} 1) (CubeGrid.{u} d)).inv ≫ nerveMap (prodCubes d) ≫
        FrOp.ofNerve (d + 1) := by
  ext Δ ⟨x, y⟩
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' e
  refine (TopCat.toSSetObjEquiv _ d').injective (ContinuousMap.ext fun t => ?_)
  rfl

/-- **The boxes of grids through products.** -/
theorem gridSplitMap_toCubeFamilies_gridProduct :
    gridSplitMap d ≫ (nerve (CubeGrid.{u} 1) ◁ CubeGrid.toCubeFamilies d) ≫ gridProduct d =
      CubeGrid.toCubeFamilies (d + 1) := by
  rw [← cancel_mono (cubeFamilies.{u} (d + 1)).ι, Category.assoc, Category.assoc,
    toCubeFamilies_gridProduct, gridSplitMap, Category.assoc, Iso.hom_inv_id_assoc,
    CubeGrid.toCubeFamilies, Subcomplex.lift_ι, ← splitGrid_prodCubes]
  rfl

/-- Families of boxes lie over the cells. -/
theorem toCubeFamilies_proj (n : ℕ) :
    CubeGrid.toCubeFamilies.{u} n ≫ cubeFamilies.proj n = nerveMap Grid.cells := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [FrOp.ofNerve_comp_proj]
  have e : CubeGrid.toCubes.{u} n ⋙ FrFam.indexFunctor n = Grid.cells :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun g g' f => heq_of_eq
      (funext fun i => FrFam.Slot.index_ofOption _ _ fun _ _ => Option.some_ne_none _)
  exact congrArg (fun F : CubeGrid.{u} n ⥤ FinPtd.{u} => nerveMap F) e

/-- A smash product after a map in the second variable. -/
theorem whiskerLeft_comp_smashProj {O L L' : SSet.{u}} (r : O ⟶ NFin.{u}) (t : L' ⟶ L)
    (c : L ⟶ NFin.{u}) : O ◁ t ≫ smashProj r c = smashProj r (t ≫ c) := by
  rw [← whiskerLeft_smashProj r c, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_smashProj]

/-- The cells of a grid are the smash product of the cells of its two parts. -/
theorem gridSplitMap_cells :
    gridSplitMap.{u} d ≫ smashProj (nerveMap Grid.cells) (nerveMap Grid.cells) =
      nerveMap Grid.cells := by
  rw [← toCubeFamilies_proj (d + 1), ← gridSplitMap_toCubeFamilies_gridProduct, Category.assoc,
    Category.assoc, gridProduct_comp_proj]
  refine congrArg (gridSplitMap d ≫ ·) ?_
  exact ((whiskerLeft_comp_smashProj (nerveMap (Grid.cells : CubeGrid.{u} 1 ⥤ FinPtd.{u}))
    (CubeGrid.toCubeFamilies d) (cubeFamilies.proj d)).trans
      (congrArg (smashProj _) (toCubeFamilies_proj d))).symm

end FieldTheoryResults.DefectTriple

end
