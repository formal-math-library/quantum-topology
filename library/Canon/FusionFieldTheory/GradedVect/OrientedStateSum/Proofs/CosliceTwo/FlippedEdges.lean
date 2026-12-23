import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageEdges

/-!
# Squares with a degenerate side at the end of the grid

The cells of the powers by grids do not change when the second entry of the cell and that of the
grid are exchanged. So a square with a degenerate side at the end of the grid is a composable pair
in the powers by grids, and hence in their décalages at the first column.

## Main results

* `FusionFieldTheory.CosliceTwo.gridFlipIso`: the exchange of the two second entries.
* `FusionFieldTheory.CosliceTwo.hasEdgesPullback_decalage_flip`: squares with a degenerate side
  at the end of the grid in the décalages of the powers by grids are composable pairs.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairIndex pairHom shiftLevels colLevels)
open Canon.GammaSpace (freeLevel)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The exchange of the two members of a pair of maps. -/
def pairSwap (x y : SimplexCategory) : mapPairs x y ⟶ mapPairs y x where
  app _ := ↾fun s ↦ (s.2, s.1)

/-- The exchange twice is the identity. -/
theorem pairSwap_pairSwap (x y : SimplexCategory) : pairSwap x y ≫ pairSwap y x = 𝟙 _ :=
  rfl

/-- The exchange is natural. -/
theorem mapBoth_comp_pairSwap {x y x' y' : SimplexCategory} (g : x ⟶ x') (h : y ⟶ y') :
    mapBoth g h ≫ pairSwap x' y' = pairSwap x y ≫ mapBoth h g :=
  rfl

variable (m : ℕ) (a r : SimplexCategory) (Z : Canon.GammaSpace.{0} 3)

/-- The exchange of the second entries of a cell and of its grid. -/
def gridSwap (s b : SimplexCategory) :
    gridCells m Z (pairIndex a b) (pairIndex r s) ≅
      gridCells m Z (pairIndex a s) (pairIndex r b) :=
  (squareCellsIso m a r Z s b).symm ≪≫
    { hom := pre Z (pairSwap b s)
      inv := pre Z (pairSwap s b)
      hom_inv_id := by rw [← pre_comp, pairSwap_pairSwap, pre_id]
      inv_hom_id := by rw [← pre_comp, pairSwap_pairSwap, pre_id] } ≪≫
    squareCellsIso m a r Z b s

/-- The exchange turns maps of cells into maps of grids. -/
theorem gridSwap_cell (s : SimplexCategory) {b b' : SimplexCategory} (g : b' ⟶ b) :
    (((gridPower Z).obj (op (pairIndex r s))).obj (m : SegalGamma)).map (pairHom (𝟙 a) g).op ≫
        (gridSwap m a r Z s b').hom =
      (gridSwap m a r Z s b).hom ≫
        (((gridPower Z).map (pairHom (𝟙 r) g).op).app (m : SegalGamma)).app
          (op (pairIndex a s)) := by
  refine (cancel_epi (squareCellsIso m a r Z s b).hom).1 ?_
  simp only [gridSwap, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (squareCellsIso_cell m a r Z s g), Iso.hom_inv_id_assoc,
    ← reassoc_of% (pre_comp (pairSwap b' s) (mapBoth (𝟙 s) g)), ← mapBoth_comp_pairSwap,
    reassoc_of% (pre_comp (mapBoth g (𝟙 s)) (pairSwap b s))]
  exact congrArg (_ ≫ ·) (squareCellsIso_grid m a r Z g s)

/-- The exchange turns maps of grids into maps of cells. -/
theorem gridSwap_grid {s s' : SimplexCategory} (g : s' ⟶ s) (b : SimplexCategory) :
    (((gridPower Z).map (pairHom (𝟙 r) g).op).app (m : SegalGamma)).app (op (pairIndex a b)) ≫
        (gridSwap m a r Z s' b).hom =
      (gridSwap m a r Z s b).hom ≫
        (((gridPower Z).obj (op (pairIndex r b))).obj (m : SegalGamma)).map
          (pairHom (𝟙 a) g).op := by
  refine (cancel_epi (squareCellsIso m a r Z s b).hom).1 ?_
  simp only [gridSwap, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (squareCellsIso_grid m a r Z g b), Iso.hom_inv_id_assoc,
    ← reassoc_of% (pre_comp (pairSwap b s') (mapBoth g (𝟙 b))), ← mapBoth_comp_pairSwap,
    reassoc_of% (pre_comp (mapBoth (𝟙 b) g) (pairSwap b s))]
  exact congrArg (_ ≫ ·) (squareCellsIso_cell m a r Z b g)

/-- **The powers by grids read at two indices are their own exchange.** -/
def gridFlipIso :
    readGrid (gridPower Z) m r (withFirst a) ≅
      (readGrid (gridPower Z) m r (withFirst a)).flip :=
  NatIso.ofComponents
    (fun s ↦ NatIso.ofComponents (fun b ↦ gridSwap m a r Z s.unop b.unop)
      fun f ↦ gridSwap_cell m a r Z s.unop f.unop)
    fun f ↦ NatTrans.ext (funext fun b ↦ gridSwap_grid m a r Z f.unop b.unop)

variable {W V U : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0}}

/-- The exchange of a homotopy fibre product is that of the exchanges. -/
def biHoPullbackFlipIso (F : W ⟶ U) (G : V ⟶ U) :
    biHoPullback ((flipFunctor _ _ _).map F) ((flipFunctor _ _ _).map G) ≅
      (biHoPullback F G).flip :=
  NatIso.ofComponents (fun b ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine hoPullback.map_congr
        ((Functor.uncurry.map ((flipFunctor _ _ _).map F)).naturality _).symm
        ((Functor.uncurry.map ((flipFunctor _ _ _).map G)).naturality _).symm ?_ ?_ ?_ <;> simp)
    fun f ↦ NatTrans.ext (funext fun s ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine hoPullback.map_congr
        ((Functor.uncurry.map ((flipFunctor _ _ _).map F)).naturality _).symm
        ((Functor.uncurry.map ((flipFunctor _ _ _).map G)).naturality _).symm ?_ ?_ ?_ <;> simp)

variable {m r} {G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
  (hK : ∀ q (l : ℕ) x, SSet.KanComplex (((G.obj q).obj (l : SegalGamma)).obj x))
  (hpt : ∀ (l : ℕ) {x : Fin 2 → SimplexCategory} (_ : x ≅ pairIndex ⦋0⦌ ⦋0⦌)
    {q q' : Fin 2 → SimplexCategory} (f : q' ⟶ q),
    IsWeakEquivalence (((G.map f.op).app (l : SegalGamma)).app (op x)))

include hK hpt

/-- A diagram which is its own exchange at the columns of at most one step gives squares with a
degenerate side at the end of the grid which are composable pairs in the décalages. -/
theorem hasEdgesPullback_decalage_flip_of
    (σ : ∀ a, readGrid G m r (withFirst a) ≅ (readGrid G m r (withFirst a)).flip)
    (h₁ : HasEdgesPullback (readGrid G m r (withFirst ⦋1⦌)))
    (h₀ : HasEdgesPullback (readGrid G m r (withFirst ⦋0⦌)) ∧
      ∃ (T : SSet.{0}) (_ : SSet.KanComplex T)
        (t : T ⟶ ((readGrid G m r (withFirst ⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋1⦌))
        (p : T ⟶ ((readGrid G m r (withFirst ⦋0⦌)).obj (op ⦋0⦌)).obj (op ⦋0⦌)),
        IsHomotopyPullback t p (secondSide (readGrid G m r (withFirst ⦋0⦌)) ⦋1⦌ 1)
          (firstMap (readGrid G m r (withFirst ⦋0⦌)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)) :
    HasEdgesPullback
      (readGrid (G ⋙ Codiagonal.decalageFunctor) m r (withFirst ⦋0⦌)).flip := by
  have pShift : HasEdgesPullback (shiftRead G m r).flip :=
    h₁.of_iso (kanComplex_read hK _) (σ ⦋1⦌ ≪≫
      (flipFunctor _ _ _).mapIso (readIso _ m r shiftLineIso.symm))
  have pPair : HasEdgesPullback (pairRead G m r).flip := by
    obtain ⟨h, T, hT, t, p, ht⟩ := h₀
    exact (h.tensor_self (kanComplex_read hK _) ht).of_iso (kanComplex_read_tensor hK)
      (((σ ⦋0⦌ ≪≫ (flipFunctor _ _ _).mapIso (readIso _ m r (Functor.rightUnitor _).symm)) ⊗ᵢ
        (σ ⦋0⦌ ≪≫ (flipFunctor _ _ _).mapIso (readIso _ m r colLineIso.symm))))
  have kU := kanComplex_unitRead (r := r) (m := m) hK
  have pUnit : HasEdgesPullback (unitRead G m r).flip :=
    hasEdgesPullback_of_isWeakEquivalence (fun b s ↦ kU s b)
      (fun b _ _ f ↦ isWeakEquivalence_unitRead_firstMap hpt f b)
      (have := isIso_unitRead_map (G := G) (m := m) (r := r) ⦋0⦌
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0);
        isWeakEquivalence_of_isIso
          (((unitRead G m r).obj (op ⦋0⦌)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
  have h := hasEdgesPullback_hoPullback (fun b s ↦ kanComplex_read hK _ s b) (fun b s ↦ kU s b)
    (fun b s ↦ kanComplex_pairRead hK s b) ((flipFunctor _ _ _).map (shiftLeg G m r))
    ((flipFunctor _ _ _).map (rowLeg G m r)) pShift pUnit pPair
  refine h.of_iso (fun b s ↦ ?_)
    (biHoPullbackFlipIso _ _ ≪≫ (flipFunctor _ _ _).mapIso (decalageReadIso G m r))
  have := kanComplex_read (r := r) (m := m) hK (withFirst ⦋0⦌ ⋙ shiftLevels) s b
  have := kanComplex_pairRead (r := r) (m := m) hK s b
  have := kU s b
  exact kanComplex_hoPullback (((shiftLeg G m r).app s).app b) (((rowLeg G m r).app s).app b)

omit hK hpt

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- **The décalages of the powers by grids: at the first column a square with a degenerate side at
the end of the grid is a composable pair.** -/
theorem hasEdgesPullback_decalage_flip :
    HasEdgesPullback
      (readGrid (gridPower Z ⋙ Codiagonal.decalageFunctor) m r (withFirst ⦋0⦌)).flip :=
  hasEdgesPullback_decalage_flip_of
    (fun q l x ↦ (isTarget_gridPower hZ hZ' q).kan ((l : SegalGamma), x))
    (fun l _ e _ _ f ↦ isWeakEquivalence_gridPower_of_iso hZ l e f) (fun a ↦ gridFlipIso m a r Z)
    (hasEdgesPullback_gridPower hZ hZ') (exists_edgesPullback_gridPower hZ hZ')

end FusionFieldTheory.CosliceTwo
