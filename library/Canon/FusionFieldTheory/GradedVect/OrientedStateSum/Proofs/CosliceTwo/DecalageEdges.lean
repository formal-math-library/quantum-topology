import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSquareLevels

/-!
# Squares with a degenerate side in the décalages of the powers by grids

At the first column a cell of the décalage of a power by a grid is a homotopy fibre product of
cells of the power: a cell with one step, over two copies of a cell without steps and the rows
degenerate at the unit. Each of the three diagrams makes a square with a degenerate side a
composable pair, so the décalages do.

## Main results

* `FusionFieldTheory.CosliceTwo.hasEdgesPullback_decalage`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)
open FusionFieldTheory.Codiagonal (pairIndex pairHom pointIndex shiftLevels colLevels rowLevels
  decalageLeg unitLeg cellsAt)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A map of the second variable alone. -/
theorem uncurry_map_second {A B : Type} [Category.{0} A] [Category.{0} B]
    (W : A ⥤ B ⥤ SSet.{0}) (a : A) {b b' : B} (f : b ⟶ b') :
    (Functor.uncurry.obj W).map (Prod.mkHom (C := A) (D := B) (𝟙 a) f) = (W.obj a).map f := by
  simp

/-- A map of the first variable alone. -/
theorem uncurry_map_first {A B : Type} [Category.{0} A] [Category.{0} B]
    (W : A ⥤ B ⥤ SSet.{0}) {a a' : A} (f : a ⟶ a') (b : B) :
    (Functor.uncurry.obj W).map (Prod.mkHom (C := A) (D := B) f (𝟙 b)) = (W.map f).app b := by
  simp

/-- A map of moved indices at one label. -/
theorem cellsAt_map (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) (m : SegalGamma)
    {x y : (Fin 2 → SimplexCategory)ᵒᵖ} (g : x ⟶ y) :
    (cellsAt C K).map (Prod.mkHom (C := SegalGamma) (D := (Fin 2 → SimplexCategory)ᵒᵖ) (𝟙 m) g) =
      (C.obj m).map (K.op.map g) :=
  uncurry_map_second C m (K.op.map g)

/-- Isomorphic lines of cells read isomorphic diagrams. -/
def readIso (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (m : ℕ) (r : SimplexCategory) {L L' : SimplexCategory ⥤ (Fin 2 → SimplexCategory)}
    (e : L ≅ L') : readGrid G m r L ≅ readGrid G m r L' :=
  Functor.isoWhiskerLeft ((withFirst r).op ⋙ G ⋙ (evaluation _ _).obj (m : SegalGamma))
    ((Functor.whiskeringLeft _ _ _).mapIso (NatIso.op e.symm))

/-- The first column with a new first vertex is the column of one step. -/
def shiftLineIso : withFirst ⦋0⦌ ⋙ shiftLevels ≅ withFirst ⦋1⦌ :=
  NatIso.ofComponents (fun b ↦ Pi.isoMk (Fin.cases (Iso.refl _)
    (Fin.cases (Iso.refl _) fun i ↦ i.elim0))) fun {b b'} f ↦ by
    funext i; fin_cases i
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
        fin_cases t <;> rfl))
    · exact (Category.comp_id (obj := SimplexCategory) _).trans
        (Category.id_comp (obj := SimplexCategory) _).symm

/-- The first column of the first column. -/
def colLineIso : withFirst ⦋0⦌ ⋙ colLevels ≅ withFirst ⦋0⦌ :=
  NatIso.ofComponents (fun b ↦ Pi.isoMk (Fin.cases (Iso.refl _)
    (Fin.cases (Iso.refl _) fun i ↦ i.elim0))) fun {b b'} f ↦ by
    funext i; fin_cases i
    · exact hom_zero_ext _ _
    · exact (Category.comp_id (obj := SimplexCategory) _).trans
        (Category.id_comp (obj := SimplexCategory) _).symm

/-- The property of a diagram read at two indices, in the maps of pairs of indices. -/
theorem isHomotopyPullback_of_hasEdgesPullback
    {G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {m : ℕ}
    {a r : SimplexCategory} (h : HasEdgesPullback (readGrid G m r (withFirst a))) :
    let side (s : SimplexCategory) (j : Fin 2) := ((G.obj (op (pairIndex r s))).obj
      (m : SegalGamma)).map (pairHom (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op
    let along {s s' : SimplexCategory} (f : s' ⟶ s) (b : SimplexCategory) :=
      ((G.map (pairHom (𝟙 r) f).op).app (m : SegalGamma)).app (op (pairIndex a b))
    IsHomotopyPullback
      (hoPullback.fst (side ⦋1⦌ 1) (along (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫ side ⦋1⦌ 0)
      (hoPullback.fst (side ⦋1⦌ 1) (along (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫
        along (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋1⦌)
      (along (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌) (side ⦋0⦌ 0) :=
  h

variable (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
  (m : ℕ) (r : SimplexCategory)

/-- The cells with a new first vertex. -/
abbrev shiftRead : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  readGrid G m r (withFirst ⦋0⦌ ⋙ shiftLevels)

/-- The two copies of the cells of the first column. -/
abbrev pairRead : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  readGrid G m r (withFirst ⦋0⦌ ⋙ 𝟭 _) ⊗
    readGrid G m r (withFirst ⦋0⦌ ⋙ colLevels)

/-- The points over no label. -/
abbrev pointRead : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (withFirst r).op ⋙ G ⋙ (evaluation _ _).obj ((0 : ℕ) : SegalGamma) ⋙
    (evaluation _ _).obj (op pointIndex) ⋙ Functor.const _

/-- The rows degenerate at the unit. -/
abbrev unitRead : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  readGrid G m r (withFirst ⦋0⦌ ⋙ rowLevels) ⊗ pointRead G r

/-- The leg of the new first vertex. -/
def shiftLeg : shiftRead G m r ⟶ pairRead G m r where
  app s :=
    { app := fun b ↦ (decalageLeg (G.obj ((withFirst r).op.obj s))).app
        ((m : SegalGamma), (withFirst ⦋0⦌).op.obj b)
      naturality := fun b b' f ↦ by
        let C := G.obj ((withFirst r).op.obj s)
        let g := (withFirst ⦋0⦌).op.map f
        refine ((congrArg (· ≫ _) (cellsAt_map C shiftLevels m g).symm).trans
          ((decalageLeg C).naturality _)).trans (congrArg (_ ≫ ·) ?_)
        exact congrArg₂ (fun u v ↦ u ⊗ₘ v) (cellsAt_map C (𝟭 _) m g)
          (cellsAt_map C colLevels m g) }
  naturality s s' f := by
    refine NatTrans.ext (funext fun b ↦ ?_)
    exact (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf (G.map ((withFirst r).op.map f)))
      ((m : SegalGamma), (withFirst ⦋0⦌).op.obj b)).symm

/-- The leg of the unit. -/
def rowLeg : unitRead G m r ⟶ pairRead G m r where
  app s :=
    { app := fun b ↦ (unitLeg (G.obj ((withFirst r).op.obj s))).app
        ((m : SegalGamma), (withFirst ⦋0⦌).op.obj b)
      naturality := fun b b' f ↦ by
        let C := G.obj ((withFirst r).op.obj s)
        let g := (withFirst ⦋0⦌).op.map f
        refine ((congrArg (fun u ↦ (u ⊗ₘ 𝟙 _) ≫ _) (cellsAt_map C rowLevels m g).symm).trans
          ((unitLeg C).naturality _)).trans (congrArg (_ ≫ ·) ?_)
        exact congrArg₂ (fun u v ↦ u ⊗ₘ v) (cellsAt_map C (𝟭 _) m g)
          (cellsAt_map C colLevels m g) }
  naturality s s' f := by
    refine NatTrans.ext (funext fun b ↦ ?_)
    exact (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf (G.map ((withFirst r).op.map f)))
      ((m : SegalGamma), (withFirst ⦋0⦌).op.obj b)).symm

/-- The décalages at the first column are the homotopy fibre products of the two legs. -/
def decalageReadIso : biHoPullback (shiftLeg G m r) (rowLeg G m r) ≅
    readGrid (G ⋙ Codiagonal.decalageFunctor) m r (withFirst ⦋0⦌) :=
  NatIso.ofComponents (fun s ↦ NatIso.ofComponents (fun b ↦ Iso.refl _) fun {b b'} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine hoPullback.map_congr ((Functor.uncurry.map (shiftLeg G m r)).naturality _).symm
        ((Functor.uncurry.map (rowLeg G m r)).naturality _).symm ?_ ?_ ?_
      · exact (uncurry_map_second _ _ _).trans (cellsAt_map (G.obj ((withFirst r).op.obj s))
          shiftLevels m ((withFirst ⦋0⦌).op.map f)).symm
      · exact (uncurry_map_second _ _ _).trans (congrArg (fun u ↦ u ⊗ₘ 𝟙 _)
          (cellsAt_map (G.obj ((withFirst r).op.obj s)) rowLevels m
            ((withFirst ⦋0⦌).op.map f)).symm)
      · exact (uncurry_map_second _ _ _).trans (congrArg₂ (fun u v ↦ u ⊗ₘ v)
          (cellsAt_map (G.obj ((withFirst r).op.obj s)) (𝟭 _) m ((withFirst ⦋0⦌).op.map f)).symm
          (cellsAt_map (G.obj ((withFirst r).op.obj s)) colLevels m
            ((withFirst ⦋0⦌).op.map f)).symm))
    fun {s s'} f ↦ NatTrans.ext (funext fun b ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine hoPullback.map_congr ((Functor.uncurry.map (shiftLeg G m r)).naturality _).symm
        ((Functor.uncurry.map (rowLeg G m r)).naturality _).symm ?_ ?_ ?_ <;>
        exact (uncurry_map_first _ _ _).trans rfl)

variable {G m r} (hK : ∀ q (l : ℕ) x, SSet.KanComplex (((G.obj q).obj (l : SegalGamma)).obj x))

include hK

/-- A diagram with Kan values is read in Kan complexes. -/
theorem kanComplex_read (L : SimplexCategory ⥤ (Fin 2 → SimplexCategory))
    (s b : SimplexCategoryᵒᵖ) : SSet.KanComplex (((readGrid G m r L).obj s).obj b) :=
  hK _ m (op (L.obj b.unop))

/-- The rows degenerate at the unit are Kan complexes. -/
theorem kanComplex_unitRead (s b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((unitRead G m r).obj s).obj b) :=
  have := kanComplex_read (r := r) (m := m) hK (withFirst ⦋0⦌ ⋙ rowLevels) s b
  have : SSet.KanComplex (((pointRead G r).obj s).obj b) := hK _ 0 (op pointIndex)
  kanComplex_tensor _ _

/-- The two copies of the first column are Kan complexes. -/
theorem kanComplex_pairRead (s b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((pairRead G m r).obj s).obj b) :=
  have := kanComplex_read (r := r) (m := m) hK (withFirst ⦋0⦌ ⋙ 𝟭 _) s b
  have := kanComplex_read (r := r) (m := m) hK (withFirst ⦋0⦌ ⋙ colLevels) s b
  kanComplex_tensor _ _

/-- The products of two copies of the first column are Kan complexes. -/
theorem kanComplex_read_tensor (s b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((readGrid G m r (withFirst ⦋0⦌) ⊗
      readGrid G m r (withFirst ⦋0⦌)).obj s).obj b) :=
  have := kanComplex_read (r := r) (m := m) hK (withFirst ⦋0⦌) s b
  kanComplex_tensor _ _

omit hK in
/-- The rows degenerate at the unit do not depend on the second entry of the cell. -/
theorem isIso_unitRead_map (s : SimplexCategory) {b b' : SimplexCategory} (f : b' ⟶ b) :
    IsIso (((unitRead G m r).obj (op s)).map f.op) := by
  have hq : IsIso (rowLevels.map ((withFirst ⦋0⦌).map f)) := by
    refine (isIso_pi_iff _).2 fun i ↦ ?_
    fin_cases i <;> exact ⟨SimplexCategory.const _ _ 0, hom_zero_ext _ _, hom_zero_ext _ _⟩
  have h₁ : IsIso (((G.obj (op (pairIndex r s))).obj (m : SegalGamma)).map
      (rowLevels.map ((withFirst ⦋0⦌).map f)).op) := inferInstance
  change IsIso ((((G.obj (op (pairIndex r s))).obj (m : SegalGamma)).map
    (rowLevels.map ((withFirst ⦋0⦌).map f)).op) ⊗ₘ 𝟙 _)
  infer_instance

variable (hpt : ∀ (l : ℕ) {x : Fin 2 → SimplexCategory} (_ : x ≅ pairIndex ⦋0⦌ ⦋0⦌)
  {q q' : Fin 2 → SimplexCategory} (f : q' ⟶ q),
  IsWeakEquivalence (((G.map f.op).app (l : SegalGamma)).app (op x)))

include hpt

omit hK in
/-- The rows degenerate at the unit are constant along the grid when the diagram is at a point. -/
theorem isWeakEquivalence_unitRead_firstMap {s s' : SimplexCategory} (f : s' ⟶ s)
    (b : SimplexCategory) :
    IsWeakEquivalence (firstMap (unitRead G m r) f b) := by
  refine (congrArg IsWeakEquivalence (tensorHom_def _ _)).mpr ?_
  exact ((hpt m (Pi.isoMk (Fin.cases (Iso.refl _)
      (Fin.cases (Iso.refl _) fun i ↦ i.elim0))) _).tensor_right _).comp
    ((hpt 0 (Pi.isoMk (Fin.cases (Iso.refl _)
      (Fin.cases (Iso.refl _) fun i ↦ i.elim0))) _).tensor_left _)

/-- At the first column the décalages have the property when the diagram has it at the columns of
at most one step and is constant along the grid at a point. -/
theorem hasEdgesPullback_decalage_of
    (h₁ : HasEdgesPullback (readGrid G m r (withFirst ⦋1⦌)))
    (h₀ : HasEdgesPullback (readGrid G m r (withFirst ⦋0⦌)) ∧
      ∃ (T : SSet.{0}) (_ : SSet.KanComplex T)
        (t : T ⟶ ((readGrid G m r (withFirst ⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋1⦌))
        (p : T ⟶ ((readGrid G m r (withFirst ⦋0⦌)).obj (op ⦋0⦌)).obj (op ⦋0⦌)),
        IsHomotopyPullback t p (secondSide (readGrid G m r (withFirst ⦋0⦌)) ⦋1⦌ 1)
          (firstMap (readGrid G m r (withFirst ⦋0⦌)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)) :
    HasEdgesPullback (readGrid (G ⋙ Codiagonal.decalageFunctor) m r (withFirst ⦋0⦌)) := by
  have pShift : HasEdgesPullback (shiftRead G m r) :=
    h₁.of_iso (kanComplex_read hK _) (readIso _ m r shiftLineIso.symm)
  have pPair : HasEdgesPullback (pairRead G m r) := by
    obtain ⟨h, T, hT, t, p, ht⟩ := h₀
    exact (h.tensor_self (kanComplex_read hK _) ht).of_iso (kanComplex_read_tensor hK)
      (readIso _ m r (Functor.rightUnitor _).symm ⊗ᵢ readIso _ m r colLineIso.symm)
  have := kanComplex_unitRead (r := r) (m := m) hK
  have pUnit : HasEdgesPullback (unitRead G m r) :=
    hasEdgesPullback_of_isWeakEquivalence this (fun s _ _ f ↦
      have := isIso_unitRead_map (G := G) (m := m) (r := r) s f
      isWeakEquivalence_of_isIso _) (isWeakEquivalence_unitRead_firstMap hpt _ _)
  have h := hasEdgesPullback_hoPullback (kanComplex_read hK _) this (kanComplex_pairRead hK)
    (shiftLeg G m r) (rowLeg G m r) pShift pUnit pPair
  refine h.of_iso (fun s b ↦ ?_) (decalageReadIso G m r)
  have := kanComplex_read (r := r) (m := m) hK (withFirst ⦋0⦌ ⋙ shiftLevels) s b
  have := kanComplex_pairRead (r := r) (m := m) hK s b
  exact kanComplex_hoPullback (((shiftLeg G m r).app s).app b) (((rowLeg G m r).app s).app b)

omit hK hpt

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ

/-- At a point the powers by grids are constant along the grid, at any index of a point. -/
theorem isWeakEquivalence_gridPower_of_iso (m : ℕ) {x : Fin 2 → SimplexCategory}
    (e : x ≅ pairIndex ⦋0⦌ ⦋0⦌) {q q' : Fin 2 → SimplexCategory} (f : q' ⟶ q) :
    IsWeakEquivalence ((((gridPower Z).map f.op).app (m : SegalGamma)).app (op x)) := by
  have : IsIso (((gridPower Z).obj (op q)).obj (m : SegalGamma) |>.map e.hom.op) := inferInstance
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
    ((((gridPower Z).obj (op q)).obj (m : SegalGamma)).map e.hom.op)) ?_
  refine (congrArg IsWeakEquivalence
    ((((gridPower Z).map f.op).app (m : SegalGamma)).naturality e.hom.op)).mpr ?_
  exact (isWeakEquivalence_gridPower_point hZ m f).comp (isWeakEquivalence_of_isIso _)

include hZ' in
/-- **The décalages of the powers by grids: at the first column a square with a degenerate side is
a composable pair.** -/
theorem hasEdgesPullback_decalage :
    HasEdgesPullback (readGrid (gridPower Z ⋙ Codiagonal.decalageFunctor) m r (withFirst ⦋0⦌)) :=
  hasEdgesPullback_decalage_of (fun q l x ↦ (isTarget_gridPower hZ hZ' q).kan ((l : SegalGamma), x))
    (fun l _ e _ _ f ↦ isWeakEquivalence_gridPower_of_iso hZ l e f)
    (hasEdgesPullback_gridPower hZ hZ') (exists_edgesPullback_gridPower hZ hZ')

end FusionFieldTheory.CosliceTwo
