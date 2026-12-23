/-
The edges of the décalages as resolved cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedCells

/-!
# Edges of décalages with strict vertices

The paths of a cell of a décalage join its vertices to those of its row and, for the new first
vertex, to the unit.  Resolved along them a point and a horizontal edge of the décalages have
strict vertices, the operators of the edge keep them, and the last face of the edge is its row.

## Main results

* `FusionFieldTheory.CosliceTwo.isHomotopyPullback_resolvedFaces`: the Segal square.
* `FusionFieldTheory.CosliceTwo.edgeResolved_face`: **the ends of a resolved edge.**
* `FusionFieldTheory.CosliceTwo.edgeResolved_last`: **its last face is the start of its path.**
* `FusionFieldTheory.CosliceTwo.pointImage_start`: the start of a point is at the unit.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (colLevels shiftLevels pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {Y Y' Y'' H H' H'' : J ⥤ SSet.{0}} {f : Y ⟶ H} {f' : Y' ⟶ H'}
  {f'' : Y'' ⟶ H''}

/-- A map of resolved cells. -/
def resolvedMap (a : Y ⟶ Y') (b : H ⟶ H') (h : f ≫ b = a ≫ f') : resolved f ⟶ resolved f' :=
  hoPullbackFunctor.map a b b h ((Category.id_comp b).trans (Category.comp_id b).symm)

/-- The strict image of a map of resolved cells. -/
theorem resolvedMap_image (a : Y ⟶ Y') (b : H ⟶ H') (h : f ≫ b = a ≫ f') :
    resolvedMap a b h ≫ resolvedImage f' = resolvedImage f ≫ b :=
  NatTrans.ext (funext fun j ↦ hoPullback.map_snd (a.app j) (b.app j) (b.app j)
    (NatTrans.congr_app h j) ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The paths of a map of resolved cells. -/
theorem resolvedMap_paths (a : Y ⟶ Y') (b : H ⟶ H') (h : f ≫ b = a ≫ f') :
    resolvedMap a b h ≫ hoPullbackPaths f' (𝟙 H') =
      hoPullbackPaths f (𝟙 H) ≫ Functor.whiskerRight b (ihom Δ[1]) :=
  NatTrans.ext (funext fun j ↦ hoPullback.map_path (a.app j) (b.app j) (b.app j)
    (NatTrans.congr_app h j) ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Cells with constant paths are natural. -/
theorem resolve_resolvedMap (a : Y ⟶ Y') (b : H ⟶ H') (h : f ≫ b = a ≫ f') :
    resolve f ≫ resolvedMap a b h = a ≫ resolve f' := by
  have hc : constPaths H ≫ Functor.whiskerRight b (ihom Δ[1]) = b ≫ constPaths H' :=
    NatTrans.ext (funext fun j ↦
      (MonoidalClosed.curry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.curry
        (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm).trans
          (MonoidalClosed.curry_natural_left _ _)))
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, resolvedMap, hoPullbackFunctor.map_fst, ← Category.assoc,
      resolve_cell, Category.id_comp, resolve_cell, Category.comp_id]
  · rw [Category.assoc, Category.assoc, resolvedMap_image, ← Category.assoc, resolve_image,
      resolve_image, h]
  · rw [Category.assoc, Category.assoc, resolvedMap_paths, ← Category.assoc, resolve, resolve,
      hoPullbackMk_path, hoPullbackMk_path, Category.assoc, hc, ← Category.assoc, h, Category.assoc]

/-- Maps of resolved cells compose. -/
theorem resolvedMap_comp (a : Y ⟶ Y') (b : H ⟶ H') (h : f ≫ b = a ≫ f') (a' : Y' ⟶ Y'')
    (b' : H' ⟶ H'') (h' : f' ≫ b' = a' ≫ f'') :
    resolvedMap a b h ≫ resolvedMap a' b' h' =
      resolvedMap (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) :=
  hoPullbackFunctor.map_comp ..

/-- The map of resolved cells of two identities. -/
theorem resolvedMap_id {a : Y ⟶ Y} {b : H ⟶ H} (ha : a = 𝟙 Y) (hb : b = 𝟙 H)
    (h : f ≫ b = a ≫ f) : resolvedMap a b h = 𝟙 _ := by
  subst ha hb
  exact NatTrans.ext (funext fun j ↦ hoPullback.map_id _ _)

namespace CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- An end of a step is a vertex. -/
theorem endCells_eq_stepMove (e : Fin 2) :
    endCells Z m e = stepMove Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) :=
  NatTrans.ext (funext fun q ↦ congrArg (fun t ↦ Z.map (placeMap m t)) (funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- The three vertices of two steps. -/
def stepVertices :
    stepCells Z m ⦋2⦌ ⟶ stepCells Z m ⦋0⦌ ⊗ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌) :=
  lift (stepMove Z m (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))
    (lift (stepMove Z m (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
      (stepMove Z m (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)))

/-- The ends of a face of two steps, among its three vertices. -/
def faceEnds (i : Fin 3) : stepCells Z m ⦋0⦌ ⊗ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌) ⟶
    stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ :=
  match i with
  | 0 => snd _ _
  | 1 => lift (fst _ _) (snd _ _ ≫ snd _ _)
  | 2 => lift (fst _ _) (snd _ _ ≫ fst _ _)

/-- The ends of a face. -/
theorem stepVertices_faceEnds (i : Fin 3) :
    stepVertices Z m ≫ faceEnds Z m i =
      stepMove Z m (SimplexCategory.δ i) ≫ stepEnds Z m := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    fin_cases i <;>
    simp [faceEnds, stepVertices, stepEnds, endCells_eq_stepMove, stepMove_comp]
  all_goals congr 1

/-- The faces of resolved triangles. -/
def resolvedFace (i : Fin 3) : resolved (stepVertices Z m) ⟶ resolved (stepEnds Z m) :=
  resolvedMap (stepMove Z m (SimplexCategory.δ i)) (faceEnds Z m i)
    (stepVertices_faceEnds Z m i)

/-- The start of a resolved step. -/
abbrev resolvedSource : resolved (stepEnds Z m) ⟶ stepCells Z m ⦋0⦌ :=
  resolvedImage _ ≫ fst _ _

/-- The end of a resolved step. -/
abbrev resolvedTarget : resolved (stepEnds Z m) ⟶ stepCells Z m ⦋0⦌ :=
  resolvedImage _ ≫ snd _ _

/-- The degenerate resolved step. -/
def resolvedPoint : stepCells Z m ⦋0⦌ ⟶ resolved (stepEnds Z m) :=
  stepMove Z m (SimplexCategory.σ (0 : Fin 1)) ≫ resolve (stepEnds Z m)

/-- The degenerate resolved triangle on a step. -/
def resolvedSection : resolved (stepEnds Z m) ⟶ resolved (stepVertices Z m) :=
  resolvedMap (stepMove Z m (SimplexCategory.σ (0 : Fin 2)))
    (lift (fst _ _) (lift (fst _ _) (snd _ _))) (by
      simp only [stepVertices, stepEnds, endCells_eq_stepMove,
        CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, stepMove_comp]
      congr! 3)

/-- The ends of the degenerate step. -/
theorem resolvedPoint_image : resolvedPoint Z m ≫ resolvedImage _ = lift (𝟙 _) (𝟙 _) := by
  rw [resolvedPoint, Category.assoc, resolve_image, stepEnds, CartesianMonoidalCategory.comp_lift]
  congr 1 <;> rw [endCells_eq_stepMove, stepMove_comp] <;>
    exact (congrArg (stepMove Z m) (SimplexCategory.isTerminalZero.hom_ext _ _)).trans
      (stepMove_id Z m _)

/-- The last and the middle face of a degenerate triangle are the step. -/
theorem resolvedSection_face (i : Fin 3) (hi : i ≠ 2) :
    resolvedSection Z m ≫ resolvedFace Z m i = 𝟙 _ := by
  refine (resolvedMap_comp ..).trans (resolvedMap_id ?_ ?_ _)
  · rw [stepMove_comp]
    refine (congrArg (stepMove Z m) ?_).trans (stepMove_id Z m _)
    fin_cases i
    · exact SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))
    · exact SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))
    · exact absurd rfl hi
  · fin_cases i
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceEnds]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceEnds]
    · exact absurd rfl hi

/-- The first face of a degenerate triangle is degenerate, with constant paths. -/
theorem resolvedSection_first :
    resolve (stepEnds Z m) ≫ resolvedSection Z m ≫ resolvedFace Z m 2 =
      stepMove Z m (SimplexCategory.σ (0 : Fin 2)) ≫ stepMove Z m (SimplexCategory.δ 2) ≫
        resolve (stepEnds Z m) := by
  rw [resolvedSection, resolvedFace, resolvedMap_comp, resolve_resolvedMap, Category.assoc]

variable {Z}

/-- **The Segal square of resolved triangles.** -/
theorem isHomotopyPullback_resolvedFaces (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((resolvedFace Z m 2).app q) ((resolvedFace Z m 0).app q)
      ((resolvedTarget Z m).app q) ((resolvedSource Z m).app q) := by
  have h₁ := isInjectivelyFibrant_stepCells m hZ'
  have h₀₀ := Canon.isInjectivelyFibrant_tensor (h₁ ⦋0⦌) (h₁ ⦋0⦌)
  have h₀₀₀ := Canon.isInjectivelyFibrant_tensor (h₁ ⦋0⦌) h₀₀
  have := (h₁ ⦋0⦌).kanComplex_obj q; have := (h₁ ⦋1⦌).kanComplex_obj q
  have := (h₁ ⦋2⦌).kanComplex_obj q
  have : SSet.KanComplex ((resolved (stepEnds Z m)).obj q) :=
    (isInjectivelyFibrant_hoPullbackFunctor (h₁ _) h₀₀ h₀₀).kanComplex_obj q
  have : SSet.KanComplex ((resolved (stepVertices Z m)).obj q) :=
    (isInjectivelyFibrant_hoPullbackFunctor (h₁ _) h₀₀₀ h₀₀₀).kanComplex_obj q
  have w₁ := isWeakEquivalence_resolve (stepEnds Z m) (h₁ ⦋1⦌) h₀₀ q
  have w₂ := isWeakEquivalence_resolve (stepVertices Z m) (h₁ ⦋2⦌) h₀₀₀ q
  have e : ∀ i, resolve (stepVertices Z m) ≫ resolvedFace Z m i =
      stepMove Z m (SimplexCategory.δ i) ≫ resolve (stepEnds Z m) := fun i ↦
    resolve_resolvedMap ..
  have ev : resolve (stepEnds Z m) ≫ resolvedTarget Z m =
      stepMove Z m (SimplexCategory.δ (0 : Fin 2)) := by
    rw [← Category.assoc, resolve_image, stepEnds, CartesianMonoidalCategory.lift_snd,
      endCells_eq_stepMove]
    congr 1; ext j; fin_cases j; rfl
  have ev' : resolve (stepEnds Z m) ≫ resolvedSource Z m =
      stepMove Z m (SimplexCategory.δ (1 : Fin 2)) := by
    rw [← Category.assoc, resolve_image, stepEnds, CartesianMonoidalCategory.lift_fst,
      endCells_eq_stepMove]
    congr 1; ext j; fin_cases j; rfl
  have w : resolvedFace Z m 2 ≫ resolvedTarget Z m = resolvedFace Z m 0 ≫ resolvedSource Z m := by
    simp only [resolvedFace, ← Category.assoc, resolvedMap_image]
    simp [faceEnds]
  have h := isHomotopyPullback_stepFaces m hZ q
  refine IsHomotopyPullback.of_isWeakEquivalence_lift (NatTrans.congr_app w q) ?_
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence w₁ w₁
    (isWeakEquivalence_id ((stepCells Z m ⦋0⦌).obj q))
    ((Category.comp_id _).trans (NatTrans.congr_app ev q).symm)
    ((Category.comp_id _).trans (NatTrans.congr_app ev' q).symm)
  refine IsWeakEquivalence.of_comp_left w₂ ?_
  refine (congrArg IsWeakEquivalence ?_).mp (h.isWeakEquivalence_lift.comp hm)
  refine (hoPullback.lift_map ..).trans (Eq.trans ?_ (hoPullback.comp_lift ..).symm)
  exact hoPullback.lift_congr _ (NatTrans.congr_app (e 2) q).symm (NatTrans.congr_app (e 0) q).symm

variable (Z)

/-- The cells at a place and at its first column, over the grids. -/
abbrev gridLegs (p : Fin 2 → SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙ (evaluation _ _).obj (op p)) ⊗
    (gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
      (evaluation _ _).obj (op (colLevels.obj p)))

/-- The moves of places of the cells. -/
abbrev gridLegsMove {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridLegs Z m p ⟶ gridLegs Z m p' :=
  Functor.whiskerLeft (gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma))
      ((evaluation _ _).map g.op) ⊗ₘ
    Functor.whiskerLeft (gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma))
      ((evaluation _ _).map (colLevels.map g).op)

/-- The paths of the cells of the décalages. -/
def legsPath (p : Fin 2 → SimplexCategory) :
    gridDecalage Z m p ⟶ Canon.pathDiagram (gridLegs Z m p) where
  app q := hoPullback.path ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app _)
    ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _)
  naturality _ _ u := hoPullback.map_path _ _ _
    (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf ((gridPower Z).map u)) _)
    (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf ((gridPower Z).map u)) _)

/-- The paths move with the places. -/
theorem gridDecalageMove_legsPath {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridDecalageMove Z m g ≫ legsPath Z m p' =
      legsPath Z m p ≫ Functor.whiskerRight (gridLegsMove Z m g) (ihom Δ[1]) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let C := (gridPower Z).obj q
  let x := CobordismLow.Local.vertexIndex m g
  have hmove : ∀ K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory),
      (Codiagonal.cellsAt C K).map x = (C.obj (m : SegalGamma)).map (K.map g).op := fun K ↦
    (congrArg (fun t ↦ NatTrans.app t (op (K.obj p)) ≫ (C.obj (m : SegalGamma)).map (K.map g).op)
      (C.map_id (m : SegalGamma))).trans (Category.id_comp _)
  refine ((hoPullbackPaths (Codiagonal.decalageLeg C) (Codiagonal.unitLeg C)).naturality x).trans
    (congrArg (_ ≫ ·) (congrArg (ihom Δ[1]).map ?_))
  exact congrArg₂ MonoidalCategory.tensorHom (hmove (𝟭 _)) (hmove colLevels)

/-- The objects of the grid powers read as points of the target. -/
def vertexCell : gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (evaluation _ _).obj (op (pairIndex ⦋0⦌ ⦋0⦌)) ⟶ stepCells Z m ⦋0⦌ where
  app q := sideCell Z m (pairIndex ⦋0⦌ ⦋0⦌) q (SimplexCategory.const (q.unop 1) ⦋0⦌ 0)
  naturality q q' u := by
    exact (congrArg (fun c ↦ (((gridPower Z).map u).app (m : SegalGamma)).app _ ≫
      sideCell Z m (pairIndex ⦋0⦌ ⦋0⦌) q' c) (SimplexCategory.isTerminalZero.hom_ext _ _)).trans
        (map_sideCell Z m (pairIndex ⦋0⦌ ⦋0⦌) u (SimplexCategory.const (q.unop 1) ⦋0⦌ 0))

/-- A vertex of the row. -/
def tailVertex {p : Fin 2 → SimplexCategory} (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p) :
    gridLegs Z m p ⟶ stepCells Z m ⦋0⦌ :=
  fst _ _ ≫ Functor.whiskerLeft (gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma))
    ((evaluation _ _).map g.op) ≫ vertexCell Z m

/-- The new first vertex. -/
def headVertex {p : Fin 2 → SimplexCategory} (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj p) :
    gridLegs Z m p ⟶ stepCells Z m ⦋0⦌ :=
  snd _ _ ≫ Functor.whiskerLeft (gridPower Z ⋙ (evaluation _ _).obj (m : SegalGamma))
    ((evaluation _ _).map g.op) ≫ vertexCell Z m

/-- The new first vertex of a horizontal place. -/
def headPlace (a : SimplexCategory) :
    pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj (pairIndex a ⦋0⦌) := fun i ↦ match i with
  | 0 => 𝟙 ⦋0⦌
  | 1 => 𝟙 ⦋0⦌

/-- The two vertices of a point of the décalages. -/
def pointLegEnds : gridLegs Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ :=
  lift (headVertex Z m (headPlace ⦋0⦌)) (tailVertex Z m (𝟙 _))

/-- The three vertices of a horizontal edge. -/
def edgeVertices : gridLegs Z m edgeShape ⟶
    stepCells Z m ⦋0⦌ ⊗ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌) :=
  lift (headVertex Z m (headPlace ⦋1⦌))
    (lift (tailVertex Z m (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))
      (tailVertex Z m (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))))

/-- A moved cell read at a vertex. -/
theorem map_vertexCell (q : (Fin 2 → SimplexCategory)ᵒᵖ) {p : Fin 2 → SimplexCategory}
    (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p) :
    (((gridPower Z).obj q).obj (m : SegalGamma)).map g.op ≫ (vertexCell Z m).app q =
      gridCellValue Z m (sideChain (pairIndex ⦋0⦌ ⦋0⦌) q.unop
          (SimplexCategory.const (q.unop 1) ⦋0⦌ 0) ≫ (appendZeroFunctor 2 1).map g)
        (generalPlace ⦋0⦌ q.unop) :=
  map_gridCellValue Z m g _ _

/-- The image of the cell of a place under the first leg. -/
theorem decalageLeg_head (q : (Fin 2 → SimplexCategory)ᵒᵖ) {p : Fin 2 → SimplexCategory}
    (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj p) :
    (Codiagonal.decalageLeg ((gridPower Z).obj q)).app ((m : SegalGamma), op p) ≫
        (headVertex Z m g).app q =
      (((gridPower Z).obj q).obj (m : SegalGamma)).map
          (g ≫ Codiagonal.shiftHead.app p).op ≫ (vertexCell Z m).app q := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((CartesianMonoidalCategory.lift_snd _ _).trans
      (cellsMap_app _ m Codiagonal.shiftHead p))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact ((((gridPower Z).obj q).obj (m : SegalGamma)).map_comp _ _).symm

/-- The image of the cell of a place under the second leg. -/
theorem decalageLeg_tail (q : (Fin 2 → SimplexCategory)ᵒᵖ) {p : Fin 2 → SimplexCategory}
    (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p) :
    (Codiagonal.decalageLeg ((gridPower Z).obj q)).app ((m : SegalGamma), op p) ≫
        (tailVertex Z m g).app q =
      (((gridPower Z).obj q).obj (m : SegalGamma)).map
          (g ≫ Codiagonal.shiftTail.app p).op ≫ (vertexCell Z m).app q := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((CartesianMonoidalCategory.lift_fst _ _).trans
      (cellsMap_app _ m Codiagonal.shiftTail p))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact ((((gridPower Z).obj q).obj (m : SegalGamma)).map_comp _ _).symm

/-- A vertex of a value along chains. -/
theorem chainValue_vertex {a : SimplexCategory} {p : Fin 2 → SimplexCategory}
    (s : a ⟶ shiftUp.obj (p 0)) (x : ⦋0⦌ ⟶ a) (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ shiftLevels.obj p)
    (hx : g 0 = x ≫ s) (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ p 1)
    (hc : SimplexCategory.const (q.unop 1) ⦋0⦌ 0 ≫ g 1 = c) :
    chainValue Z m s q c ≫ (stepMove Z m x).app q =
      shiftCell Z m p q ≫ (((gridPower Z).obj q).obj (m : SegalGamma)).map g.op ≫
        (vertexCell Z m).app q := by
  refine (Category.assoc _ _ _).trans (congrArg (shiftCell Z m p q ≫ ·)
    ((gridCellValue_map Z m _ _ _).trans (Eq.trans ?_ (map_vertexCell Z m q g).symm)))
  refine congrArg₂ (gridCellValue Z m) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · exact hx.symm.trans ((Category.id_comp (g 0)).symm.trans
        (congrArg (· ≫ g 0) (SimplexCategory.isTerminalZero.hom_ext _ _)))
    · exact (Category.id_comp _).trans hc.symm
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The start of the paths. -/
theorem legsPath_start (p : Fin 2 → SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (legsPath Z m p ≫ Canon.pathDiagram.eval _ 0).app q =
      shiftCell Z m p q ≫
        (Codiagonal.decalageLeg ((gridPower Z).obj q)).app ((m : SegalGamma), op p) :=
  (hoPullback.condition₀ _ _).symm

/-- The new first vertex of a value along chains is at the start of the paths. -/
theorem chainValue_head {a : SimplexCategory} {p : Fin 2 → SimplexCategory}
    (s : a ⟶ shiftUp.obj (p 0)) (x : ⦋0⦌ ⟶ a) (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj p)
    (hx : (g ≫ Codiagonal.shiftHead.app p) 0 = x ≫ s) (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (c : q.unop 1 ⟶ p 1)
    (hc : SimplexCategory.const (q.unop 1) ⦋0⦌ 0 ≫ (g ≫ Codiagonal.shiftHead.app p) 1 = c) :
    chainValue Z m s q c ≫ (stepMove Z m x).app q =
      (legsPath Z m p ≫ Canon.pathDiagram.eval _ 0 ≫ headVertex Z m g).app q := by
  refine (chainValue_vertex Z m s x _ hx q c hc).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ (headVertex Z m g).app q) (legsPath_start Z m p q)).symm.trans
    (Category.assoc _ _ _))
  exact (congrArg (shiftCell Z m p q ≫ ·) (decalageLeg_head Z m q g).symm).trans
    (Category.assoc _ _ _).symm

/-- A vertex of the row of a value along chains is at the start of the paths. -/
theorem chainValue_tail {a : SimplexCategory} {p : Fin 2 → SimplexCategory}
    (s : a ⟶ shiftUp.obj (p 0)) (x : ⦋0⦌ ⟶ a) (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p)
    (hx : (g ≫ Codiagonal.shiftTail.app p) 0 = x ≫ s) (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (c : q.unop 1 ⟶ p 1)
    (hc : SimplexCategory.const (q.unop 1) ⦋0⦌ 0 ≫ (g ≫ Codiagonal.shiftTail.app p) 1 = c) :
    chainValue Z m s q c ≫ (stepMove Z m x).app q =
      (legsPath Z m p ≫ Canon.pathDiagram.eval _ 0 ≫ tailVertex Z m g).app q := by
  refine (chainValue_vertex Z m s x _ hx q c hc).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ (tailVertex Z m g).app q) (legsPath_start Z m p q)).symm.trans
    (Category.assoc _ _ _))
  exact (congrArg (shiftCell Z m p q ≫ ·) (decalageLeg_tail Z m q g).symm).trans
    (Category.assoc _ _ _).symm

/-- The ends of a point are at the start of its paths. -/
theorem pointValue_ends :
    pointValue Z m ≫ stepEnds Z m =
      legsPath Z m (sidePlace ⦋0⦌) ≫ Canon.pathDiagram.eval _ 0 ≫ pointLegEnds Z m := by
  simp only [stepEnds, pointLegEnds, endCells_eq_stepMove, CartesianMonoidalCategory.comp_lift]
  congr 1 <;> refine NatTrans.ext (funext fun q ↦ ?_)
  · exact chainValue_head Z m (p := sidePlace ⦋0⦌) (𝟙 ⦋1⦌) _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) q _
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  · exact chainValue_tail Z m (p := sidePlace ⦋0⦌) (𝟙 ⦋1⦌) _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl))) q _
      (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The vertices of an edge are at the start of its paths. -/
theorem edgeCell_vertices :
    edgeCell Z m ≫ stepVertices Z m =
      legsPath Z m edgeShape ≫ Canon.pathDiagram.eval _ 0 ≫ edgeVertices Z m := by
  simp only [stepVertices, edgeVertices, CartesianMonoidalCategory.comp_lift]
  congr 1
  · refine NatTrans.ext (funext fun q ↦ ?_)
    exact chainValue_head Z m (p := edgeShape) (𝟙 ⦋2⦌) _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) q _
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  congr 1 <;> refine NatTrans.ext (funext fun q ↦ ?_)
  · exact chainValue_tail Z m (p := edgeShape) (𝟙 ⦋2⦌) _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl))) q _
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  · exact chainValue_tail Z m (p := edgeShape) (𝟙 ⦋2⦌) _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl))) q _
      (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- Paths followed by a map, evaluated. -/
theorem whiskerRight_eval {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{0}} (k : A ⟶ B)
    (e : Fin 2) :
    Functor.whiskerRight k (ihom Δ[1]) ≫ Canon.pathDiagram.eval B e =
      Canon.pathDiagram.eval A e ≫ k :=
  NatTrans.ext (funext fun j ↦
    Canon.ihom_map_evalVertex (k.app j) (SSet.stdSimplex.obj₀Equiv.symm e))

/-- **A point of the décalages with strict vertices.** -/
def pointResolved : gridDecalage Z m (sidePlace ⦋0⦌) ⟶ resolved (stepEnds Z m) :=
  hoPullbackMk (pointValue Z m)
    (legsPath Z m _ ≫ Canon.pathDiagram.eval _ 1 ≫ pointLegEnds Z m)
    (legsPath Z m _ ≫ Functor.whiskerRight (pointLegEnds Z m) (ihom Δ[1]))
    (by rw [Category.assoc, whiskerRight_eval, pointValue_ends])
    (by rw [Category.assoc, whiskerRight_eval, Category.comp_id])

/-- **A horizontal edge with strict vertices.** -/
def edgeResolved : gridDecalage Z m edgeShape ⟶ resolved (stepVertices Z m) :=
  hoPullbackMk (edgeCell Z m)
    (legsPath Z m _ ≫ Canon.pathDiagram.eval _ 1 ≫ edgeVertices Z m)
    (legsPath Z m _ ≫ Functor.whiskerRight (edgeVertices Z m) (ihom Δ[1]))
    (by rw [Category.assoc, whiskerRight_eval, edgeCell_vertices])
    (by rw [Category.assoc, whiskerRight_eval, Category.comp_id])

/-- The vertices of a moved cell of a row. -/
theorem gridLegsMove_tailVertex {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p)
    (x : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p') :
    gridLegsMove Z m g ≫ tailVertex Z m x = tailVertex Z m (x ≫ g) := by
  rw [tailVertex, tailVertex, CartesianMonoidalCategory.tensorHom_fst_assoc, ← Category.assoc
    (Functor.whiskerLeft _ _), ← Functor.whiskerLeft_comp, ← Functor.map_comp]
  rfl

/-- The new first vertex of a moved cell. -/
theorem gridLegsMove_headVertex {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p)
    (x : pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj p') :
    gridLegsMove Z m g ≫ headVertex Z m x = headVertex Z m (x ≫ colLevels.map g) := by
  rw [headVertex, headVertex, CartesianMonoidalCategory.tensorHom_snd_assoc, ← Category.assoc
    (Functor.whiskerLeft _ _), ← Functor.whiskerLeft_comp, ← Functor.map_comp]
  rfl

/-- The vertices of an end of an edge. -/
theorem gridLegsMove_pointEnds (e : Fin 2) (i : Fin 3)
    (h : SimplexCategory.δ i = shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) :
    gridLegsMove Z m (p := edgeShape) (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)) ≫
        pointLegEnds Z m =
      edgeVertices Z m ≫ faceEnds Z m i := by
  have hh : headPlace ⦋0⦌ ≫ colLevels.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)) =
      headPlace ⦋1⦌ := funext fun j ↦ by
    fin_cases j <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  have h' := congrArg (fun t : ⦋1⦌ ⟶ ⦋2⦌ ↦ (t.toOrderHom 1).val) h
  rw [pointLegEnds, CartesianMonoidalCategory.comp_lift, gridLegsMove_headVertex, hh,
    gridLegsMove_tailVertex, Category.id_comp]
  have h'' := congrArg (fun t : ⦋1⦌ ⟶ ⦋2⦌ ↦ (t.toOrderHom 0).val) h
  fin_cases i <;> fin_cases e <;> first
    | exact absurd h' (by decide)
    | exact absurd h'' (by decide)
    | (refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceEnds, edgeVertices] <;> rfl)

/-- The ends of a resolved point, as an image of the paths. -/
theorem pointResolved_image :
    pointResolved Z m ≫ resolvedImage _ =
      legsPath Z m _ ≫ Canon.pathDiagram.eval _ 1 ≫ pointLegEnds Z m :=
  hoPullbackMk_snd ..

/-- **The ends of a resolved edge** are the resolved points of its ends. -/
theorem edgeResolved_face (e : Fin 2) (i : Fin 3)
    (h : SimplexCategory.δ i = shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) :
    edgeResolved Z m ≫ resolvedFace Z m i = edgeEnd Z m e ≫ pointResolved Z m := by
  have hk := gridLegsMove_pointEnds Z m e i h
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, resolvedFace, resolvedMap, hoPullbackFunctor.map_fst,
      ← Category.assoc, edgeResolved, pointResolved, hoPullbackMk_fst, hoPullbackMk_fst,
      edgeEnd_pointValue Z m e i h]
  · rw [Category.assoc, Category.assoc, resolvedFace, resolvedMap_image, ← Category.assoc,
      edgeResolved, hoPullbackMk_snd, pointResolved_image, ← Category.assoc (edgeEnd Z m e),
      gridDecalageMove_legsPath, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (Functor.whiskerRight _ _), whiskerRight_eval, Category.assoc, hk]
  · rw [Category.assoc, Category.assoc, resolvedFace, resolvedMap_paths, ← Category.assoc,
      edgeResolved, pointResolved, hoPullbackMk_path, hoPullbackMk_path,
      ← Category.assoc (edgeEnd Z m e),
      gridDecalageMove_legsPath, Category.assoc, Category.assoc, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp, hk]

/-- The vertices of the last face are those of the row. -/
theorem edgeVertices_snd :
    edgeVertices Z m ≫ snd _ _ = fst _ _ ≫ edgeRowValue Z m ≫ stepEnds Z m := by
  rw [edgeVertices, CartesianMonoidalCategory.lift_snd, stepEnds,
    CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, tailVertex,
    tailVertex, endCells_eq_stepMove, endCells_eq_stepMove]
  congr 1 <;> congr 1 <;> refine NatTrans.ext (funext fun q ↦ (map_vertexCell Z m q _).trans
    (Eq.trans ?_ (gridCellValue_map Z m _ _ _).symm)) <;>
    congr 1 <;> funext j <;> fin_cases j <;> first
      | exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
      | exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x; rfl))

/-- **The last face of a resolved edge is the start of its path**, resolved at the end. -/
theorem edgeResolved_last :
    edgeResolved Z m ≫ resolvedFace Z m 0 = edgePath Z m ≫ resolvePath (stepEnds Z m) := by
  have hp : edgePath Z m =
      legsPath Z m edgeShape ≫ Functor.whiskerRight (fst _ _ ≫ edgeRowValue Z m) (ihom Δ[1]) :=
    rfl
  have hk : edgeVertices Z m ≫ faceEnds Z m 0 = (fst _ _ ≫ edgeRowValue Z m) ≫ stepEnds Z m :=
    (edgeVertices_snd Z m).trans (Category.assoc _ _ _).symm
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, resolvedFace, resolvedMap, hoPullbackFunctor.map_fst,
      ← Category.assoc, edgeResolved, resolvePath, hoPullbackMk_fst, hoPullbackMk_fst,
      edgePath_start]
  · rw [Category.assoc, Category.assoc, resolvedFace, resolvedMap_image, ← Category.assoc,
      edgeResolved, resolvePath, hoPullbackMk_snd, hoPullbackMk_snd, hp]
    simp only [Category.assoc]
    refine (congrArg (fun t ↦ legsPath Z m edgeShape ≫ Canon.pathDiagram.eval _ 1 ≫ t) hk).trans ?_
    refine Eq.trans ?_ (Category.assoc (legsPath Z m edgeShape) _ _).symm
    refine congrArg (legsPath Z m edgeShape ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ stepEnds Z m)
      (whiskerRight_eval (fst _ _ ≫ edgeRowValue Z m) 1).symm).trans (Category.assoc _ _ _))
  · rw [Category.assoc, Category.assoc, resolvedFace, resolvedMap_paths, ← Category.assoc,
      edgeResolved, resolvePath, hoPullbackMk_path, hoPullbackMk_path, hp]
    simp only [Category.assoc]
    refine Eq.trans ?_ (Category.assoc (legsPath Z m edgeShape) _ _).symm
    refine congrArg (legsPath Z m edgeShape ≫ ·) ?_
    exact (Functor.whiskerRight_comp ..).symm.trans ((congrArg (Functor.whiskerRight · (ihom Δ[1]))
      hk).trans (Functor.whiskerRight_comp ..))

/-- The unit of a grid power read as a point of the target at the label zero. -/
def unitVertex (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((gridPower Z).obj q).obj (0 : ℕ)).obj (op Codiagonal.pointIndex) ⟶
      (stepCells Z 0 ⦋0⦌).obj q :=
  (((gridPower Z).obj q).obj (0 : ℕ)).map
      (Quiver.Hom.op fun i ↦ SimplexCategory.const _ (Codiagonal.pointIndex i) (Fin.last _)) ≫
    (vertexCell Z 0).app q

/-- **The start of a resolved point is at the unit.** -/
theorem pointImage_start (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (pointResolved Z m ≫ resolvedSource Z m).app q =
      (hoPullback.snd ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app
          ((m : SegalGamma), op (sidePlace ⦋0⦌)))
        ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _) ≫ snd _ _ ≫ unitVertex Z q) ≫
          (stepsUnit Z m ⦋0⦌).app q := by
  rw [← Category.assoc, pointResolved_image, pointLegEnds]
  simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (headVertex Z m (headPlace ⦋0⦌)).app q)
    (hoPullback.condition₁ _ _).symm)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (CartesianMonoidalCategory.tensorHom_snd _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  let C := (gridPower Z).obj q
  let w : pairIndex ⦋0⦌ ⦋0⦌ ⟶ Codiagonal.pointIndex :=
    fun i ↦ SimplexCategory.const _ (Codiagonal.pointIndex i) (Fin.last _)
  have hnat := ((C.map (SegalGamma.unitHom (m : ℕ))).naturality w.op)
  have hv : (C.map (SegalGamma.unitHom (m : ℕ))).app (op (pairIndex ⦋0⦌ ⦋0⦌)) ≫
      (vertexCell Z m).app q = (vertexCell Z 0).app q ≫ (stepsUnit Z m ⦋0⦌).app q :=
    label_gridCellValue Z (SegalGamma.unitHom (m : ℕ)) _ _
  refine Eq.trans ?_ (Category.assoc ((C.obj (0 : ℕ)).map w.op) _ _).symm
  refine Eq.trans ?_ (congrArg ((C.obj (0 : ℕ)).map w.op ≫ ·) hv)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ (vertexCell Z m).app q) ?_)
    (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ hnat.symm)
  refine congrArg (_ ≫ ·) ((((C.obj (m : SegalGamma))).map_comp _ _).symm.trans
    (congrArg (C.obj (m : SegalGamma)).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

end CosliceTwo

end FusionFieldTheory
