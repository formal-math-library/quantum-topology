import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowLower
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint

/-!
# Open elbows valued in a theory of lists

Read along a line of colours, a map out of coloured curves is on open curves in the component of
a map out of lists: the colours contract to one and open framed curves are their lists of
crossings.  One homotopy between the two gives at each open curve a path of cells, natural in
labels and levels; at the elbows of the cut circle it runs to the cup and the cap.

## Main definitions

* `CobordismLow.Slices.curveCell`, `curvePath`: the cells of the values at a curve.

## Main results

* `CobordismLow.Slices.exists_listTheory`: the homotopy to a map out of lists.
* `CobordismLow.Slices.δ_one_curvePath_open`, `δ_zero_curvePath_open`: its ends.
* `CobordismLow.Slices.toListBord_openArrowVertex`, `toListBord_openLowerVertex`: the lists.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.DimensionOne (openFieldBord openFieldι toListBord)
open CobordismLow.DimensionOne.Lists (Family familyVertex listsDiagram)
open CobordismLow.DimensionTwo
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Slices

/-- The index of cells read as that of curves. -/
def cellRead (m k : ℕ) :
    DimensionOne.Index.mk m k ⟶ forgetLast.obj (Local.Index.mk m (DualPart.cellIndex k 0)) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋k⦌)

/-- Maps of labels and levels of cells, as maps of indices. -/
abbrev cellArrow {m m' k k' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    Local.Index.mk m (DualPart.cellIndex k 0) ⟶ Local.Index.mk m' (DualPart.cellIndex k' 0) :=
  (g, ((cellIndexFunctor 1 2).map
    ((θ, 𝟙 ⦋0⦌) : ((⦋k'⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋k⦌, ⦋0⦌))).op)

/-- The same maps of curves. -/
abbrev curveArrow {m m' k k' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    DimensionOne.Index.mk m k ⟶ DimensionOne.Index.mk m' k' :=
  (g, Quiver.Hom.op fun _ ↦ θ)

/-- Reading is natural. -/
theorem cellRead_comp {m m' k k' : ℕ} (g : @Quiver.Hom SegalGamma _ m m') (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    cellRead m k ≫ forgetLast.map (cellArrow g θ) = curveArrow g θ ≫ cellRead m' k' := by
  refine Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  match i with
  | 0 => exact (Category.comp_id θ).trans (Category.id_comp θ).symm

variable {X : Local.Diagram 1} {Z : Local.Diagram 2} {m m' k k' : ℕ}

/-- The cell of the value of a map out of curves at a curve. -/
def curveCell (u : forgetLast ⋙ X ⟶ Z) (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))) _⦋0⦌ :=
  (u.app (Local.Index.mk m (DualPart.cellIndex k 0))).app (op ⦋0⦌)
    ((X.map (cellRead m k)).app (op ⦋0⦌) c)

/-- The path of cells of a homotopy of maps out of curves at a curve. -/
def curvePath (H : (forgetLast ⋙ X) ⋙ tensorRight Δ[1] ⟶ Z)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))) _⦋1⦌ :=
  (H.app (Local.Index.mk m (DualPart.cellIndex k 0))).app (op ⦋1⦌)
    ((X.obj (forgetLast.obj (Local.Index.mk m (DualPart.cellIndex k 0)))).σ 0
      ((X.map (cellRead m k)).app (op ⦋0⦌) c), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- Cells of curves are natural in labels and levels. -/
theorem map_curveCell (u : forgetLast ⋙ X ⟶ Z) (g : @Quiver.Hom SegalGamma _ m m')
    (θ : ⦋k'⦌ ⟶ ⦋k⦌) (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.map (cellArrow g θ)).app (op ⦋0⦌) (curveCell u c) =
      curveCell u ((X.map (curveArrow g θ)).app (op ⦋0⦌) c) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (cellArrow g θ))
    (op ⦋0⦌)) _).symm.trans (congrArg ((u.app _).app (op ⦋0⦌)) ?_)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg X.map (cellRead_comp g θ)).trans (X.map_comp _ _)) (op ⦋0⦌)) c)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) c).symm

/-- **The paths of cells are natural in labels and levels.** -/
theorem map_curvePath (H : (forgetLast ⋙ X) ⋙ tensorRight Δ[1] ⟶ Z)
    (g : @Quiver.Hom SegalGamma _ m m') (θ : ⦋k'⦌ ⟶ ⦋k⦌)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.map (cellArrow g θ)).app (op ⦋1⦌) (curvePath H c) =
      curvePath H ((X.map (curveArrow g θ)).app (op ⦋0⦌) c) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality (cellArrow g θ))
    (op ⦋1⦌)) _).symm.trans (congrArg ((H.app _).app (op ⦋1⦌)) (Prod.ext ?_ rfl))
  refine (NatTrans.naturality_apply (X.map (forgetLast.map (cellArrow g θ))) _ _).trans
    (congrArg _ ?_)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg X.map (cellRead_comp g θ)).trans (X.map_comp _ _)) (op ⦋0⦌)) c)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) c).symm

/-- A map of labels on the cells is the one of their indices. -/
theorem cellArrow_id_right (g : @Quiver.Hom SegalGamma _ m m') :
    cellArrow g (𝟙 ⦋k⦌) = (g, 𝟙 (op (DualPart.cellIndex k 0))) :=
  Prod.ext rfl (congrArg Quiver.Hom.op ((cellIndexFunctor 1 2).map_id (⦋k⦌, ⦋0⦌)))

/-- **The images along maps of labels of a path of cells** are the paths at the images. -/
theorem mapPoint_curvePath (H : (forgetLast ⋙ X) ⋙ tensorRight Δ[1] ⟶ Z)
    (g : @Quiver.Hom SegalGamma _ m m') (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (((Bridge.cellsMap 1 ((Functor.curry.obj Z).map g)).app (op ⦋k⦌)).app (op ⦋0⦌)).app (op ⦋1⦌)
        (curvePath H c) =
      curvePath H ((X.map (curveArrow g (𝟙 ⦋k⦌))).app (op ⦋0⦌) c) := by
  rw [← map_curvePath, cellArrow_id_right]
  rfl

/-- The images along maps of labels of a cell are the cells at the images. -/
theorem mapPoint_curveCell (u : forgetLast ⋙ X ⟶ Z) (g : @Quiver.Hom SegalGamma _ m m')
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    Bridge.mapPoint (Bridge.cellsMap 1 ((Functor.curry.obj Z).map g)) (curveCell u c) =
      curveCell u ((X.map (curveArrow g (𝟙 ⦋k⦌))).app (op ⦋0⦌) c) := by
  rw [← map_curveCell, cellArrow_id_right]
  rfl

/-- The faces of a path of cells are the paths at the faces. -/
theorem map_level_curvePath (H : (forgetLast ⋙ X) ⋙ tensorRight Δ[1] ⟶ Z) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (((NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj (m : SegalGamma))).map θ.op).app
        (op ⦋0⦌)).app (op ⦋1⦌) (curvePath H c) =
      curvePath H ((X.map (curveArrow (𝟙 _) θ)).app (op ⦋0⦌) c) := by
  rw [← map_curvePath]
  rfl

/-- The faces of a cell are the cells at the faces. -/
theorem levelMap_curveCell (u : forgetLast ⋙ X ⟶ Z) (θ : ⦋k'⦌ ⟶ ⦋k⦌)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    Bridge.levelMap (W := NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj (m : SegalGamma)))
        θ (curveCell u c) =
      curveCell u ((X.map (curveArrow (𝟙 _) θ)).app (op ⦋0⦌) c) := by
  rw [← map_curveCell]
  rfl

/-- The paths start at the cells of the first map. -/
theorem δ_one_curvePath {H : (forgetLast ⋙ X) ⋙ tensorRight Δ[1] ⟶ Z} {u : forgetLast ⋙ X ⟶ Z}
    (h : ∀ d, SSet.ι₀ ≫ H.app d = u.app d)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))).δ 1 (curvePath H c) = curveCell u c := by
  refine (SSet.δ_naturality_apply (H.app (Local.Index.mk m (DualPart.cellIndex k 0))) 1
    _).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (h _) (op ⦋0⦌)) _)
  refine congrArg ((H.app _).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ
      (X.obj (forgetLast.obj (Local.Index.mk m (DualPart.cellIndex k 0)))) (i := 0)) _
  · exact SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)

/-- The paths end at the cells of the second map. -/
theorem δ_zero_curvePath {H : (forgetLast ⋙ X) ⋙ tensorRight Δ[1] ⟶ Z} {u : forgetLast ⋙ X ⟶ Z}
    (h : ∀ d, SSet.ι₁ ≫ H.app d = u.app d)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))).δ 0 (curvePath H c) = curveCell u c := by
  refine (SSet.δ_naturality_apply (H.app (Local.Index.mk m (DualPart.cellIndex k 0))) 0
    _).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (h _) (op ⦋0⦌)) _)
  refine congrArg ((H.app _).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self
      (X.obj (forgetLast.obj (Local.Index.mk m (DualPart.cellIndex k 0)))) (i := 0)) _
  · exact SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)

/-- Cells of a composite are cells at the images. -/
theorem curveCell_comp {X' : Local.Diagram 1} (f : X ⟶ X') (u : forgetLast ⋙ X' ⟶ Z)
    (c : (X.obj (DimensionOne.Index.mk m k)) _⦋0⦌) :
    curveCell (Functor.whiskerLeft forgetLast f ≫ u) c =
      curveCell u ((f.app _).app (op ⦋0⦌) c) :=
  congrArg ((u.app _).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (cellRead m k)) (op ⦋0⦌)) c)

/-- The cell of a family of lists. -/
theorem curveCell_familyVertex (z : forgetLast ⋙ listsDiagram ⟶ Z) (F : Family m k) :
    curveCell z (familyVertex F) =
      (z.app (Local.Index.mk m (DualPart.cellIndex k 0))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ F) := by
  refine congrArg ((z.app _).app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
  show F.pull (DimensionOne.Lists.labelMap (𝟙 _)) OrderHom.id = F
  rw [DimensionOne.Lists.labelMap_id]
  exact Family.pull_id

variable {Y : Type} [TopologicalSpace Y]

/-- **Open curves with colours along a line are valued as lists.** -/
theorem exists_listTheory (hZ : Canon.IsInjectivelyFibrant Z)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) :
    ∃ (z : forgetLast ⋙ listsDiagram ⟶ Z)
      (H : (forgetLast ⋙ openFieldBord (colouredFrameType ℝ)) ⋙ tensorRight Δ[1] ⟶ Z),
      (∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft forgetLast
        (openFieldι (colouredFrameType ℝ) ≫ recolour f) ≫ u).app d) ∧
      ∀ d, SSet.ι₁ ≫ H.app d =
        (Functor.whiskerLeft forgetLast (forgetOpen ℝ ≫ toListBord) ≫ z).app d := by
  have hw := mapSpace.isWeakEquivalence_precomp_of_levelwise
    (f := Functor.whiskerLeft forgetLast toListBord)
    (fun d ↦ (Bridge.isWeakEquivalence_iff _).2
      (DimensionOne.isWeakEquivalence_toListBord_app (forgetLast.obj d))) hZ
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2
    (.mk (mapSpace.ofHom (Functor.whiskerLeft forgetLast (plainColour (f 0)) ≫ u)))
  obtain ⟨c, rfl⟩ := c.mk_surjective
  obtain ⟨z, rfl⟩ := mapSpace.ofHom_surjective c
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  have h₁ := mapSpace.π₀_mk_ofHom_comp_left (Functor.whiskerLeft forgetLast (forgetOpen ℝ)) hc
  have h₀ : colourAt (contractLine f) 0 = f := ContinuousMap.ext fun r ↦ congrArg f (by simp)
  have h₂ : colourAt (contractLine f) 1 = ContinuousMap.const ℝ (f 0) :=
    ContinuousMap.ext fun r ↦ congrArg f (by simp)
  have hf : SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft forgetLast (recolour f))) =
      SSet.π₀.mk (mapSpace.ofHom
        (Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const ℝ (f 0))))) :=
    mapSpace.π₀_mk_ofHom_of_homotopy
      (Functor.whiskerLeft forgetLast (colourHomotopy (contractLine f)))
      (fun d ↦ (ι₀_colourHomotopy _ (forgetLast.obj d)).trans (by rw [h₀]; rfl))
      fun d ↦ (ι₁_colourHomotopy _ (forgetLast.obj d)).trans (by rw [h₂]; rfl)
  have h₃ := mapSpace.π₀_mk_ofHom_comp_right (mapSpace.π₀_mk_ofHom_comp_left
    (Functor.whiskerLeft forgetLast (openFieldι (colouredFrameType ℝ))) hf) u
  simp only [← Functor.whiskerLeft_comp] at h₃
  rw [← forgetOpen_plainColour] at h₃
  simp only [Functor.whiskerLeft_comp, Category.assoc] at h₃ h₁
  obtain ⟨H, e₀, e₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hZ (h₃.trans h₁.symm)
  exact ⟨z, H, fun d ↦ (e₀ d).trans (by simp), fun d ↦ (e₁ d).trans (by simp)⟩

section Homotopy

variable {u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z} {f : C(ℝ, Y)}
  {z : forgetLast ⋙ listsDiagram ⟶ Z}
  {H : (forgetLast ⋙ openFieldBord (colouredFrameType ℝ)) ⋙ tensorRight Δ[1] ⟶ Z}
  (c : ((openFieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk m k)) _⦋0⦌)

/-- The path at an open curve starts at its value with the colours along the line. -/
theorem δ_one_curvePath_open (h : ∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft forgetLast
      (openFieldι (colouredFrameType ℝ) ≫ recolour f) ≫ u).app d) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))).δ 1 (curvePath H c) =
      curveCell u (((recolour f).app _).app (op ⦋0⦌) c.1) :=
  (δ_one_curvePath h c).trans (curveCell_comp _ _ c)

/-- The path at an open curve ends at the value of its lists. -/
theorem δ_zero_curvePath_open (h : ∀ d, SSet.ι₁ ≫ H.app d =
      (Functor.whiskerLeft forgetLast (forgetOpen ℝ ≫ toListBord) ≫ z).app d) {F : Family m k}
    (hc : ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) c = familyVertex F) :
    (Z.obj (Local.Index.mk m (DualPart.cellIndex k 0))).δ 0 (curvePath H c) =
      (z.app (Local.Index.mk m (DualPart.cellIndex k 0))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ F) :=
  ((δ_zero_curvePath h c).trans (curveCell_comp _ _ c)).trans
    ((congrArg (curveCell z) hc).trans (curveCell_familyVertex z F))

end Homotopy

open DimensionOne.Lists in
/-- **The lists of the upper elbow are the cap.** -/
theorem toListBord_openArrowVertex :
    ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) openArrowVertex =
      familyVertex (capFamily (sideName_injective.ne (by decide : true ≠ false))) :=
  toListBord_forgetOpen openArrowVertex fun φ hφ s ↦
    crossingFamily_lineElbow φ (fun p ↦ congrFun (hφ p) 0) s

open DimensionOne.Lists in
/-- The lists of its two ends are the two points. -/
theorem toListBord_openEndsVertex :
    ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) openEndsVertex =
      familyVertex (capPoints (sideName_injective.ne (by decide : true ≠ false))) :=
  toListBord_forgetOpen openEndsVertex fun φ hφ s ↦
    crossingFamily_lineEnds φ (fun p ↦ congrFun (hφ p) 0) s

open DimensionOne.Lists in
/-- **The lists of the lower elbow are the cup.** -/
theorem toListBord_openLowerVertex (F : Family 1 1)
    (hF : F.lists 0 = {[downAt 1 (sideName false), upAt 1 (sideName true)]}) :
    ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) openLowerVertex = familyVertex F := by
  refine toListBord_forgetOpen openLowerVertex fun φ hφ s ↦ ?_
  refine Family.ext (funext fun β ↦ ?_)
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (lists_crossingFamily_lowerElbow φ (fun p ↦ congrFun (hφ p) 0) s 0).trans hF.symm

open DimensionOne.Lists in
/-- The lists of its two ends are the two points. -/
theorem toListBord_openLowerEnds :
    ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) openLowerEnds =
      familyVertex (capPoints (sideName_injective.ne (by decide : true ≠ false))) :=
  toListBord_forgetOpen openLowerEnds fun φ hφ s ↦
    crossingFamily_lineEnds φ (fun p ↦ congrFun (hφ p) 0) s

end CobordismLow.Slices
