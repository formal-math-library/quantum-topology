import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Edges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.TopLine
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Vertical

/-!
# The two lines at the point

At the point of the grid the strict line and the line of top cells of a family have the same
levels and map alike into the total spaces, and a vertical undercategory part of an edge of the
strict line is one of the same edge read in the line of top cells.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_topLine_edge`
* `FusionFieldTheory.CosliceTwo.exists_verticalEdge_of_strict`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- From the point of the top line to that of the strict line. -/
def linePointHom : (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋0⦌ ⟶
    (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌ :=
  Codiagonal.entriesHom (k := (sliceFunctor (0 : Fin 2) (zeroIndex 2)).obj ⦋0⦌)
    (k' := (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌) (𝟙 _) (𝟙 _)

/-- At the point the two lines map alike into the total space. -/
theorem topLine_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    (C.obj (r : SegalGamma)).map linePointHom.op ≫ (topLine C r).app (op ⦋0⦌) =
      (strictLine C r).app (op ⦋0⦌) := by
  have := Codiagonal.isIso_restrict_zero C r
  refine (cancel_mono (Codiagonal.restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _))).1 ?_
  let X := C.obj (r : SegalGamma)
  have e : Codiagonal.levMap C r (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 ⦋0⦌) = 𝟙 _ := by
    rw [Subsingleton.elim (SimplexCategory.isTerminalZero.from ⦋0⦌) (𝟙 ⦋0⦌), Codiagonal.levMap,
      Codiagonal.pairHom_id, op_id, CategoryTheory.Functor.map_id]
  refine (Category.assoc _ _ _).trans ((congrArg (X.map linePointHom.op ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (X.map (topHom ⦋0⦌).op ≫ ·)
      (Codiagonal.ofSquares_restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
      (Codiagonal.isBelow_point _ _))))).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (X.map (verSlice.app ⦋0⦌).op ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg ((Codiagonal.toLevels C r).app _ ≫ ·)
      ((Codiagonal.verticalTotal_restrict _ _ _).trans e)).trans (Category.comp_id _))))).symm
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (Codiagonal.toLevels C r).app _) ?_))
  refine (congrArg (· ≫ _) (X.map_comp linePointHom.op (topHom ⦋0⦌).op).symm).trans
    ((X.map_comp _ (Codiagonal.planeHom (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op).symm.trans (congrArg X.map
      (Quiver.Hom.unop_inj ?_)))
  exact Codiagonal.entries_ext (SimplexCategory.isTerminalZero.hom_ext _ _)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- At the point the two lines map each point alike. -/
theorem topLine_zero_apply (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    (x : ((C.obj (r : SegalGamma)).obj
      (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))) _⦋0⦌) :
    ((topLine C r).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((C.obj (r : SegalGamma)).map linePointHom.op).app (op ⦋0⦌) x) =
      ((strictLine C r).app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  rw [← topLine_zero]
  rfl

/-- The top line of a family on an edge. -/
theorem mapPoint_topTotal (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : ℕ) (e : levelPoint (lineCells T (r : SegalGamma) 0) 1) :
    mapPoint (topTotal T r) e = ((topLine (T.obj (op ⦋1⦌)) r).app (op ⦋0⦌)).app (op ⦋0⦌) e :=
  rfl

/-- The strict line of a family on an edge. -/
theorem mapPoint_strictTotal (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : ℕ) (e : levelPoint (lineCells T (r : SegalGamma) 1) 1) :
    mapPoint (strictTotal T r) e =
      ((strictLine (T.obj (op ⦋1⦌)) r).app (op ⦋0⦌)).app (op ⦋0⦌) e :=
  rfl

/-- **An edge of the strict line at the point is one of the top line**, with the same image in the
total spaces and corresponding underlying point of the family. -/
theorem exists_topLine_edge (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : ℕ) (e : levelPoint (lineCells T (r : SegalGamma) 1) 1) :
    ∃ e' : levelPoint (lineCells T (r : SegalGamma) 0) 1,
      mapPoint (topTotal T r) e' = mapPoint (strictTotal T r) e ∧
      lineEdge T (r : SegalGamma) 0 e' =
        (((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).map linePointHom.op).app (op ⦋0⦌)
          (lineEdge T (r : SegalGamma) 1 e) :=
  ⟨(((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).map linePointHom.op).app (op ⦋0⦌)
    (lineEdge T (r : SegalGamma) 1 e),
    (mapPoint_topTotal T r _).trans <| (topLine_zero_apply (T.obj (op ⦋1⦌)) r
      (lineEdge T (r : SegalGamma) 1 e)).trans (mapPoint_strictTotal T r e).symm, rfl⟩

/-- The strict line reaches the components of the vertical line in the total space. -/
theorem mem_range_strictLine_of_verticalTotal (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (r : ℕ) (m : SimplexCategory) {z : ((Codiagonal.total C r).obj (op m)) _⦋0⦌}
    (hz : z ∈ Set.range (((Codiagonal.verticalTotal C r).app (op m)).app (op ⦋0⦌))) :
    SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((strictLine C r).app (op m))) := by
  obtain ⟨v, rfl⟩ := hz
  have hu : IsIso ((Functor.whiskerRight (NatTrans.op verSlice) (C.obj (r : SegalGamma))).app
      (op m)) := by
    have : IsIso (verSlice.app m) :=
      ⟨Codiagonal.entriesHom (𝟙 _) (𝟙 _), Codiagonal.entries_ext rfl rfl,
        Codiagonal.entries_ext rfl rfl⟩
    change IsIso ((C.obj (r : SegalGamma)).map (verSlice.app m).op)
    infer_instance
  obtain ⟨w, hw⟩ := ((@isWeakEquivalence_of_isIso _ _ _ hu).comp
    (Codiagonal.isWeakEquivalence_toLevels C r _)).bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  exact ⟨SSet.π₀.mk w, congrArg (SSet.mapπ₀ ((Codiagonal.verticalTotal C r).app (op m))) hw⟩

/-- The undercategory parts are natural in the grid. -/
theorem underEdge_map (Z : Canon.GammaSpace.{0} 3) (r : ℕ) {q q' : Fin 2 → SimplexCategory}
    (f : q ⟶ q') (x : ((((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op q')) _⦋0⦌) :
    underEdge Z r q (((((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).map f.op).app (op ⦋0⦌) x) =
      ((Codiagonal.diagramMap (Codiagonal.decalageMap ((gridPower Z).map f.op))).app
        (Codiagonal.lineIndex r ⦋1⦌)).app (op ⦋0⦌) (underEdge Z r q' x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((((toUnder Z).app (op ⦋1⦌)).app (r : SegalGamma)).naturality f.op) (op ⦋0⦌)) x

/-- A commutative square carries the components of one side into those of the other. -/
theorem mem_range_mapπ₀_of_square {A B A' B' : SSet.{0}} {f : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'}
    {f' : A' ⟶ B'} (h : a ≫ f' = f ≫ b) {z : B _⦋0⦌}
    (hz : SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ f)) :
    SSet.π₀.mk (b.app (op ⦋0⦌) z) ∈ Set.range (SSet.mapπ₀ f') := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  refine ⟨SSet.π₀.mk (a.app (op ⦋0⦌) w), ?_⟩
  rw [SSet.mapπ₀_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h, ← SSet.mapπ₀_mk]
  exact congrArg (SSet.mapπ₀ b) hw

/-- A vertical undercategory part stays one at another grid. -/
theorem mem_range_strictLine_map (Z : Canon.GammaSpace.{0} 3) (r : ℕ)
    {q q' : Fin 2 → SimplexCategory} (f : q ⟶ q')
    (x : ((((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op q')) _⦋0⦌)
    (hx : SSet.π₀.mk (underEdge Z r q' x) ∈ Set.range (SSet.mapπ₀
      ((strictLine (Codiagonal.decalage ((gridPower Z).obj (op q'))) r).app (op ⦋1⦌)))) :
    SSet.π₀.mk (underEdge Z r q
        (((((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).map f.op).app (op ⦋0⦌) x)) ∈
      Set.range (SSet.mapπ₀
        ((strictLine (Codiagonal.decalage ((gridPower Z).obj (op q))) r).app (op ⦋1⦌))) := by
  rw [underEdge_map]
  exact mem_range_mapπ₀_of_square (strictLine_naturality _ r ⦋1⦌) hx

/-- The strict line lands in the components of the vertical line. -/
theorem range_mapπ₀_strictLine_subset (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)
    (m : SimplexCategory) :
    Set.range (SSet.mapπ₀ ((strictLine C r).app (op m))) ⊆
      Set.range (SSet.mapπ₀ ((Codiagonal.verticalTotal C r).app (op m))) := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  exact ⟨SSet.π₀.mk (((Codiagonal.toLevels C r).app _).app (op ⦋0⦌)
    (((C.obj (r : SegalGamma)).map (verSlice.app m).op).app (op ⦋0⦌) w)), rfl⟩

-- The undercategory levels unfold to total spaces through several functor categories.
set_option maxHeartbeats 800000 in
/-- The undercategory part of a top edge, read at the point. -/
theorem underPart_eq_underEdge (Z : Canon.GammaSpace.{0} 3) (r : ℕ)
    (e : levelPoint (lineCells (levels Z) (r : SegalGamma) 0) 1) :
    (underPart Z r ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) e =
      underEdge Z r _ (lineEdge (levels Z) (r : SegalGamma) 0 e) := by
  unfold underPart underEdge underAt lineEdge lineAt lineMap
  rfl

/-- **A vertical edge of the strict line at the point is a vertical edge of the top line**, with
the same image in the total spaces. -/
theorem exists_verticalEdge_of_strict (Z : Canon.GammaSpace.{0} 3) (r : ℕ)
    (e : levelPoint (lineCells (levels Z) (r : SegalGamma) 1) 1)
    (he : underEdge Z r _ (lineEdge (levels Z) (r : SegalGamma) 1 e) ∈
      Set.range (((Codiagonal.verticalTotal (Codiagonal.decalage
        (pointGrid Z)) r).app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ e' : levelPoint (lineCells (levels Z) (r : SegalGamma) 0) 1,
      mapPoint (topTotal (levels Z) r) e' = mapPoint (strictTotal (levels Z) r) e ∧
      IsVerticalEdge Z r e' := by
  refine Exists.elim (exists_topLine_edge (levels Z) r e) fun e' h => ⟨e', h.1, ?_⟩
  have hx := mem_range_strictLine_map Z r linePointHom (lineEdge (levels Z) (r : SegalGamma) 1 e)
    (mem_range_strictLine_of_verticalTotal _ r ⦋1⦌ he)
  rw [← h.2, ← underPart_eq_underEdge] at hx
  exact range_mapπ₀_strictLine_subset _ r ⦋1⦌ hx

end FusionFieldTheory.CosliceTwo
