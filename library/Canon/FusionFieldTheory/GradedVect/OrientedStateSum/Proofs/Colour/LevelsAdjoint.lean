import Canon.CobordismGeneral.Values.Proofs.Hom.CounitPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.PointLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictFibration
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Adjunctions at the point of the grid, in the levels

The strict line and the line of top cells of the levels agree at the point of the grid, so an edge
of the strict line there is one of the line of top cells with the same image in the total spaces,
for any pins of its ends. On the line of top cells the map to the undercategories is a levelwise
weak equivalence, hence it reflects adjunctions.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.pointToTop`: from the point of the strict line to the top line.
* `FusionFieldTheory.CosliceTwo.exists_adjunction_topTotal_of_toUnder`: adjunctions of the line
  of top cells from those of their undercategory parts.
* `FusionFieldTheory.CosliceTwo.exists_adjunction_strictTotal_of_toUnder`: **adjunctions of the
  strict line from those of their undercategory parts.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open MarkedDecalage (lowerRows lowerMap)

/-- From the point of the strict line to the line of top cells. -/
def pointToTop (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : ℕ) :
    lowerRows (lineCells T (r : SegalGamma) 1) ⟶ lineCells T (r : SegalGamma) 0 where
  app n := constSpaceMap (((T.obj n).obj (r : SegalGamma)).map linePointHom.op) ≫
    constMap ((lineCells T (r : SegalGamma) 0).obj n)
  naturality _ _ θ := by
    refine NatTrans.ext (funext fun m ↦ ?_)
    let h := (T.map θ).app (r : SegalGamma)
    refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h.naturality linePointHom.op).symm).trans ?_)).trans
        (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h.naturality _).symm)

/-- The point of the strict line maps alike to the total spaces along both lines. -/
theorem pointToTop_topTotal
    (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : ℕ) :
    pointToTop T r ≫ topTotal T r =
      lowerMap (lineCells T (r : SegalGamma) 1) ≫ strictTotal T r := by
  refine NatTrans.ext (funext fun n ↦ NatTrans.ext (funext fun m ↦ ?_))
  let c := (SimplexCategory.const m.unop ⦋0⦌ 0).op
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((topLine (T.obj n) r).naturality c)).trans
      (Eq.trans ?_ ((strictLine (T.obj n) r).naturality c).symm))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (topLine_zero (T.obj n) r))

section Point

variable (W : SimplicialObject (SimplicialObject SSet.{0}))

/-- The map from the constant rows fixes the cells of height zero. -/
theorem lowerMap_app_zero (n : SimplexCategoryᵒᵖ) :
    ((lowerMap W).app n).app (op ⦋0⦌) = 𝟙 _ :=
  constMap_app_zero (W.obj n)

/-- The pins of the constant rows are, at height zero, those of the space. -/
theorem isIso_pinnedMap_lowerMap (n : SimplexCategoryᵒᵖ) :
    IsIso (((Bridge.pinnedMap (lowerMap W)).app n).app (op ⦋0⦌)) := by
  have h₀ := fun n ↦ lowerMap_app_zero W n
  have : IsIso (((lowerMap W).app n).app (op ⦋0⦌)) := by rw [h₀]; exact IsIso.id _
  have : IsIso (((vertexRowsMap (pointsSpaceMap ((lowerMap W).app (op ⦋0⦌)))).app n).app
      (op ⦋0⦌)) := by
    have : IsIso ((pointsSpaceMap ((lowerMap W).app (op ⦋0⦌))).app (op ⦋0⦌)) := by
      change IsIso (discrete.map _)
      have : IsIso ((((lowerMap W).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
        rw [h₀]; exact IsIso.id _
      infer_instance
    change IsIso ((vertexPower.obj n).map _)
    infer_instance
  have : IsIso (((vertexRowsMap ((lowerMap W).app (op ⦋0⦌))).app n).app (op ⦋0⦌)) := by
    change IsIso ((vertexPower.obj n).map _)
    have : IsIso (((lowerMap W).app (op ⦋0⦌)).app (op ⦋0⦌)) := by rw [h₀]; exact IsIso.id _
    infer_instance
  exact hoPullback.isIso_map _ _ _
    (congrArg (fun t => (t.app n).app (op ⦋0⦌)) (vertexLeg_naturality (lowerMap W)))
    (congrArg (fun t => (t.app n).app (op ⦋0⦌)) (markLeg_naturality (lowerMap W)))

variable {W}

/-- A pinned cell of height zero comes from one of the constant rows. -/
def pointPin {n : ℕ} (y : levelPoint (pinned W) n) : levelPoint (pinned (lowerRows W)) n :=
  (@inv _ _ _ _ _ (isIso_pinnedMap_lowerMap W (op ⦋n⦌))).app (op ⦋0⦌) y

/-- It lies over the cell. -/
theorem mapPoint_pointPin {n : ℕ} (y : levelPoint (pinned W) n) :
    mapPoint (Bridge.pinnedMap (lowerMap W)) (pointPin y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (@IsIso.inv_hom_id _ _ _ _ _ (isIso_pinnedMap_lowerMap W (op ⦋n⦌))) (op ⦋0⦌)) y

variable {W' : SimplicialObject (SimplicialObject SSet.{0})}

/-- The marks of the ends of an image of a cell of height zero. -/
theorem markOf_pointPin (φ : lowerRows W ⟶ W') (y : levelPoint (pinned W) 1) (θ : ⦋0⦌ ⟶ ⦋1⦌) :
    markOf (pinnedMark W') (levelMap θ
        (mapPoint (Bridge.pinnedMap φ) (pointPin y))) =
      mapPoint φ (markOf (pinnedMark W) (levelMap θ y)) := by
  refine (congrArg (markOf _) (levelMap_mapPoint _ _ _)).trans ((marksOf_mapPoint _ 0).trans
    (congrArg (mapPoint φ) ?_))
  refine Eq.trans ?_ (congrArg (fun z ↦ markOf (pinnedMark W)
    (levelMap θ z)) (mapPoint_pointPin y))
  refine Eq.trans ?_ (((congrArg (markOf _) (levelMap_mapPoint _ _ _)).trans
    (marksOf_mapPoint _ 0)).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (lowerMap_app_zero W (op ⦋0⦌))
    (op ⦋0⦌)) _).symm

variable {hr : ∀ a, IsSegalSpace (W.obj a)} {hc : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace (W'.obj a)} {hc' : ∀ b, IsSegalSpace (W' ⋙ (evaluation _ _).obj b)}

/-- A 1-morphism of height zero, mapped along a map out of the constant rows. -/
def pointArr (φ : lowerRows W ⟶ W') {a b : MarkedBicat (isMarked_pinned hr hc)} (v : a ⟶ b) :
    (⟨mapPoint φ a.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶ ⟨mapPoint φ b.mark⟩ :=
  ⟨mapPoint (Bridge.pinnedMap φ) (pointPin v.edge),
    (markOf_pointPin φ v.edge _).trans (congrArg (mapPoint φ) v.start_eq),
    (markOf_pointPin φ v.edge _).trans (congrArg (mapPoint φ) v.end_eq)⟩

variable {V : SimplicialObject (SimplicialObject SSet.{0})} {φ : lowerRows W ⟶ W'} {ψ : W' ⟶ V}
  {χ : W ⟶ V}

/-- Points go along composites. -/
theorem mapPoint_square {A B B' C : SimplicialObject (SimplicialObject SSet.{0})} {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') {n : ℕ} (x : levelPoint A n) :
    mapPoint g (mapPoint f x) = mapPoint g' (mapPoint f' x) :=
  congrArg (fun t ↦ mapPoint t x) h

/-- Cells of height zero go alike along the two sides of a square out of the constant rows. -/
theorem mapPoint_pinnedMap_pointPin (h : φ ≫ ψ = lowerMap W ≫ χ) {n : ℕ}
    (y : levelPoint (pinned W) n) :
    mapPoint (Bridge.pinnedMap ψ) (mapPoint (Bridge.pinnedMap φ) (pointPin y)) =
      mapPoint (Bridge.pinnedMap χ) y :=
  (mapPoint_square ((Bridge.pinnedMap_comp φ ψ).trans ((congrArg Bridge.pinnedMap h).trans
    (Bridge.pinnedMap_comp (lowerMap W) χ).symm)) (pointPin y)).trans
      (congrArg (mapPoint (Bridge.pinnedMap χ)) (mapPoint_pointPin y))

/-- Objects go alike along the two sides of a square out of the constant rows. -/
theorem mapPoint_of_lowerMap (h : φ ≫ ψ = lowerMap W ≫ χ) (x : levelPoint W 0) :
    mapPoint ψ (mapPoint φ x) = mapPoint χ x :=
  (mapPoint_square h x).trans (congrArg (mapPoint χ)
    ((congrArg (fun t ↦ t.app (op ⦋0⦌) x) (lowerMap_app_zero W (op ⦋0⦌))).trans rfl :
      mapPoint (lowerMap W) x = x))

/-- 1-morphisms with the same edges and ends are adjoint alike. -/
theorem nonempty_adjunction_of_edge_eq {a b a' b' : MarkedBicat (isMarked_pinned hr hc)}
    {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'} (ha : a.mark = a'.mark)
    (hb : b.mark = b'.mark) (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (adj : Nonempty (f ⊣ g)) : Nonempty (f' ⊣ g') := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨a'⟩ := a'; obtain ⟨b'⟩ := b'
  obtain rfl : a = a' := ha
  obtain rfl : b = b' := hb
  obtain rfl : f = f' := MarkedArr.ext' hf
  obtain rfl : g = g' := MarkedArr.ext' hg
  exact adj

/-- Adjunctions of the images of 1-morphisms of height zero along one side of a square out of the
constant rows are adjunctions along the other. -/
theorem nonempty_adjunction_of_pointArr {hV : ∀ a, IsSegalSpace (V.obj a)}
    {hV' : ∀ b, IsSegalSpace (V ⋙ (evaluation _ _).obj b)} (h : φ ≫ ψ = lowerMap W ≫ χ)
    {a b : MarkedBicat (isMarked_pinned hr hc)} (v : a ⟶ b) (v' : b ⟶ a)
    (adj :
      let F := pinnedMarkMap ψ hr' hc' hV hV'
      let w : (⟨mapPoint φ a.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶
          ⟨mapPoint φ b.mark⟩ := pointArr (hr := hr) (hc := hc) (hr' := hr') (hc' := hc') φ v
      let w' : (⟨mapPoint φ b.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶
          ⟨mapPoint φ a.mark⟩ := pointArr (hr := hr) (hc := hc) (hr' := hr') (hc' := hc') φ v'
      Nonempty (F.pseudofunctor.map w ⊣ F.pseudofunctor.map w')) :
    Nonempty ((pinnedMarkMap χ hr hc hV hV').pseudofunctor.map v ⊣
      (pinnedMarkMap χ hr hc hV hV').pseudofunctor.map v') :=
  nonempty_adjunction_of_edge_eq (hr := hV) (hc := hV') (mapPoint_of_lowerMap h a.mark)
    (mapPoint_of_lowerMap h b.mark)
    (mapPoint_pinnedMap_pointPin h v.edge) (mapPoint_pinnedMap_pointPin h v'.edge) adj

end Point

/-- The Segal condition in the first index passes along a levelwise weak equivalence. -/
theorem isSegalSpace_column_of_isWeakEquivalence
    {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
    (φ : Y ⟶ Y') (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
    (hφ : ∀ a b, HigherCat.IsWeakEquivalence ((φ.app a).app b)) {b : SimplexCategoryᵒᵖ}
    (h : IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) :
    IsSegalSpace (Y' ⋙ (evaluation _ _).obj b) :=
  (isSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerRight φ ((evaluation _ _).obj b))
    (fun _ ↦ hφ _ b) (fun _ ↦ hY _ b) (fun _ ↦ hY' _ b)).1 h

/-- 1-morphisms whose images along a levelwise weak equivalence are adjoint have adjoint images
along every map. -/
theorem nonempty_adjunction_of_weakEquivalence
    {X Y V : SimplicialObject (SimplicialObject SSet.{0})} {ψ : X ⟶ Y} {χ : X ⟶ V}
    (hψ : ∀ a b, HigherCat.IsWeakEquivalence ((ψ.app a).app b))
    {hX : ∀ a, IsSegalSpace (X.obj a)} {hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b)}
    {hY : ∀ a, IsSegalSpace (Y.obj a)} {hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {hV : ∀ a, IsSegalSpace (V.obj a)} {hV' : ∀ b, IsSegalSpace (V ⋙ (evaluation _ _).obj b)}
    {a b : MarkedBicat (isMarked_pinned hX hX')} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (pinnedMarkMap ψ hX hX' hY hY').pseudofunctor.map f ⊣
      (pinnedMarkMap ψ hX hX' hY hY').pseudofunctor.map g) :
    Nonempty ((pinnedMarkMap χ hX hX' hV hV').pseudofunctor.map f ⊣
      (pinnedMarkMap χ hX hX' hV hV').pseudofunctor.map g) := by
  have hff := CobordismGeneral.Values.full_faithful_pinnedMarkMap (hrows := hY) (hcols := hY')
    (hrows' := hX) (hcols' := hX') hψ
  have := (hff a a).1; have := (hff b b).1; have := (hff a b).2; have := (hff b a).2
  obtain ⟨adj', -⟩ := CobordismGeneral.Values.exists_adjunction_of_map _ adj
  exact ⟨Pseudofunctor.mapAdjunction _ adj'⟩

section Bicat

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The line of top cells is Segal in the chain length. -/
theorem isSegalSpace_topLine_row (r : ℕ) (m : SimplexCategoryᵒᵖ) :
    IsSegalSpace (lineCells (levels Z) (r : SegalGamma) 0 ⋙ (evaluation _ _).obj m) :=
  IsSegalSpace.of_iso (cellsLineRowIso (levels Z) r 0 m) (isSegalSpace_cells_levels hZ hZ' _)

/-- The line of top cells is Segal in the length of the grid. -/
theorem isSegalSpace_topLine_column (r : ℕ) (n : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((lineCells (levels Z) (r : SegalGamma) 0).obj n) :=
  (isCompleteSegalSpace_slice_levels hZ hZ' n r 0 (zeroIndex 2)).1

/-- The undercategories along the top line are Segal in the chain length. -/
theorem isSegalSpace_underLine_row (r : ℕ) (m : SimplexCategoryᵒᵖ) :
    IsSegalSpace (lineCells (underLevels Z) (r : SegalGamma) 0 ⋙ (evaluation _ _).obj m) :=
  isSegalSpace_column_of_isWeakEquivalence _ (kanComplex_topLevels hZ hZ' r)
    (kanComplex_topUnder hZ hZ' r) (isWeakEquivalence_toUnder_top hZ hZ' r)
    (isSegalSpace_topLine_row hZ hZ' r m)

/-- The undercategories along the top line are Segal in the length of the grid. -/
theorem isSegalSpace_underLine_column (r : ℕ) (n : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((lineCells (underLevels Z) (r : SegalGamma) 0).obj n) :=
  (isSegalSpace_iff_of_isWeakEquivalence
    ((lineMap (toUnder Z) (r : SegalGamma) 0).app n)
    (fun _ ↦ isWeakEquivalence_toUnder_top hZ hZ' r n _)
    (fun _ ↦ kanComplex_topLevels hZ hZ' r n _) (fun _ ↦ kanComplex_topUnder hZ hZ' r n _)).1
      (isSegalSpace_topLine_column hZ hZ' r n)

/-- The undercategory parts of the line of top cells, on marks. -/
abbrev underMarkMap (r : ℕ) :=
  pinnedMarkMap (lineMap (toUnder Z) (r : SegalGamma) 0)
    (isSegalSpace_topLine_column hZ hZ' r) (isSegalSpace_topLine_row hZ hZ' r)
    (isSegalSpace_underLine_column hZ hZ' r) (isSegalSpace_underLine_row hZ hZ' r)

variable {r : ℕ}
  {hr : ∀ a, IsSegalSpace ((((familyObj (levels Z)).obj (r : SegalGamma)).cells 1).obj a)}
  {hc : ∀ b, IsSegalSpace (((familyObj (levels Z)).obj (r : SegalGamma)).cells 1 ⋙
    (evaluation _ _).obj b)}

/-- **The line of top cells.** 1-morphisms whose undercategory parts are adjoint are adjoint in
the total spaces. -/
theorem exists_adjunction_topTotal_of_toUnder
    {a b : MarkedBicat (isMarked_pinned (isSegalSpace_topLine_column hZ hZ' r)
      (isSegalSpace_topLine_row hZ hZ' r))} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (underMarkMap hZ hZ' r).pseudofunctor.map f ⊣
      (underMarkMap hZ hZ' r).pseudofunctor.map g) :
    let F := pinnedMarkMap (topTotal (levels Z) r) (isSegalSpace_topLine_column hZ hZ' r)
      (isSegalSpace_topLine_row hZ hZ' r) hr hc
    Nonempty (F.pseudofunctor.map f ⊣ F.pseudofunctor.map g) :=
  nonempty_adjunction_of_weakEquivalence (isWeakEquivalence_toUnder_top hZ hZ' r) adj

/-- A 1-morphism of the strict line at the point, in the line of top cells. -/
abbrev topArr {a b : MarkedBicat (isMarked_pinned (isSegalSpace_levelsLine_column hZ hZ' r)
    (isSegalSpace_levelsLine_row hZ hZ' r))} (v : a ⟶ b) :=
  pointArr (hr := isSegalSpace_levelsLine_column hZ hZ' r)
    (hc := isSegalSpace_levelsLine_row hZ hZ' r) (hr' := isSegalSpace_topLine_column hZ hZ' r)
    (hc' := isSegalSpace_topLine_row hZ hZ' r) (pointToTop (levels Z) r) v

/-- **The strict line at the point.** Two 1-morphisms of the strict line, pinned in any way, are
adjoint in the total spaces as soon as their undercategory parts in the line of top cells are. -/
theorem exists_adjunction_strictTotal_of_toUnder
    {a m : MarkedBicat (isMarked_pinned (isSegalSpace_levelsLine_column hZ hZ' r)
      (isSegalSpace_levelsLine_row hZ hZ' r))} (v₀ : a ⟶ m) (v : m ⟶ a)
    (adj : (underMarkMap hZ hZ' r).pseudofunctor.map (topArr hZ hZ' v₀) ⊣
      (underMarkMap hZ hZ' r).pseudofunctor.map (topArr hZ hZ' v)) :
    let S := pinnedMarkMap (strictTotal (levels Z) r) (isSegalSpace_levelsLine_column hZ hZ' r)
      (isSegalSpace_levelsLine_row hZ hZ' r) hr hc
    Nonempty (S.pseudofunctor.map v₀ ⊣ S.pseudofunctor.map v) :=
  nonempty_adjunction_of_pointArr (pointToTop_topTotal (levels Z) r) v₀ v
    (exists_adjunction_topTotal_of_toUnder hZ hZ' adj)

end Bicat

end FusionFieldTheory.CosliceTwo
