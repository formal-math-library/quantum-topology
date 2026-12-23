import Canon.CobordismProgram.Retract.Proofs.Double.StandardCells
import Canon.CobordismProgram.Retract.Proofs.Formal.Rows
import Canon.CobordismProgram.Retract.Proofs.Formal.Sides

/-!
# From the double of the half-interval to the crossing

Four wall cells connect the double of the half-interval with the crossing: a cylinder that moves
the minimum of `t₀ = y² + 1/2` to `y = -1`, below a new first interval; a triangle that puts the
interval `[0, 1/4]` between the minimum and the wall; the two strands `y < -1` and `-1 < y` over
its last edge; and a cylinder from the second strand to the crossing.  Their faces which are to
be collapsed lie on the negative side.

## Main results

* `CobordismProgram.Retract.exists_doubleCells`: the four cells.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local

namespace CobordismProgram.Retract

open Fold

noncomputable section

variable {n r r' l : ℕ} {a b : SimplexCategory}

/-- The index map of a map of the entries in the first direction. -/
abbrev rowEdge (n r : ℕ) (g : a ⟶ b) : rowIndex n r b ⟶ rowIndex n r a :=
  vertexIndex r ((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map g))

/-- The index map of a map of labels. -/
abbrev rowLabel (n : ℕ) (f : @Quiver.Hom SegalGamma _ r r') (a : SimplexCategory) :
    rowIndex n r a ⟶ rowIndex n r' a :=
  (f, 𝟙 _)

/-- Intervals in the first direction and unit intervals in the others. -/
def rowBox (n : ℕ) (J : IntSimplex a.len l) :
    ∀ i : Fin (n + 1), IntSimplex (((consFunctor n).obj (a, zeroIndex n)) i).len l :=
  Fin.cases J fun _ => IntSimplex.unitFamily 0 l

/-- A change of the parameter changes the first intervals. -/
theorem rowBox_spatial {l' : ℕ} (J : IntSimplex a.len l) (f : Fin (l' + 1) → Fin (l + 1)) :
    (fun i => (rowBox n J i).spatial f) = rowBox n (J.spatial f) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- An edge selects first intervals. -/
theorem rowBox_reindex (J : IntSimplex b.len l) (g : a ⟶ b) :
    (fun i => (rowBox n J i).reindex
      (((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map g)) i).toOrderHom) =
      rowBox n (J.reindex g.toOrderHom) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- A point of the box lies between the first and the last interval. -/
theorem mem_range_of_mem_rowBox {J : IntSimplex a.len l}
    {q : (Fin (n + 1) → ℝ) × ExtSimplex l} (hq : q ∈ boxFamily (rowBox n J)) :
    J.a 0 q.2 < q.1 0 ∧ q.1 0 < J.b (Fin.last _) q.2 :=
  hq 0

/-- An edge acts on tuples by selecting intervals. -/
theorem wallDiagram_map_rowEdge (g : a ⟶ b) {L : SimplexCategoryᵒᵖ}
    (p : ((wallDiagram n).obj (rowIndex n r b)).obj L) :
    ((wallDiagram n).map (rowEdge n r g)).app L p = StableWallTuple.reindex
      (fun i => (((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map g)) i)
        |>.toOrderHom) p := by
  have h : StableWallTuple.gamma id p = p := Subtype.ext (StableStrTuple.gamma_id p.1)
  conv_rhs => rw [← h]
  rfl

/-- A map of labels acts on tuples by unions. -/
theorem wallDiagram_map_rowLabel (f : @Quiver.Hom SegalGamma _ r r') {L : SimplexCategoryᵒᵖ}
    (p : ((wallDiagram n).obj (rowIndex n r a)).obj L) :
    ((wallDiagram n).map (rowLabel n f a)).app L p = StableWallTuple.gamma f.hom.toFun p := by
  have h : ∀ q : StableWallTuple n (n + 1) r' (fun i =>
      (((consFunctor n).obj (a, zeroIndex n)) i).len) L.unop.len,
      StableWallTuple.reindex (fun _ => OrderHom.id) q = q := fun q =>
    Subtype.ext (StableStrTuple.reindex_id q.1)
  exact h _

/-- Tuples with the same intervals and graphs are equal. -/
theorem wallTuple_ext {k : Fin (n + 1) → ℕ} {p q : StableWallTuple n (n + 1) r k l}
    (hI : p.1.1.1 = q.1.1.1) (hG : ∀ β, p.1.1.2 β = q.1.1.2 β) : p = q :=
  Subtype.ext (Subtype.ext (Prod.ext hI (funext hG)))

/-- The intervals `[0, 1/4]` and `[3/4, 1]`. -/
def outerPair (l : ℕ) : IntSimplex 1 l :=
  IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The intervals `[-2, -3/2]` and `[3/4, 1]`. -/
def lowPair (l : ℕ) : IntSimplex 1 l :=
  IntSimplex.constPair l (-2) (-3 / 2) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The intervals `[-2, -3/2]`, `[0, 1/4]` and `[3/4, 1]`. -/
def lowTriple (l : ℕ) : IntSimplex 2 l where
  a j _ := ![-2, 0, 3 / 4] j
  b j _ := ![-3 / 2, 1 / 4, 1] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by fin_cases j <;> norm_num
  a_mono i j h _ := by fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | norm_num
  b_mono i j h _ := by fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | norm_num

/-- The time of an edge. -/
def edgeTime : Fin 2 → ℝ := ![0, 1]

/-- The intervals of the first cylinder. -/
def sweepPair : IntSimplex 1 1 := IntSimplex.conv edgeTime (outerPair 1) (lowPair 1)

/-- The first cylinder is a cell. -/
theorem isCell_moving_sweep (n : ℕ) :
    IsCell (rowBox n (a := ⦋1⦌) sweepPair) edgeTime moving Set.univ where
  isOpen := isOpen_univ
  mem_of_mem_closure _ _ _ _ _ := trivial
  isBounded := ⟨4, fun s y _ _ h => by
    have h' : moving.toFun (ExtSimplex.stepTime edgeTime s) y <
        (1 - ExtSimplex.stepTime edgeTime s) * 1 + ExtSimplex.stepTime edgeTime s * 1 := h
    have h0 : 0 ≤ ExtSimplex.stepTime edgeTime s := Real.smoothTransition.nonneg _
    have h1 : ExtSimplex.stepTime edgeTime s ≤ 1 := Real.smoothTransition.le_one _
    generalize ExtSimplex.stepTime edgeTime s = τ at h' h0 h1
    rw [moving_toFun] at h'
    rw [abs_le]
    constructor <;> by_contra! hy <;> nlinarith [mul_nonneg h0 (sq_nonneg y)]⟩
  slope_ne_zero j s y _ ha hb hz := by
    change Fin 2 at j
    have h0 : 0 ≤ ExtSimplex.stepTime edgeTime s := Real.smoothTransition.nonneg _
    have h1 : ExtSimplex.stepTime edgeTime s ≤ 1 := Real.smoothTransition.le_one _
    fin_cases j
    · have hb' : moving.toFun (ExtSimplex.stepTime edgeTime s) y ≤
          (1 - ExtSimplex.stepTime edgeTime s) * (1 / 4) +
            ExtSimplex.stepTime edgeTime s * (-3 / 2) := hb
      generalize ExtSimplex.stepTime edgeTime s = τ at hb' h0 h1 hz
      rw [moving_slope] at hz
      rw [moving_toFun] at hb'
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    · have ha' : (1 - ExtSimplex.stepTime edgeTime s) * (3 / 4) +
          ExtSimplex.stepTime edgeTime s * (3 / 4) ≤
            moving.toFun (ExtSimplex.stepTime edgeTime s) y := ha
      generalize ExtSimplex.stepTime edgeTime s = τ at ha' h0 h1 hz
      rw [moving_slope] at hz
      rw [moving_toFun] at ha'
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 h0]
  wall j s _ ha := by
    change Fin 2 at j
    have h0 : 0 ≤ ExtSimplex.stepTime edgeTime s := Real.smoothTransition.nonneg _
    fin_cases j
    · show (1 - ExtSimplex.stepTime edgeTime s) * (1 / 4) +
        ExtSimplex.stepTime edgeTime s * (-3 / 2) < moving.toFun _ 0
      rw [moving_toFun]
      nlinarith
    · have ha' : (1 - ExtSimplex.stepTime edgeTime s) * (3 / 4) +
          ExtSimplex.stepTime edgeTime s * (3 / 4) ≤
            moving.toFun (ExtSimplex.stepTime edgeTime s) 0 := ha
      rw [moving_toFun] at ha'
      nlinarith

/-- The triangle is a cell. -/
theorem isCell_moving_triple (n : ℕ) :
    IsCell (rowBox n (a := ⦋2⦌) (lowTriple 0)) (fun _ => 1) moving Set.univ where
  isOpen := isOpen_univ
  mem_of_mem_closure _ _ _ _ _ := trivial
  isBounded := ⟨4, fun s y _ _ h => by
    have h' : moving.toFun (ExtSimplex.stepTime (fun _ => 1) s) y < 1 := h
    rw [ExtSimplex.stepTime_one, moving_toFun] at h'
    rw [abs_le]
    constructor <;> nlinarith⟩
  slope_ne_zero j s y _ ha hb hz := by
    change Fin 3 at j
    rw [ExtSimplex.stepTime_one, moving_slope] at hz
    rw [ExtSimplex.stepTime_one, moving_toFun] at ha hb
    obtain rfl : y = -1 := by linarith
    fin_cases j
    · change (1 + 1 / 2) * (-1 : ℝ) ^ 2 + 3 * 1 * -1 + 1 / 2 ≤ -3 / 2 at hb
      linarith
    · change (0 : ℝ) ≤ (1 + 1 / 2) * (-1 : ℝ) ^ 2 + 3 * 1 * -1 + 1 / 2 at ha
      linarith
    · change (3 / 4 : ℝ) ≤ (1 + 1 / 2) * (-1 : ℝ) ^ 2 + 3 * 1 * -1 + 1 / 2 at ha
      linarith
  wall j s _ ha := by
    change Fin 3 at j
    rw [ExtSimplex.stepTime_one, moving_toFun] at ha ⊢
    fin_cases j
    · show (-3 / 2 : ℝ) < _
      linarith
    · show (1 / 4 : ℝ) < _
      linarith
    · change (3 / 4 : ℝ) ≤ _ at ha
      linarith

/-- The two strands of the triangle. -/
def strand (β : Fin 2) : Set ℝ := ![Set.Iio (-1), Set.Ioi (-1)] β

/-- The strands are cells. -/
theorem isCell_strand (n : ℕ) (β : Fin 2) :
    IsCell (rowBox n (a := ⦋1⦌) (outerPair 0)) (fun _ => 1) moving (strand β) where
  isOpen := by
    fin_cases β
    · exact isOpen_Iio
    · exact isOpen_Ioi
  mem_of_mem_closure s y hy ha _ := by
    have ha' : (0 : ℝ) < moving.toFun (ExtSimplex.stepTime (fun _ => 1) s) y := ha
    rw [ExtSimplex.stepTime_one, moving_toFun] at ha'
    have hne : y ≠ -1 := by rintro rfl; norm_num at ha'
    fin_cases β
    · exact lt_of_le_of_ne ((closure_Iio (-1 : ℝ)).le hy) hne
    · exact lt_of_le_of_ne ((closure_Ioi (-1 : ℝ)).le hy) (Ne.symm hne)
  isBounded := ⟨4, fun s y _ _ h => by
    have h' : moving.toFun (ExtSimplex.stepTime (fun _ => 1) s) y < 1 := h
    rw [ExtSimplex.stepTime_one, moving_toFun] at h'
    rw [abs_le]
    constructor <;> nlinarith⟩
  slope_ne_zero j s y hy _ _ hz := by
    rw [ExtSimplex.stepTime_one, moving_slope] at hz
    obtain rfl : y = -1 := by linarith
    fin_cases β <;> simp [strand] at hy
  wall j s _ ha := by
    change Fin 2 at j
    rw [ExtSimplex.stepTime_one, moving_toFun] at ha ⊢
    fin_cases j
    · show (1 / 4 : ℝ) < _
      linarith
    · change (3 / 4 : ℝ) ≤ _ at ha
      linarith

/-- The last cylinder is a cell. -/
theorem isCell_straight (n : ℕ) :
    IsCell (rowBox n (a := ⦋1⦌) (outerPair 1)) edgeTime straight (Set.Ioi (-1)) where
  isOpen := isOpen_Ioi
  mem_of_mem_closure s y hy ha _ := by
    have hy' : -1 ≤ y := (closure_Ioi (-1 : ℝ)).le hy
    refine lt_of_le_of_ne hy' fun e => ?_
    have ha' : (0 : ℝ) < straight.toFun (ExtSimplex.stepTime edgeTime s) y := ha
    have h0 : 0 ≤ ExtSimplex.stepTime edgeTime s := Real.smoothTransition.nonneg _
    have h1 : ExtSimplex.stepTime edgeTime s ≤ 1 := Real.smoothTransition.le_one _
    rw [straight_toFun, ← e] at ha'
    nlinarith
  isBounded := ⟨3, fun s y hy _ h => by
    have h' : straight.toFun (ExtSimplex.stepTime edgeTime s) y < 1 := h
    have hy' : -1 < y := hy
    have h0 : 0 ≤ ExtSimplex.stepTime edgeTime s := Real.smoothTransition.nonneg _
    have h1 : ExtSimplex.stepTime edgeTime s ≤ 1 := Real.smoothTransition.le_one _
    rw [straight_toFun] at h'
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    by_contra! hy₃
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ y - 3 by linarith)]⟩
  slope_ne_zero j s y hy _ _ hz := by
    have hy' : -1 < y := hy
    have h0 : 0 ≤ ExtSimplex.stepTime edgeTime s := Real.smoothTransition.nonneg _
    have h1 : ExtSimplex.stepTime edgeTime s ≤ 1 := Real.smoothTransition.le_one _
    rw [straight_slope] at hz
    generalize ExtSimplex.stepTime edgeTime s = τ at hz h0 h1
    rcases h1.lt_or_eq with h | h
    · nlinarith [mul_pos (sub_pos.2 h) (show (0 : ℝ) < 3 * y + 3 by linarith)]
    · subst h
      norm_num at hz
  wall j s _ ha := by
    change Fin 2 at j
    rw [straight_toFun] at ha ⊢
    fin_cases j
    · show (1 / 4 : ℝ) < _
      linarith
    · change (3 / 4 : ℝ) ≤ _ at ha
      linarith

/-- The first cylinder. -/
def sweepCell (n : ℕ) : ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌ :=
  cellTuple (rowBox n (a := ⦋1⦌) sweepPair) edgeTime moving (fun _ : Fin 1 => Set.univ)
    (fun _ => isCell_moving_sweep n) Subsingleton.pairwise

/-- The triangle. -/
def triangleCell (n : ℕ) : ((wallDiagram n).obj (rowIndex n 1 ⦋2⦌)) _⦋0⦌ :=
  cellTuple (rowBox n (a := ⦋2⦌) (lowTriple 0)) (fun _ => 1) moving (fun _ : Fin 1 => Set.univ)
    (fun _ => isCell_moving_triple n) Subsingleton.pairwise

/-- The strands are disjoint. -/
theorem pairwise_disjoint_strand : Pairwise (Function.onFun Disjoint strand) := by
  intro β β' hne
  fin_cases β <;> fin_cases β' <;>
    first
      | exact absurd rfl hne
      | exact Set.Iio_disjoint_Ioi_of_le le_rfl
      | exact (Set.Iio_disjoint_Ioi_of_le le_rfl).symm

/-- The two strands. -/
def strandCell (n : ℕ) : ((wallDiagram n).obj (rowIndex n 2 ⦋1⦌)) _⦋0⦌ :=
  cellTuple (rowBox n (a := ⦋1⦌) (outerPair 0)) (fun _ => 1) moving strand (isCell_strand n)
    pairwise_disjoint_strand

/-- The last cylinder. -/
def straightCell (n : ℕ) : ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌ :=
  cellTuple (rowBox n (a := ⦋1⦌) (outerPair 1)) edgeTime straight (fun _ : Fin 1 => Set.Ioi (-1))
    (fun _ => isCell_straight n) Subsingleton.pairwise

/-- A restriction of a cell is a cell. -/
theorem cellGraph_inter_rowBox {k : SimplexCategory} {J : IntSimplex b.len l}
    {w : Fin (l + 1) → ℝ} {P : Profile} {V : Set ℝ} (g : k ⟶ b) :
    cellGraph (rowBox n J) w P V ∩ {z | z.1.1.2 ∈ boxFamily fun i => (rowBox n J i).reindex
      (((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map g)) i).toOrderHom} =
      cellGraph (rowBox n (J.reindex g.toOrderHom)) w P V := by
  rw [← rowBox_reindex]
  exact cellGraph_inter_box (boxFamily_reindex_subset _ _)

/-- A part of a cell below the wall value is on the negative side. -/
theorem neg_of_mem_cellGraph_moving {k : Fin (n + 1) → ℕ} {I : ∀ i, IntSimplex (k i) l}
    {w : Fin (l + 1) → ℝ} {V : Set ℝ} {z : FrGraph n (n + 1) l}
    (hz : z ∈ cellGraph I w moving V)
    (hb : (I 0).b (Fin.last (k 0)) z.1.1.2.2 ≤ 1 / 4) : z.1.1.1 0 < 0 := by
  obtain ⟨-, h₂, -, h₄, -⟩ := hz
  have h0 : 0 ≤ ExtSimplex.stepTime w z.1.1.2.2 := Real.smoothTransition.nonneg _
  have := (h₂ 0).2
  rw [moving_toFun] at h₄
  by_contra! hy
  nlinarith [mul_nonneg h0 (sq_nonneg (z.1.1.1 0)), mul_nonneg h0 hy]

/-- A part of the last cylinder below the wall value is on the negative side. -/
theorem neg_of_mem_cellGraph_straight {k : Fin (n + 1) → ℕ} {I : ∀ i, IntSimplex (k i) l}
    {w : Fin (l + 1) → ℝ} {V : Set ℝ} {z : FrGraph n (n + 1) l}
    (hz : z ∈ cellGraph I w straight V)
    (hb : (I 0).b (Fin.last (k 0)) z.1.1.2.2 ≤ 1 / 4) : z.1.1.1 0 < 0 := by
  obtain ⟨-, h₂, -, h₄, -⟩ := hz
  have h0 : 0 ≤ ExtSimplex.stepTime w z.1.1.2.2 := Real.smoothTransition.nonneg _
  have h1 : ExtSimplex.stepTime w z.1.1.2.2 ≤ 1 := Real.smoothTransition.le_one _
  have := (h₂ 0).2
  rw [straight_toFun] at h₄
  by_contra! hy
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (z.1.1.1 0)), mul_nonneg h0 hy,
    mul_nonneg (sub_nonneg.2 h1) hy]

/-- The vertices of a sweep. -/
theorem sweepPair_spatial :
    sweepPair.spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom = outerPair 0 ∧
      sweepPair.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom = lowPair 0 := by
  constructor
  · rw [sweepPair, IntSimplex.conv_spatial, IntSimplex.conv_eq_left]
    · rfl
    · intro j
      fin_cases j
      rfl
  · rw [sweepPair, IntSimplex.conv_spatial, IntSimplex.conv_eq_right]
    · rfl
    · intro j
      fin_cases j
      rfl

/-- The times at the vertices. -/
theorem edgeTime_vertex :
    edgeTime ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom = (fun _ => 0) ∧
      edgeTime ∘ (SimplexCategory.δ (0 : Fin 2)).toOrderHom = fun _ => 1 := by
  constructor <;> (funext j; fin_cases j; rfl)

/-- The start of the first cylinder is the double of the half-interval. -/
theorem sweepCell_start :
    ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (1 : Fin 2)).op (sweepCell n) =
      ((Functor.uncurry.map (double n (n + 1))).app (rowIndex n 1 ⦋1⦌)).app (op ⦋0⦌)
        (halfInterval n) := by
  refine wallTuple_ext ?_ fun β => ?_
  · show (fun i => (rowBox n (a := ⦋1⦌) sweepPair i).spatial _) = _
    rw [rowBox_spatial]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sweepPair_spatial.1
    · rfl
  · show GraphInf.map _ ⁻¹' cellGraph (rowBox n (a := ⦋1⦌) sweepPair) edgeTime moving Set.univ =
      doubleGraph ((StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
        (rowBox n (a := ⦋1⦌) (outerPair 0)) (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
        ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
          (halfIntervalFrame n).repr.symm.toLinearEquiv)).graphInf ∩ GraphInf.halfSpace _ _ _ _)
    rw [doubleGraph_inter_halfSpace, graphInf_graphBox_eq_cellGraph _ _ (fun i => ?_),
      doubleGraph_cellGraph, cellGraph_preimage_map, rowBox_spatial]
    · congr 1
      · exact congrArg (rowBox n (a := ⦋1⦌)) sweepPair_spatial.1
      · exact edgeTime_vertex.1
    · show (halfIntervalFrame n).repr.symm (EuclideanSpace.single (finRotate (n + 1) i) 1) = _
      rw [OrthonormalBasis.repr_symm_single, halfIntervalFrame, OrthonormalBasis.reindex_apply,
        Equiv.symm_apply_apply, EuclideanSpace.basisFun_apply]

/-- The end of the first cylinder is the long edge of the triangle. -/
theorem sweepCell_finish :
    ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 2)).op (sweepCell n) =
      ((wallDiagram n).map (rowEdge n 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌)
        (triangleCell n) := by
  rw [wallDiagram_map_rowEdge]
  have hJ : lowPair 0 = (lowTriple 0).reindex (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
    IntSimplex.ext (funext fun j => funext fun s => by fin_cases j <;> rfl)
      (funext fun j => funext fun s => by fin_cases j <;> rfl)
  have hI : (fun i => (rowBox n (a := ⦋1⦌) sweepPair i).spatial
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = fun i => (rowBox n (a := ⦋2⦌) (lowTriple 0) i
        |>.reindex (((consFunctor n).map ((Prod.sectL SimplexCategory (zeroIndex n)).map
          (SimplexCategory.δ (1 : Fin 3)))) i).toOrderHom) := by
    rw [rowBox_spatial, rowBox_reindex, sweepPair_spatial.2, hJ]
  refine wallTuple_ext hI fun β => ?_
  refine (cellGraph_preimage_map _).trans (Eq.trans ?_ (cellGraph_inter_rowBox _).symm)
  exact congrArg₂ (fun I w => cellGraph I w moving Set.univ) (hI.trans (rowBox_reindex _ _))
    edgeTime_vertex.2

/-- The union of the strands is the last edge of the triangle. -/
theorem strandCell_union :
    ((wallDiagram n).map (rowLabel n (SegalGamma.ofFun (m' := 1) ![1, 1]) ⦋1⦌)).app (op ⦋0⦌)
        (strandCell n) =
      ((wallDiagram n).map (rowEdge n 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌)
        (triangleCell n) := by
  rw [wallDiagram_map_rowEdge, wallDiagram_map_rowLabel]
  have hJ : outerPair 0 = (lowTriple 0).reindex (SimplexCategory.δ (0 : Fin 3)).toOrderHom :=
    IntSimplex.ext (funext fun j => funext fun s => by fin_cases j <;> rfl)
      (funext fun j => funext fun s => by fin_cases j <;> rfl)
  refine wallTuple_ext ?_ fun β => ?_
  · show rowBox n (a := ⦋1⦌) (outerPair 0) = _
    rw [hJ, ← rowBox_reindex]
    rfl
  · show (⋃ γ : Fin 2, ⋃ (_ : _ = β.succ),
      cellGraph (rowBox n (a := ⦋1⦌) (outerPair 0)) (fun _ => 1) moving (strand γ)) =
        cellGraph (rowBox n (a := ⦋2⦌) (lowTriple 0)) (fun _ => 1) moving Set.univ ∩ _
    refine Eq.trans ?_ ((cellGraph_inter_rowBox _).trans
      (congrArg (fun J => cellGraph (rowBox n J) _ moving Set.univ) hJ.symm)).symm
    refine (iUnion_cellGraph {γ : Fin 2 | _ = β.succ} strand).trans
      (cellGraph_congr fun q hq y => ⟨?_, fun _ _ => rfl⟩)
    refine ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have hy : y ≠ -1 := by
      rintro rfl
      have h' := (mem_range_of_mem_rowBox hq).1
      rw [h.2, ExtSimplex.stepTime_one, moving_toFun] at h'
      simp [outerPair] at h'
      norm_num at h'
    refine Set.mem_iUnion₂.2 ?_
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact ⟨0, by fin_cases β; rfl, hy⟩
    · exact ⟨1, by fin_cases β; rfl, hy⟩

/-- The start of the last cylinder is the second strand. -/
theorem straightCell_start :
    ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (1 : Fin 2)).op
        (straightCell n) =
      ((wallDiagram n).map (rowLabel n (SegalGamma.segalMorphism 2 1) ⦋1⦌)).app (op ⦋0⦌)
        (strandCell n) := by
  rw [wallDiagram_map_rowLabel]
  refine wallTuple_ext ?_ fun β => ?_
  · show (fun i => (rowBox n (a := ⦋1⦌) (outerPair 1) i).spatial _) = rowBox n (outerPair 0)
    rw [rowBox_spatial]
    rfl
  · show GraphInf.map _ ⁻¹'
      cellGraph (rowBox n (a := ⦋1⦌) (outerPair 1)) edgeTime straight (Set.Ioi (-1)) =
        ⋃ γ : Fin 2, ⋃ (_ : _ = β.succ),
          cellGraph (rowBox n (a := ⦋1⦌) (outerPair 0)) (fun _ => 1) moving (strand γ)
    refine (cellGraph_preimage_map _).trans ((congrArg₂ (fun I w => cellGraph I w straight _)
      (rowBox_spatial _ _) edgeTime_vertex.1).trans ?_)
    refine Eq.trans ?_ (iUnion_cellGraph {γ : Fin 2 | _ = β.succ} strand).symm
    refine cellGraph_congr fun q _ y => ⟨?_, fun _ _ => ?_⟩
    · rw [show (⋃ γ ∈ {γ : Fin 2 | (SegalGamma.segalMorphism 2 1).hom.toFun γ.succ = β.succ},
          strand γ) = Set.Ioi (-1) by
        ext u
        fin_cases β
        simp [Fin.exists_fin_two, strand, SegalGamma.segalMorphism]]
      simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, straight_toFun, moving_toFun]
      constructor <;> rintro ⟨hy, h⟩ <;> exact ⟨hy, h.trans (by ring)⟩
    · simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, straight_slope, moving_slope]
      ring

/-- The end of the last cylinder is the crossing. -/
theorem straightCell_finish :
    ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 2)).op
        (straightCell n) = PBordFrWallGamma.crossing n := by
  refine wallTuple_ext ?_ fun β => ?_
  · show (fun i => (rowBox n (a := ⦋1⦌) (outerPair 1) i).spatial _) = _
    rw [rowBox_spatial]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  · show GraphInf.map _ ⁻¹'
      cellGraph (rowBox n (a := ⦋1⦌) (outerPair 1)) edgeTime straight (Set.Ioi (-1)) =
        (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))
          (rowBox n (a := ⦋1⦌) (outerPair 0)) (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit
          (crossingFrame n)).graphInf
    refine (cellGraph_preimage_map _).trans ((congrArg₂ (fun I w => cellGraph I w straight _)
      (rowBox_spatial _ _) edgeTime_vertex.2).trans
      (Eq.trans ?_ (graphInf_graphBox_eq_cellGraph _ _ (fun i => ?_)).symm))
    · refine cellGraph_congr fun q hq y => ⟨⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩,
        fun _ _ => rfl⟩
      have h' := (mem_range_of_mem_rowBox hq).1
      rw [h.2, ExtSimplex.stepTime_one, straight_toFun] at h'
      have h'' : (0 : ℝ) < (1 - 1) * (3 / 2 * y ^ 2 + 3 * y + 1 / 2) + 1 * (y + 1 / 2) := h'
      show -1 < y
      linarith
    · refine PiLp.ext fun j => ?_
      show (Pi.single (finRotate (n + 1) i) 1 : Fin (n + 1) → ℝ) (finRotate (n + 1) j) =
        EuclideanSpace.single i (1 : ℝ) j
      simp [Pi.single_apply, PiLp.single_apply]

/-- **The double of the half-interval and the crossing are connected by wall cells.** -/
theorem exists_doubleCells (n : ℕ) :
    ∃ (g₁ : ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌)
      (s₂ : ((wallDiagram n).obj (rowIndex n 1 ⦋2⦌)) _⦋0⦌)
      (t₂ : ((wallDiagram n).obj (rowIndex n 2 ⦋1⦌)) _⦋0⦌)
      (g₂ : ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)) _⦋1⦌),
      ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (1 : Fin 2)).op g₁ =
        ((Functor.uncurry.map (double n (n + 1))).app (rowIndex n 1 ⦋1⦌)).app (op ⦋0⦌)
          (halfInterval n) ∧
      ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 2)).op g₁ =
        ((wallDiagram n).map (rowEdge n 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌) s₂ ∧
      (minusSub n).Mem (((wallDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋1⦌) g₁) ∧
      (minusSub n).Mem
        (((wallDiagram n).map (rowEdge n 1 (SimplexCategory.δ (2 : Fin 3)))).app (op ⦋0⦌) s₂) ∧
      (minusSub n).Mem (((wallDiagram n).map
        (rowLabel n (SegalGamma.segalMorphism 2 0) ⦋1⦌)).app (op ⦋0⦌) t₂) ∧
      ((wallDiagram n).map (rowLabel n (SegalGamma.ofFun (m' := 1) ![1, 1]) ⦋1⦌)).app (op ⦋0⦌)
          t₂ =
        ((wallDiagram n).map (rowEdge n 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) s₂ ∧
      (minusSub n).Mem (((wallDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌)
        (((wallDiagram n).map (rowLabel n (SegalGamma.segalMorphism 2 1) ⦋1⦌)).app (op ⦋0⦌) t₂)) ∧
      ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (1 : Fin 2)).op g₂ =
        ((wallDiagram n).map (rowLabel n (SegalGamma.segalMorphism 2 1) ⦋1⦌)).app (op ⦋0⦌) t₂ ∧
      ((wallDiagram n).obj (rowIndex n 1 ⦋1⦌)).map (SimplexCategory.δ (0 : Fin 2)).op g₂ =
        PBordFrWallGamma.crossing n ∧
      (minusSub n).Mem (((wallDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋1⦌) g₂) := by
  refine ⟨sweepCell n, triangleCell n, strandCell n, straightCell n, sweepCell_start,
    sweepCell_finish, ?_, ?_, ?_, strandCell_union, ?_, straightCell_start, straightCell_finish,
    ?_⟩
  all_goals
    rw [mem_minusSub_iff]
    try rw [wallDiagram_map_rowEdge]
    try rw [wallDiagram_map_rowLabel]
  · rintro β z ⟨hz, hB⟩
    refine neg_of_mem_cellGraph_moving (I := rowBox n (a := ⦋0⦌)
      (sweepPair.reindex sourceEnd.toOrderHom))
        ((Set.ext_iff.1 (cellGraph_inter_rowBox _) z).1 ⟨hz, hB⟩) ?_
    show (1 - ExtSimplex.stepTime edgeTime z.1.1.2.2) * (1 / 4) +
      ExtSimplex.stepTime edgeTime z.1.1.2.2 * (-3 / 2) ≤ 1 / 4
    have : 0 ≤ ExtSimplex.stepTime edgeTime z.1.1.2.2 := Real.smoothTransition.nonneg _
    linarith
  · rintro β z ⟨hz, hB⟩
    exact neg_of_mem_cellGraph_moving (I := rowBox n (a := ⦋1⦌)
      ((lowTriple 0).reindex (SimplexCategory.δ (2 : Fin 3)).toOrderHom))
      ((Set.ext_iff.1 (cellGraph_inter_rowBox _) z).1 ⟨hz, hB⟩) le_rfl
  · intro β z hz
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨hγ₀, hz'⟩ := Set.mem_iUnion.1 hγ
    fin_cases γ
    · have hy : z.1.1.1 0 < -1 := hz'.2.2.1
      linarith
    · fin_cases β
      simp [SegalGamma.segalMorphism] at hγ₀
  · rintro β z ⟨hz, hB⟩
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hγ
    change z ∈ cellGraph (rowBox n (a := ⦋1⦌) (outerPair 0)) (fun _ => 1) moving (strand γ) at hz'
    exact neg_of_mem_cellGraph_moving (I := rowBox n (a := ⦋0⦌)
      ((outerPair 0).reindex sourceEnd.toOrderHom))
        ((Set.ext_iff.1 (cellGraph_inter_rowBox _) z).1 ⟨hz', hB⟩) le_rfl
  · rintro β z ⟨hz, hB⟩
    exact neg_of_mem_cellGraph_straight (I := rowBox n (a := ⦋0⦌)
      ((outerPair 1).reindex sourceEnd.toOrderHom))
        ((Set.ext_iff.1 (cellGraph_inter_rowBox _) z).1 ⟨hz, hB⟩) le_rfl

end

end CobordismProgram.Retract
