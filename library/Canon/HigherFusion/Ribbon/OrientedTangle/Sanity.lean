import Canon.HigherFusion.Ribbon.Category
import Canon.HigherFusion.Ribbon.FullTurn
import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Moves
import Canon.Lemmas.HigherFusion.Ribbon.OrientedTangleSegal
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Cup

/-!
# Tests of oriented framed tangles

The generating point is the vertical line through the origin of the gap square with the projection
to the horizontal coordinates as trivialisation; exchanging the two coordinates gives the point
with the other orientation.  The trivialisations kill exactly a line at every point.  Pulling back
along the full turn rotates a trivialisation counterclockwise: a quarter of the way round, the
first row has become the second coordinate.  Without a horizontal gap there are only empty
tangles, and between two intervals of heights there is the straight strand.  In each direction two
families with a common end glue to exactly one family.  The tubes of operators of cells act on
tangles by the simplicial operators of the space of tangles.  Every cell with one gap, whatever its
intervals, is related to the cell of one point by a framed picture.  The cup, a parabola with a
normal frame, is a tangle that turns back: it runs from the empty tangle to two points with opposite
orientations.
-/

namespace HigherFusion.OrientedTangle.Sanity

open scoped Matrix Real ContDiff

open Real (cos sin)

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

/-- The middle of the strand of the generating point. -/
def middle : Total 0 3 0 :=
  (0, ![0, 0, -2], ExtSimplex.vertex 0)

/-- The projection to the horizontal coordinates. -/
def horizontal : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun b : Fin 2 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b.castSucc

/-- The middle of the strand is a point of the generating tangle. -/
theorem middle_mem : middle ∈ (OrientedTangSimplex.point 0).M := by
  refine ⟨rfl, fun b => ?_, fun i => ?_⟩
  · fin_cases b <;> simp [middle]
  · change 4 * (((0 : Fin (pointCell.len i + 1)) : ℕ) : ℝ) - 3 < middle.2.1 i ∧
      middle.2.1 i < 4 * (((Fin.last (pointCell.len i) : Fin _) : ℕ) : ℝ) - 1
    rw [Fin.val_zero, Fin.val_last, show pointCell.len = ![1, 1, 0] from rfl]
    fin_cases i <;> norm_num [middle]

/-- The strand is vertical: off the origin of the plane there are no points. -/
theorem off_axis_notMem (x : Total 0 3 0) (h : x.2.1 0 ≠ 0) :
    x ∉ (OrientedTangSimplex.point 0).M :=
  fun hx => h (hx.2.1 0)

/-- At the middle the trivialisation of the generating point reads off the horizontal
coordinates. -/
theorem point_normal (v : Fin 3 → ℝ) (b : Fin 2) :
    (OrientedTangSimplex.point 0).normal middle v b = v b.castSucc :=
  congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L v b)
    (Set.indicator_of_mem (s := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len 0).M) middle_mem
      fun _ => horizontal)

/-- The generating point points upwards: the lifts of the two coordinates followed by the upward
vector are a positive basis, and the upward vector is tangent to the strand. -/
theorem point_orientation :
    0 < (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det ∧
      (OrientedTangSimplex.point 0).normal middle ![1, 0, 0] = ![1, 0] ∧
      (OrientedTangSimplex.point 0).normal middle ![0, 1, 0] = ![0, 1] ∧
      ((0, ![0, 0, 1], 0) : Ambient 0 3 0) ∈
        tangentSpace (Total.toAmbient '' (OrientedTangSimplex.point 0).M) middle.toAmbient := by
  refine ⟨by simp [Matrix.det_fin_three], funext fun b => ?_, funext fun b => ?_,
    ((OrientedTangSimplex.point 0).normal_eq_zero_iff _ middle_mem _).1 (funext fun b => ?_)⟩ <;>
  · rw [point_normal]
    fin_cases b <;> rfl

/-- A horizontal vector is not tangent to the generating point. -/
theorem horizontal_not_tangent :
    ((0, ![1, 0, 0], 0) : Ambient 0 3 0) ∉
      tangentSpace (Total.toAmbient '' (OrientedTangSimplex.point 0).M) middle.toAmbient := by
  intro h
  have := congrFun (((OrientedTangSimplex.point 0).normal_eq_zero_iff _ middle_mem _).2 h) 0
  rw [point_normal] at this
  simp at this

/-- The kernel of a trivialisation is a line. -/
theorem finrank_ker_normal {k : Fin 3 → ℕ} {l : ℕ} (σ : OrientedTangSimplex k l)
    (x : Total 0 3 l) (hx : x ∈ σ.M) :
    Module.finrank ℝ (σ.normal x).toLinearMap.ker = 1 := by
  have h := (σ.normal x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (σ.surjective_normal x hx)] at h
  simp at h
  omega

/-- No family has a trivialisation that is zero at one of its points. -/
theorem normal_ne_zero {k : Fin 3 → ℕ} {l : ℕ} (σ : OrientedTangSimplex k l)
    (x : Total 0 3 l) (hx : x ∈ σ.M) : σ.normal x ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := σ.surjective_normal x hx ![1, 0]
  rw [h] at hv
  simpa using congrFun hv 0

/-- The same strand with the other orientation: the two coordinates are exchanged. -/
def negativePoint : OrientedTangSimplex pointCell.len 0 where
  toPBordSimplex := (OrientedTangSimplex.point 0).toPBordSimplex
  normal := (OrientedTangSimplex.point 0).M.indicator fun _ =>
    ContinuousLinearMap.pi fun b : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (b.rev.castSucc)
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := continuousOn_const.congr fun _ hx => Set.indicator_of_mem hx _
  surjective_normal x hx w := by
    rw [Set.indicator_of_mem hx]
    exact ⟨![w 1, w 0, 0], funext fun b => by fin_cases b <;> rfl⟩
  normal_eq_zero_iff x hx v := by
    rw [Set.indicator_of_mem hx, ← (OrientedTangSimplex.point 0).normal_eq_zero_iff x hx v]
    have e : (OrientedTangSimplex.point 0).normal x = horizontal :=
      Set.indicator_of_mem (s := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len 0).M) hx
        fun _ => horizontal
    rw [e]
    simp [funext_iff, Fin.forall_fin_two, horizontal, and_comm]

/-- The two orientations give two different tangles on the same curve. -/
theorem negativePoint_ne_point :
    negativePoint.M = (OrientedTangSimplex.point 0).M ∧
      negativePoint ≠ OrientedTangSimplex.point 0 := by
  refine ⟨rfl, fun h => ?_⟩
  have e : negativePoint.normal middle ![1, 0, 0] 0 = 0 := by
    simp [negativePoint, Set.indicator_of_mem middle_mem]
  rw [h, point_normal] at e
  simp at e

/-- The intervals of the cell of the generator: `[-3, -1]` and `[1, 3]` in the two horizontal
directions and `[-3, -1]` alone for the heights. -/
theorem pointCell_values (s : ExtSimplex pointCell.dim) :
    pointCell.dim = 0 ∧ pointCell.len = ![1, 1, 0] ∧
      (∀ i, (pointCell.I i).a 0 s = -3 ∧ (pointCell.I i).b 0 s = -1) ∧
      ((pointCell.I 0).a (Fin.last _) s = 1 ∧ (pointCell.I 0).b (Fin.last _) s = 3) := by
  refine ⟨rfl, rfl, fun i => ?_, ?_⟩
  · change 4 * (((0 : Fin (pointCell.len i + 1)) : ℕ) : ℝ) - 3 = -3 ∧
      4 * (((0 : Fin (pointCell.len i + 1)) : ℕ) : ℝ) - 1 = -1
    norm_num [Fin.val_zero]
  · change 4 * (((Fin.last (pointCell.len 0) : Fin _) : ℕ) : ℝ) - 3 = 1 ∧
      4 * (((Fin.last (pointCell.len 0) : Fin _) : ℕ) : ℝ) - 1 = 3
    rw [Fin.val_last, show pointCell.len 0 = 1 from rfl]
    norm_num

/-- The gap of the cell of the generator has room for a strand over the origin. -/
theorem middle_mem_tubeSpace : (middle.2 : SpacePoint pointCell.dim) ∈ pointCell.tubeSpace :=
  (mem_tubeSpace_squareCell (l := 0)).2
    ⟨by simp [middle], by simp [middle], by simp [middle]; norm_num⟩

/-- The level `(1, 1, 0)` of the tangles contains the generating point, with its intervals. -/
theorem orientedTang_point :
    ∃ σ : (OrientedTang.obj (op fun i => ⦋pointCell.len i⦌)) _⦋0⦌,
      (σ : OrientedTangSimplex pointCell.len 0).M = (OrientedTangSimplex.point 0).M ∧
        (σ : OrientedTangSimplex pointCell.len 0).normal middle ≠ 0 :=
  ⟨OrientedTangSimplex.point 0, rfl, normal_ne_zero _ middle middle_mem⟩

/-- The cell on which twists are read is the cell of the generator. -/
theorem squareCell_zero_eq_pointCell : squareCell 0 = pointCell :=
  rfl

/-- The cell of the generator leaves no room for composing: every height in its box lies in the
one interval. -/
theorem pointCell_inSlab {x : SpacePoint pointCell.dim} (hx : x ∈ boxFamily pointCell.I) :
    pointCell.InSlab 2 x :=
  ⟨0, (hx 2).1.le, (hx 2).2.le.trans_eq (congrArg (fun j => (pointCell.I 2).b j x.2)
    (Fin.ext (show ((Fin.last (pointCell.len 2) : Fin _) : ℕ) = 0 from rfl)))⟩

/-- Every trivialisation on the curve of the generating point kills exactly the vertical
vectors. -/
theorem normal_eq_zero_iff_vertical (σ : OrientedTangSimplex pointCell.len 0)
    (h : σ.M = (OrientedTangSimplex.point 0).M) (v : Fin 3 → ℝ) :
    σ.normal middle v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [σ.normal_eq_zero_iff middle (h ▸ middle_mem), h,
    ← (OrientedTangSimplex.point 0).normal_eq_zero_iff middle middle_mem, funext_iff,
    Fin.forall_fin_two, point_normal, point_normal]
  rfl

/-- Where a horizontal direction has no gap there are only empty tangles, so these levels are
those of a delooping. -/
theorem eq_empty_of_no_gap {k : Fin 3 → ℕ} {l : ℕ} (σ : OrientedTangSimplex k l) {i : Fin 3}
    (hi : i ≠ 2) (hk : k i = 0) : σ.M = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx => by
    have hb := σ.subset_box x hx i
    exact not_mem_slab_of_ne_two σ.toPBordSimplex hi hx 0
      ⟨hb.1.le, hb.2.le.trans_eq (congrArg (fun j => (σ.I i).b j x.2.2)
        (Fin.ext (by simpa using hk)))⟩

/-- The cell with the gaps of the cell of the generator and the two intervals `[-3, -5/2]` and
`[-3/2, -1]` of heights. -/
def stackedCell : Cell :=
  ⟨0, fun _ => 1, fun i =>
    { a := fun j _ => ![4, 4, 3 / 2] i * ((j : ℕ) : ℝ) - 3
      b := fun j _ => ![4, 4, 3 / 2] i * ((j : ℕ) : ℝ) - 3 + ![2, 2, 1 / 2] i
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by fin_cases i <;> norm_num
      a_mono := fun _ _ h _ => by fin_cases i <;> norm_num <;> exact_mod_cast h
      b_mono := fun _ _ h _ => by fin_cases i <;> norm_num <;> exact_mod_cast h },
    fun i j j' h s => by
      have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
      dsimp only
      fin_cases i <;> norm_num <;> linarith⟩

/-- The strand of the generator between the two intervals of heights. -/
theorem exists_strand :
    ∃ σ : OrientedTangSimplex stackedCell.len 0,
      (∀ s, (σ.I 2).b 0 s < (σ.I 2).a 1 s) ∧
      (∀ h : ℝ, h ∈ Set.Ioo (-3 : ℝ) (-1) →
        ((0, ![0, 0, h], ExtSimplex.vertex 0) : Total 0 3 0) ∈ σ.M) ∧
      ∀ v b, σ.normal middle v b = v b.castSucc := by
  have hbox : ∀ x : SpacePoint stackedCell.dim, x ∈ boxFamily stackedCell.I →
      ((x.1, ExtSimplex.map OrderHom.id x.2) : SpacePoint pointCell.dim) ∈
        boxFamily pointCell.I := fun x hx i => by
    have h := hx i
    change ![4, 4, 3 / 2] i * ((0 : ℕ) : ℝ) - 3 < x.1 i ∧
      x.1 i < ![4, 4, 3 / 2] i * ((1 : ℕ) : ℝ) - 3 + ![2, 2, 1 / 2] i at h
    change 4 * ((0 : ℕ) : ℝ) - 3 < x.1 i ∧
      x.1 i < 4 * ((pointCell.len i : ℕ) : ℝ) - 1
    rw [show pointCell.len = ![1, 1, 0] from rfl]
    fin_cases i <;> norm_num at h ⊢ <;> exact h
  have hslab : ∀ i x, stackedCell.InSlab i x →
      pointCell.InSlab i (x.1, ExtSimplex.map OrderHom.id x.2) := by
    rintro i x ⟨j, h⟩
    have hj : ((j : ℕ) : ℝ) = 0 ∨ ((j : ℕ) : ℝ) = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 j.2) with h | h <;> simp [h]
    change ![4, 4, 3 / 2] i * ((j : ℕ) : ℝ) - 3 ≤ x.1 i ∧
      x.1 i ≤ ![4, 4, 3 / 2] i * ((j : ℕ) : ℝ) - 3 + ![2, 2, 1 / 2] i at h
    obtain rfl | hi := eq_or_ne i 2
    · refine ⟨0, ?_⟩
      change 4 * ((0 : ℕ) : ℝ) - 3 ≤ x.1 2 ∧ x.1 2 ≤ 4 * ((0 : ℕ) : ℝ) - 1
      simp only [Matrix.cons_val] at h
      rcases hj with hj | hj <;> rw [hj] at h <;> norm_num at h ⊢ <;> constructor <;> linarith
    · refine ⟨⟨j, ?_⟩, ?_⟩
      · change (j : ℕ) < ![1, 1, 0] i + 1
        fin_cases i <;> simp at hi ⊢ <;> exact Nat.lt_succ_iff.1 j.2
      change 4 * ((j : ℕ) : ℝ) - 3 ≤ x.1 i ∧ x.1 i ≤ 4 * ((j : ℕ) : ℝ) - 1
      fin_cases i <;> simp at hi h ⊢ <;> rcases hj with hj | hj <;> rw [hj] at h ⊢ <;>
        constructor <;> linarith
  let f : TubeMap stackedCell pointCell :=
    TubeMap.inclusion stackedCell pointCell OrderHom.id hbox hslab
  let σ : OrientedTangSimplex stackedCell.len 0 :=
    OrientedTangSimplex.pullback f OrderHom.id (OrientedTangSimplex.point 0)
      (OrientedTang.onCells.point.2.1 0 _ OrderHom.id)
  have hover : ∀ h : ℝ, TubeMap.over (J := stackedCell) OrderHom.id
      ((0, ![0, 0, h], ExtSimplex.vertex 0) : Total 0 3 0) =
        (![0, 0, h], ExtSimplex.vertex 0) :=
    fun h => Prod.ext rfl (extSimplex_zero_subsingleton _ _)
  have hU : ∀ h : ℝ, h ∈ Set.Ioo (-3 : ℝ) (-1) →
      ((![0, 0, h], ExtSimplex.vertex 0) : SpacePoint stackedCell.dim) ∈ f.U := fun h hh => by
    refine ⟨fun i => ?_, ?_⟩
    · change ![4, 4, 3 / 2] i * ((0 : ℕ) : ℝ) - 3 < ![0, 0, h] i ∧
        ![0, 0, h] i < ![4, 4, 3 / 2] i * ((1 : ℕ) : ℝ) - 3 + ![2, 2, 1 / 2] i
      fin_cases i <;> norm_num
      exact hh
    · exact Eq.subst (motive := fun t => ((![0, 0, h], t) : SpacePoint 0) ∈ pointCell.tubeSpace)
        (extSimplex_zero_subsingleton (ExtSimplex.vertex 0) _)
        ((mem_tubeSpace_squareCell (l := 0)).2 ⟨by simp, by simp, by simpa using hh⟩)
  have hM : ∀ h : ℝ, h ∈ Set.Ioo (-3 : ℝ) (-1) →
      ((0, ![0, 0, h], ExtSimplex.vertex 0) : Total 0 3 0) ∈
        (OrientedTangSimplex.point 0).M := fun h hh => by
    refine ⟨rfl, fun b => ?_, fun i => ?_⟩
    · fin_cases b <;> simp
    · change 4 * ((0 : ℕ) : ℝ) - 3 < ![0, 0, h] i ∧
        ![0, 0, h] i < 4 * ((pointCell.len i : ℕ) : ℝ) - 1
      rw [show pointCell.len = ![1, 1, 0] from rfl]
      fin_cases i <;> norm_num
      exact hh
  have himage : ∀ h : ℝ, h ∈ Set.Ioo (-3 : ℝ) (-1) →
      TubeMap.imagePoint f OrderHom.id ((0, ![0, 0, h], ExtSimplex.vertex 0) : Total 0 3 0) =
        (0, ![0, 0, h], ExtSimplex.vertex 0) := fun h hh => by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change f.ψ (TubeMap.over OrderHom.id _) = _
    rw [hover]
    exact Set.indicator_of_mem (hU h hh) _
  have hmem : ∀ h : ℝ, h ∈ Set.Ioo (-3 : ℝ) (-1) →
      ((0, ![0, 0, h], ExtSimplex.vertex 0) : Total 0 3 0) ∈
        f.preimage OrderHom.id (OrientedTangSimplex.point 0).M := fun h hh =>
    ⟨(hover h).symm ▸ hU h hh, (himage h hh).symm ▸ hM h hh⟩
  have h2 : (-2 : ℝ) ∈ Set.Ioo (-3 : ℝ) (-1) := by norm_num
  refine ⟨σ, fun s => ?_, hmem, fun v b => ?_⟩
  · change ![(4 : ℝ), 4, 3 / 2] 2 * ((0 : ℕ) : ℝ) - 3 + ![(2 : ℝ), 2, 1 / 2] 2 <
      ![(4 : ℝ), 4, 3 / 2] 2 * ((1 : ℕ) : ℝ) - 3
    norm_num
    simp only [Matrix.cons_val]
    norm_num
  refine (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L v b)
    (OrientedTangSimplex.pullback_normal f OrderHom.id (OrientedTangSimplex.point 0)
      (OrientedTang.onCells.point.2.1 0 _ OrderHom.id) (hmem _ h2))).trans ?_
  rw [himage _ h2, hover]
  change (OrientedTangSimplex.point 0).normal middle
    (Matrix.toLin' (spaceJacobian f.ψ (![0, 0, -2], ExtSimplex.vertex 0)) v) b = _
  have hJ : spaceJacobian f.ψ (![0, 0, -2], ExtSimplex.vertex 0) = 1 :=
    TubeMap.spaceJacobian_indicator_fst f.isOpen (hU _ h2)
  rw [hJ, Matrix.toLin'_one, point_normal]
  rfl

/-- An operator of the levels keeps the points in the box of the selected intervals, with their
trivialisations. -/
theorem orientedTang_map {k k' : Fin 3 → SimplexCategory} (g : k' ⟶ k) (l : ℕ)
    (σ : OrientedTangSimplex (fun i => (k i).len) l) (x : Total 0 3 l) :
    let τ : OrientedTangSimplex (fun i => (k' i).len) l :=
      (OrientedTang.map g.op).app (op ⦋l⦌) σ
    (x ∈ τ.M → x ∈ σ.M ∧ τ.normal x = σ.normal x) ∧
      (∀ i j, (τ.I i).a j x.2.2 = (σ.I i).a ((g i).toOrderHom j) x.2.2) :=
  ⟨fun hx => ⟨hx.1, OrientedTangSimplex.reindex_normal _ σ hx⟩, fun _ _ => rfl⟩

/-- An operator of the levels loses nothing in the boxes of the selected intervals: the tangles
are exactly those parts of the family, with the same trivialisations. -/
theorem orientedTang_map_mem_iff {k k' : Fin 3 → SimplexCategory} (g : k' ⟶ k) (l : ℕ)
    (σ : OrientedTangSimplex (fun i => (k i).len) l) (x : Total 0 3 l) :
    let τ : OrientedTangSimplex (fun i => (k' i).len) l :=
      (OrientedTang.map g.op).app (op ⦋l⦌) σ
    x ∈ τ.M ↔ x ∈ σ.M ∧ x.2 ∈ boxFamily τ.I :=
  Iff.rfl

/-- Strict Segal conditions: in each direction two families, with `p + 1` and `q + 1` intervals,
that agree over the common interval are the parts of exactly one family, with tangle and
trivialisation. -/
theorem orientedTang_existsUnique_glue (i : Fin 3) (k : Fin 3 → SimplexCategory) (p q : ℕ)
    (L : SimplexCategoryᵒᵖ)
    (σ₁ : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).obj (op ⦋p⦌)).obj L)
    (σ₂ : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).obj (op ⦋q⦌)).obj L)
    (h : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op).app L σ₁ =
      ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
        (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op).app L σ₂) :
    ∃! σ : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).obj (op ⦋p + q⦌)).obj L,
      ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
          (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app L σ = σ₁ ∧
        ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
          (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app L σ = σ₂ :=
  existsUnique_orientedTang_slice_glue i k p q L σ₁ σ₂ h

/-- The height `h` on the strand of the generating point. -/
def atHeight (h : ℝ) : Total 0 3 0 :=
  (0, ![0, 0, h], ExtSimplex.vertex 0)

/-- The points of the strand between the two ends. -/
theorem atHeight_mem {h : ℝ} (hh : h ∈ Set.Ioo (-3 : ℝ) (-1)) :
    atHeight h ∈ (OrientedTangSimplex.point 0).M := by
  refine ⟨rfl, fun b => ?_, fun i => ?_⟩
  · fin_cases b <;> simp [atHeight]
  · change 4 * ((0 : ℕ) : ℝ) - 3 < ![0, 0, h] i ∧
      ![0, 0, h] i < 4 * ((pointCell.len i : ℕ) : ℝ) - 1
    rw [show pointCell.len = ![1, 1, 0] from rfl]
    fin_cases i <;> norm_num
    exact hh

/-- The determinant of a trivialisation on the two horizontal vectors. -/
def horizontalDet (L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : ℝ :=
  L ![1, 0, 0] 0 * L ![0, 1, 0] 1 - L ![1, 0, 0] 1 * L ![0, 1, 0] 0

/-- On the vertical strand every trivialisation is one of the horizontal plane. -/
private theorem horizontalDet_ne_zero {l : ℕ} (σ : OrientedTangSimplex pointCell.len l)
    (hM : σ.M = (OrientedTangSimplex.point l).M) {x : Total 0 3 l} (hx : x ∈ σ.M) :
    horizontalDet (σ.normal x) ≠ 0 := by
  intro hdet
  set L := σ.normal x with hL
  have hx' : x ∈ (OrientedTangSimplex.point l).M := hM ▸ hx
  have hup : L ![0, 0, 1] = 0 := (σ.normal_eq_zero_iff _ hx _).2 <| by
    rw [hM]
    refine ((OrientedTangSimplex.point l).normal_eq_zero_iff _ hx' _).1 ?_
    rw [show (OrientedTangSimplex.point l).normal x = horizontal from
      Set.indicator_of_mem (s := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len l).M)
        hx' fun _ => horizontal]
    exact funext fun b => by fin_cases b <;> rfl
  have hsplit : ∀ v : Fin 3 → ℝ, L v = v 0 • L ![1, 0, 0] + v 1 • L ![0, 1, 0] := fun v => by
    have e : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [e, map_add, map_add, map_smul, map_smul, map_smul, hup]
    simp
  obtain ⟨v, hv⟩ := σ.surjective_normal _ hx ![1, 0]
  obtain ⟨w, hw⟩ := σ.surjective_normal _ hx ![0, 1]
  rw [← hL, hsplit] at hv hw
  have e₁ := congrFun hv 0
  have e₂ := congrFun hv 1
  have e₃ := congrFun hw 0
  have e₄ := congrFun hw 1
  simp at e₁ e₂ e₃ e₄
  unfold horizontalDet at hdet
  have h01 : (0 : ℝ) = 1 := by
    linear_combination (-(v 0 * w 1 - v 1 * w 0)) * hdet + (w 0 * L ![1, 0, 0] 1 +
    w 1 * L ![0, 1, 0] 1) * e₁ + e₄ - (v 0 * L ![1, 0, 0] 1 + v 1 * L ![0, 1, 0] 1) * e₃
  exact zero_ne_one h01

/-- Along a path in the vertical strands of a family the trivialisation keeps its sign. -/
private theorem horizontalDet_pos_of_path {l : ℕ} (σ : OrientedTangSimplex pointCell.len l)
    (hM : σ.M = (OrientedTangSimplex.point l).M) {γ : ℝ → Total 0 3 l} (hγ : Continuous γ)
    {J : Set ℝ} (hJ : _root_.IsPreconnected J)
    (hmem : ∀ t ∈ J, γ t ∈ (OrientedTangSimplex.point l).M)
    {t u : ℝ} (ht : t ∈ J) (hu : u ∈ J) (h : 0 < horizontalDet (σ.normal (γ t))) :
    0 < horizontalDet (σ.normal (γ u)) := by
  rw [← hM] at hmem
  have hc : ContinuousOn (fun t => horizontalDet (σ.normal (γ t))) J := by
    have hn := σ.continuousOn_normal.comp hγ.continuousOn hmem
    have happ : ∀ v b, ContinuousOn (fun t => σ.normal (γ t) v b) J :=
      fun v b => (continuous_apply b).comp_continuousOn (hn.clm_apply continuousOn_const)
    exact ((happ _ _).mul (happ _ _)).sub ((happ _ _).mul (happ _ _))
  by_contra hle
  obtain ⟨r, hr, hr0⟩ := hJ.intermediate_value hu ht hc ⟨not_lt.1 hle, h.le⟩
  exact horizontalDet_ne_zero σ hM (hmem r hr) hr0

/-- A curve has one orientation along a strand: a trivialisation on the vertical strand that is
positive at one height is positive at every height. -/
theorem orientation_constant (σ : OrientedTangSimplex pointCell.len 0)
    (hM : σ.M = (OrientedTangSimplex.point 0).M) (h : 0 < horizontalDet (σ.normal (atHeight (-2))))
    (u : ℝ) (hu : u ∈ Set.Ioo (-3 : ℝ) (-1)) : 0 < horizontalDet (σ.normal (atHeight u)) :=
  horizontalDet_pos_of_path σ hM
    (continuous_const.prodMk ((continuous_pi fun i => by
      fin_cases i <;> first | exact continuous_const | exact continuous_id).prodMk
        continuous_const)) isPreconnected_Ioo (fun _ ht => atHeight_mem ht)
    (show (-2 : ℝ) ∈ Set.Ioo (-3 : ℝ) (-1) by norm_num) hu h

/-- A strand may turn: the generating point pulled back along the cup is the curve `x₁ = 0`,
`x₂ = -4 x₀²`, a tangle between two intervals of heights.  Its trivialisation is positive on the
horizontal vectors to the right of the highest point and negative to the left, so the strand runs
up on one side and down on the other, and at the highest point its tangent is horizontal. -/
theorem exists_turning_strand :
    ∃ σ : (OrientedTang.obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      let τ : OrientedTangSimplex (fun _ => 1) 0 := σ
      (∀ x : Total 0 3 0, x ∈ τ.M ↔
        x.2.1 2 ∈ Set.Ioo (-3 : ℝ) 3 ∧ x.2.1 1 = 0 ∧ x.2.1 2 = -(4 * x.2.1 0 ^ 2)) ∧
      (∀ x ∈ τ.M, horizontalDet (τ.normal x) = 20000 * x.2.1 0) ∧
      τ.normal (0, 0, ExtSimplex.vertex 0) ![1, 0, 0] = 0 := by
  let τ : OrientedTangSimplex cupCell.len 0 :=
    OrientedTangSimplex.pullback cupTube OrderHom.id (OrientedTangSimplex.point 0)
      (OrientedTang.onCells.point.2.1 0 _ OrderHom.id)
  have hover : ∀ x : Total 0 3 0, TubeMap.over (J := cupCell) OrderHom.id x = x.2 := fun x =>
    Prod.ext rfl (extSimplex_zero_subsingleton _ _)
  have himage : ∀ x : Total 0 3 0, x.2 ∈ cupSet →
      TubeMap.imagePoint cupTube OrderHom.id x = (0, cupMap x.2, x.2.2) := fun x hx => by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change cupTube.ψ (TubeMap.over OrderHom.id x) = _
    rw [hover]
    exact Set.indicator_of_mem hx _
  have hpoint : ∀ x : Total 0 3 0, x.2 ∈ cupSet →
      ((0, cupMap x.2, x.2.2) ∈ (OrientedTangSimplex.point 0).M ↔
        x.2.1 1 = 0 ∧ x.2.1 2 = -(4 * x.2.1 0 ^ 2)) := fun x hx => by
    constructor
    · rintro ⟨-, h, -⟩
      have h0 : 100 * (x.2.1 0 ^ 2 + x.2.1 2 / 4) = 0 := h 0
      have h1 : 100 * x.2.1 1 = 0 := h 1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨rfl, fun b => ?_, fun i => ?_⟩
      · fin_cases b
        · change 100 * (x.2.1 0 ^ 2 + x.2.1 2 / 4) = 0
          rw [h2]
          ring
        · change 100 * x.2.1 1 = 0
          rw [h1, mul_zero]
      · change 4 * ((0 : ℕ) : ℝ) - 3 < cupMap x.2 i ∧
          cupMap x.2 i < 4 * ((pointCell.len i : ℕ) : ℝ) - 1
        rw [show pointCell.len = ![1, 1, 0] from rfl]
        fin_cases i <;> simp [cupMap, h1, h2] <;> norm_num
        ring_nf
        norm_num
  have hM : ∀ x : Total 0 3 0, x ∈ τ.M ↔
      x.2.1 2 ∈ Set.Ioo (-3 : ℝ) 3 ∧ x.2.1 1 = 0 ∧ x.2.1 2 = -(4 * x.2.1 0 ^ 2) := fun x => by
    constructor
    · rintro ⟨hU', hx⟩
      have hU : x.2 ∈ cupSet := hover x ▸ hU'
      exact ⟨hU.1, (hpoint x hU).1 (himage x hU ▸ hx)⟩
    · rintro ⟨hz, h1, h2⟩
      have hU : x.2 ∈ cupSet := ⟨hz, by rw [h2]; ring_nf; norm_num, by rw [h1]; norm_num⟩
      exact ⟨(hover x).symm ▸ hU, (himage x hU).symm ▸ (hpoint x hU).2 ⟨h1, h2⟩⟩
  have hnormal : ∀ x ∈ τ.M, ∀ v : Fin 3 → ℝ,
      τ.normal x v = ![200 * x.2.1 0 * v 0 + 25 * v 2, 100 * v 1] := fun x hx v => by
    have hU : x.2 ∈ cupSet := hover x ▸ hx.1
    refine (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L v)
      (OrientedTangSimplex.pullback_normal cupTube OrderHom.id (OrientedTangSimplex.point 0)
        (OrientedTang.onCells.point.2.1 0 _ OrderHom.id) hx)).trans ?_
    have hJ : spaceJacobian cupTube.ψ (TubeMap.over (J := cupCell) OrderHom.id x) =
        cupFrame x.2 0 := by
      rw [hover]
      exact spaceJacobian_cup hU
    have hL : (OrientedTangSimplex.point 0).normal (0, cupMap x.2, x.2.2) = horizontal :=
      Set.indicator_of_mem (s := (OrientedTangSimplex.point 0).M) (himage x hU ▸ hx.2)
        fun _ => horizontal
    rw [himage x hU, hL, hJ]
    ext b
    change Matrix.toLin' (cupFrame x.2 0) v b.castSucc = _
    fin_cases b <;>
      simp [cupFrame, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨τ, hM, fun x hx => ?_, ?_⟩
  · simp only [horizontalDet]
    rw [hnormal x hx, hnormal x hx]
    simp
    ring
  · rw [hnormal _ ((hM _).2 ⟨by norm_num, rfl, by simp⟩)]
    simp

/-- An operator of the simplices pulls the families back. -/
theorem orientedTang_spatial {k : Fin 3 → SimplexCategory} {l m : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌)
    (σ : OrientedTangSimplex (fun i => (k i).len) l) (x : Total 0 3 m)
    (hx : Total.map f.toOrderHom x ∈ σ.M) :
    let τ : OrientedTangSimplex (fun i => (k i).len) m := (OrientedTang.obj (op k)).map f.op σ
    x ∈ τ.M ∧ τ.normal x = σ.normal (Total.map f.toOrderHom x) :=
  ⟨hx, OrientedTangSimplex.spatial_normal _ σ hx⟩

/-- The point of the diagram is, over every simplex of parameters, the vertical strand. -/
theorem diagram_point_eq :
    OrientedTang.onCells.point.1 0 OrderHom.id OrderHom.id = OrientedTangSimplex.point 0 :=
  rfl

/-- The reading of the point is the vertical strand. -/
theorem reading_point :
    (OrientedTang.onCells.reading fun i => ⦋pointCell.len i⦌).app (op ⦋0⦌)
        OrientedTang.onCells.point =
      OrientedTangSimplex.point 0 :=
  rfl

/-- A reading has the standard intervals. -/
theorem reading_intervals (k : Fin 3 → SimplexCategory) (n : ℕ)
    (σ : TangleFamily (Cell.standard fun i => (k i).len) n) (i : Fin 3) (s : ExtSimplex n) :
    let τ : OrientedTangSimplex (fun i => (k i).len) n :=
      (OrientedTang.onCells.reading k).app (op ⦋n⦌) σ
    (τ.I i).a 0 s = -3 := by
  intro τ
  have h : τ.I = _ := σ.2.1 n (OrderHom.const _ 0) OrderHom.id
  rw [h]
  change 4 * (((0 : Fin ((k i).len + 1)) : ℕ) : ℝ) - 3 = -3
  norm_num [Fin.val_zero]

/-- The quarter of the interval of parameters. -/
def quarter : ExtSimplex 1 :=
  ⟨![3 / 4, 1 / 4], by simp [Fin.sum_univ_two]; norm_num⟩

/-- The middle over the quarter. -/
def middleQuarter : Total 0 3 1 :=
  (0, ![0, 0, -2], quarter)

/-- The middle over the quarter lies in the strand region of the turned cell. -/
theorem middleQuarter_mem : (middleQuarter.2 : SpacePoint 1) ∈ (squareCell 1).tubeSpace :=
  mem_tubeSpace_squareCell.2
    ⟨by simp [middleQuarter], by simp [middleQuarter], by simp [middleQuarter]; norm_num⟩

/-- The centre line does not move under the full turn. -/
theorem fullTurnMap_middleQuarter : fullTurnMap middleQuarter.2 = ![0, 0, -2] := by
  rw [fullTurnMap_of_mem middleQuarter_mem]
  ext i
  fin_cases i <;> simp [middleQuarter, turnSquare, turnedPlane, squareToPlane, planeToSquare]

/-- The middle over a parameter of the interval. -/
def middleAt (s : ExtSimplex 1) : Total 0 3 1 :=
  (0, ![0, 0, -2], s)

/-- The middles of the strands of the constant family over the interval. -/
private theorem middleAt_mem (s : ExtSimplex 1) : middleAt s ∈ (OrientedTangSimplex.point 1).M := by
  refine ⟨rfl, fun b => ?_, fun i => ?_⟩
  · fin_cases b <;> simp [middleAt]
  · change 4 * (((0 : Fin (pointCell.len i + 1)) : ℕ) : ℝ) - 3 < (![0, 0, -2] : Fin 3 → ℝ) i ∧
      (![0, 0, -2] : Fin 3 → ℝ) i < 4 * (((Fin.last (pointCell.len i) : Fin _) : ℕ) : ℝ) - 1
    rw [Fin.val_zero, Fin.val_last, show pointCell.len = ![1, 1, 0] from rfl]
    fin_cases i <;> norm_num

/-- Families keep the orientation: a path of tangles on the vertical strand that starts with a
positive trivialisation ends with one, so no path on it joins the generating point to the same
strand with the other orientation. -/
theorem orientation_constant_path (σ : OrientedTangSimplex pointCell.len 1)
    (hM : σ.M = (OrientedTangSimplex.point 1).M)
    (h : 0 < horizontalDet (σ.normal (middleAt (ExtSimplex.vertex 0)))) :
    0 < horizontalDet (σ.normal (middleAt (ExtSimplex.vertex 1))) := by
  let γ : ℝ → ExtSimplex 1 := fun t => ⟨![1 - t, t], by simp [Fin.sum_univ_two]⟩
  have hγ : Continuous γ := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.sub continuous_id
    · exact continuous_id) _
  have h0 : γ 0 = ExtSimplex.vertex 0 := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [γ, ExtSimplex.vertex])
  have h1 : γ 1 = ExtSimplex.vertex 1 := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [γ, ExtSimplex.vertex])
  rw [← h0] at h
  rw [← h1]
  exact horizontalDet_pos_of_path σ hM (γ := fun t => middleAt (γ t))
    (continuous_const.prodMk (continuous_const.prodMk hγ)) isPreconnected_univ
    (fun _ _ => middleAt_mem _) (Set.mem_univ 0) (Set.mem_univ 1) h

/-- The generating point pulled back along the full turn, as a family over the interval. -/
def turned : OrientedTangSimplex (squareCell 1).len 1 :=
  ((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) OrientedTang.onCells.point).1 1 OrderHom.id
    (OrderHom.const (Fin 2) (0 : Fin 1))

/-- Pulling the generating point back along the full turn composes its trivialisation with the
rotation by the angle of the turn, at every parameter. -/
theorem turned_normal (s : ExtSimplex 1) (v : Fin 3 → ℝ) :
    middleAt s ∈ turned.M ∧ turned.normal (middleAt s) v =
      ![cos (turnAngle s) * v 0 - sin (turnAngle s) * v 1,
        sin (turnAngle s) * v 0 + cos (turnAngle s) * v 1] := by
  have hs : ((![0, 0, -2], s) : SpacePoint 1) ∈ (squareCell 1).tubeSpace :=
    mem_tubeSpace_squareCell.2 ⟨by simp, by simp, by simp; norm_num⟩
  have hover : TubeMap.over (J := squareCell 1) OrderHom.id (middleAt s) = (![0, 0, -2], s) :=
    Prod.ext rfl (ExtSimplex.map_id _)
  have himage : TubeMap.imagePoint fullTurn OrderHom.id (middleAt s) = middleAt s := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change fullTurn.ψ (TubeMap.over OrderHom.id (middleAt s)) = _
    rw [hover]
    change fullTurnMap (![0, 0, -2], s) = _
    rw [fullTurnMap_of_mem hs]
    ext i
    fin_cases i <;> simp [middleAt, turnSquare, turnedPlane, squareToPlane, planeToSquare]
  have hM : middleAt s ∈ (OrientedTangSimplex.point 1).M := middleAt_mem s
  have hx : middleAt s ∈ fullTurn.preimage OrderHom.id (OrientedTangSimplex.point 1).M := by
    refine ⟨?_, ?_⟩
    · rw [hover]
      exact hs
    · rw [himage]
      exact hM
  refine ⟨hx, ?_⟩
  refine (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L v)
    (OrientedTangSimplex.pullback_normal fullTurn OrderHom.id (OrientedTangSimplex.point 1)
      (OrientedTang.onCells.point.2.1 1 _ (OrderHom.const (Fin 2) (0 : Fin 1))) hx)).trans ?_
  rw [himage, hover]
  change (OrientedTangSimplex.point 1).normal (middleAt s)
    (Matrix.toLin' (spaceJacobian fullTurnMap (![0, 0, -2], s)) v) = _
  rw [show (OrientedTangSimplex.point 1).normal (middleAt s) = horizontal from
    Set.indicator_of_mem (s := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len 1).M) hM
      fun _ => horizontal]
  rw [spaceJacobian_fullTurnMap hs, turnMatrix_centre (by simp) (by simp)]
  ext b
  fin_cases b <;>
    simp [horizontal, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- Pulling the generating point back along the full turn rotates its trivialisation: a quarter
of the way round it reads `(v₁, -v₀)` on a vector `v`, the composite with the derivative, where
the untransported trivialisation would read `(v₀, v₁)`. -/
theorem fullTurn_pullback (v : Fin 3 → ℝ) :
    let σ : OrientedTangSimplex (squareCell 1).len 1 :=
      ((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) OrientedTang.onCells.point).1 1
        OrderHom.id (OrderHom.const (Fin 2) (0 : Fin 1))
    middleQuarter ∈ σ.M ∧ σ.normal middleQuarter v = ![v 1, -v 0] := by
  intro σ
  obtain ⟨hx, hn⟩ := turned_normal quarter v
  refine ⟨hx, hn.trans ?_⟩
  rw [show turnAngle quarter = -(π / 2) by simp [turnAngle, quarter]; ring]
  simp

/-- The full turn read as a path in the space of the generating point: over the interval of
simplices it runs once round the loop of rotated trivialisations. -/
def turningPoint : TangleFamily pointCell 1 :=
  let F : TangleFamily (squareCell 1) 0 :=
    (OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) OrientedTang.onCells.point
  ⟨fun p _ η => F.1 p η (OrderHom.const _ 0), fun p _ η => F.2.1 p η (OrderHom.const _ 0),
    fun p q α _ η => F.2.2 p q α η (OrderHom.const _ 0)⟩

/-- The diagram has paths that are not constant: the full turn at the generating point. -/
theorem exists_nonconstant_path :
    ∃ σ : (OrientedTang.onCells.obj (op pointCell)) _⦋1⦌,
      (OrientedTang.onCells.obj (op pointCell)).σ (0 : Fin 1)
        ((OrientedTang.onCells.obj (op pointCell)).δ (1 : Fin 2) σ) ≠ σ := by
  refine ⟨turningPoint, fun h => ?_⟩
  have h1 := congrArg (fun F : TangleFamily pointCell 1 =>
    (F.1 1 (OrderHom.const _ 0) OrderHom.id).normal (middleAt quarter) ![1, 0, 0]) h
  let c : Fin 2 →o Fin 2 :=
    (SimplexCategory.δ (1 : Fin 2)).toOrderHom.comp (SimplexCategory.σ (0 : Fin 1)).toOrderHom
  have hc : ((turningPoint.restrict c).1 1 (OrderHom.const _ 0) OrderHom.id) = turned.spatial c :=
    (((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) OrientedTang.onCells.point).2.2 1 1 c
      OrderHom.id (OrderHom.const _ 0)).symm
  change ((turningPoint.restrict c).1 1 (OrderHom.const _ 0) OrderHom.id).normal _ _ =
    turned.normal _ _ at h1
  have hm : Total.map c (middleAt quarter) = middleAt (ExtSimplex.vertex 0) := by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (funext fun i => ?_)))
    have hc0 : (c : Fin 2 → Fin 2) = fun _ => 0 := funext fun j => by
      fin_cases j <;> rfl
    change (ExtSimplex.map c quarter).1 i = (ExtSimplex.vertex (0 : Fin 2)).1 i
    rw [hc0]
    fin_cases i <;> simp [quarter, ExtSimplex.map, ExtSimplex.pushforward_apply, ExtSimplex.vertex,
      Fin.sum_univ_two]; norm_num
  rw [hc, OrientedTangSimplex.spatial_normal _ _ (hm ▸ (turned_normal _ 0).1), hm,
    (turned_normal _ _).2, (turned_normal _ _).2] at h1
  have := congrFun h1 0
  rw [show turnAngle quarter = -(π / 2) by simp [turnAngle, quarter]; ring] at this
  simp [turnAngle, ExtSimplex.vertex] at this

/-- A reading loses nothing: a simplex of the diagram at a standard cell is determined by its
tangles over the top simplex. -/
theorem reading_injective (k : Fin 3 → SimplexCategory) (n : ℕ) :
    Function.Injective ((OrientedTang.onCells.reading k).app (op ⦋n⦌)) := by
  intro (σ : TangleFamily (Cell.standard fun i => (k i).len) n)
    (τ : TangleFamily (Cell.standard fun i => (k i).len) n) h
  refine TangleFamily.ext' fun p θ η => ?_
  have key : ∀ F : TangleFamily (Cell.standard fun i => (k i).len) n,
      F.1 p θ η = (F.1 n (OrderHom.const _ 0) OrderHom.id).spatial η := fun F => by
    have hθ : θ = (OrderHom.const (Fin (n + 1)) (0 : Fin 1)).comp η :=
      OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _)
    rw [hθ]
    exact (F.2.2 n p η (OrderHom.const _ 0) OrderHom.id).symm
  rw [key σ, key τ]
  exact congrArg (OrientedTangSimplex.spatial η) h

/-- A reading is onto the simplices with standard intervals: each is the top tangle of the family
of its pullbacks. -/
theorem reading_surjective (k : Fin 3 → SimplexCategory) (n : ℕ)
    (σ : OrientedTangSimplex (fun i => (k i).len) n)
    (hσ : ∀ i, σ.I i = HigherTangle.standardIntervals _ n) :
    ∃ F : TangleFamily (Cell.standard fun i => (k i).len) n,
      (OrientedTang.onCells.reading k).app (op ⦋n⦌) F = σ := by
  refine ⟨⟨fun p _ η => σ.spatial η, fun p θ η => funext fun i => ?_,
    fun p q α θ η => (OrientedTangSimplex.spatial_comp α η σ).symm⟩,
    OrientedTangSimplex.spatial_id σ⟩
  exact congrArg (IntSimplex.spatial (η : Fin (p + 1) → Fin (n + 1))) (hσ i)

/-- The intervals of the cell of one point do not matter: every cell with its numbers of
intervals, at any places, has a framed picture into it whose tube is the whole strand region,
stretched onto the gap and the heights in the standard places. -/
theorem exists_picture_to_pointCell (J : Shape 0) :
    ∃ f : FramedPictureCell.mk J.cell ⟶ FramedPictureCell.mk pointCell,
      f.1.tube.U = J.cell.tubeSpace ∧
      ∀ x ∈ J.cell.tubeSpace, 2 * x.1 2 = J.bottom x.2 + J.top x.2 →
        (∀ i : Fin 2, 2 * x.1 i.castSucc = J.gapLo i x.2 + J.gapHi i x.2) →
          f.1.tube.ψ x = middle.2.1 := by
  let C : Shape 0 := ⟨fun _ => HigherTangle.standardIntervals _ 0, pointCell.2.2.2⟩
  have hb : C.bottom (ExtSimplex.vertex 0) = -3 ∧ C.top (ExtSimplex.vertex 0) = -1 := by
    constructor
    · change 4 * ((0 : ℕ) : ℝ) - 3 = -3
      norm_num
    · change 4 * ((0 : ℕ) : ℝ) - 1 = -1
      norm_num
  have hg : ∀ i, C.gapLo i (ExtSimplex.vertex 0) = -1 ∧ C.gapHi i (ExtSimplex.vertex 0) = 1 :=
    fun i => by
      constructor
      · change 4 * ((0 : ℕ) : ℝ) - 1 = -1
        norm_num
      · change 4 * (((Fin.last (squareLen i.castSucc) : Fin _) : ℕ) : ℝ) - 3 = 1
        fin_cases i <;> norm_num [squareLen]
  let M : Move J C :=
    { lo := J.gapLo
      hi := J.gapHi
      low := fun _ => -3
      high := fun _ => -1
      smooth_lo := fun i => (J.1 i.castSucc).smooth_b 0
      smooth_hi := fun i => (J.1 i.castSucc).smooth_a _
      smooth_low := ExtSimplex.isSmooth_const _
      smooth_high := ExtSimplex.isSmooth_const _
      gapLo_le := fun _ _ => le_rfl
      lo_lt_hi := J.gapLo_lt_gapHi
      le_gapHi := fun _ _ => le_rfl
      bottom_le := fun _ => hb.1.le
      low_le_high := fun _ => by norm_num
      high_le := fun _ => hb.2.ge
      bottom_lt_high := fun _ => by rw [hb.1]; norm_num
      low_lt_top := fun _ => by rw [hb.2]; norm_num }
  have hW : M.window = J.cell.tubeSpace := Set.ext fun x => (Shape.mem_tubeSpace J).symm
  refine ⟨M.picture, hW, fun x hx hz hh => (M.picture_ψ (hW.ge hx)).trans (funext fun i => ?_)⟩
  have hT := sub_pos.2 (J.bottom_lt_top x.2)
  induction i using Fin.lastCases with
  | last =>
    have e : middle.2.1 (Fin.last 2) = -2 := rfl
    rw [e, Move.affine, Fin.snoc_last]
    simp only [Move.heightScale, M]
    field_simp
    linarith
  | cast i =>
    have hG := sub_pos.2 (J.gapLo_lt_gapHi i x.2)
    have e : middle.2.1 i.castSucc = 0 := by fin_cases i <;> simp [middle]
    rw [e, Move.affine, Fin.snoc_castSucc]
    simp only [Move.scale, M, (hg i).1, (hg i).2]
    field_simp
    linarith [hh i]

/-- The tangles of the diagram at a cell lie in the part of its boxes left to strands: over each
parameter, in the open box and away from the intervals of the two horizontal directions. -/
theorem tangles_subset_tubeSpace {K : Cell} {n : ℕ} (F : TangleFamily K n) (p : ℕ)
    (θ : Fin (p + 1) →o Fin (K.dim + 1)) (η : Fin (p + 1) →o Fin (n + 1)) {x : Total 0 3 p}
    (hx : x ∈ (F.1 p θ η).M) :
    ((x.2.1, ExtSimplex.map θ x.2.2) : SpacePoint K.dim) ∈ K.tubeSpace :=
  TubeMap.mem_tubeSpace (f := TubeMap.id K) (θ := θ) (F.2.1 p θ η) hx

/-- The empty tangle over intervals whose last end moves along the interval of parameters. -/
def movingEmpty : OrientedTangSimplex (fun _ => 0) 1 where
  I _ :=
    { a := fun _ _ => -3
      b := fun _ s => (s.1 1) ^ 2
      smooth_a := fun _ => ⟨fun _ => -3, contDiff_const, fun _ => rfl⟩
      smooth_b := fun _ => ⟨fun x => (x 1) ^ 2, (contDiff_apply ℝ ℝ 1).pow 2, fun _ => rfl⟩
      lt := fun _ s => by nlinarith [sq_nonneg (s.1 1)]
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }
  M := ∅
  subset_box := fun _ h => h.elim
  isBounded := by simp
  isClosed := by simp
  proper := by simp
  submersion := fun _ h => h.elim
  cut_submersive := by simp
  normal := 0
  normal_eq_zero _ _ := rfl
  continuousOn_normal := continuousOn_empty _
  surjective_normal _ h := h.elim
  normal_eq_zero_iff _ h := h.elim

/-- The levels of the space of tangles are spaces, not sets: some path has two different ends. -/
theorem orientedTang_exists_path :
    ∃ σ : (OrientedTang.obj (op fun _ => ⦋0⦌)) _⦋1⦌,
      (OrientedTang.obj (op fun _ => ⦋0⦌)).δ (0 : Fin 2) σ ≠
        (OrientedTang.obj (op fun _ => ⦋0⦌)).δ (1 : Fin 2) σ := by
  refine ⟨movingEmpty, fun h => ?_⟩
  have h1 := congrArg (fun τ : OrientedTangSimplex (fun _ => 0) 0 =>
    (τ.I 0).b 0 (ExtSimplex.vertex 0)) h
  change (movingEmpty.I 0).b 0 (ExtSimplex.map _ _) = (movingEmpty.I 0).b 0 (ExtSimplex.map _ _)
    at h1
  simp [movingEmpty, ExtSimplex.map, ExtSimplex.vertex, ExtSimplex.pushforward_apply,
    SimplexCategory.δ] at h1

/-- At the ends of the interval the full turn returns the generating point. -/
theorem fullTurn_vertex (v : Fin 2) :
    (OrientedTang.onCells.map (squareVertexMap v).op).app (op ⦋0⦌)
      ((OrientedTang.onCells.map fullTurn.op).app (op ⦋0⦌) OrientedTang.onCells.point) =
        OrientedTang.onCells.point := by
  have h : OrientedTang.onCells.map fullTurn.op ≫ OrientedTang.onCells.map (squareVertexMap v).op =
      𝟙 (OrientedTang.onCells.obj (op pointCell)) := by
    rw [← OrientedTang.onCells.map_comp, ← op_comp, squareVertexMap_comp_fullTurn]
    exact OrientedTang.onCells.map_id _
  exact congrArg (fun F : OrientedTang.onCells.obj (op pointCell) ⟶
    OrientedTang.onCells.obj (op pointCell) => F.app (op ⦋0⦌) OrientedTang.onCells.point) h

/-- The diagram extends the simplicial operators of the space of tangles: the tube of an operator
of cells whose intervals are selected ones of the target acts as the selection of these intervals
does there, restricting the tangles to the smaller box with their trivialisations. -/
theorem operator_pullback {J K : BoxCell} (e : J ⟶ K) {n : ℕ}
    (h : ∀ i j s, (J.cell.I i).a j s = (K.cell.I i).a (e.1.2 i j) (ExtSimplex.map e.1.1 s) ∧
      (J.cell.I i).b j s = (K.cell.I i).b (e.1.2 i j) (ExtSimplex.map e.1.1 s))
    (σ : TangleFamily K.cell n) (p : ℕ) (θ : Fin (p + 1) →o Fin (J.cell.dim + 1))
    (η : Fin (p + 1) →o Fin (n + 1)) :
    (TangleFamily.pull (CellOperator.tube e) σ).1 p θ η =
      (σ.1 p (e.1.1.comp θ) η).reindex e.1.2 := by
  set τ := σ.1 p (e.1.1.comp θ) η
  have hτ : τ.I = fun i => (K.cell.I i).spatial (e.1.1.comp θ) := σ.2.1 _ _ _
  have hI : (fun i => (J.cell.I i).spatial θ) = fun i => (τ.I i).reindex (e.1.2 i) := by
    funext i
    rw [hτ]
    refine IntSimplex.ext ?_ ?_ <;> funext j s
    · exact ((h i j _).1).trans (congrArg _ (ExtSimplex.map_comp θ e.1.1 s).symm)
    · exact ((h i j _).2).trans (congrArg _ (ExtSimplex.map_comp θ e.1.1 s).symm)
  have himage : ∀ x, TubeMap.over θ x ∈ (CellOperator.tube e).U →
      TubeMap.imagePoint (CellOperator.tube e) θ x = x := fun x hx =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Set.indicator_of_mem hx _) rfl)
  have hM : (OrientedTangSimplex.pullback (CellOperator.tube e) θ τ hτ).M =
      (τ.reindex e.1.2).M := by
    ext x
    constructor
    · rintro ⟨hU, hx⟩
      rw [himage x hU] at hx
      refine ⟨hx, ?_⟩
      have := hU.1
      change x.2 ∈ boxFamily fun i => (τ.I i).reindex (e.1.2 i)
      rw [← hI]
      exact this
    · rintro ⟨hx, hb⟩
      change x.2 ∈ boxFamily fun i => (τ.I i).reindex (e.1.2 i) at hb
      rw [← hI] at hb
      have hU : TubeMap.over θ x ∈ (CellOperator.tube e).U := by
        refine ⟨hb, ?_⟩
        have := TubeMap.mem_tubeSpace (f := CellOperator.tube e) hτ hx
        rw [OrderHom.comp_coe, ExtSimplex.map_comp] at this
        exact this
      exact ⟨hU, (himage x hU).symm ▸ hx⟩
  change OrientedTangSimplex.pullback (CellOperator.tube e) θ τ hτ = _
  refine OrientedTangSimplex.ext_normal (PBordSimplex.ext hI hM) fun x hx => ?_
  have hx' : x ∈ TubeMap.preimage (CellOperator.tube e) θ τ.M := hx
  rw [OrientedTangSimplex.pullback_normal (CellOperator.tube e) θ τ hτ hx']
  have hJ : spaceJacobian (CellOperator.tube e).ψ (TubeMap.over θ x) = 1 :=
    TubeMap.spaceJacobian_indicator_fst (CellOperator.tube e).isOpen hx'.1
  rw [himage x hx'.1, hJ, Matrix.toLin'_one,
    OrientedTangSimplex.reindex_normal _ _ ((Set.ext_iff.1 hM x).1 hx)]
  exact ContinuousLinearMap.comp_id _

/-- Pulling back along the identity keeps the point. -/
theorem identity_pullback :
    (OrientedTang.onCells.map (𝟙 (op pointCell))).app (op ⦋0⦌) OrientedTang.onCells.point =
      OrientedTang.onCells.point := by
  rw [OrientedTang.onCells.map_id]
  rfl

/-! ### A tangle that turns back -/

/-- The equations of the parabola `h = 3 x²` in the plane `y = 0`. -/
def cupEquation (e : Ambient 0 3 0) : Fin 3 → ℝ :=
  ![e.2.1 1, e.2.1 2 - 3 * e.2.1 0 ^ 2, e.2.2 0 - 1]

/-- The equations of the parabola are smooth. -/
theorem contDiff_cupEquation : ContDiff ℝ ∞ cupEquation := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [cupEquation] <;> simp <;> fun_prop

/-- The derivative of the equations of the parabola. -/
theorem fderiv_cupEquation (x e : Ambient 0 3 0) : fderiv ℝ cupEquation x e =
    ![e.2.1 1, e.2.1 2 - 6 * x.2.1 0 * e.2.1 0, e.2.2 0] := by
  have h : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_cupEquation.differentiable (by simp) x) fun i => ?_
  fin_cases i
  · simpa [cupEquation] using h (x.2.1 1) (e.2.1 1)
  · have h' : HasDerivAt (fun s : ℝ => x.2.1 2 + s * e.2.1 2 - 3 * (x.2.1 0 + s * e.2.1 0) ^ 2)
        (e.2.1 2 - 6 * x.2.1 0 * e.2.1 0) 0 :=
      ((h _ _).sub (((h _ _).pow 2).const_mul 3)).congr_deriv (by norm_num; ring)
    simpa [cupEquation] using h'
  · simpa [cupEquation] using (h (x.2.2 0) (e.2.2 0)).sub_const 1

/-- The part of the parabola in the box `(-3, 3)³`. -/
def cupSet : Set (Total 0 3 0) :=
  {x | (x.2.1 1 = 0 ∧ x.2.1 2 = 3 * x.2.1 0 ^ 2) ∧
    x.2 ∈ boxFamily fun _ : Fin 3 => HigherTangle.standardIntervals 1 0}

/-- The box of the cup. -/
theorem mem_cupBox {q : (Fin 3 → ℝ) × ExtSimplex 0} :
    (q ∈ boxFamily fun _ : Fin 3 => HigherTangle.standardIntervals 1 0) ↔
      ∀ i, -3 < q.1 i ∧ q.1 i < 3 :=
  forall_congr' fun i => by
    change 4 * ((0 : ℕ) : ℝ) - 3 < q.1 i ∧ q.1 i < 4 * ((1 : ℕ) : ℝ) - 1 ↔ _
    norm_num

/-- At each of its points the parabola is cut out by its equations. -/
theorem isLocalEquation_cupSet {x : Total 0 3 0} (hx : x ∈ cupSet) :
    IsLocalEquation (Total.toAmbient '' cupSet) x.toAmbient cupEquation := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0
    fun _ : Fin 3 => HigherTangle.standardIntervals 1 0
  refine ⟨contDiff_cupEquation, fun y => ⟨(0, ![0, y 0, y 1], fun _ => y 2), ?_⟩, W, hW,
    (hWI x).2 hx.2, Set.ext fun e => ⟨?_, ?_⟩⟩
  · rw [fderiv_cupEquation]
    ext i
    fin_cases i <;> simp
  · rintro ⟨⟨y, hy, rfl⟩, he⟩
    refine ⟨funext fun i => ?_, he⟩
    have hs : y.2.2.1 0 = 1 := by simpa using y.2.2.2
    fin_cases i <;> simp [cupEquation, Total.toAmbient, hy.1.1, hy.1.2, hs]
  · rintro ⟨he, heW⟩
    have h : ∀ i, cupEquation e i = 0 := congrFun he
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [cupEquation, Matrix.cons_val] at h0 h1 h2
    let y : Total 0 3 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩)
    exact ⟨⟨y, ⟨⟨h0, by linarith⟩, (hWI y).1 heW⟩, rfl⟩, heW⟩

/-- The normal frame of the parabola over the point with first coordinate `t`: the coordinate `y`
and the height over the tangent line. -/
def cupFrame (t : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![0, 1, 0; -(6 * t), 0, 1])

/-- The values of the normal frame of the parabola. -/
theorem cupFrame_apply (t : ℝ) (v : Fin 3 → ℝ) : cupFrame t v = ![v 1, v 2 - 6 * t * v 0] := by
  ext b
  fin_cases b <;> simp [cupFrame, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The parabola is closed in its box. -/
theorem mem_cupSet_of_mem_closure (x : Total 0 3 0) (hx : x ∈ closure cupSet)
    (hb : x.2 ∈ boxFamily fun _ : Fin 3 => HigherTangle.standardIntervals 1 0) : x ∈ cupSet := by
  have hc : IsClosed {x : Total 0 3 0 | x.2.1 1 = 0 ∧ x.2.1 2 = 3 * x.2.1 0 ^ 2} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop))
  exact ⟨closure_minimal (fun y hy => hy.1) hc hx, hb⟩

/-- The cup: the parabola `h = 3 x²` in the plane `y = 0`, with a normal frame. -/
def cup : OrientedTangSimplex (fun _ => 1) 0 where
  I _ := HigherTangle.standardIntervals 1 0
  M := cupSet
  subset_box _ hx := hx.2
  isBounded := (Set.toFinite _).isBounded
  isClosed := mem_cupSet_of_mem_closure
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded (Set.toFinite _).isBounded
    mem_cupSet_of_mem_closure hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 3, cupEquation, (finrank_ambient 0 3 0).symm, isLocalEquation_cupSet hx,
      fun e he => ?_, fun w hw => ⟨0, map_zero _, ?_⟩⟩
    · rw [fderiv_cupEquation] at he
      rw [mem_simplexDirection, Fin.sum_univ_one]
      exact congrFun he 2
    · rw [mem_simplexDirection, Fin.sum_univ_one] at hw
      exact (funext fun i => (congrArg w (Fin.fin_one_eq_zero i)).trans hw).symm
  cut_submersive i j x hx h1 h2 := by
    have hb := mem_cupBox.1 hx.2
    have hj : ((j : ℕ) : ℝ) = 0 ∨ ((j : ℕ) : ℝ) = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 j.2) with h | h <;> simp [h]
    change 4 * ((j : ℕ) : ℝ) - 3 ≤ x.2.1 i at h1
    change x.2.1 i ≤ 4 * ((j : ℕ) : ℝ) - 1 at h2
    have hx0 : x.2.1 0 ^ 2 < 1 := by nlinarith [(hb 2).2, hx.1.2]
    obtain rfl : i = 2 := by
      by_contra hi
      have h : x.2.1 i ^ 2 < 1 := by
        fin_cases i
        · exact hx0
        · simp [show x.2.1 1 = 0 from hx.1.1]
        · exact absurd rfl hi
      rcases hj with hj | hj <;> rw [hj] at h1 h2 <;> nlinarith
    have h0 : x.2.1 0 ≠ 0 := fun h0 => by
      have h := hx.1.2
      rw [h0] at h
      rcases hj with hj | hj <;> rw [hj] at h1 h2 <;> linarith
    refine ⟨⟨x, hx, rfl⟩, 3, cupEquation, (finrank_ambient 0 3 0).symm, isLocalEquation_cupSet hx,
      fun e he => ⟨Submodule.mem_top, (mem_simplexDirection _).2 ?_⟩, fun w hw => ?_⟩
    · rw [fderiv_cupEquation] at he
      exact (Fin.sum_univ_one _).trans (congrFun he 2)
    · have hw' : w.2 0 = 0 := (Fin.sum_univ_one _).symm.trans ((mem_simplexDirection _).1 hw.2)
      let c : ℝ := w.1 ⟨2, le_rfl⟩
      refine ⟨(0, ![c / (6 * x.2.1 0), 0, c], w.2), ?_, Prod.ext (funext fun k => ?_) rfl⟩
      · rw [fderiv_cupEquation]
        ext k
        fin_cases k
        · rfl
        · simp [Total.toAmbient]
          field_simp
          ring
        · exact hw'
      · obtain ⟨k, hk⟩ := k
        obtain rfl : k = 2 := le_antisymm (Fin.le_last k) hk
        rfl
  normal := cupSet.indicator fun x => cupFrame (x.2.1 0)
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := by
    refine ContinuousOn.congr (f := fun x : Total 0 3 0 => cupFrame (x.2.1 0)) ?_
      fun _ hx => Set.indicator_of_mem hx _
    refine (continuous_clm_apply.2 fun v => ?_).continuousOn
    simp only [cupFrame_apply]
    refine continuous_pi fun b => ?_
    fin_cases b <;> simp <;> fun_prop
  surjective_normal x hx w := by
    rw [Set.indicator_of_mem hx]
    exact ⟨![0, w 0, w 1], by rw [cupFrame_apply]; ext b; fin_cases b <;> simp⟩
  normal_eq_zero_iff x hx v := by
    rw [Set.indicator_of_mem hx, tangentSpace_eq_ker (isLocalEquation_cupSet hx) ⟨x, hx, rfl⟩,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_cupEquation, cupFrame_apply]
    simp [funext_iff, Fin.forall_fin_succ, Total.toAmbient]

/-- The point of the cup with first coordinate `t`. -/
def cupPoint (t : ℝ) : Total 0 3 0 :=
  (0, ![t, 0, 3 * t ^ 2], ExtSimplex.vertex 0)

/-- The points of the cup are those with first coordinate in `(-1, 1)`. -/
theorem mem_cup_iff (x : Total 0 3 0) : x ∈ cup.M ↔ ∃ t ∈ Set.Ioo (-1 : ℝ) 1, x = cupPoint t := by
  constructor
  · intro hx
    have h2 := (mem_cupBox.1 hx.2 2).2
    rw [hx.1.2] at h2
    have ht : |x.2.1 0| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
    refine ⟨x.2.1 0, abs_lt.1 ht, Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_)
      (Subsingleton.elim _ _))⟩
    fin_cases i
    · rfl
    · exact hx.1.1
    · exact hx.1.2
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨rfl, rfl⟩, mem_cupBox.2 fun i => ?_⟩
    have ht2 : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 ht)
    fin_cases i
    · exact (⟨by linarith [ht.1], by linarith [ht.2]⟩ : -3 < t ∧ t < 3)
    · exact ⟨neg_lt_zero.2 three_pos, three_pos⟩
    · exact (⟨by nlinarith [sq_nonneg t], by linarith⟩ : -3 < 3 * t ^ 2 ∧ 3 * t ^ 2 < 3)

/-- The normal frame of the cup. -/
theorem cup_normal {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (v : Fin 3 → ℝ) :
    cup.normal (cupPoint t) v = ![v 1, v 2 - 6 * t * v 0] := by
  rw [← cupFrame_apply]
  have h : cupPoint t ∈ cupSet := (mem_cup_iff _).2 ⟨t, ht, rfl⟩
  exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) => L v)
    (Set.indicator_of_mem h fun x => cupFrame (x.2.1 0))

/-- Tangles may turn back: at its lowest point the cup has a horizontal tangent line. -/
theorem cup_turns_back : cupPoint 0 ∈ cup.M ∧ ((0, ![1, 0, 0], 0) : Ambient 0 3 0) ∈
    tangentSpace (Total.toAmbient '' cup.M) (cupPoint 0).toAmbient := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have h := (mem_cup_iff _).2 ⟨0, h0, rfl⟩
  refine ⟨h, (cup.normal_eq_zero_iff _ h _).1 ?_⟩
  rw [cup_normal h0]
  ext b
  fin_cases b <;> simp

/-- The cup runs from the empty tangle to two points: it has no points of negative height and two
points at every positive height. -/
theorem cup_heights : (∀ x ∈ cup.M, 0 ≤ x.2.1 2) ∧
    ∀ h ∈ Set.Ioo (0 : ℝ) 3, {x ∈ cup.M | x.2.1 2 = h}.ncard = 2 := by
  refine ⟨fun x hx => hx.1.2.symm ▸ by positivity, fun h hh => ?_⟩
  obtain ⟨r, hr, hrh⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r ^ 2 = h :=
    have h3 : 0 < h / 3 := div_pos hh.1 three_pos
    ⟨√(h / 3), Real.sqrt_pos.2 h3, by rw [Real.sq_sqrt h3.le]; ring⟩
  have hr1 : r < 1 := by nlinarith [hh.2]
  have e : {x ∈ cup.M | x.2.1 2 = h} = {cupPoint r, cupPoint (-r)} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_cup_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, -, rfl⟩, ht⟩
      have ht' : 3 * t ^ 2 = h := ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show t ^ 2 = r ^ 2 by linarith) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨r, ⟨by linarith, hr1⟩, rfl⟩, hrh⟩
      · exact ⟨⟨-r, ⟨by linarith, by linarith⟩, rfl⟩, (congrArg (3 * ·) (neg_sq r)).trans hrh⟩
  rw [e, Set.ncard_pair fun h => ?_]
  have : r = -r := congrArg (fun x : Total 0 3 0 => x.2.1 0) h
  linarith

/-- The two ends of the cup have opposite orientations: the tangent vectors that follow a positive
normal frame go from left to right, down to the lowest point and up again. -/
theorem cup_orientation {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) {u w v : Fin 3 → ℝ}
    (hu : cup.normal (cupPoint t) u = ![1, 0]) (hw : cup.normal (cupPoint t) w = ![0, 1])
    (hv : cup.normal (cupPoint t) v = 0) (h : 0 < (Matrix.of ![u, w, v]).det) :
    0 < v 0 ∧ v 2 = 6 * t * v 0 := by
  rw [cup_normal ht] at hu hw hv
  have hu0 : u 1 = 1 := congrFun hu 0
  have hu1 : u 2 - 6 * t * u 0 = 0 := congrFun hu 1
  have hw0 : w 1 = 0 := congrFun hw 0
  have hw1 : w 2 - 6 * t * w 0 = 1 := congrFun hw 1
  have hv0 : v 1 = 0 := congrFun hv 0
  have hv1 : v 2 - 6 * t * v 0 = 0 := congrFun hv 1
  refine ⟨?_, by linarith⟩
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.of_apply, Matrix.cons_val] at h
  rw [hu0, hw0, hv0, sub_eq_zero.1 hv1, sub_eq_iff_eq_add.1 hw1] at h
  linarith

end

end HigherFusion.OrientedTangle.Sanity
