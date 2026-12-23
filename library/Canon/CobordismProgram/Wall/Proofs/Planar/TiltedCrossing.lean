import Canon.CobordismProgram.DomainWall.Proofs.Transfer
import Canon.CobordismProgram.Wall.Proofs.Planar.SheetMap
import Canon.CobordismProgram.Chains.Proofs.Pointed
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Tilted crossings

The crossing interval in dimension two has a frame of negative determinant: its first vector goes
along the last time and its second one along the first.  Negating the first vector is an involution
of the framed surfaces with a wall, and it turns the crossing into a planar sheet.  Tilting this
sheet over the last time by a small function of the parameter keeps it planar, and with a positive
tilt its wall rises and it reads as the walk downwards across one level.

## Main definitions

* `CobordismProgram.Walls.Planar.mirror`: negation of the first vector, on surfaces with a wall.
* `CobordismProgram.Walls.Planar.tiltedCrossing`: the tilted crossings.

## Main results

* `CobordismProgram.Walls.Planar.mirror_sideCrossing`.
* `CobordismProgram.Walls.Planar.sheetElement_tiltedCrossing`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow (Opens.fieldBord Opens.value Opens.fieldBordMap Local.Index)
open CobordismLow.DimensionOne.Lists
open CobordismProgram.Excision (IsAdmissible sideSub)
open CobordismProgram.Chains (Chain)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

/-- The first vector negated. -/
def mirrorValue : C((frameType 2 2).Value, (frameType 2 2).Value) :=
  ⟨fun w ↦ ![-w 0, w 1],
    continuous_pi (Fin.forall_fin_two.2 ⟨(continuous_apply 0).neg, continuous_apply 1⟩)⟩

/-- Negating the first vector keeps frames. -/
theorem isAdmissible_mirrorValue (W : Submodule ℝ (Ambient 2)) (w : (frameType 2 2).Value)
    (h : (frameType 2 2).IsAdmissible W w) : (frameType 2 2).IsAdmissible W (mirrorValue w) := by
  refine ⟨LinearIndependent.pair_iff.2 fun s t e ↦ ?_,
    Fin.forall_fin_two.2 ⟨W.neg_mem (h.2 0), h.2 1⟩⟩
  obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1
    (show LinearIndependent ℝ ![w 0, w 1] from (List.ofFn_inj.1 rfl :
      ![w 0, w 1] = w) ▸ h.1) (-s) t (by rw [neg_smul, ← smul_neg]; exact e)
  exact ⟨neg_eq_zero.1 hs, ht⟩

/-- Negation of the first vectors of framed surfaces. -/
def mirrorFrames : Opens.fieldBord (frameType 2 2) ⟶ Opens.fieldBord (frameType 2 2) :=
  Opens.fieldBordMap mirrorValue isAdmissible_mirrorValue

/-- The surfaces with a wall stay so. -/
theorem mem_mirrorFrames {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (z : ((sideSub planeWallSide).toDiagram.obj d).obj L) :
    (sideSub planeWallSide).Mem ((((sideSub planeWallSide).ι ≫ mirrorFrames).app d).app L z) :=
  ⟨fun p ↦ z.2.1 p, fun i j p ↦ z.2.2 i j p⟩

/-- **Negation of the first vector**, on the framed surfaces with a wall. -/
def mirror : (sideSub planeWallSide).toDiagram ⟶ (sideSub planeWallSide).toDiagram :=
  Local.Sub.lift ((sideSub planeWallSide).ι ≫ mirrorFrames) (sideSub planeWallSide)
    mem_mirrorFrames

/-- It is an involution. -/
theorem mirror_mirror : mirror ≫ mirror = 𝟙 _ := by
  ext d L (z : ((sideSub planeWallSide).toDiagram.obj d).obj L)
  exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦
    funext (Fin.forall_fin_two.2 ⟨neg_neg _, rfl⟩))

section Tilted

variable {a b : SimplexCategory}

/-- The intervals of the crossing. -/
def crossingGrid (a : SimplexCategory) :
    IntervalGrid (fun i ↦ ((Wall.crossingIndex 1).2.unop i).len) a.len :=
  Fin.cases
    { lo := fun j _ ↦ ![(0 : ℝ), 3 / 4] j
      hi := fun j _ ↦ ![(1 / 4 : ℝ), 1] j
      continuous_lo := fun _ ↦ continuous_const
      continuous_hi := fun _ ↦ continuous_const
      lo_lt_hi := fun j _ ↦ by revert j; exact Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩
      monotone_lo := fun _ ↦ Fin.monotone_iff_le_succ.2 fun i ↦ by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        show (0 : ℝ) ≤ 3 / 4
        norm_num
      monotone_hi := fun _ ↦ Fin.monotone_iff_le_succ.2 fun i ↦ by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        show (1 / 4 : ℝ) ≤ 1
        norm_num }
    fun _ ↦
    { lo := fun _ _ ↦ 0
      hi := fun _ _ ↦ 1
      continuous_lo := fun _ ↦ continuous_const
      continuous_hi := fun _ ↦ continuous_const
      lo_lt_hi := fun _ _ ↦ one_pos
      monotone_lo := fun _ ↦ monotone_const
      monotone_hi := fun _ ↦ monotone_const }

/-- Inside the box the times are in the unit square. -/
theorem mem_Ioo_of_mem_box {z : (Fin 2 → ℝ) × TopologicalSimplex a.len}
    (hz : z ∈ (crossingGrid a).box) : z.1 0 ∈ Ioo (0 : ℝ) 1 ∧ z.1 1 ∈ Ioo (0 : ℝ) 1 :=
  ⟨hz 0, hz 1⟩

variable (c : C(TopologicalSimplex a.len, ℝ))

/-- The height of the crossing tilted by a function of the parameter. -/
def tiltHeight (z : (Fin 2 → ℝ) × TopologicalSimplex a.len) : ℝ :=
  z.1 0 - 1 / 2 + c z.2 * (z.1 1 - 1 / 2)

/-- The height is smooth along the times. -/
theorem isSmoothAlongFibres_tiltHeight (U : Set ((Fin 2 → ℝ) × TopologicalSimplex a.len)) :
    IsSmoothAlongFibres (tiltHeight c) U :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : (Fin 2 → ℝ) × ℝ ↦ x.1 0 - 1 / 2 + x.2 * (x.1 1 - 1 / 2)) (by fun_prop)
    c.continuous U

/-- The derivative along the times. -/
theorem hasFDerivAt_tiltHeight (z : (Fin 2 → ℝ) × TopologicalSimplex a.len) :
    HasFDerivAt (fun t ↦ tiltHeight c (t, z.2))
      (ContinuousLinearMap.proj 0 + c z.2 • ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)
      z.1 :=
  ((hasFDerivAt_apply (𝕜 := ℝ) 0 z.1).sub_const (1 / 2)).add
    (((hasFDerivAt_apply (𝕜 := ℝ) 1 z.1).sub_const (1 / 2)).const_mul (c z.2))

/-- The slopes of the height. -/
theorem timeSlope_tiltHeight (z : (Fin 2 → ℝ) × TopologicalSimplex a.len) :
    timeSlope 0 (tiltHeight c) z = 1 ∧ timeSlope 1 (tiltHeight c) z = c z.2 := by
  simp [timeSlope, fibreDeriv, (hasFDerivAt_tiltHeight c z).fderiv]

variable {c} (hc : ∀ s, c s ∈ Icc (0 : ℝ) (1 / 4))

include hc in
/-- Over the cuts of the first time the height is not zero. -/
theorem tiltHeight_ne_zero {z : (Fin 2 → ℝ) × TopologicalSimplex a.len}
    (hz : z ∈ (crossingGrid a).box) (i : Fin 2)
    (hi : z.1 0 ∈ Icc ((crossingGrid a 0).lo i z.2) ((crossingGrid a 0).hi i z.2)) :
    tiltHeight c z ≠ 0 := by
  obtain ⟨hc₀, hc₁⟩ := hc z.2
  obtain ⟨-, h₀, h₁⟩ := mem_Ioo_of_mem_box hz
  have hle : abs (c z.2 * (z.1 1 - 1 / 2)) ≤ 1 / 4 * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hc₀]
    exact mul_le_mul hc₁ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.1 hle
  unfold tiltHeight
  intro h
  fin_cases i
  · change z.1 0 ∈ Icc (0 : ℝ) (1 / 4) at hi
    linarith [hi.2]
  · change z.1 0 ∈ Icc (3 / 4 : ℝ) 1 at hi
    linarith [hi.1]

include hc in
/-- With a positive tilt it is the height of a sheet with a rising wall. -/
theorem isSheetHeight_tiltHeight (hpos : ∀ s, 0 < c s) :
    IsSheetHeight (q := (Wall.crossingIndex 1).2) (crossingGrid a) (tiltHeight c) where
  smooth := isSmoothAlongFibres_tiltHeight c _
  rises z _ _ := (timeSlope_tiltHeight c z).2 ▸ hpos z.2
  cut₀ _ hz i hi := tiltHeight_ne_zero hc hz i hi
  cut₁ z _ _ _ _ := (timeSlope_tiltHeight c z).1 ▸ one_ne_zero

/-- **The crossing, mirrored and tilted.** -/
def tiltedCrossing (c : C(TopologicalSimplex a.len, ℝ)) :
    GraphData 2 1 (fun i ↦ ((Wall.crossingIndex 1).2.unop i).len) a where
  grid := crossingGrid a
  label := some 0
  map z j := if j = 0 then tiltHeight c z else 0
  times _ := ![![0, -1], ![1, 0]]
  isGraphMap := by
    refine ⟨⟨1, fun z _ j hj ↦ if_neg (Nat.one_le_iff_ne_zero.1 hj), ?_⟩, ?_⟩
    · refine ((isSmoothAlongFibres_tiltHeight c _).comp_left
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)).congr
          (crossingGrid a).isOpen_box fun z _ ↦ funext fun j ↦ ?_
      simp
    · have : CompactSpace (TopologicalSimplex a.len) :=
        isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
      refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
      have hcont : Continuous fun z ↦ if j = 0 then tiltHeight c z else (0 : ℝ) := by
        by_cases hj : j = 0
        · simp only [hj, if_true, tiltHeight]
          fun_prop
        · simp only [hj, if_false]
          fun_prop
      refine (((isCompact_Icc (a := fun _ : Fin 2 ↦ (0 : ℝ)) (b := fun _ ↦ 1)).prod
        (isCompact_univ (X := TopologicalSimplex a.len))).image hcont).isBounded.subset ?_
      rw [image_image]
      exact image_mono fun z hz ↦ ⟨⟨Fin.forall_fin_two.2 ⟨(mem_Ioo_of_mem_box hz).1.1.le,
        (mem_Ioo_of_mem_box hz).2.1.le⟩, Fin.forall_fin_two.2 ⟨(mem_Ioo_of_mem_box hz).1.2.le,
        (mem_Ioo_of_mem_box hz).2.2.le⟩⟩, mem_univ _⟩
  continuousOn_times := continuousOn_const
  linearIndependent _ _ := LinearIndependent.pair_iff.2 fun s t e ↦ by
    have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    simp at e₀ e₁
    exact ⟨e₁, e₀⟩

/-- The vectors of the frame of a tilted crossing. -/
theorem value_tiltedCrossing (p : (tiltedCrossing c).bordism.family.total) :
    ((Opens.value (tiltedCrossing c).bordism p 0).2 = ![0, -1] ∧
      wallDiff (Opens.value (tiltedCrossing c).bordism p) 0 = -c p.1.2) ∧
      (Opens.value (tiltedCrossing c).bordism p 1).2 = ![1, 0] ∧
        wallDiff (Opens.value (tiltedCrossing c).bordism p) 1 = 1 := by
  have h : ∀ w : Fin 2 → ℝ,
      (graphVelocity (tiltedCrossing c).map (timeParam p.1) w).1 0 = w 0 + c p.1.2 * w 1 :=
    fun w ↦ by
      change fderiv ℝ (fun t ↦ tiltHeight c (t, p.1.2)) p.1.1.2 w = _
      rw [(hasFDerivAt_tiltHeight c (p.1.1.2, p.1.2)).fderiv]
      simp
  refine ⟨⟨rfl, (h ![0, -1]).trans (by simp)⟩, rfl, (h ![1, 0]).trans (by simp)⟩

/-- A tilted crossing is in the planar part, whatever the point. -/
theorem planar_tiltedCrossing (p : (tiltedCrossing c).bordism.family.total) :
    timesDet (frame (tiltedCrossing c).bordism p) = 1 ∧
      wallSlope (frame (tiltedCrossing c).bordism p) = -1 ∧
      IsGoodFrame (frame (tiltedCrossing c).bordism p) ∧
      planeDet (timesRow 0 (frame (tiltedCrossing c).bordism p))
        (wallDiff (frame (tiltedCrossing c).bordism p)) = c p.1.2 := by
  obtain ⟨⟨h₀, d₀⟩, h₁, d₁⟩ := value_tiltedCrossing p
  have hs : wallSlope (frame (tiltedCrossing c).bordism p) = -1 := by
    simp [wallSlope, CobordismGeneral.Slices.lastTimes, frame, h₀, h₁, d₁,
      show Fin.last 1 = (1 : Fin 2) from rfl]
  refine ⟨by simp [timesDet, frame, h₀, h₁], hs, Or.inr ?_, ?_⟩
  · simp [hs, CobordismGeneral.Slices.lastTimes, frame, h₀, show Fin.last 1 = (1 : Fin 2) from rfl]
  · simp [planeDet, timesRow, frame, h₀, h₁, d₀, d₁]

include hc in
/-- **Tilted crossings are planar surfaces with a wall.** -/
theorem isAdmissible_tiltedCrossing :
    IsAdmissible planarRegionSide (tiltedCrossing c).bordism := by
  refine ⟨fun p ↦ ?_, fun i j p hp h0 ↦ ?_⟩
  · obtain ⟨hd, -, hg, -⟩ := planar_tiltedCrossing p
    have hpos : timesPositive (tiltedCrossing c).bordism p := one_pos.trans_eq hd.symm
    exact ⟨⟨fun _ ↦ (value_tiltedCrossing p).2.2.symm ▸ one_pos, fun _ ↦ ⟨hpos, hg⟩⟩,
      hpos, hg.isUpperFrame, fun _ ↦ hg⟩
  · obtain ⟨-, hz, hG⟩ := ((tiltedCrossing c).mem_total_iff.1 p.2)
    revert j
    fin_cases i
    · intro j hp
      exact absurd ((congrFun hG 0).symm.trans h0) (tiltHeight_ne_zero hc hz j hp)
    · intro j hp
      exact (surjectsOntoWallTimesFrom_one_iff p).2
        (by rw [(planar_tiltedCrossing p).2.1]; norm_num)

include hc in
/-- With a positive tilt they are sheets with a rising wall. -/
theorem mem_risingSheets_tiltedCrossing (hpos : ∀ s, 0 < c s) :
    risingSheets.Mem (d := Wall.crossingIndex 1) (l := op a) (tiltedCrossing c).bordism := by
  have hp := isAdmissible_tiltedCrossing hc
  have hr : ∀ p, risingPoint (tiltedCrossing c).bordism p := fun p _ ↦
    (hpos _).trans_eq (planar_tiltedCrossing p).2.2.2.symm
  refine ⟨(mem_singleSub_sheetParts_iff isPointProperty_risingPlanarPoint
    exists_mem_of_risingPlanarPoint (d := Wall.crossingIndex 1) (L := op a)
    (x := (tiltedCrossing c).bordism)).2
      ⟨fun p ↦ ⟨(hp.1 p).2, hr p⟩, (tiltedCrossing c).injOn_timeParam⟩,
    fun p ↦ ⟨hp.1 p, hr p⟩, hp.2⟩

/-- Pulling back pulls back the tilt. -/
theorem tiltedCrossing_reindex (c : C(TopologicalSimplex b.len, ℝ)) (f : a ⟶ b) :
    StructuredFamily.reindex (tiltedCrossing c).bordism some (fun _ ↦ OrderHom.id) f =
      (tiltedCrossing (c.comp (TopologicalSimplex.map f))).bordism :=
  ((tiltedCrossing c).reindex_bordism some (fun _ ↦ OrderHom.id) f).trans
    (GraphData.bordism_ext _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
      fun _ _ _ ↦ ⟨rfl, rfl⟩)

end Tilted

/-- The tuple of the crossing in dimension two. -/
abbrev crossingTuple :
    FramedTuple 2 1 (fun i ↦ ((Wall.crossingIndex 1).2.unop i).len) 0 :=
  (PBordFrWallGamma.crossing 1).1

/-- The crossing in dimension two, before stabilisation. -/
abbrev crossingSimplex : StrSimplex (EuclideanSpace ℝ (Fin (1 + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 + 1)))) 1 (1 + 1) (1 + 1)
      (fun i ↦ ((Wall.crossingIndex 1).2.unop i).len) 0 :=
  StrSimplex.graphBox (Fin.cases
      (IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      fun _ ↦ IntSimplex.unitFamily 0 0)
    (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit (crossingFrame 1)

/-- The member of the crossing is its graph. -/
theorem part_crossingTuple (β : Fin 1) :
    crossingTuple.forget.toFamily.part β =
      paramBundle (Total.toInf '' crossingSimplex.M) := by
  refine congrArg paramBundle ?_
  show GraphInf.support _ _ (crossingTuple.1.2 β) = _
  rw [show crossingTuple.1.2 β = crossingSimplex.graphInf from rfl]
  exact StrSimplex.image_graphInf _

/-- The times of the frame of the crossing. -/
theorem crossingFrame_one_symm (j : Fin 2) :
    (crossingFrame 1).symm (EuclideanSpace.single j 1) = ![![0, 1], ![1, 0]] j := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  fin_cases j <;> fin_cases i <;> simp [crossingFrame]

/-- The member of the crossing over the topological simplex is that without tilt. -/
theorem mem_part_crossingTuple_iff (β : Fin 1) (q : Point 2 0) :
    (q.1, stdIncl 0 q.2) ∈ crossingTuple.forget.toFamily.part β ↔
      q ∈ (tiltedCrossing (a := ⦋0⦌) 0).part β := by
  rw [part_crossingTuple, GraphData.part_eq _ (congrArg some (Subsingleton.elim 0 β))]
  constructor
  · rintro ⟨x, ⟨hx, hxc⟩, hxq⟩
    have ht : x.2.1 = q.1.2 := congrArg (fun y : TotalInf 2 0 ↦ y.2.1) hxq
    have hx' : (q.1.2, x.2.2) ∈ boxFamily crossingSimplex.I := ht ▸ hx
    refine ⟨Fin.forall_fin_two.2 ⟨hx' 0, hx' 1⟩, funext fun j ↦ ?_⟩
    have hv : extendZero 1 x.1 j = q.1.1 j := congrArg (fun y : TotalInf 2 0 ↦ y.1 j) hxq
    rcases eq_or_ne j 0 with rfl | hj
    · rw [← hv, extendZero_one_zero]
      simpa [tiltedCrossing, tiltHeight, timeParam, ← ht] using hxc
    · rw [← hv]
      simp [extendZero, tiltedCrossing, hj]
  · rintro ⟨hbox, hG⟩
    refine ⟨(fun _ ↦ q.1.2 0 - 1 / 2, q.1.2, stdIncl 0 q.2),
      ⟨Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩, rfl⟩, Prod.ext (funext fun j ↦ ?_) rfl⟩
    show extendZero 1 _ j = q.1.1 j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [extendZero_one_zero, congrFun hG 0]
      simp [tiltedCrossing, tiltHeight, timeParam]
    · rw [congrFun hG j]
      simp [extendZero, tiltedCrossing, hj]

/-- At the points of the crossing the mirrored frame is that without tilt. -/
theorem mirrorValue_vec_crossingTuple (q : Point 2 0)
    (hq : (q.1, stdIncl 0 q.2) ∈ crossingTuple.forget.toFamily.total)
    (hq' : q ∈ (tiltedCrossing (a := ⦋0⦌) 0).bordism.family.total) :
    mirrorValue (crossingTuple.vec ⟨_, hq⟩) =
      Opens.value (tiltedCrossing (a := ⦋0⦌) 0).bordism ⟨q, hq'⟩ := by
  obtain ⟨x, hxM, hxq⟩ : FramedTuple.pointInf (q.1, stdIncl 0 q.2) ∈
      Total.toInf '' crossingSimplex.M := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    rw [part_crossingTuple] at hβ
    exact hβ
  rw [crossingTuple.vec_eq (β := 0) (σ := crossingSimplex) rfl ⟨x, hxM⟩ hxq]
  have hf : ∀ j, crossingSimplex.frame ⟨x, hxM⟩ j =
      (fun _ ↦ (![![0, 1], ![1, 0]] j : Fin 2 → ℝ) 0, ![![0, 1], ![1, 0]] j) := fun j ↦ by
    show ((fun _ ↦ (crossingFrame 1).symm (EuclideanSpace.single j 1) 0,
      (crossingFrame 1).symm (EuclideanSpace.single j 1)) : (Fin 1 → ℝ) × (Fin 2 → ℝ)) = _
    rw [crossingFrame_one_symm]
  have hd : ∀ (i : ℕ) (w : Fin 2 → ℝ),
      (graphVelocity (tiltedCrossing (a := ⦋0⦌) 0).map (timeParam q) w).1 i =
        if i = 0 then w 0 else 0 := fun i w ↦ by
    change fderiv ℝ (fun t ↦ if i = 0 then tiltHeight 0 (t, q.2) else 0) q.1.2 w = _
    by_cases hi : i = 0
    · simp only [hi, if_true, (hasFDerivAt_tiltHeight 0 (q.1.2, q.2)).fderiv]
      simp
    · simp [hi]
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> refine Prod.ext (funext fun i ↦ ?_) ?_
  all_goals simp only [mirrorValue, hf, inclLinear_eq]
  · exact Eq.trans (b := -(extendZero 1 (fun _ ↦ (0 : ℝ)) i)) rfl
      (Eq.trans (by simp [extendZero]) (hd i ![0, -1]).symm)
  · exact funext (Fin.forall_fin_two.2 ⟨neg_zero, rfl⟩)
  · exact Eq.trans (b := extendZero 1 (fun _ ↦ (1 : ℝ)) i) rfl
      (Eq.trans (by simp [extendZero]) (hd i ![1, 0]).symm)
  · rfl

/-- **The crossing, mirrored, has no tilt.** -/
theorem mirror_sideCrossing :
    ((mirror.app (Wall.crossingIndex 1)).app (op ⦋0⦌) (Wall.sideCrossing 1)).1 =
      ((tiltedCrossing (a := ⦋0⦌) 0).bordism :) :=
  StructuredFamily.eq_of_value_eq (BordismFamily.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (funext fun β ↦ Set.ext fun q ↦ mem_part_crossingTuple_iff β q)) fun q hq hq' ↦
      mirrorValue_vec_crossingTuple q (FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) hq)
        hq'

end CobordismProgram.Walls.Planar
