import Canon.Lemmas.HigherFusion.Ribbon.SqueezedTube
import Canon.HigherFusion.Ribbon.Picture

/-!
# The gaps of a standard cell and the fold onto the cell of one point

In a standard cell strands lie in the squares of side `2` round the points `4σ` of the two
horizontal directions.  Moving each of them to the square round the origin and forgetting the
height gives a picture from the standard cell into the cell of one point, framed by letting the
third diagonal entry grow from zero to one.

## Main definitions

* `HigherFusion.GapColour len`: the gaps of the two horizontal directions.
* `HigherFusion.gapColour`: the gap round a point of the strand region.
* `HigherFusion.foldPicture len`: the fold.

## Main results

* `HigherFusion.mem_tubeSpace_standard`, `HigherFusion.inSlab_two_standard`: the standard cell.
-/

open scoped ContDiff Matrix Topology
open Set Filter HigherBord CategoryTheory

noncomputable section

namespace HigherFusion

variable {len : Fin 3 → ℕ}

/-- The gaps of the two horizontal directions of the standard cell. -/
abbrev GapColour (len : Fin 3 → ℕ) : Type :=
  Fin (len 0) × Fin (len 1)

/-- The centre of a gap. -/
def gapCentre (σ : GapColour len) : Fin 2 → ℝ :=
  ![4 * ((σ.1 : ℕ) : ℝ), 4 * ((σ.2 : ℕ) : ℝ)]

/-- The point lies in the square of side `2` round the centre of the gap. -/
def InGap (σ : GapColour len) (y : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 2, |y i.castSucc - gapCentre σ i| < 1

/-- A point lies round the centre of one gap at most. -/
theorem InGap.unique {σ τ : GapColour len} {y : Fin 3 → ℝ} (h : InGap σ y) (h' : InGap τ y) :
    σ = τ := by
  have key : ∀ {a b : ℕ} {z : ℝ}, |z - 4 * (a : ℝ)| < 1 → |z - 4 * (b : ℝ)| < 1 → a = b := by
    intro a b z ha hb
    rw [abs_lt] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
    · have := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt hlt)
      push_cast at this
      linarith
  exact Prod.ext (Fin.ext (key (h 0) (h' 0))) (Fin.ext (key (h 1) (h' 1)))

/-- The squares are open. -/
theorem isOpen_setOf_inGap (σ : GapColour len) : IsOpen {y | InGap σ y} := by
  simp only [InGap, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((continuous_apply (i.castSucc : Fin 3)).sub continuous_const).abs) continuous_const

/-- In a direction of a standard cell the gaps are the open intervals of radius `1` round `4j`. -/
theorem standard_gap_iff {i : Fin 3} {y : SpacePoint (Cell.standard len).dim} :
    ((-3 < y.1 i ∧ y.1 i < 4 * (len i : ℝ) - 1) ∧ ¬ (Cell.standard len).InSlab i y) ↔
      ∃ j : Fin (len i), |y.1 i - 4 * ((j : ℕ) : ℝ)| < 1 := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hs⟩
    have hno : ∀ n : ℕ, n ≤ len i → ¬ (4 * (n : ℝ) - 3 ≤ y.1 i ∧ y.1 i ≤ 4 * (n : ℝ) - 1) :=
      fun n hn h => hs ⟨⟨n, Nat.lt_succ_of_le hn⟩, h⟩
    have h0 : -1 < y.1 i := by
      by_contra! h
      exact hno 0 (Nat.zero_le _) ⟨by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 4 * (n : ℝ) - 1 ≤ y.1 i ∧ y.1 i < 4 * (n : ℝ) + 3 :=
      ⟨⌊(y.1 i + 1) / 4⌋₊, by linarith [Nat.floor_le (show 0 ≤ (y.1 i + 1) / 4 by linarith)],
        by linarith [Nat.lt_floor_add_one ((y.1 i + 1) / 4)]⟩
    have hlt : n < len i := by
      by_contra! h
      have := Nat.cast_le (α := ℝ).2 h
      linarith
    refine ⟨⟨n, hlt⟩, abs_lt.2 ⟨?_, ?_⟩⟩
    · by_contra! h
      exact hno n hlt.le ⟨by linarith, by linarith [show y.1 i ≤ 4 * (n : ℝ) - 1 by linarith]⟩
    · by_contra! h
      exact hno (n + 1) hlt ⟨by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨j, hj⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hj
    have hj' := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt j.2)
    push_cast at hj'
    refine ⟨⟨by linarith [((j : ℕ).cast_nonneg : (0 : ℝ) ≤ (j : ℕ))], by linarith⟩, ?_⟩
    rintro ⟨n, hn₁, hn₂⟩
    change 4 * ((n : ℕ) : ℝ) - 3 ≤ y.1 i at hn₁
    change y.1 i ≤ 4 * ((n : ℕ) : ℝ) - 1 at hn₂
    rcases le_or_gt (n : ℕ) (j : ℕ) with hle | hlt
    · have := Nat.cast_le (α := ℝ).2 hle
      linarith
    · have := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt hlt)
      push_cast at this
      linarith

/-- The strand region of a standard cell. -/
theorem mem_tubeSpace_standard {y : SpacePoint (Cell.standard len).dim} :
    y ∈ (Cell.standard len).tubeSpace ↔
      (∃ σ : GapColour len, InGap σ y.1) ∧ -3 < y.1 2 ∧ y.1 2 < 4 * (len 2 : ℝ) - 1 := by
  have ha : ∀ i, ((Cell.standard len).I i).a 0 y.2 = -3 := fun i => by
    change 4 * (((0 : Fin (len i + 1)) : ℕ) : ℝ) - 3 = -3
    simp
  have hb : ∀ i, ((Cell.standard len).I i).b (Fin.last _) y.2 = 4 * (len i : ℝ) - 1 := fun _ => rfl
  have hbox : y ∈ boxFamily (Cell.standard len).I ↔
      ∀ i, -3 < y.1 i ∧ y.1 i < 4 * (len i : ℝ) - 1 := by
    simp only [boxFamily, Set.mem_ofPred_eq, ha, hb]
  rw [Cell.tubeSpace, Set.mem_ofPred_eq, hbox]
  constructor
  · rintro ⟨h, h0, h1⟩
    obtain ⟨j, hj⟩ := standard_gap_iff.1 ⟨h 0, h0⟩
    obtain ⟨j', hj'⟩ := standard_gap_iff.1 ⟨h 1, h1⟩
    exact ⟨⟨(j, j'), fun i => by fin_cases i <;> [exact hj; exact hj']⟩, h 2⟩
  · rintro ⟨⟨σ, hσ⟩, h2⟩
    have h0 := standard_gap_iff.2 ⟨σ.1, hσ 0⟩
    have h1 := standard_gap_iff.2 ⟨σ.2, hσ 1⟩
    refine ⟨fun i => ?_, h0.2, h1.2⟩
    fin_cases i
    · exact h0.1
    · exact h1.1
    · exact h2

/-- The intervals of the last direction of a standard cell. -/
theorem inSlab_two_standard {y : SpacePoint (Cell.standard len).dim} :
    (Cell.standard len).InSlab 2 y ↔ ∃ j ≤ len 2, |y.1 2 - (4 * (j : ℝ) - 2)| ≤ 1 := by
  constructor
  · rintro ⟨j, h₁, h₂⟩
    change 4 * ((j : ℕ) : ℝ) - 3 ≤ y.1 2 at h₁
    change y.1 2 ≤ 4 * ((j : ℕ) : ℝ) - 1 at h₂
    exact ⟨j, Nat.le_of_lt_succ j.2, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨j, hj, h⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, by change 4 * (j : ℝ) - 3 ≤ _; linarith,
      by change _ ≤ 4 * (j : ℝ) - 1; linarith⟩

open Classical in
/-- The gap round the point, if there is one. -/
def gapColour (y : Fin 3 → ℝ) : Option (GapColour len) :=
  if h : ∃ σ : GapColour len, InGap σ y then some h.choose else none

/-- The gap round a point in a square. -/
theorem gapColour_of_inGap {σ : GapColour len} {y : Fin 3 → ℝ} (h : InGap σ y) :
    gapColour y = some σ := by
  have he : ∃ τ : GapColour len, InGap τ y := ⟨σ, h⟩
  rw [gapColour, dif_pos he, he.choose_spec.unique h]

/-- A point in a square has the points near it in the square. -/
theorem eventually_inGap {σ : GapColour len} {y : Fin 3 → ℝ} (h : InGap σ y) :
    ∀ᶠ z in 𝓝 y, InGap σ z :=
  (isOpen_setOf_inGap σ).eventually_mem h

open Classical in
/-- The coordinates round the centre of the gap, at the height `-2`. -/
def foldMap (y : SpacePoint (Cell.standard len).dim) : Fin 3 → ℝ :=
  if h : ∃ σ : GapColour len, InGap σ y.1 then
    ![y.1 0 - gapCentre h.choose 0, y.1 1 - gapCentre h.choose 1, -2] else 0

/-- In a square the fold is the translation. -/
theorem foldMap_of_inGap {σ : GapColour len} {y : SpacePoint (Cell.standard len).dim}
    (h : InGap σ y.1) : foldMap y = ![y.1 0 - gapCentre σ 0, y.1 1 - gapCentre σ 1, -2] := by
  have he : ∃ τ : GapColour len, InGap τ y.1 := ⟨σ, h⟩
  rw [foldMap, dif_pos he, he.choose_spec.unique h]

/-- The derivative of the fold. -/
theorem hasFDerivAt_foldMap {y : SpacePoint (Cell.standard len).dim}
    (hy : y ∈ (Cell.standard len).tubeSpace) :
    HasFDerivAt (fun z => ((Cell.standard len).tubeSpace).indicator foldMap (z, y.2))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal ![1, 1, 0]))) y.1 := by
  obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standard.1 hy).1
  let D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal ![1, 1, 0]))
  have he : (fun z => ((Cell.standard len).tubeSpace).indicator foldMap (z, y.2)) =ᶠ[𝓝 y.1]
      fun z => D z + ![-gapCentre σ 0, -gapCentre σ 1, -2] := by
    filter_upwards [eventually_inGap hσ,
      ((Cell.standard len).isOpen_tubeSpace.preimage
        (continuous_id.prodMk continuous_const)).mem_nhds (show (y.1, y.2) ∈ _ from hy)] with z hz
          hz'
    rw [indicator_of_mem (show (z, y.2) ∈ (Cell.standard len).tubeSpace from hz'),
      foldMap_of_inGap (y := (z, y.2)) hz]
    funext i
    fin_cases i <;> simp [D, Matrix.mulVec_diagonal, sub_eq_add_neg]
  exact (D.hasFDerivAt.add_const _).congr_of_eventuallyEq he

/-- The Jacobian of the fold. -/
theorem spaceJacobian_foldMap {y : SpacePoint (Cell.standard len).dim}
    (hy : y ∈ (Cell.standard len).tubeSpace) :
    spaceJacobian (((Cell.standard len).tubeSpace).indicator foldMap) y =
      Matrix.diagonal ![1, 1, 0] := by
  rw [spaceJacobian, (hasFDerivAt_foldMap hy).fderiv]
  simp

/-- The fold satisfies the conditions on a tube. -/
theorem isTubeMap_fold (len : Fin 3 → ℕ) :
    IsTubeMap (Cell.standard len) pointCell (OrderHom.const _ 0) (Cell.standard len).tubeSpace
      (((Cell.standard len).tubeSpace).indicator foldMap) := by
  let K := Cell.standard len
  have hmap : ∀ y ∈ K.tubeSpace, ∃ σ : GapColour len, InGap σ y.1 ∧
      K.tubeSpace.indicator foldMap y = ![y.1 0 - gapCentre σ 0, y.1 1 - gapCentre σ 1, -2] :=
    fun y hy => (mem_tubeSpace_standard.1 hy).1.imp fun σ hσ =>
      ⟨hσ, (indicator_of_mem hy _).trans (foldMap_of_inGap hσ)⟩
  have hmem : ∀ y ∈ K.tubeSpace, (K.tubeSpace.indicator foldMap y,
      ExtSimplex.map (OrderHom.const _ (0 : Fin (pointCell.dim + 1))) y.2) ∈ pointCell.tubeSpace :=
    fun y hy => by
    obtain ⟨σ, hσ, e⟩ := hmap y hy
    rw [e]
    exact mem_tubeSpace_pointCell.2 ⟨by simpa using hσ 0, by simpa using hσ 1,
      by simp; norm_num, by simp⟩
  have hslab : ∀ y ∈ K.tubeSpace, pointCell.InSlab 2 (K.tubeSpace.indicator foldMap y,
      ExtSimplex.map (OrderHom.const _ (0 : Fin (pointCell.dim + 1))) y.2) := fun y hy => by
    obtain ⟨σ, -, e⟩ := hmap y hy
    rw [e]
    refine ⟨0, ?_, ?_⟩
    · change 4 * ((0 : ℕ) : ℝ) - 3 ≤ (-2 : ℝ)
      norm_num
    · change (-2 : ℝ) ≤ 4 * ((0 : ℕ) : ℝ) - 1
      norm_num
  have hrow : ∀ y ∈ K.tubeSpace, ∀ v : Fin 3 → ℝ,
      spaceJacobian (K.tubeSpace.indicator foldMap) y *ᵥ v = ![v 0, v 1, 0] := fun y hy v => by
    rw [spaceJacobian_foldMap hy]
    funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  dsimp only [IsTubeMap]
  refine ⟨K.isOpen_tubeSpace, subset_rfl, fun y hy => indicator_of_notMem hy _, hmem, ?_,
    fun y hy w => ⟨![w 0, w 1, 0], by rw [hrow y hy]; simp, by rw [hrow y hy]; simp⟩,
    fun y hy => ?_, fun y hy _ => ⟨hslab y hy, fun v => by rw [hrow y hy]; simp⟩,
    fun y hy _ => ⟨hslab y hy, fun v _ => by rw [hrow y hy]; simp,
      fun w => ⟨![w 0, w 1, 0], by simp, by rw [hrow y hy]; simp, by rw [hrow y hy]; simp⟩⟩,
    fun L _ _ => ?_, fun L hL hLc V hV hVc => ?_⟩
  · intro v hv
    obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standard.1 (show spaceRetract v ∈ K.tubeSpace from hv)).1
    have hd : ContDiff ℝ ∞ fun u : (Fin 3 → ℝ) × (Fin (K.dim + 1) → ℝ) =>
        (![u.1 0 - gapCentre σ 0, u.1 1 - gapCentre σ 1, -2] : Fin 3 → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    refine (hd.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(K.isOpen_tubeSpace.preimage (continuous_spaceRetract _)).mem_nhds hv,
      (continuous_fst.tendsto v).eventually (eventually_inGap hσ)] with u hu hu'
    exact (indicator_of_mem (show spaceRetract u ∈ K.tubeSpace from hu) _).trans
      (foldMap_of_inGap (σ := σ) hu')
  · exact (congrArg Matrix.det (spaceJacobian_foldMap hy)).trans_ge (by simp [Fin.prod_univ_three])
  · refine ⟨(fun u : Fin 2 → ℝ => (![u 0, u 1, -2], ExtSimplex.vertex 0)) ''
      Metric.closedBall 0 1, ?_, (isCompact_closedBall _ _).image ?_, fun y hy _ => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ i
      have hu' : ∀ i : Fin 2, |u i| ≤ 1 := fun i => (Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm u i).trans (mem_closedBall_zero_iff.1 hu))
      have h0 := abs_le.1 (hu' 0)
      have h1 := abs_le.1 (hu' 1)
      fin_cases i
      · change 4 * ((0 : ℕ) : ℝ) - 3 < u 0 ∧ u 0 < 4 * ((1 : ℕ) : ℝ) - 1
        norm_num
        constructor <;> linarith
      · change 4 * ((0 : ℕ) : ℝ) - 3 < u 1 ∧ u 1 < 4 * ((1 : ℕ) : ℝ) - 1
        norm_num
        constructor <;> linarith
      · change 4 * ((0 : ℕ) : ℝ) - 3 < (-2 : ℝ) ∧ (-2 : ℝ) < 4 * ((0 : ℕ) : ℝ) - 1
        norm_num
    · refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
      fin_cases i <;> simp <;> fun_prop
    · obtain ⟨σ, hσ, e⟩ := hmap y hy
      rw [e]
      refine ⟨fun i => y.1 i.castSucc - gapCentre σ i, mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (Real.norm_eq_abs _).trans_le
          (hσ i).le), Prod.ext (by funext i; fin_cases i <;> rfl)
            (Subsingleton.elim (α := ExtSimplex 0) _ _)⟩
  · let g : GapColour len → SpacePoint K.dim → SpacePoint pointCell.dim := fun σ y =>
      (![y.1 0 - gapCentre σ 0, y.1 1 - gapCentre σ 1, -2],
        ExtSimplex.map (OrderHom.const _ (0 : Fin (pointCell.dim + 1))) y.2)
    have hg : ∀ σ, Continuous (g σ) := fun σ => by
      refine Continuous.prodMk (continuous_pi fun i => ?_)
        ((ExtSimplex.continuous_map _).comp' continuous_snd)
      fin_cases i <;> simp <;> fun_prop
    convert hLc.inter_right (isClosed_iUnion_of_finite fun σ =>
      hVc.isClosed.preimage (hg σ)) using 1
    ext y
    constructor
    · rintro ⟨hy, hyL, hyV⟩
      obtain ⟨σ, -, e⟩ := hmap y hy
      rw [e] at hyV
      exact ⟨hyL, mem_iUnion.2 ⟨σ, hyV⟩⟩
    · rintro ⟨hyL, hyV⟩
      obtain ⟨σ, hσV⟩ := mem_iUnion.1 hyV
      obtain ⟨h0, h1, -, -⟩ := mem_tubeSpace_pointCell.1 (hV hσV)
      have hσ : InGap σ y.1 := fun i => by
        fin_cases i
        · simpa [g] using h0
        · simpa [g] using h1
      have hb := hL hyL 2
      have hy : y ∈ K.tubeSpace := mem_tubeSpace_standard.2 ⟨⟨σ, hσ⟩,
        (by simpa [K, Cell.standard, HigherTangle.standardIntervals] using hb :
          -3 < y.1 2 ∧ y.1 2 < 4 * (len 2 : ℝ) - 1)⟩
      exact ⟨hy, hyL, by rw [indicator_of_mem hy, foldMap_of_inGap hσ]; exact hσV⟩

/-- The fold of a standard cell. -/
def foldTube (len : Fin 3 → ℕ) : TubeMap (Cell.standard len) pointCell :=
  ⟨(OrderHom.const _ 0, (Cell.standard len).tubeSpace,
    ((Cell.standard len).tubeSpace).indicator foldMap), isTubeMap_fold len⟩

/-- The frames of the fold. -/
def foldFrame (len : Fin 3 → ℕ) :
    SpacePoint (Cell.standard len).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  ((Cell.standard len).tubeSpace).indicator fun _ t => Matrix.diagonal ![1, 1, (t : ℝ)]

/-- The frames of the fold frame it for the rotation `1`. -/
theorem isFraming_foldFrame (len : Fin 3 → ℕ) :
    IsFraming (foldTube len : Cell.standard len ⟶ pointCell) 1 (foldFrame len) := by
  have he : ∀ y ∈ (Cell.standard len).tubeSpace, ∀ t : unitInterval,
      foldFrame len y t = Matrix.diagonal ![1, 1, (t : ℝ)] := fun y hy t =>
    congrFun (indicator_of_mem hy _) t
  dsimp only [IsFraming]
  refine ⟨fun y hy t => congrFun (indicator_of_notMem hy _) t, ?_, fun y hy => ?_,
    fun y hy t ht => ?_, fun y hy => ?_⟩
  · refine ContinuousOn.congr (f := fun z : SpacePoint (Cell.standard len).dim × unitInterval =>
      Matrix.diagonal (![1, 1, (z.2 : ℝ)] : Fin 3 → ℝ)) ?_ fun z hz => he _ hz.1 _
    refine (Continuous.matrix_diagonal (continuous_pi fun i => ?_)).continuousOn
    fin_cases i <;> simp <;> fun_prop
  · exact (he y hy 0).trans (by rw [Set.Icc.coe_zero]; exact (spaceJacobian_foldMap hy).symm)
  · rw [he y hy, Matrix.det_diagonal]
    simpa [Fin.prod_univ_three] using ht
  · rw [he y hy]
    change _ = rotationMatrix 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- **The fold of a standard cell onto the cell of one point.** -/
def foldPicture (len : Fin 3 → ℕ) :
    PictureCell.mk (Cell.standard len) ⟶ PictureCell.mk pointCell :=
  ⟨(foldTube len, 1, foldFrame len), isFraming_foldFrame len⟩

end HigherFusion

end
