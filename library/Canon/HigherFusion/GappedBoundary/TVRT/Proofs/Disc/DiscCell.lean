import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Disc.DiscGrid

/-!
# The planar cell at the unit is the disc

The planar map of the arm opening to the right sends a grid of the type of the unit of the planar
steps, whose function is the round height, to the disc that fills the bounding circle.

## Main results

* `FieldTheoryResults.TVRT.exists_disc_grid`: the planar cell at the unit is the disc.
-/

open CategoryTheory Bundle Simplicial Opposite Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.TVRT

open HigherFusion HigherFusion.Arm HigherBord CobordismProgram CobordismProgram.Fold Canon
  Canon.Bordism BdryChart

section reindex

variable {a b : SimplexCategory} (u : C(TopologicalSimplex b.len, unitInterval))

/-- Restriction of the parameters restricts the deformation. -/
theorem discFamily_reindex (f : a ⟶ b) :
    (discFamily u).reindex some (fun _ ↦ OrderHom.id) f =
      discFamily (u.comp (TopologicalSimplex.map f)) := by
  have hI : ((discFamily u).reindex some (fun _ ↦ OrderHom.id) f).family.intervals =
      discBands a := rfl
  have hmem : ∀ p : Point 3 a.len,
      p ∈ ((discFamily u).reindex some (fun _ ↦ OrderHom.id) f).family.total ↔
        p ∈ (discFamily (u.comp (TopologicalSimplex.map f))).family.total := fun p ↦ by
    constructor
    · intro hp
      have h := ((discFamily u).family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f p hp).1
      exact (mem_discFamily_iff _ p).2 ((mem_discFamily_iff u _).1 h)
    · intro hp
      have h := (mem_discFamily_iff _ p).1 hp
      obtain ⟨β, hβ⟩ := mem_iUnion.1 ((mem_discFamily_iff u
        (p.1, TopologicalSimplex.map f p.2)).2 h)
      exact mem_iUnion.2 ⟨β, (mem_box_discBands_iff (q := timeParam p)).2 h.1, β, rfl, hβ⟩
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · exact hI
    · obtain rfl : β = 0 := Subsingleton.elim _ _
      ext q
      simpa [BordismFamily.total, iUnion_const] using hmem q
  · have hb := ((discFamily u).family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f p hp).1
    refine Eq.trans (vec_discFamily u ⟨_, hb⟩ i)
      (Eq.trans ?_ (vec_discFamily _ ⟨p, hp'⟩ i).symm)
    have hu : ∀ v, (valleyTurn (u.comp (TopologicalSimplex.map f))).unturn (timeParam p) v =
        (valleyTurn u).unturn (p.1.2, TopologicalSimplex.map f p.2) v := fun _ ↦ rfl
    rw [vec_arcConst, vec_arcConst, hu]
    refine congrArg₂ (fun (c : ℝ) (v : Ambient 3) ↦ c • v) rfl (congrArg _ ?_)
    exact congrArg (fun z ↦ (arcFamily.str : Framing _).vec z i)
      (Subtype.ext (Prod.ext rfl (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)))

end reindex

/-- The deformation of the arm over the interval. -/
def discPath : StructuredFamily (framingStructure 3) 1 (fun i ↦ (discLevel i).len) ⦋1⦌ :=
  discFamily ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
    ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩

/-- The two ends of the deformation are in one component. -/
theorem π₀_mk_discFamily :
    SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op discLevel))
        (discFamily (a := ⦋0⦌) (ContinuousMap.const _ 0)) =
      SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op discLevel))
        (discFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)) := by
  refine SSet.π₀.sound (X := ((Canon.PBordFr 3).level 1).obj (op discLevel))
    (SSet.Edge.mk discPath ?_ ?_)
  · refine (discFamily_reindex _ (SimplexCategory.δ (1 : Fin 2))).trans
      (congrArg discFamily (ContinuousMap.ext fun s ↦ Subtype.ext ?_))
    exact map_δ_apply_one 1 s
  · refine (discFamily_reindex _ (SimplexCategory.δ (0 : Fin 2))).trans
      (congrArg discFamily (ContinuousMap.ext fun s ↦ Subtype.ext ?_))
    exact map_δ_apply_one 0 s

/-- The level of the disc among the levels of the planar grids. -/
def discGridHom : discLevel ⟶ squareIndex 1 1 1 := fun i ↦
  match i with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- A normal arm turned by the turn of the valley is the beginning of the deformation. -/
theorem turned_eq_discFamily {T : PlanarTurn 0 1 0}
    {J : IntervalGrid (fun i ↦ (discLevel i).len) 0}
    (hσ : IsNormalCell (0 + 1) (arcConst ⦋0⦌)) (hT : T.IsTurnOn J)
    (eT : T = valleyTurn (a := ⦋0⦌) (ContinuousMap.const _ 0)) (eJ : J = discBands ⦋0⦌) :
    hσ.turned (a := ⦋0⦌) T J hT = discFamily (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  subst eT eJ
  refine framedFamily_ext rfl fun p hp hp' ↦ funext fun i ↦ ?_
  refine (IsNormalCell.vec_turned hσ hT ⟨p, hp⟩ i).trans
    (Eq.trans ?_ (vec_discFamily _ ⟨p, hp'⟩ i).symm)
  have e : valleyStretch (a := ⦋0⦌) (ContinuousMap.const _ 0) (timePoint
      (valleyTurn (a := ⦋0⦌) (ContinuousMap.const _ 0)).timeMap p) i = 1 := by
    fin_cases i <;> simp [valleyStretch]
  rw [e, one_smul]

/-- **The planar cell at the unit is the beginning of the deformation.** -/
theorem planarVertex_discGrid :
    (isNormalCell_arcFamily.planarVertex (j := 0) (r := 1) (mul_one (1 : ℝ)) ⦋0⦌
        (discGrid (ContinuousMap.const _ 1))).reindex some
      (fun i ↦ (discGridHom i).toOrderHom) (𝟙 ⦋0⦌) =
      discFamily (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  rw [← IsNormalCell.planarVertex_reindex]
  refine turned_eq_discFamily _ _ ?_ ?_
  · have h1 : ∀ x : (Fin (1 + 2 + 0) → ℝ) × TopologicalSimplex 0,
        lowerWeight (j := 0) x = 1 := fun x ↦ by simp [lowerWeight]
    rw [PlanarGrid.turn, dif_pos (show MeetsBothBands _ from fun i hi ↦ absurd hi
        (Nat.not_lt_zero _))]
    refine PlanarTurn.ext (funext fun y ↦ ?_) (funext fun x ↦ ?_) (funext fun x ↦ ?_)
    · simp [PlanarProfile.turn, PlanarProfile.time, PlanarProfile.across, PlanarGrid.reindex,
        PlanarProfile.reindex, discGrid, valleyTurn, valleyTime]
      ring_nf
    · simp [PlanarProfile.turn, valleyTurn, h1]
    · simp [PlanarProfile.turn, PlanarProfile.time, PlanarProfile.across, PlanarGrid.reindex,
        PlanarProfile.reindex, discGrid, valleyTurn, valleyTime, valleyDepth,
        Canon.Bordism.planarPair, h1]
      ring_nf
  · have hg : ∀ i p, ((discGridHom i).toOrderHom p : ℕ) = p := fun i p ↦ by
      fin_cases i <;> rfl
    funext i
    refine IntervalFamily.ext (funext fun p ↦ funext fun s ↦ ?_) (funext fun p ↦ funext fun s ↦ ?_)
    · show discCentres i ((discGridHom i).toOrderHom p) -
          widenedRadius i (ContinuousMap.const _ (1 : unitInterval) (TopologicalSimplex.map _ s)) =
        (discIntervals i).a p (ExtSimplex.vertex 0)
      simp only [discCentres, widenedRadius, hg, ContinuousMap.const_apply]
      fin_cases i <;> fin_cases p <;>
        simp [discIntervals, IntSimplex.constPair, IntSimplex.unitFamily] <;> norm_num
    · show discCentres i ((discGridHom i).toOrderHom p) +
          widenedRadius i (ContinuousMap.const _ (1 : unitInterval) (TopologicalSimplex.map _ s)) =
        (discIntervals i).b p (ExtSimplex.vertex 0)
      simp only [discCentres, widenedRadius, hg, ContinuousMap.const_apply]
      fin_cases i <;> fin_cases p <;>
        simp [discIntervals, IntSimplex.constPair, IntSimplex.unitFamily] <;> norm_num

/-- The paraboloid over the intervals of the disc is a bordism of the round chart. -/
theorem isBordism_disc : roundChart.IsBordism discIntervals discIntervals := by
  refine Arc.isBordism_chart (fun _ _ => by norm_num) (fun j τ _ t hA hB => ?_)
    fun j τ _ t _ _ hd => ?_
  · rw [intA_self] at hA
    rw [intB_self] at hB
    rw [intA_self, intB_self]
    fin_cases j
    · right
      show (1 : ℝ) ≤ roundHeight t
      have : t ≤ 1 / 4 := hB
      unfold roundHeight
      nlinarith
    · right
      show (1 : ℝ) ≤ roundHeight t
      have : 3 / 4 ≤ t := hA
      unfold roundHeight
      nlinarith
  · rw [deriv_roundHeight] at hd
    obtain rfl : t = 1 / 2 := by linarith
    rw [intA_self, intB_self]
    fin_cases j
    · right; left
      show (-1 : ℝ) < roundHeight (1 / 2)
      norm_num [roundHeight]
    · left
      show roundHeight (1 / 2) < (0 : ℝ)
      norm_num [roundHeight]

/-- The disc is the bordism of the round chart over its intervals. -/
theorem bordism_disc :
    (BdryChart.bordism isBordism_disc fun _ : Fin 1 => (0 : ℝ)) = boundingDisc := by
  have hI : (moving discIntervals discIntervals fun _ : Fin 1 => (0 : ℝ)) = discIntervals :=
    moving_zero _ _
  refine Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_))
  have hb : ∀ q : (Fin 3 → ℝ) × ExtSimplex 0, q ∈ boxFamily discIntervals ↔
      q.1 ∈ box discIntervals discIntervals
        (ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) q.2) := fun q => by
    conv_lhs => rw [← hI]
    exact mem_boxFamily_moving
  refine Arc.mem_graph_chart.trans (Iff.trans ?_ (mem_graphInf_planarStrSimplex _ _ _ _ z).symm)
  simp only [deriv_roundHeight]
  constructor
  · rintro ⟨hbox, x, hx, h1, hv1, hv2⟩
    have hheight : circleHeight (x, z.1.1.2.1 0) = z.1.1.2.1 1 := by
      rw [h1]
      unfold circleHeight roundHeight
      ring
    refine ⟨(fun _ => x, z.1.1.2), (fun _ => frameCoord z 0, z.1.2.2),
      ⟨hheight, (hb _).2 hbox⟩, ?_, ?_⟩
    · rw [fderiv_circleHeight]
      simp only [hv2, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine Prod.ext (Prod.ext (Prod.ext hx rfl) (Prod.ext hv1 rfl))
        (congrArg (TotalSpace.mk PUnit.unit) (WithLp.ofLp_injective 2 (funext fun i => ?_)))
      fin_cases i
      · rfl
      · exact (congrFun hv2 0).symm
      · exact (congrFun hv2 2).symm
  · rintro ⟨q, u, hq, hu, rfl⟩
    rw [fderiv_circleHeight] at hu
    have hh : circleHeight (q.1 0, q.2.1 0) = q.2.1 1 := hq.1
    refine ⟨(hb _).1 hq.2, q.1 0, ?_, ?_, ?_, ?_⟩
    · exact congrArg (extendZero 1) (funext fun m => congrArg q.1 (Subsingleton.elim m 0))
    · show q.2.1 1 = 64 * q.1 0 ^ 2 + roundHeight (q.2.1 0)
      rw [← hh]
      unfold circleHeight roundHeight
      ring
    · exact congrArg (extendZero 1) (funext fun m => congrArg u.1 (Subsingleton.elim m 0))
    · funext m
      fin_cases m
      · rfl
      · show u.2 1 = 2 * 64 * q.1 0 * u.1 0 + 128 * (q.2.1 0 - 1 / 2) * u.2 0
        rw [← hu]
        ring
      · rfl

/-- The disc over the topological simplex. -/
theorem framedRestrict_boundingDisc :
    ((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc =
      BdryChart.restrict isBordism_disc := by
  rw [← bordism_disc]
  rfl

/-- **The end of the deformation is the disc.** -/
theorem discFamily_one :
    discFamily (a := ⦋0⦌) (ContinuousMap.const _ 1) = BdryChart.restrict isBordism_disc := by
  set F := discFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)
  have hbox : ∀ t : Fin 3 → ℝ, t ∈ box discIntervals discIntervals 0 ↔
      t 0 ∈ Ioo (0 : ℝ) 1 ∧ t 1 ∈ Ioo (-2 : ℝ) 1 ∧ t 2 ∈ Ioo (0 : ℝ) 1 := fun t ↦ by
    simp only [box, intA_self, intB_self, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun h i ↦ by
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2⟩
  have hden : ∀ d : ℝ, d ∈ Ico (0 : ℝ) (3 / 2) → denom (1 / 2 + d / 64) = 1 := fun d hd ↦ by
    rw [denom, smoothTransition.zero_of_nonpos (by linarith [hd.2]), zero_mul, add_zero]
  have hmem : ∀ p : Point 3 0, p ∈ F.family.total ↔
      p ∈ (BdryChart.restrict isBordism_disc).family.total := by
    intro p
    refine (mem_discFamily_iff _ p).trans
      (Iff.trans ?_ (BdryChart.mem_total_restrict_iff isBordism_disc p).symm)
    rw [hbox]
    refine and_congr_right fun hb ↦ ?_
    have hd : valleyDepth (a := ⦋0⦌) (timeParam p) = p.1.2 1 - roundHeight (p.1.2 0) := rfl
    constructor
    · rintro ⟨hx, he⟩
      simp only [ContinuousMap.const_apply, Icc.coe_one, hd] at he
      have hlt : p.1.2 1 - roundHeight (p.1.2 0) < 3 / 2 := by
        unfold roundHeight
        nlinarith [hb.2.1.2, sq_nonneg (p.1.2 0 - 1 / 2)]
      have hge : 0 ≤ p.1.2 1 - roundHeight (p.1.2 0) := by
        by_contra hc
        nlinarith [valleyTime_lt_half (u := 1) ⟨zero_le_one, le_rfl⟩ (not_le.1 hc),
          mul_nonneg (sq_nonneg (p.1.1 0))
            (denom_pos (valleyTime 1 (p.1.2 1 - roundHeight (p.1.2 0)))).le]
      rw [valleyTime_one ⟨by linarith, by linarith⟩, hden _ ⟨hge, hlt⟩] at he
      refine ⟨![p.1.1 0, p.1.2 0, p.1.2 2], Prod.ext (funext fun m ↦ ?_) (funext fun i ↦ ?_)⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [roundChart, Arc.chart, Arc.pos, extendZeroProd, extendZero]
        · simp [extendZeroProd, extendZero, show ¬m < 1 by omega, hx m hm]
      · fin_cases i
        · rfl
        · show p.1.2 1 = 64 * p.1.1 0 ^ 2 + roundHeight (p.1.2 0)
          linarith
        · rfl
    · rintro ⟨q, hq⟩
      have hx0 : p.1.1 0 = q 0 := by
        rw [hq]; simp [roundChart, Arc.chart, Arc.pos, extendZeroProd, extendZero]
      have ht0 : p.1.2 0 = q 1 := by rw [hq]; rfl
      have ht1 : p.1.2 1 = 64 * q 0 ^ 2 + roundHeight (q 1) := by rw [hq]; rfl
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [hq]; simp [extendZeroProd, extendZero, show ¬m < 1 by omega]
      · simp only [ContinuousMap.const_apply, Icc.coe_one, hd, ht0, ht1, add_sub_cancel_right]
        have h2 : 64 * q 0 ^ 2 < 3 / 2 := by
          have := hb.2.1.2
          rw [ht1] at this
          unfold roundHeight at this
          nlinarith [sq_nonneg (q 1 - 1 / 2)]
        have h3 : (0 : ℝ) ≤ 64 * q 0 ^ 2 := by positivity
        rw [valleyTime_one ⟨by linarith, by linarith⟩, hden _ ⟨h3, h2⟩, hx0]
        ring
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · refine (intervals_discFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)).trans
        (funext fun m ↦ IntervalFamily.ext
        (funext fun j ↦ funext fun s ↦ ((restrict_lo isBordism_disc m j s).trans ?_).symm)
        (funext fun j ↦ funext fun s ↦ ((restrict_hi isBordism_disc m j s).trans ?_).symm))
      · rfl
      · rfl
    · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim _ _
      ext q
      simpa [BordismFamily.total, iUnion_const] using hmem q
  · obtain ⟨hb, q, hq⟩ := (BdryChart.mem_total_restrict_iff isBordism_disc p).1 hp'
    rw [hbox] at hb
    refine (vec_discFamily _ ⟨p, hp⟩ i).trans
      (Eq.trans ?_ (BdryChart.vec_restrict isBordism_disc ⟨p, hp'⟩ q hq i).symm)
    have hx0 : p.1.1 0 = q 0 := by
      rw [hq]; simp [roundChart, Arc.chart, Arc.pos, extendZeroProd, extendZero]
    have ht0 : p.1.2 0 = q 1 := by rw [hq]; rfl
    have ht1 : p.1.2 1 = 64 * q 0 ^ 2 + roundHeight (q 1) := by rw [hq]; rfl
    set T := valleyTurn (a := ⦋0⦌) (ContinuousMap.const _ 1)
    have hd : valleyDepth (a := ⦋0⦌) (timeParam p) = 64 * q 0 ^ 2 := by
      show p.1.2 1 - roundHeight (p.1.2 0) = _
      rw [ht0, ht1, add_sub_cancel_right]
    have h2 : 64 * q 0 ^ 2 < 3 / 2 := by
      have := hb.2.1.2
      rw [ht1] at this
      unfold roundHeight at this
      nlinarith [sq_nonneg (q 1 - 1 / 2)]
    have hI : (64 * q 0 ^ 2) ∈ Ioo (-2 : ℝ) 2 := ⟨by nlinarith [sq_nonneg (q 0)], by linarith⟩
    have hτ : T.timeMap (timeParam p) (planarFst 0 1) = 1 / 2 + q 0 ^ 2 := by
      rw [PlanarTurn.timeMap_planarFst, time_valleyTurn, hd, ContinuousMap.const_apply,
        Icc.coe_one, valleyTime_one hI]
      ring
    have hparam : armParam 1 (timePoint T.timeMap p).1 0 = q 0 := by
      show p.1.1 0 * Real.sqrt
          (denom (1 / 2 + 1 * (T.timeMap (timeParam p) (planarFst 0 1) - 1 / 2)))
        = q 0
      rw [hτ, one_mul, add_sub_cancel_left, denom,
        smoothTransition.zero_of_nonpos (by linarith), hx0]
      simp
    have hdh : deriv height (q 0) = 1 := deriv_height_of_sq_lt (by linarith)
    obtain ⟨hsF, hsS⟩ := slopes_valleyTurn (a := ⦋0⦌) (u := ContinuousMap.const _ 1)
      (x := timeParam p) (hd ▸ hI)
    have hr : valleyRate 1 (64 * q 0 ^ 2) = 1 / 64 := by simp [valleyRate]
    have hw : T.weight (timeParam p) = 1 := by
      show middleWeight (valleyTime _ (valleyDepth (timeParam p))) = 1
      rw [hd, ContinuousMap.const_apply, Icc.coe_one, valleyTime_one hI,
        middleWeight_eq_one (by linarith [sq_nonneg (q 0)]) (by linarith)]
    have hS : T.entrySnd (timeParam p) = 1 / 64 := by
      simp only [PlanarTurn.entrySnd, hw, T, hsS, hd, ContinuousMap.const_apply, Icc.coe_one, hr]
      ring
    have hdet : T.det (timeParam p) = 1 / 64 := (entries_valleyTurn.2).symm.trans hS
    have hF : T.entryFst (timeParam p) = -(2 * (q 1 - 1 / 2)) := by
      simp only [PlanarTurn.entryFst, hw, T, hsF, hd, ContinuousMap.const_apply, Icc.coe_one, hr,
        show (timeParam p).1 (planarFst 0 1) = q 1 from ht0]
      ring
    rw [vec_arcConst]
    erw [vec_armFamily (one_mul (1 : ℝ))]
    have hsp := (speed_pos (q 0)).ne'
    rw [BdryChart.frame, roundChart, Arc.deriv_chart]
    have hang : T.angle (timeParam p) = π / 2 := rfl
    have hstr : valleyStretch (a := ⦋0⦌) (ContinuousMap.const _ 1) (timePoint T.timeMap p) =
        ![speed (q 0), 1, 1] := by
      unfold valleyStretch
      rw [hparam]
      simp
    have hU : ∀ v : Ambient 3, T.unturn (timeParam p) v =
        (v.1, ![-(v.2 1), (v.2 0 - 2 * (q 1 - 1 / 2) * v.2 1) * 64, v.2 2]) := fun v ↦ by
      simp only [PlanarTurn.unturn, hang, hS, hdet, hF, Real.cos_pi_div_two, Real.sin_pi_div_two]
      refine Prod.ext rfl (funext fun n ↦ ?_)
      fin_cases n <;> simp [planarFst, planarSnd]
      all_goals ring
    rw [hstr, hparam, hdh, hU]
    refine Prod.ext (funext fun m ↦ ?_) (funext fun n ↦ ?_)
    · fin_cases i <;> cases m <;> simp [Arc.chart, extendZeroProd, extendZero, hsp]
    · fin_cases i <;> fin_cases n <;>
        simp [Arc.chart, extendZeroProd, deriv_roundHeight]
      all_goals (try field_simp)
      all_goals ring

/-- **The planar cell of the arm at the unit is the disc.** -/
theorem exists_disc_grid :
    ∃ P : ((planarGrids 0 1).obj (op (squareIndex 1 1 1))) _⦋0⦌,
      SSet.π₀.mk P = squareWalk 1 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]) isWalk_unit ∧
        SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op discLevel))
            ((isNormalCell_arcFamily.planarVertex (j := 0) (r := 1) (mul_one (1 : ℝ)) ⦋0⦌ P).reindex
              some (fun i ↦ (discGridHom i).toOrderHom) (𝟙 ⦋0⦌)) =
          SSet.π₀.mk (((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc) := by
  refine ⟨discGrid (ContinuousMap.const _ 1), π₀_mk_discGrid, ?_⟩
  rw [planarVertex_discGrid, π₀_mk_discFamily, discFamily_one, ← framedRestrict_boundingDisc]
  rfl

end FieldTheoryResults.TVRT

end
