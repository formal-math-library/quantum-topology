import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ChartRestrict
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.Flip

/-!
# The arms of the bounding circle as normal cells

Over the topological simplex the arm opening to the right is a normal `1`-cell on the grid of
bands, and the arm opening to the left is the cell which the planar map of the former gives at
the step rising against its orientation.

## Main definitions

* `HigherFusion.Arm.arcFamily`, `HigherFusion.Arm.mirrorArcFamily`: the restricted arms.

## Main results

* `HigherFusion.Arm.isNormalCell_arcFamily`
* `HigherFusion.Arm.π₀_mk_planarCell_arcFamily`
-/

open CategoryTheory Bundle Simplicial Opposite Set
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Arm

open HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism BdryChart

variable {ε : ℝ}

/-- The restriction of an arm with product ends. -/
def armFamily (hε : ε * ε = 1) :
    StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) ⦋0⦌ :=
  BdryChart.restrict (isBordism_armEnd hε)

/-- The arm opening to the right over the topological simplex. -/
def arcFamily : StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) ⦋0⦌ :=
  armFamily (one_mul 1)

/-- The arm opening to the left over the topological simplex. -/
def mirrorArcFamily : StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) ⦋0⦌ :=
  armFamily (show (-1 : ℝ) * -1 = 1 by norm_num)

theorem intervals_armFamily (hε : ε * ε = 1) :
    (armFamily hε).family.intervals = bandGrid (fun i ↦ (arrowLevel i).len) 0 := by
  funext i
  refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
  · refine (restrict_lo (isBordism_armEnd hε) i j s).trans ?_
    rw [armInts_eq]
    fin_cases i <;> fin_cases j <;> rfl
  · refine (restrict_hi (isBordism_armEnd hε) i j s).trans ?_
    rw [armInts_eq]
    fin_cases i <;> fin_cases j <;> rfl

/-- The parameters of a point of an arm. -/
def armParam (ε : ℝ) (p : Ambient 3) : Fin 3 → ℝ :=
  ![p.1 0 * Real.sqrt (denom (1 / 2 + ε * (p.2 0 - 1 / 2))), p.2 1, p.2 2]

/-- The points of an arm with product ends. -/
theorem armEnd_pos (hε : ε * ε = 1) (τ : ℝ) (q : Fin 3 → ℝ) :
    ((chart ε hε).at_ 1).pos (τ, q) =
      (fun _ => height (q 0), ![1 / 2 + ε * q 0 ^ 2, q 1, q 2]) := by
  simp [BdryChart.at_, chart, pos, denomAt, height]

theorem mem_box_armInts_iff {t : Fin 3 → ℝ} :
    t ∈ box armInts armInts 0 ↔ ∀ i, t i ∈ Ioo (0 : ℝ) 1 := by
  simp only [box, intA_self, intB_self, armInts_eq, mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  fin_cases i <;> exact Iff.rfl

/-- The points of a restricted arm. -/
theorem mem_armFamily_iff (hε : ε * ε = 1) (p : Point 3 0) :
    p ∈ (armFamily hε).family.total ↔ (∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ m, 1 ≤ m → p.1.1 m = 0) ∧
      p.1.1 0 ^ 2 * denom (1 / 2 + ε * (p.1.2 0 - 1 / 2)) = ε * (p.1.2 0 - 1 / 2) := by
  refine (BdryChart.mem_total_restrict_iff (isBordism_armEnd hε) p).trans ?_
  rw [mem_box_armInts_iff]
  refine and_congr_right fun _ ↦ ?_
  have hd : ∀ t, 0 ≤ denom t := fun t ↦ by linarith [half_le_denom t]
  constructor
  · rintro ⟨q, hq⟩
    rw [armEnd_pos] at hq
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [hq]
      simp [extendZeroProd, extendZero, show ¬m < 1 by omega]
    · have h0 : p.1.1 0 = height (q 0) := by rw [hq]; simp [extendZeroProd, extendZero]
      have h1 : p.1.2 0 = 1 / 2 + ε * q 0 ^ 2 := by rw [hq]; rfl
      have h2 : ε * (p.1.2 0 - 1 / 2) = q 0 ^ 2 := by
        rw [h1]
        linear_combination q 0 ^ 2 * hε
      rw [h2, h0, height, div_pow, Real.sq_sqrt (hd _)]
      exact div_mul_cancel₀ _ (by linarith [half_le_denom (1 / 2 + q 0 ^ 2)])
  · rintro ⟨hx, he⟩
    refine ⟨armParam ε p.1, ?_⟩
    rw [armEnd_pos]
    have hu : armParam ε p.1 0 ^ 2 = ε * (p.1.2 0 - 1 / 2) := by
      simp [armParam, mul_pow, Real.sq_sqrt (hd _)]
      linarith
    have hh : height (armParam ε p.1 0) = p.1.1 0 := by
      rw [height, hu]
      exact mul_div_cancel_right₀ _
        (Real.sqrt_pos.2 (by linarith [half_le_denom (1 / 2 + ε * (p.1.2 0 - 1 / 2))])).ne'
    refine Prod.ext (funext fun m ↦ ?_) (funext fun i ↦ ?_)
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [extendZeroProd, extendZero, hh]
      · simp [extendZeroProd, extendZero, show ¬m < 1 by omega, hx m hm]
    · fin_cases i
      · show p.1.2 0 = 1 / 2 + ε * armParam ε p.1 0 ^ 2
        rw [hu]
        linear_combination -(p.1.2 0 - 1 / 2) * hε
      · rfl
      · rfl

/-- The derivative of an arm with product ends. -/
theorem deriv_armEnd (hε : ε * ε = 1) (q v : Fin 3 → ℝ) :
    ((chart ε hε).at_ 1).deriv (0, q) v =
      (fun _ => deriv height (q 0) * v 0, ![2 * ε * q 0 * v 0, v 1, v 2]) := by
  refine deriv_apply_eq _ ?_
  simp only [armEnd_pos]
  have e : ∀ i, HasDerivAt (fun η : ℝ => (q + η • v) i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (q i)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · exact ((contDiff_height.differentiable (by simp) (q 0)).hasDerivAt.comp_of_eq 0 (e 0)
      (by simp))
  · fin_cases i
    · refine ((((e 0).pow 2).const_mul ε).const_add (1 / 2)).congr_deriv ?_
      simp
      ring
    · exact e 1
    · exact e 2

/-- The vectors of a restricted arm. -/
theorem vec_armFamily (hε : ε * ε = 1) (p : (armFamily hε).family.total) (i : Fin 3) :
    ((armFamily hε).str : Framing _).vec p i = extendZeroProd 1 3
      (![(fun _ => deriv height (armParam ε p.1.1 0) / speed (armParam ε p.1.1 0),
          ![2 * ε * armParam ε p.1.1 0 / speed (armParam ε p.1.1 0), 0, 0]),
        ((0 : Fin 1 → ℝ), ![0, -ε, 0]), ((0 : Fin 1 → ℝ), ![0, 0, 1])] i) := by
  obtain ⟨-, q, hq⟩ := (BdryChart.mem_total_restrict_iff (isBordism_armEnd hε) p.1).1 p.2
  have hq0 : q = armParam ε p.1.1 := by
    refine (((chart ε hε).at_ 1).coord_pos (0, q)).symm.trans ?_
    rw [hq]
    simp [BdryChart.at_, chart, armParam, denomAt, extendZeroProd, extendZero]
  refine (BdryChart.vec_restrict (isBordism_armEnd hε) p q hq i).trans (congrArg _ ?_)
  rw [hq0, BdryChart.frame, deriv_armEnd]
  fin_cases i <;> refine Prod.ext (funext fun m ↦ ?_) (funext fun j ↦ ?_) <;>
    (try fin_cases j) <;> simp [BdryChart.at_, chart, basis, div_eq_mul_inv]

/-- The denominator is positive. -/
theorem denom_pos (t : ℝ) : 0 < denom t :=
  lt_of_lt_of_le (by norm_num) (half_le_denom t)

/-- The denominator far from the vertex. -/
theorem denom_of_two_thirds_le {t : ℝ} (ht : 2 / 3 ≤ t) : denom t = 6 * (t - 1 / 2) := by
  rw [denom, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Far from the vertex the height is constant. -/
theorem deriv_height_eq_zero {u : ℝ} (hu : 1 / 6 ≤ u ^ 2) : deriv height u = 0 := by
  have key : ∀ v : ℝ, 1 / 6 < v ^ 2 → deriv height v = 0 := fun v hv ↦ by
    have h0 : v ≠ 0 := fun h ↦ by norm_num [h] at hv
    have hval : ∀ w : ℝ, 1 / 6 < w ^ 2 → height w = w / |w| / Real.sqrt 6 := fun w hw ↦ by
      rw [height, denom_of_two_thirds_le (by linarith), add_sub_cancel_left,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, div_div, mul_comm]
    have hsign : ∀ w : ℝ, 0 < w * v → w / |w| = v / |v| := fun w hw ↦ by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [abs_of_pos h₁, abs_of_pos h₂, div_self h₁.ne', div_self h₂.ne']
      · rw [abs_of_neg h₁, abs_of_neg h₂, div_neg, div_neg, div_self h₁.ne, div_self h₂.ne]
    have he : height =ᶠ[𝓝 v] fun _ => height v := by
      filter_upwards [(isOpen_lt continuous_const (continuous_pow 2)).mem_nhds hv,
        (isOpen_lt continuous_const (continuous_mul_const v)).mem_nhds
          (mul_self_pos.2 h0)] with w h₁ h₂
      rw [hval w h₁, hval v hv, hsign w h₂]
    rw [he.deriv_eq, deriv_const]
  have hc : Continuous (deriv height) := contDiff_height.continuous_deriv (by simp)
  have ht : Filter.Tendsto (fun e : ℝ => u * (1 + e)) (𝓝[>] 0) (𝓝 u) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine (isClosed_eq hc continuous_const).mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  refine key _ ?_
  have he' : (0 : ℝ) < e := he
  rw [mul_pow]
  nlinarith [mul_pos (show (0 : ℝ) < u ^ 2 by linarith) he']

/-- The time of a point of the arm opening to the right, at a point in the unit cube. -/
theorem half_le_of_mem_arcFamily {p : Point 3 0} (hp : p ∈ arcFamily.family.total) :
    1 / 2 ≤ p.1.2 0 := by
  obtain ⟨-, -, he⟩ := (mem_armFamily_iff (one_mul 1) p).1 hp
  nlinarith [mul_nonneg (sq_nonneg (p.1.1 0)) (denom_pos (1 / 2 + 1 * (p.1.2 0 - 1 / 2))).le]

/-- **The arm opening to the right is a normal `1`-cell.** -/
theorem isNormalCell_arcFamily : IsNormalCell 1 arcFamily where
  intervals_eq := intervals_armFamily _
  mem_of_rel x s t u h hp := by
    obtain ⟨-, hx, he⟩ := (mem_armFamily_iff (one_mul 1) _).1 hp
    refine (mem_armFamily_iff (one_mul 1) _).2 ⟨fun i ↦ (h.1 i).2, hx, ?_⟩
    simp only [one_mul, add_sub_cancel] at he ⊢
    rcases h.2 0 Nat.zero_lt_one with h0 | ⟨m, hm, hs⟩
    · rwa [← h0]
    obtain rfl : m = 0 := le_antisymm hm (Fin.zero_le m)
    rcases hs with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · linarith [half_le_of_mem_arcFamily hp, show t 0 ≤ 1 / 3 from h₁]
    · rw [denom_of_two_thirds_le h₁] at he
      rw [denom_of_two_thirds_le h₂]
      have : x 0 ^ 2 * 6 = 1 :=
        mul_right_cancel₀ (show t 0 - 1 / 2 ≠ 0 by linarith) (by linarith)
      linear_combination (u 0 - 1 / 2) * this
  vec_eq_of_rel p q hx hs h := by
    rcases h.2 0 Nat.zero_lt_one with h0 | ⟨m, hm, hs'⟩
    · have hparam : armParam 1 p.1.1 0 = armParam 1 q.1.1 0 := by
        simp [armParam, hx, h0]
      refine funext fun i ↦ (vec_armFamily (one_mul 1) p i).trans
        (Eq.trans ?_ (vec_armFamily (one_mul 1) q i).symm)
      rw [hparam]
    obtain rfl : m = 0 := le_antisymm hm (Fin.zero_le m)
    rcases hs' with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · linarith [half_le_of_mem_arcFamily p.2, show p.1.1.2 0 ≤ 1 / 3 from h₁]
    have key : ∀ r : (armFamily (one_mul (1 : ℝ))).family.total, 2 / 3 ≤ r.1.1.2 0 →
        deriv height (armParam 1 r.1.1 0) = 0 ∧
          2 * 1 * armParam 1 r.1.1 0 / speed (armParam 1 r.1.1 0) = SignType.sign (r.1.1.1 0) := by
      intro r hr
      obtain ⟨-, -, he⟩ := (mem_armFamily_iff (one_mul 1) r.1).1 r.2
      set d := denom (1 / 2 + 1 * (r.1.1.2 0 - 1 / 2))
      have hd0 : 0 < Real.sqrt d := Real.sqrt_pos.2 (denom_pos _)
      have hu : armParam 1 r.1.1 0 = r.1.1.1 0 * Real.sqrt d := rfl
      have hu2 : armParam 1 r.1.1 0 ^ 2 = r.1.1.2 0 - 1 / 2 := by
        rw [hu, mul_pow, Real.sq_sqrt (denom_pos _).le, he, one_mul]
      have hh : deriv height (armParam 1 r.1.1 0) = 0 := deriv_height_eq_zero (by linarith)
      refine ⟨hh, ?_⟩
      have h0 : armParam 1 r.1.1 0 ≠ 0 := fun h ↦ by rw [h] at hu2; linarith
      have hsp : speed (armParam 1 r.1.1 0) = 2 * |armParam 1 r.1.1 0| := by
        rw [speed, hh, show (0 : ℝ) ^ 2 + 4 * armParam 1 r.1.1 0 ^ 2 =
          (2 * armParam 1 r.1.1 0) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul, abs_two]
      rw [hsp, mul_one, mul_div_mul_left _ _ two_ne_zero]
      rcases lt_trichotomy (r.1.1.1 0) 0 with hn | hz | hp'
      · have : armParam 1 r.1.1 0 < 0 := by rw [hu]; exact mul_neg_of_neg_of_pos hn hd0
        rw [abs_of_neg this, div_neg, div_self h0, sign_neg hn]
        simp
      · exact absurd (by rw [hu, hz, zero_mul]) h0
      · have : 0 < armParam 1 r.1.1 0 := by rw [hu]; exact mul_pos hp' hd0
        rw [abs_of_pos this, div_self h0, sign_pos hp']
        simp
    refine funext fun i ↦ (vec_armFamily (one_mul 1) p i).trans
      (Eq.trans ?_ (vec_armFamily (one_mul 1) q i).symm)
    rw [(key p h₁).1, (key p h₁).2, (key q h₂).1, (key q h₂).2]
    simp [hx]

/-- **The planar map sends the step rising against the orientation to the arm opening to the
left.** -/
theorem π₀_mk_planarCell_arcFamily
    (hk : ∀ i : Fin (1 + 2 + 0), (i : ℕ) ≤ 0 → (arrowLevel i).len ≠ 0) :
    SSet.π₀.mk (X := ((Canon.PBordFr (1 + 2 + 0)).level 1).obj (op arrowLevel))
        (((planarCell (j := 0) 1 (mul_one 1) isNormalCell_arcFamily).app (op arrowLevel)).app
          (op ⦋0⦌) (bandStep 0 1 (k := fun i ↦ (arrowLevel i).len) hk 1 (Or.inl rfl))) =
      SSet.π₀.mk (X := ((Canon.PBordFr (1 + 2 + 0)).level 1).obj (op arrowLevel))
        mirrorArcFamily := by
  obtain ⟨σ, hσ, hI, hmem, hvec⟩ :=
    exists_flipped_cell (r := 1) (v := arrowLevel) isNormalCell_arcFamily hk
  refine hσ.trans (congrArg SSet.π₀.mk ?_)
  have hne : (-1 : ℝ) * -1 = 1 := by norm_num
  have hiff : ∀ p : Point 3 0, p ∈ σ.family.total ↔ p ∈ (armFamily hne).family.total := fun p ↦ by
    refine (hmem p).trans ?_
    refine (mem_armFamily_iff (one_mul 1) _).trans
      (Iff.trans ?_ (mem_armFamily_iff hne p).symm)
    have e0 : Function.update p.1.2 (planarFst 0 1) (1 - p.1.2 (planarFst 0 1)) 0 =
        1 - p.1.2 0 := Function.update_self ..
    refine and_congr ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ (and_congr_right fun _ ↦ ?_)
    · rcases eq_or_ne i (planarFst 0 1) with rfl | hi
      · have := h (planarFst 0 1)
        simp only [Function.update_self, Set.mem_Ioo] at this ⊢
        constructor <;> linarith
      · simpa [Function.update_of_ne hi] using h i
    · rcases eq_or_ne i (planarFst 0 1) with rfl | hi
      · have := h (planarFst 0 1)
        simp only [Function.update_self, Set.mem_Ioo] at this ⊢
        constructor <;> linarith
      · simpa [Function.update_of_ne hi] using h i
    · simp only [e0, one_mul]
      rw [show 1 - p.1.2 0 - 1 / 2 = -1 * (p.1.2 0 - 1 / 2) by ring]
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · exact hI.trans (intervals_armFamily hne).symm
    · obtain rfl : β = 0 := Subsingleton.elim _ _
      ext q
      have := hiff q
      simpa [BordismFamily.total, iUnion_const, mirrorArcFamily] using this
  · replace hp' : p ∈ (armFamily hne).family.total := hp'
    have hq : ((p.1.1, Function.update p.1.2 (planarFst 0 1) (1 - p.1.2 (planarFst 0 1))), p.2) ∈
        arcFamily.family.total := (hmem p).1 hp
    rw [hvec ⟨p, hp⟩ ⟨_, hq⟩ rfl rfl i]
    refine Eq.trans ?_ (vec_armFamily hne ⟨p, hp'⟩ i).symm
    have hv : (arcFamily.str : Framing _).vec ⟨_, hq⟩ i = _ :=
      vec_armFamily (one_mul (1 : ℝ)) ⟨_, hq⟩ i
    rw [hv]
    have hparam : armParam 1 (p.1.1, Function.update p.1.2 (planarFst 0 1)
        (1 - p.1.2 (planarFst 0 1))) 0 = armParam (-1) p.1 0 := by
      have e : Function.update p.1.2 (planarFst 0 1) (1 - p.1.2 (planarFst 0 1)) (0 : Fin 3) =
          1 - p.1.2 0 := Function.update_self (planarFst 0 1) _ _
      unfold armParam
      rw [Matrix.cons_val_zero, Matrix.cons_val_zero]
      dsimp only
      rw [e,
        show 1 / 2 + 1 * (1 - p.1.2 0 - 1 / 2) = 1 / 2 + -1 * (p.1.2 0 - 1 / 2) by ring]
    rw [hparam]
    generalize armParam (-1) p.1 0 = u
    fin_cases i <;> refine Prod.ext (funext fun _ ↦ rfl) (funext fun m ↦ ?_) <;> fin_cases m <;>
      simp [extendZeroProd, planarFst, planarSnd, neg_div]

end HigherFusion.Arm

end
