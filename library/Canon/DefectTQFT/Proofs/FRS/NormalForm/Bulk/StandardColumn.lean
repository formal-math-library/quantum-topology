/-
The standard vertical ribbons of a frame.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.TargetColumn

/-!
# The standard columns

The standard vertical ribbon of a frame is a smooth regular curve in the region which stands over
the segment to its slot, with a smooth framing which does not wind, and it arrives at the field
vertically framed.

## Main results

* `DefectTQFT.FRS.BulkFrame.isPlainColumn_columnStrand`: it is a plain column.
* `DefectTQFT.FRS.BulkFrame.contMDiff_columnFraming`: its framing is smooth.
* `DefectTQFT.FRS.exists_lowBound`: a curve inside the region is low in fine coordinates.
-/

open CategoryTheory Set
open Real (smoothTransition)
open DGGPR.Spanning (unsquash)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {R m : ℝ}

theorem columnProfile_of_le {s : ℝ} (hs : s ≤ 1 / 2) : columnProfile s = 0 := by
  rw [columnProfile, expNegInvGlue.zero_of_nonpos (by linarith), zero_div]

theorem columnProfile_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < columnProfile s :=
  div_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos one_pos)

theorem columnProfile_one : columnProfile 1 = 1 := by
  rw [columnProfile, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    div_self (expNegInvGlue.pos_of_pos one_pos).ne']

theorem monotone_columnProfile : Monotone columnProfile := fun x y h =>
  div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith)) (expNegInvGlue.nonneg _)

theorem columnProfile_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    columnProfile s ∈ Icc (0 : ℝ) 1 :=
  ⟨(columnProfile_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)).ge.trans (monotone_columnProfile hs.1),
    (monotone_columnProfile hs.2).trans columnProfile_one.le⟩

theorem contDiff_columnProfile : ContDiff ℝ ∞ columnProfile :=
  (expNegInvGlue.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _

theorem deriv_columnProfile_of_le {s : ℝ} (hs : s ≤ 1 / 2) : deriv columnProfile s = 0 :=
  (uniqueDiffOn_Iic (1 / 2 : ℝ) s hs).eq_deriv _
    (contDiff_columnProfile.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const s (Iic (1 / 2)) (0 : ℝ)).congr (fun _ => columnProfile_of_le)
      (columnProfile_of_le hs))

theorem deriv_columnProfile_pos {s : ℝ} (hs : 1 / 2 < s) : 0 < deriv columnProfile s := by
  have hx : 0 < 2 * s - 1 := by linarith
  have hE : HasDerivAt expNegInvGlue (Real.exp (-(2 * s - 1)⁻¹) * (-(-((2 * s - 1) ^ 2)⁻¹)))
      (2 * s - 1) := by
    refine ((Real.hasDerivAt_exp _).comp (2 * s - 1)
      (hasDerivAt_inv hx.ne').neg).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [expNegInvGlue, not_le.2 (mem_Ioi.1 hy)]
  rw [((hE.comp s (((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const 1)).div_const _ :
    HasDerivAt columnProfile _ s).deriv, neg_neg, mul_one]
  exact div_pos (mul_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hx 2))) two_pos)
    (expNegInvGlue.pos_of_pos one_pos)

theorem columnHeight_one : columnHeight R m 1 = 0 :=
  columnHeight_of_one_le le_rfl

theorem columnHeight_nonneg (hm : 0 < m) (hmR : m ≤ R) {s : ℝ} (hs : s ≤ 1) :
    0 ≤ columnHeight R m s := by
  rcases hs.eq_or_lt with rfl | h
  · exact columnHeight_one.ge
  · exact (columnHeight_pos hm hmR h).le

theorem deriv_columnHeight_one : deriv (columnHeight R m) 1 = 0 :=
  (uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici).eq_deriv _
    ((contDiff_columnHeight R m).differentiable (by simp) 1).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (0 : ℝ)).congr
      (fun _ => columnHeight_of_one_le) columnHeight_one)

theorem injOn_columnHeight (hm : 0 < m) (hmR : m ≤ R) :
    InjOn (columnHeight R m) (Icc 0 1) := by
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
      columnHeight R m y < columnHeight R m x := fun x hx y hy hxy => by
    rcases hy.2.eq_or_lt with rfl | h1
    · exact columnHeight_one.trans_lt (columnHeight_pos hm hmR hxy)
    · exact columnHeight_lt hm hmR hxy h1
  intro x hx y hy e
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (key x hx y hy h).ne' e
  · exact (key y hy x hx h).ne e

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

omit [RightRigidCategory C] in
/-- A curve inside the region is low in sufficiently fine coordinates. -/
theorem exists_lowBound (D : Double X) {f : ℝ → X.carrier × ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hlt : ∀ s ∈ K, (f s).2 ^ 2 < D.height (f s).1) :
    ∃ B : ℝ, ∀ Λ : ℝ, B ≤ Λ → 0 < Λ → ∀ s ∈ K,
      |unsquash ((f s).2 / Real.sqrt (D.height (f s).1)) / Λ| ≤ 1 / 16 := by
  have hc : ContinuousOn (fun s => unsquash ((f s).2 / Real.sqrt (D.height (f s).1))) K := by
    intro s hs
    have h0 : 0 < D.height (f s).1 := lt_of_le_of_lt (sq_nonneg _) (hlt s hs)
    have hb : |(f s).2 / Real.sqrt (D.height (f s).1)| < 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 h0), div_lt_one (Real.sqrt_pos.2 h0),
        ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (hlt s hs)
    refine (DGGPR.Spanning.contDiffAt_unsquash hb).continuousAt.comp_continuousWithinAt
      (f := fun s => (f s).2 / Real.sqrt (D.height (f s).1))
      (ContinuousWithinAt.div (hf s hs).snd
        (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
          (D.isBoundaryDefining.contMDiff.continuous.continuousAt.comp_continuousWithinAt
            (hf s hs).fst)) (Real.sqrt_pos.2 h0).ne')
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨16 * B, fun Λ hΛ h0 s hs => ?_⟩
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have := hB s hs
  rw [Real.norm_eq_abs] at this
  linarith

namespace BulkFrame

variable (F : BulkFrame X b)

/-- The frame times the line. -/
def slabMap (z : (ℝ × ℝ) × ℝ) : X.carrier × ℝ :=
  (F z.1, z.2)

omit [RightRigidCategory C] in
theorem hasMFDerivAt_slabMap {z : (ℝ × ℝ) × ℝ} (hz : z.1 ∈ F.dom) :
    HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.slabMap z
      (((F.diff z.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) :=
  (((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp z hasFDerivAt_fst.hasMFDerivAt).prodMk
    hasFDerivAt_snd.hasMFDerivAt

omit [RightRigidCategory C] in
theorem contMDiffOn_slabMap :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ F.slabMap (Prod.fst ⁻¹' F.dom) :=
  fun z hz => (((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hz)).comp z
    contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt).contMDiffWithinAt

variable {D : Double X} {a : ℝ} {above : Bool}

omit [RightRigidCategory C] in
theorem columnPoint_mem_dom (above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((columnSlot above * columnProfile s, columnProfile s) : ℝ × ℝ) ∈ F.dom :=
  F.slot_mem_dom above (columnProfile_mem_Icc hs)

omit [RightRigidCategory C] in
/-- The standard column is smooth. -/
theorem contMDiff_columnStrand (R m : ℝ) (above : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (F.columnStrand R m above) (Icc 0 1) :=
  F.contMDiffOn_slabMap.comp
    ((((contDiff_const.mul contDiff_columnProfile).prodMk contDiff_columnProfile).prodMk
      (contDiff_const.mul (contDiff_columnHeight R m))).contMDiff.contMDiffOn (s := Icc (0 : ℝ) 1))
    fun _ hs => F.columnPoint_mem_dom above hs

omit [RightRigidCategory C] in
/-- The velocity of the standard column. -/
theorem curveVelocity_columnStrand (R m : ℝ) (above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (F.columnStrand R m above) s =
      (F.diff (columnSlot above * columnProfile s, columnProfile s)
          (columnSlot above * deriv columnProfile s, deriv columnProfile s),
        columnSide above * deriv (columnHeight R m) s) := by
  have hp := (contDiff_columnProfile.differentiable (by simp) s).hasDerivAt
  have hw : HasDerivWithinAt (fun t => (((columnSlot above * columnProfile t, columnProfile t) :
      ℝ × ℝ), columnSide above * columnHeight R m t))
      (((columnSlot above * deriv columnProfile s, deriv columnProfile s) : ℝ × ℝ),
        columnSide above * deriv (columnHeight R m) s) (Icc 0 1) s :=
    (((hp.const_mul _).prodMk hp).prodMk (((contDiff_columnHeight R m).differentiable
      (by simp) s).hasDerivAt.const_mul _)).hasDerivWithinAt
  have h1 := (F.hasMFDerivAt_slabMap (z := ((columnSlot above * columnProfile s, columnProfile s),
    columnSide above * columnHeight R m s)) (F.columnPoint_mem_dom above hs)
    ).comp_hasMFDerivWithinAt s hw.hasFDerivWithinAt.hasMFDerivWithinAt
  refine (congrArg (fun T => T (1 : ℝ)) (h1.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)))).trans ?_
  show ((F.diff (columnSlot above * columnProfile s, columnProfile s)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      ((1 : ℝ) • (((columnSlot above * deriv columnProfile s, deriv columnProfile s) : ℝ × ℝ),
        columnSide above * deriv (columnHeight R m) s)) = _
  rw [one_smul]
  rfl

omit [RightRigidCategory C] in
/-- The standard framing is smooth. -/
theorem contMDiff_columnFraming (R m a : ℝ) (above : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨F.columnStrand R m above s, F.columnFraming a above s⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) := by
  set O : Set ((ℝ × ℝ) × ℝ) := Prod.fst ⁻¹' F.dom
  have hO : IsOpen O := F.isOpen_dom.preimage continuous_fst
  set w : ℝ → (ℝ × ℝ) × ℝ := fun s =>
    ((columnSlot above * columnProfile s, columnProfile s), columnSide above * columnHeight R m s)
  set v : ℝ → (ℝ × ℝ) × ℝ := fun s =>
    ((columnSide above * (1 - smoothTransition (4 * s - 2)) * (1 - s),
      columnSide above * a * (1 - smoothTransition (4 * s - 1)) * (1 - s)), s)
  have hw : ContDiff ℝ ∞ w :=
    ((contDiff_const.mul contDiff_columnProfile).prodMk contDiff_columnProfile).prodMk
      (contDiff_const.mul (contDiff_columnHeight R m))
  have hS : ∀ c : ℝ, ContDiff ℝ ∞ fun s : ℝ => smoothTransition (4 * s - c) := fun c =>
    smoothTransition.contDiff.comp (by fun_prop)
  have hv : ContDiff ℝ ∞ v :=
    (((contDiff_const.mul (contDiff_const.sub (hS 2))).mul (contDiff_const.sub contDiff_id)).prodMk
      ((contDiff_const.mul (contDiff_const.sub (hS 1))).mul (contDiff_const.sub contDiff_id))
      ).prodMk contDiff_id
  have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ).tangent ∞
      (fun s => (⟨w s, v s⟩ : TangentBundle 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ))) (Icc 0 1) :=
    Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨hw.contMDiff.contMDiffOn, hv.contMDiff.contMDiffOn⟩
  refine ((F.contMDiffOn_slabMap.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    hO.uniqueMDiffOn).comp hsec fun s hs => F.columnPoint_mem_dom above hs).congr fun s hs => ?_
  have hd : w s ∈ O := F.columnPoint_mem_dom above hs
  have e := (congrArg (fun L => L (v s)) ((mfderivWithin_of_isOpen (f := F.slabMap) hO hd).trans
    (F.hasMFDerivAt_slabMap hd).mfderiv)).symm
  exact congrArg (fun x => (⟨F.slabMap (w s), x⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) e

omit [RightRigidCategory C] in
theorem bound_le_sqrt (D : Double X) (F : BulkFrame X b) {m : ℝ}
    (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F q)) :
    m ≤ Real.sqrt (D.height (X.bulkPt b)) := by
  rw [← F.map_zero]
  exact Real.le_sqrt_of_sq_le
    (hbelow _ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩).le

omit [RightRigidCategory C] in
/-- **The standard column is in the region, on its side.** -/
theorem columnStrand_side (hm : 0 < m) (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F q))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < columnSide above *
        (F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s).2 ∧
      (F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s).2 ^ 2 <
        D.height (F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s).1 := by
  set R := Real.sqrt (D.height (X.bulkPt b)) with hR
  have hmR : m ≤ R := bound_le_sqrt D F hbelow
  have hpos := columnHeight_pos hm hmR hs.2
  refine ⟨?_, ?_⟩
  · show 0 < columnSide above * (columnSide above * columnHeight R m s)
    rwa [← mul_assoc, columnSide_mul_self, one_mul]
  show (columnSide above * columnHeight R m s) ^ 2 <
    D.height (F (columnSlot above * columnProfile s, columnProfile s))
  rw [mul_pow, ← sq_abs (columnSide above), abs_columnSide, one_pow, one_mul]
  rcases le_or_gt s (1 / 2) with h | h
  · rw [columnProfile_of_le h, mul_zero, show F (0, 0) = X.bulkPt b from F.map_zero,
      ← Real.sq_sqrt (D.isBoundaryDefining.nonneg (X.bulkPt b)), ← hR]
    exact pow_lt_pow_left₀ ((columnHeight_lt hm hmR hs.1 hs.2).trans_eq (columnHeight_zero R m))
      hpos.le two_ne_zero
  · refine lt_of_le_of_lt (pow_le_pow_left₀ hpos.le ?_ 2)
      (hbelow _ (columnPoint_mem above (columnProfile_mem_Icc (Ioo_subset_Icc_self hs))))
    rw [columnHeight, smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, zero_add]
    exact mul_le_of_le_one_right hm.le ((div_le_one (expNegInvGlue.pos_of_pos one_pos)).2
      (expNegInvGlue.monotone (by linarith [hs.1])))

omit [RightRigidCategory C] in
/-- The standard column is framed off its velocity. -/
theorem independent_columnStrand (hm : 0 < m) (hmR : m ≤ R) (a : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![curveVelocity (F.columnStrand R m above) s,
      F.columnFraming a above s] := by
  have hd := F.columnPoint_mem_dom above hs
  rw [F.curveVelocity_columnStrand R m above hs, LinearIndependent.pair_iff, columnFraming]
  intro x y e
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, ← map_smul, ← map_add,
    smul_eq_mul] at e
  obtain ⟨e1, e2⟩ := e
  have e1' := (F.chart.bijective_diff hd).injective
    (e1.trans (_root_.map_zero (F.chart.diff _)).symm)
  simp only [Prod.mk_eq_zero] at e1'
  obtain ⟨ex, ey⟩ := e1'
  rcases le_or_gt s (1 / 2) with h | h
  · rw [deriv_columnProfile_of_le h, smoothTransition.zero_of_nonpos
      (show 4 * s - 2 ≤ 0 by linarith)] at ex
    have h1 : columnSide above * (1 - 0) * (1 - s) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (by norm_num)) (by linarith)
      cases above <;> norm_num [columnSide]
    have hy : y = 0 := (mul_eq_zero.1 (by linarith [ex] :
      y * (columnSide above * (1 - 0) * (1 - s)) = 0)).resolve_right h1
    subst hy
    obtain ⟨d, hd', hdd⟩ := exists_hasDerivAt_columnHeight hm hmR (s := s) (by linarith)
    rw [hdd.deriv, zero_mul, add_zero] at e2
    refine ⟨(mul_eq_zero.1 e2).resolve_right (mul_ne_zero ?_ hd'.ne), rfl⟩
    cases above <;> norm_num [columnSide]
  · rw [smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith)] at ey
    have hx : x = 0 := (mul_eq_zero.1 (by linarith [ey] :
      x * deriv columnProfile s = 0)).resolve_right (deriv_columnProfile_pos h).ne'
    subst hx
    rw [zero_mul, zero_add] at e2
    exact ⟨rfl, (mul_eq_zero.1 e2).resolve_right (by linarith)⟩

omit [RightRigidCategory C] in
/-- **The standard column does not wind.** -/
theorem isPlainColumn_columnStrand (hm : 0 < m)
    (hbelow : ∀ q ∈ frameRect, m ^ 2 < D.height (F q)) (a : ℝ) (above : Bool) :
    IsPlainColumn D.height F above (F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above)
      (F.columnFraming a above) where
  start := by
    show (F (columnSlot above * columnProfile 0, columnProfile 0),
      columnSide above * columnHeight _ m 0) = _
    rw [columnProfile_of_le (by norm_num), mul_zero, columnHeight_zero,
      show F (0, 0) = X.bulkPt b from F.map_zero]
  side _ hs := F.columnStrand_side hm hbelow hs
  profile := by
    refine ⟨columnProfile, monotone_columnProfile.monotoneOn _,
      columnProfile_of_le (by norm_num), columnProfile_one, fun _ _ => rfl, fun s hs => ?_⟩
    refine ⟨_, _, deriv columnProfile s, rfl, ?_, fun h0 => ?_, fun h0 => ?_⟩
    · rw [F.curveVelocity_columnStrand _ m above (Ioo_subset_Icc_self hs), ← map_smul]
      dsimp only
      congr 1
      ext <;> simp [mul_comm]
    · have h : s ≤ 1 / 2 := not_lt.1 fun h => (columnProfile_pos h).ne' h0
      rw [smoothTransition.zero_of_nonpos (show 4 * s - 2 ≤ 0 by linarith), sub_zero, mul_one,
        ← mul_assoc, columnSide_mul_self, one_mul]
      linarith [hs.2]
    · have h : 1 / 2 < s := not_le.1 fun h => h0 (columnProfile_of_le h)
      rw [smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith), sub_self, mul_zero,
        zero_mul, mul_zero, sub_zero, zero_mul, sub_zero, ← mul_assoc, ← mul_assoc,
        columnSide_mul_self, one_mul]
      exact ⟨mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) (by linarith [hs.2]),
        fun _ => mul_pos (deriv_columnProfile_pos h) (show (0 : ℝ) < s by linarith)⟩

omit [RightRigidCategory C] in
/-- The end of the standard column. -/
theorem columnStrand_end (R m a : ℝ) (above : Bool) :
    F.columnStrand R m above 1 = (F (columnSlot above, 1), 0) ∧
      F.columnFraming a above 1 = (0, 1) ∧
      curveVelocity (F.columnStrand R m above) 1 =
        (F.diff (columnSlot above, 1)
          (columnSlot above * deriv columnProfile 1, deriv columnProfile 1), 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [columnStrand, columnProfile_one, mul_one, columnHeight_one, mul_zero]
  · rw [columnFraming]
    simp only [sub_self, mul_zero, Prod.mk_zero_zero]
    exact Prod.ext (_root_.map_zero _) rfl
  · rw [F.curveVelocity_columnStrand R m above (right_mem_Icc.2 zero_le_one), columnProfile_one,
      mul_one, deriv_columnHeight_one, mul_zero]

omit [RightRigidCategory C] in
theorem injOn_columnStrand (hm : 0 < m) (hmR : m ≤ R) (above : Bool) :
    InjOn (F.columnStrand R m above) (Icc 0 1) := fun x hx y hy e =>
  injOn_columnHeight hm hmR hx hy (mul_left_cancel₀
    (show columnSide above ≠ 0 by cases above <;> norm_num [columnSide]) (congrArg Prod.snd e))

end BulkFrame

end DefectTQFT.FRS

end
