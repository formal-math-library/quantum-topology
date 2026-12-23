/-
An open set around the moving region whose images at different constituents stay apart.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Motion
import Canon.Bridge.Proofs.Clasper.Polar.Signs
import Canon.Lemmas.Clasper.SurgeryTube

/-!
# The support of the polar isotopy at a constituent

Inside the domain of a star chart the polar isotopy can be supported in an open set that meets the
far halves of the overlap boxes only near the own cores and misses closed tubes about the far
cores.  The supports at the two ends of an edge then have disjoint images.

## Main definitions and results

* `Clasper.Polar.supportRegion`, `Clasper.Polar.isOpen_supportRegion`: the open set.
* `Clasper.Polar.movingRegion_subset_supportRegion`: it contains the moving region.
* `Clasper.Polar.exists_eq_stdTube_of_mem_supportRegion`: what it is in a far half of a box.
-/

open Set Function Real Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace Clasper.Polar

/-- An open neighbourhood of the standard core, in the coordinates of its slot. -/
def coreNhd : Set (ℝ × ℂ) :=
  {q | q.2 ≠ 1 ∧ |‖q.2 - 1‖ - 2| < 1 / 500 ∧ |q.1 - coreSurface q.2| < 1 / 500}

/-- The half of the closed box around the standard band that is nearer to the other end. -/
def farHalfBox : Set (ℝ × ℂ) :=
  {q | |q.1| ≤ 1 ∧ 13 / 5 ≤ q.2.re ∧ q.2.re ≤ 7 / 2 ∧ |q.2.im| ≤ 11 / 5}

/-- Closed tubes about the images of the standard core under the symmetries of the band, turned to
all slots. -/
def farTubes : Set (ℝ × ℂ) :=
  ⋃ (j : Fin 3) (b : Bool),
    (fun x => slotRot j (stdFlip b (stdTube x))) '' (Icc 0 (2 * π) ×ˢ closedBall 0 (1 / 10))

/-- The open set that supports the polar isotopy in the chart domain `D`. -/
def supportRegion (D : Set (ℝ × ℂ)) : Set (ℝ × ℂ) :=
  D ∩ {p | 1 / 2 < ‖p.2‖} ∩
    (⋂ j : Fin 3, slotRotInv j ⁻¹' (farHalfBoxᶜ ∪ coreNhd)) ∩ farTubesᶜ

theorem isClosed_farTubes : IsClosed farTubes := by
  refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun b => ?_
  have hc : Continuous (stdFlip b) := by
    cases b
    · exact continuous_fst.prodMk (continuous_const.sub continuous_snd)
    · exact continuous_fst.neg.prodMk
        (continuous_const.sub (Complex.continuous_conj.comp continuous_snd))
  exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image ((contDiff_slotRot j).continuous.comp
    (hc.comp contDiff_stdTube.continuous))).isClosed

theorem isOpen_supportRegion {D : Set (ℝ × ℂ)} (hD : IsOpen D) : IsOpen (supportRegion D) := by
  refine ((hD.inter (isOpen_lt continuous_const continuous_snd.norm)).inter
    (isOpen_iInter_of_finite fun j => ?_)).inter isClosed_farTubes.isOpen_compl
  refine IsOpen.preimage (continuous_fst.prodMk (continuous_const.mul continuous_snd)) ?_
  refine IsOpen.union ?_ ?_
  · exact ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)).inter
        ((isClosed_le (Complex.continuous_re.comp continuous_snd) continuous_const).inter
          (isClosed_le (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))
            continuous_const)))).isOpen_compl
  · rw [isOpen_iff_mem_nhds]
    rintro q ⟨h1, h2, h3⟩
    have hc : ContinuousAt (fun q : ℝ × ℂ => |q.1 - coreSurface q.2|) q :=
      (continuousAt_fst.sub
        ((contDiffAt_coreSurface h1).continuousAt.comp continuousAt_snd)).abs
    filter_upwards [continuousAt_snd.eventually (isOpen_ne.mem_nhds h1),
      ((continuous_snd.sub continuous_const).norm.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds h2), hc.eventually (gt_mem_nhds h3)] with x a b c
    exact ⟨a, b, c⟩

/-- A point near the core is in a thin standard tube. -/
theorem exists_eq_stdTube_of_mem_coreNhd {q : ℝ × ℂ} (h : q ∈ coreNhd) :
    ∃ t w, ‖w‖ < 1 / 10 ∧ q = stdTube (t, w) := by
  obtain ⟨h1, h2, h3⟩ := h
  set a := 20 * (‖q.2 - 1‖ - 2) with ha
  set w : ℂ := ⟨a, 20 * (coreSurface q.2 - q.1)⟩
  refine ⟨(q.2 - 1).arg, w, ?_, ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im w).trans_lt ?_
    rw [abs_lt] at h2 h3
    have : |a| < 1 / 25 := abs_lt.2 ⟨by linarith, by linarith⟩
    have : |20 * (coreSurface q.2 - q.1)| < 1 / 25 := abs_lt.2 ⟨by linarith, by linarith⟩
    show |a| + |20 * (coreSurface q.2 - q.1)| < 1 / 10
    linarith
  · have hz : (stdTube ((q.2 - 1).arg, (a : ℂ))).2 = q.2 := by
      have := Complex.norm_mul_exp_arg_mul_I (q.2 - 1)
      simp only [stdTube, Complex.ofReal_re]
      rw [show 2 + a / 20 = ‖q.2 - 1‖ by linarith, this]
      ring
    have hh := congrArg Prod.fst (stdTube_real (q.2 - 1).arg (a := a) (by
      linarith [norm_pos_iff.2 (sub_ne_zero.2 h1)]))
    simp only [hz] at hh
    simp only [stdTube, Complex.ofReal_re, Complex.ofReal_im, zero_div, sub_zero] at hh hz
    refine Prod.ext ?_ hz.symm
    simp only [stdTube, w, hh]
    ring

/-- In the far half of a box the support is in the thin tube about the own core. -/
theorem exists_eq_stdTube_of_mem_supportRegion {D : Set (ℝ × ℂ)} {j : Fin 3} {q : ℝ × ℂ}
    (h : slotRot j q ∈ supportRegion D) (hq : q ∈ stdOverlap) (hre : 13 / 5 ≤ q.2.re) :
    ∃ t w, ‖w‖ < 1 / 10 ∧ q = stdTube (t, w) := by
  have h' := mem_iInter.1 h.1.2 j
  simp only [mem_preimage, slotRotInv_slotRot, mem_union, mem_compl_iff] at h'
  rcases h' with h' | h'
  · exact absurd ⟨hq.1.le, hre, hq.2.2.1.le, hq.2.2.2.le⟩ h'
  · exact exists_eq_stdTube_of_mem_coreNhd h'

/-- The support misses the closed tubes about the far cores. -/
theorem slotRot_stdFlip_stdTube_notMem_supportRegion {D : Set (ℝ × ℂ)} (j : Fin 3) (b : Bool)
    (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    slotRot j (stdFlip b (stdTube (t, w))) ∉ supportRegion D := by
  intro h
  refine h.2 (mem_iUnion₂.2 ⟨j, b, (toIcoMod two_pi_pos 0 t, w),
    ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico two_pi_pos 0 t),
      mem_closedBall_zero_iff.2 hw⟩, ?_⟩)
  have hp : Periodic (fun t => stdTube (t, w)) (2 * π) := fun t => stdTube_add_two_pi t w
  exact congrArg _ (congrArg _ (hp.sub_zsmul_eq _))

/-- The distance from the centre of the far core in terms of a bound on the radius and the
cosine. -/
theorem dist_far_lt {c s ρ : ℝ} (hs : s ^ 2 + c ^ 2 = 1)
    (h : 0 < ρ ^ 2 - 42 / 5 * c * ρ + (21 / 5) ^ 2 - (2009 / 1000) ^ 2) :
    2009 / 1000 < √((ρ * c - 21 / 5) ^ 2 + (ρ * s) ^ 2) := by
  refine (Real.lt_sqrt (by norm_num)).2 ?_
  have e : ρ * ρ * (s ^ 2 + c ^ 2) = ρ * ρ * 1 := by rw [hs]
  nlinarith

/-- The bound on the radius in terms of the cosine of the angle. -/
theorem radiusBound_le {φ c r : ℝ} (h : cos φ ≤ c) (hc : c ≤ r) (h219 : 219 / 100 ≤ r + 1 / 200)
    (hsq : c ^ 2 + 3 ≤ (r - c) ^ 2) : radiusBound φ ≤ r + 1 / 200 := by
  refine max_le ?_ h219
  have hR := sqrt_sq_eq φ
  have h0 := Real.sqrt_nonneg (cos φ ^ 2 + 3)
  have h1 := neg_one_le_cos φ
  rw [coreRadius]
  by_contra hlt
  nlinarith

/-- In the coordinates of another slot, a point within the bound has real part less than
`13 / 5`, and its distance from the centre of the far core exceeds the radius of the far tubes. -/
theorem far_bound {φ ψ ρ : ℝ} (hsum : cos φ + cos ψ ≤ 1) (hρ : 0 ≤ ρ)
    (hρφ : ρ ≤ radiusBound φ) :
    (ρ * cos ψ < 13 / 5) ∧ 2009 / 1000 < √((ρ * cos ψ - 21 / 5) ^ 2 + (ρ * sin ψ) ^ 2) := by
  have hc1 := cos_le_one ψ
  have h3 : ρ ≤ 601 / 200 := hρφ.trans ((radiusBound_le (c := 1) (r := 3) (cos_le_one φ)
    (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  rcases le_or_gt (cos ψ) (1 / 2) with h | h
  · refine ⟨by nlinarith, dist_far_lt (Real.sin_sq_add_cos_sq ψ) ?_⟩
    nlinarith [sq_nonneg (ρ - 21 / 10), mul_le_mul_of_nonneg_left h hρ]
  rcases le_or_gt (cos ψ) (87 / 100) with h' | h'
  · have h2 : ρ ≤ 2310 / 1000 := hρφ.trans ((radiusBound_le (c := 1 / 2) (r := 2305 / 1000)
      (by linarith) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
    refine ⟨by nlinarith, dist_far_lt (Real.sin_sq_add_cos_sq ψ) ?_⟩
    nlinarith [sq_nonneg (ρ - 21 / 5 * (87 / 100)), mul_le_mul_of_nonneg_left h' hρ]
  · have h2 : ρ ≤ 219 / 100 := hρφ.trans ((radiusBound_le (c := 13 / 100) (r := 2185 / 1000)
      (by linarith) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
    refine ⟨by nlinarith, dist_far_lt (Real.sin_sq_add_cos_sq ψ) ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hc1 hρ]

/-- The same bounds away from the band in the own slot. -/
theorem own_bound {φ ρ : ℝ} (hc : cos φ < 9 / 10) (hρ : 0 ≤ ρ) (hρφ : ρ ≤ radiusBound φ) :
    (ρ * cos φ < 13 / 5) ∧ 2009 / 1000 < √((ρ * cos φ - 21 / 5) ^ 2 + (ρ * sin φ) ^ 2) := by
  have h2 : ρ ≤ 2858 / 1000 := hρφ.trans ((radiusBound_le (c := 9 / 10) (r := 2853 / 1000)
    hc.le (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num))
  refine ⟨by nlinarith, dist_far_lt (Real.sin_sq_add_cos_sq φ) ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hc.le hρ]

theorem norm_stdFlip_snd_sub (b : Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    ‖(stdFlip b (stdTube (t, w))).2 - (21 / 5 : ℂ)‖ ≤ 2009 / 1000 := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have e : ‖((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ 2009 / 1000 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  set z := ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  cases b
  · show ‖(26 / 5 - (1 + z) : ℂ) - 21 / 5‖ ≤ _
    rw [show (26 / 5 - (1 + z) : ℂ) - 21 / 5 = -z by ring, norm_neg]
    exact e
  · show ‖(26 / 5 - (starRingEnd ℂ) (1 + z) : ℂ) - 21 / 5‖ ≤ _
    rw [map_add, map_one, show (26 / 5 - (1 + (starRingEnd ℂ) z) : ℂ) - 21 / 5 =
      -(starRingEnd ℂ) z by ring, norm_neg, Complex.norm_conj]
    exact e

/-- The moving region is in the support region of a domain that contains the turned standard
domains. -/
theorem movingRegion_subset_supportRegion {K : Set (Fin 3)} {D : Set (ℝ × ℂ)}
    (hD : ∀ k ∈ K, ∀ q ∈ leafDomain, slotRot k q ∈ D) :
    movingRegion K ⊆ supportRegion D := by
  rintro p ⟨k, hk, φ, ρ, h, rfl, hcase⟩
  have hρ : 1 / 2 < ρ ∧ ρ ≤ radiusBound φ := by
    rcases hcase with ⟨rfl, -⟩ | ⟨-, -, h1, h2⟩
    · exact ⟨by linarith [one_le_coreRadius φ], coreRadius_le_radiusBound φ⟩
    · exact ⟨h1, h2⟩
  have hρ0 : 0 ≤ ρ := by linarith
  have hn : ‖(polarPoint φ ρ h).2‖ = ρ := by
    simp [polarPoint, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hρ0]
  -- the point in the coordinates of any slot
  have key : ∀ j, ∃ ψ, slotRotInv j (slotRot k (polarPoint φ ρ h)) = polarPoint ψ ρ h ∧
      (j = k ∧ ψ = φ ∨ cos φ + cos ψ ≤ 1) := by
    intro j
    refine ⟨φ + 2 * π * (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / 3, ?_, ?_⟩
    · refine (slotRot_eq_iff j).1 ?_ |>.symm
      refine Prod.ext rfl ?_
      simp only [slotRot, polarPoint, slotDir]
      rw [mul_left_comm, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rcases eq_or_ne j k with rfl | hne
      · exact Or.inl ⟨rfl, by ring⟩
      · right
        obtain ⟨h1, h2, -⟩ := cos_add_cos_le_one φ
        have hcos : ∀ n : ℤ, cos (φ + 2 * π / 3 + n * (2 * π)) = cos (φ + 2 * π / 3) ∧
            cos (φ - 2 * π / 3 + n * (2 * π)) = cos (φ - 2 * π / 3) := fun n =>
          ⟨cos_add_int_mul_two_pi _ n, cos_add_int_mul_two_pi _ n⟩
        fin_cases k <;> fin_cases j <;> try exact absurd rfl hne
        · convert h2 using 2; rw [← (hcos 0).2]; congr 1; push_cast; ring
        · convert h1 using 2; rw [← (hcos (-1)).1]; congr 1; push_cast; ring
        · convert h1 using 2; rw [← (hcos 0).1]; congr 1; push_cast; ring
        · convert h2 using 2; rw [← (hcos 0).2]; congr 1; push_cast; ring
        · convert h2 using 2; rw [← (hcos 1).2]; congr 1; push_cast; ring
        · convert h1 using 2; rw [← (hcos 0).1]; congr 1; push_cast; ring
  have hsin : ∀ ψ, ‖(polarPoint ψ ρ h).2 - (21 / 5 : ℂ)‖ =
      √((ρ * cos ψ - 21 / 5) ^ 2 + (ρ * sin ψ) ^ 2) := fun ψ => by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [polarPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring_nf
  have hre : ∀ ψ, (polarPoint ψ ρ h).2.re = ρ * cos ψ := fun ψ => by
    simp [polarPoint, Complex.exp_ofReal_mul_I_re]
  have hdom : polarPoint φ ρ h ∈ leafDomain := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hc, hh, h1, h2⟩
    · obtain ⟨t, ht⟩ := exists_stdTube_eq φ
      rw [← ht]
      exact (stdTube_mem_leafDomain_of_norm_le_two t (w := 0) (by simp)).1
    · refine ⟨Or.inl ⟨hh, ?_⟩, by rw [hn]; linarith⟩
      rw [hn]
      linarith [radiusBound_le (c := 9 / 10) (r := 2853 / 1000) hc.le (by norm_num) (by norm_num)
        (by norm_num)]
  refine ⟨⟨⟨hD k hk _ hdom, ?_⟩, mem_iInter.2 fun j => ?_⟩, ?_⟩
  · show 1 / 2 < ‖slotDir k * (polarPoint φ ρ h).2‖
    rw [norm_mul, hn, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hρ.1
  · obtain ⟨ψ, hψ, hc⟩ := key j
    simp only [mem_preimage, hψ, mem_union, mem_compl_iff]
    rcases hc with ⟨rfl, hψφ⟩ | hsum
    · subst ψ
      rcases hcase with ⟨rfl, rfl⟩ | ⟨hc, -, -, -⟩
      · right
        obtain ⟨t, ht⟩ := exists_stdTube_eq φ
        have hne : (polarPoint φ (coreRadius φ) (coreHeight φ)).2 ≠ 1 := fun e => by
          have := norm_coreRadius_sub_one φ
          simp only [polarPoint] at e
          rw [e] at this
          norm_num at this
        refine ⟨hne, ?_, ?_⟩
        · simp [polarPoint, norm_coreRadius_sub_one]
        · simp [polarPoint, coreHeight]
      · left
        exact fun hb => absurd hb.2.1 (by rw [hre]; linarith [(own_bound hc hρ0 hρ.2).1])
    · left
      exact fun hb => absurd hb.2.1 (by rw [hre]; linarith [(far_bound hsum hρ0 hρ.2).1])
  · simp only [farTubes, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    rintro j b ⟨t, w⟩ ⟨-, hw⟩ he
    obtain ⟨ψ, hψ, hc⟩ := key j
    rw [← he, slotRotInv_slotRot] at hψ
    rw [mem_closedBall_zero_iff] at hw
    have hfar := norm_stdFlip_snd_sub b t hw
    rw [hψ, hsin] at hfar
    rcases hc with ⟨rfl, hψφ⟩ | hsum
    · subst ψ
      rcases hcase with ⟨rfl, rfl⟩ | ⟨hc, -, -, -⟩
      · obtain ⟨t', ht'⟩ := exists_stdTube_eq φ
        exact stdTube_ne_stdFlip_stdTube b t' t (w := 0) (w' := w) (by simp)
          (hw.trans (by norm_num)) (ht'.trans hψ.symm)
      · linarith [(own_bound hc hρ0 hρ.2).2]
    · linarith [(far_bound hsum hρ0 hρ.2).2]

end Clasper.Polar
