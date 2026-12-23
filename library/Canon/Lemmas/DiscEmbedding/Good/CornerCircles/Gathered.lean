/-
The circles of the corners, run with the corner in a short interval.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.Manifold.RadialPush

/-!
# Gathered circles of corners

The circle of a corner may be run so that the corner takes only a short interval before the
crossing and nothing changes near the crossing.  A collar which makes at most one turn round the
circle is then nearly straight over the whole corner.

## Main results

* `DiscEmbedding.cornerGather`: the new time.
* `DiscEmbedding.lt_of_fract_cornerGather`: the corner lies just before the crossing.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.gatheredCircle`: the circle in the new time.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.isTube_gatheredCircle`: it is a framed circle.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open PairTube

theorem exists_gatherProfile : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ x, 0 < deriv μ x) ∧
    (∀ x ≤ 1 / 16, μ x = x) ∧ (∀ x, 15 / 16 ≤ x → μ x = x) ∧ μ (29 / 32) ≤ 7 / 16 := by
  obtain ⟨μ, hμ, hd, h0, h1, ha⟩ := Manifold.exists_pushProfile (x₀ := 1 / 16) (x₁ := 3 / 32)
    (a := 9 / 16) (x₂ := 15 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨fun x => 1 - μ (1 - x), contDiff_const.sub (hμ.comp (contDiff_const.sub contDiff_id)),
    fun x => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have h := ((((hμ.differentiable (by simp)) (1 - x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_sub 1))).const_sub 1
    rw [show (fun x : ℝ => 1 - μ (1 - x)) = fun x => 1 - (μ ∘ HSub.hSub 1) x from rfl, h.deriv]
    simpa using hd _
  · simp [h1 (1 - x) (by linarith)]
  · simp [h0 (1 - x) (by linarith)]
  · have := ha (1 - 29 / 32) (by norm_num)
    show 1 - μ (1 - 29 / 32) ≤ 7 / 16
    linarith

/-- A time which passes the whole corner just before each whole turn and is the old time near
whole turns. -/
def cornerGather (x : ℝ) : ℝ := ⌊x⌋ + exists_gatherProfile.choose (Int.fract x)

theorem cornerGather_add_int (x : ℝ) (n : ℤ) : cornerGather (x + n) = cornerGather x + n := by
  simp only [cornerGather, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

theorem cornerGather_of_abs_le {x : ℝ} {n : ℤ} (h : |x - n| ≤ 1 / 16) : cornerGather x = x := by
  obtain ⟨-, -, h0, h1, -⟩ := exists_gatherProfile.choose_spec
  obtain ⟨ha, hb⟩ := abs_le.1 h
  rcases le_or_gt 0 (x - n) with hn | hn
  · have hf : Int.fract x = x - n := Int.fract_eq_iff.2 ⟨hn, by linarith, n, by ring⟩
    rw [cornerGather, h0 _ (by rw [hf]; linarith), Int.floor_add_fract]
  · have hf : Int.fract x = x - n + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, n - 1, by push_cast; ring⟩
    rw [cornerGather, h1 _ (by rw [hf]; linarith), Int.floor_add_fract]

theorem hasDerivAt_cornerGather (x : ℝ) :
    ∃ d > 0, HasDerivAt cornerGather d x ∧ ContDiffAt ℝ ∞ cornerGather x := by
  obtain ⟨hμ, hd, h0, h1, -⟩ := exists_gatherProfile.choose_spec
  set μ := exists_gatherProfile.choose with hμdef
  set m : ℤ := ⌊x⌋
  have hf : x - (m : ℝ) = Int.fract x := rfl
  have hev : cornerGather =ᶠ[𝓝 x] fun y => m + μ (y - m) := by
    filter_upwards [(Ioo_mem_nhds (show (m : ℝ) - 1 / 32 < x by
      linarith [Int.fract_nonneg x, hf]) (show x < m + 1 by linarith [Int.fract_lt_one x, hf]))]
      with y hy
    rcases lt_or_ge y m with hlt | hle
    · rw [cornerGather_of_abs_le (n := m) (abs_le.2 ⟨by linarith [hy.1], by linarith⟩),
        h0 _ (by linarith)]
      ring
    · have hfl : ⌊y⌋ = m := Int.floor_eq_iff.2 ⟨hle, hy.2⟩
      simp only [cornerGather, Int.fract, hfl, ← hμdef]
  refine ⟨deriv μ (x - m), hd _, ?_,
    (contDiff_const.add (hμ.comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq
      hev⟩
  exact ((((hμ.differentiable (by simp)) _).hasDerivAt.comp x
    ((hasDerivAt_id x).sub_const (m : ℝ))).const_add (m : ℝ)).congr_of_eventuallyEq hev
    |>.congr_deriv (mul_one _)

theorem contDiff_cornerGather : ContDiff ℝ ∞ cornerGather :=
  contDiff_iff_contDiffAt.2 fun x => (hasDerivAt_cornerGather x).choose_spec.2.2

theorem strictMono_cornerGather : StrictMono cornerGather :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h, -⟩ := hasDerivAt_cornerGather x
    rwa [h.deriv]

theorem cornerGather_intCast (n : ℤ) : cornerGather n = n :=
  cornerGather_of_abs_le (n := n) (by norm_num)

theorem floor_cornerGather (x : ℝ) : ⌊cornerGather x⌋ = ⌊x⌋ :=
  Int.floor_eq_iff.2 ⟨(cornerGather_intCast _).ge.trans
      (strictMono_cornerGather.monotone (Int.floor_le x)),
    (strictMono_cornerGather (Int.lt_floor_add_one x)).trans_eq (by
      rw [show ((⌊x⌋ : ℝ) + 1) = ((⌊x⌋ + 1 : ℤ) : ℝ) by push_cast; ring, cornerGather_intCast])⟩

/-- **The corner lies just before the crossing.** -/
theorem lt_of_fract_cornerGather {x : ℝ} (h : 7 / 16 < Int.fract (cornerGather x)) :
    29 / 32 < Int.fract x := by
  obtain ⟨hμ, hd, -, -, h7⟩ := exists_gatherProfile.choose_spec
  by_contra hle
  have h1 : exists_gatherProfile.choose (Int.fract x) ≤ 7 / 16 :=
    ((strictMono_of_deriv_pos hd).monotone (not_lt.1 hle)).trans h7
  rw [Int.fract, floor_cornerGather, cornerGather, add_sub_cancel_left] at h
  linarith

/-- The place in the new time. -/
def gatherPlace (z : ℂ) : ℂ := (cornerGather z.re : ℂ) + (z.im : ℂ) * I

@[simp]
theorem gatherPlace_re (z : ℂ) : (gatherPlace z).re = cornerGather z.re := by simp [gatherPlace]

@[simp]
theorem gatherPlace_im (z : ℂ) : (gatherPlace z).im = z.im := by simp [gatherPlace]

theorem contDiff_gatherPlace : ContDiff ℝ ∞ gatherPlace :=
  (ofRealCLM.contDiff.comp (contDiff_cornerGather.comp reCLM.contDiff)).add
    ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const)

theorem gatherPlace_add {z n : ℂ} (hn : n ∈ circlePeriods) :
    gatherPlace (z + n) = gatherPlace z + n := by
  obtain ⟨m, rfl⟩ := mem_circlePeriods.1 hn
  refine Complex.ext ?_ ?_ <;> simp [cornerGather_add_int]

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The circle of a corner in the new time. -/
def gatheredCircle (η : ℝ) (pq : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  P.circle η pq (gatherPlace p.1, p.2)

theorem gatheredCircle_line (η x : ℝ) :
    P.gatheredCircle η pq ((x : ℂ), 0) = P.loop pq ((cornerGather x : ℂ), 0) := by
  rw [gatheredCircle, show gatherPlace (x : ℂ) = (cornerGather x : ℂ) by simp [gatherPlace],
    circle_line]

/-- Near the crossing it is the circle of the corner. -/
theorem gatheredCircle_eq_circle (η : ℝ) {p : ℂ × ℂ} {n : ℤ} (h : |p.1.re - n| ≤ 1 / 16) :
    P.gatheredCircle η pq p = P.circle η pq p := by
  rw [gatheredCircle, show gatherPlace p.1 = p.1 from
    Complex.ext (by simp [cornerGather_of_abs_le h]) (by simp)]

/-- It is a framed circle with the same core. -/
theorem isTube_gatheredCircle {η : ℝ} (h : IsTube J circlePeriods (P.circle η pq)) :
    IsTube J circlePeriods (P.gatheredCircle η pq) := by
  refine isTube_comp (φ := fun p : ℂ × ℂ => (gatherPlace p.1, p.2)) isOpen_univ
    h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p) (fun p _ => h.mem_interior p)
    ((contDiff_gatherPlace.comp contDiff_fst).prodMk contDiff_snd) (fun p => ?_)
    (fun _ => mem_univ _) fun p q => ?_
  · obtain ⟨d, hd, hd', -⟩ := hasDerivAt_cornerGather p.1.re
    have hg : HasFDerivAt gatherPlace (ofRealCLM.comp (d • reCLM) + imCLM.smulRight I) p.1 := by
      refine ((ofRealCLM.hasFDerivAt.comp p.1 (hd'.comp_hasFDerivAt p.1 reCLM.hasFDerivAt)).add
        ((imCLM.smulRight I).hasFDerivAt)).congr_of_eventuallyEq (.of_forall fun z => ?_)
      simp [gatherPlace]
    refine ⟨_, (hg.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd,
      (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
    rw [Prod.ext_iff] at hv
    obtain ⟨h1, h2⟩ := hv
    simp [Complex.ext_iff, hd.ne'] at h1
    exact Prod.ext (Complex.ext h1.1 h1.2) h2
  · rw [h.eq_iff]
    refine and_congr_right fun _ => ⟨fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨m, hm⟩ := mem_circlePeriods.1 hn
      have hre := congrArg Complex.re hm
      have him := congrArg Complex.im hm
      simp at hre him
      refine mem_circlePeriods.2 ⟨m, Complex.ext ?_ (by simpa using him)⟩
      have he : q.1.re = p.1.re + m := strictMono_cornerGather.injective (by
        rw [cornerGather_add_int]; linarith)
      simp
      linarith
    · have := gatherPlace_add (z := p.1) hn
      rw [add_sub_cancel] at this
      rw [this]
      simpa using hn

end PlumbedDiscs.CornerPlan

end DiscEmbedding
