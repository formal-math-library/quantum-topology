/-
Meridians of what is built on one socket die when a parallel of the other socket does.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyParallels

/-!
# The meridians of the children

Over the line of one socket of a torus stand the normal circles of radius `ρ` at an offset. This
torus meets a sheet which leaves the other socket along its normal ray in one point. Its line
along the socket is homotopic to an imaginary parallel, so when this dies the small loops round
the sheet at that point die, as they are the puncture loop.

## Main results

* `DiscEmbedding.TubedDiscs.socket_not_apply`: the two sockets near their crossing.
* `DiscEmbedding.TubedDiscs.socket_not_crossing`: the two socket circles cross once.
* `DiscEmbedding.TubedDiscs.exists_hasNullMeridianAt_socket`: the meridian of a child.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Half a turn. -/
theorem circlePoint_half : circlePoint (1 / 2) = -1 := by
  rw [circlePoint_eq, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  simp

/-- A turn is half a turn when its point is a real number which is not positive. -/
theorem exists_int_of_circlePoint {θ r : ℝ} (hr : 0 < r) (him : ((r : ℂ) * circlePoint θ).im = 0)
    (hre : ((r : ℂ) * circlePoint θ).re ≤ 0) : ∃ n : ℤ, θ - 1 / 2 = n := by
  simp only [im_ofReal_mul, re_ofReal_mul, mul_eq_zero, hr.ne', false_or] at him hre
  have hre' : (circlePoint θ).re ≤ 0 := nonpos_of_mul_nonpos_right hre hr
  have hn := norm_circlePoint θ
  have hsq : (circlePoint θ).re ^ 2 = 1 := by
    have h := Complex.sq_norm (circlePoint θ)
    rw [hn, Complex.normSq_apply, him] at h
    nlinarith
  have h1 : (circlePoint θ).re = -1 := by nlinarith
  exact circlePoint_eq_circlePoint_iff.1
    (by rw [circlePoint_half]; exact Complex.ext (by simp [h1]) (by simp [him]))

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- Near the crossing the tube of one socket reads in the tube of the other with the coordinates
exchanged and the fibre reflected. -/
theorem socket_not_apply (s : Bool) (pq : {pq // pq ∈ T.pairs}) {z : ℂ} (hz : |z.re| < 1 / 4)
    (w : ℂ) :
    T.socket (!s) pq (z, w) = T.socket s pq
      (⟨-(if s then 1 else -1) * OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) z.im,
        (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)).symm ((if s then 1 else -1) * z.re)⟩,
        -w) := by
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)
  have hgt : g.target = ball (0 : ℝ) (1 / 4) :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have h : g (g.symm ((if s then 1 else -1) * z.re)) = (if s then 1 else -1) * z.re := by
    refine g.right_inv ?_
    rw [hgt, mem_ball_zero_iff, Real.norm_eq_abs]
    cases s <;> simpa using hz
  rw [T.socket_apply, T.socket_apply]
  cases s <;>
    simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h ⊢ <;>
    rw [h] <;> refine congrArg _ (Prod.ext ?_ ?_) <;>
    simp [Complex.ext_iff, g]

/-- The two socket circles of a torus cross at their base points alone. -/
theorem socket_not_crossing (s : Bool) (q : {pq // pq ∈ T.pairs}) {t : ℝ}
    (h : T.socket (!s) q ((t : ℂ), 0) ∈ range fun u : ℝ => T.socket s q ((u : ℂ), 0)) :
    ∃ m : ℤ, t = m := by
  obtain ⟨u, hu⟩ := h
  simp only [T.socket_core_apply] at hu
  obtain ⟨⟨m, hm⟩, l, hl⟩ := mem_gaussLattice.1 ((T.isTube_torus _ q.2).eq_iff _ _ |>.1 hu).2
  cases s <;> simp at hm hl
  exacts [⟨m, hm⟩, ⟨l, hl⟩]

variable [IsManifold J ∞ M]

/-- **The meridian of a child.** `G` is, near the socket `s`, the collar along its normal ray and
meets the other socket only at the crossing; `Z` is, near that one, in fibre coordinate zero or
in real fibres without offset; small imaginary parallels of that one die off both. Then the small
loops round `G` die at points as near as wished to the crossing. -/
theorem exists_hasNullMeridianAt_socket (s : Bool) (pq : {pq // pq ∈ T.pairs}) {Z G : Set M}
    (hZc : IsClosed Z) (hGc : IsClosed G)
    (hflat : ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      (T.socket s pq (z, w) ∈ G ↔ z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re))
    (hcross : ∀ t : ℝ, T.socket (!s) pq ((t : ℂ), 0) ∈ G → ∃ n : ℤ, t = n)
    (hZ : ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      T.socket (!s) pq (z, w) ∈ Z → w = 0 ∨ (z.im = 0 ∧ w.im = 0))
    (hnull : ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (J.interior M \ (Z ∪ G)) (T.socket (!s) pq) 0 1 ((η : ℂ) * I))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ρ : ℝ, |x| < δ ∧ 0 < ρ ∧ ρ < δ ∧
      HasNullMeridianAt (J.interior M \ Z) G (T.socket s pq ((x : ℂ), (ρ : ℂ))) := by
  classical
  set C := T.socket (!s) pq with hCdef
  have hC : IsTube J circlePeriods C := T.isTube_socket _ _
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)
  have hgt : g.target = ball (0 : ℝ) (1 / 4) :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have hg0 : g.symm 0 = 0 := OpenPartialHomeomorph.univBall_symm_apply_center _ _
  -- the child in the tube of the other socket
  have hGtube : ∃ δ' > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ' → ‖w‖ < δ' →
      (C (z, w) ∈ G ↔ (∃ n : ℤ, z.re = n) ∧ w.im = 0 ∧ w.re ≤ 0) := by
    obtain ⟨δG, hδG, hflat⟩ := hflat
    obtain ⟨η₀, hη₀, hη₀4, hsymm⟩ : ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 4 ∧
        ∀ a : ℝ, |a| < η₀ → |g.symm ((if s then 1 else -1) * a)| < δG := by
      have h0 : (0 : ℝ) ∈ g.target := by rw [hgt]; simp
      have hc : Tendsto (fun a : ℝ => |g.symm ((if s then 1 else -1) * a)|) (𝓝 0) (𝓝 0) := by
        have := (continuous_abs.continuousAt.comp ((g.continuousAt_symm h0).comp_of_eq
          (f := fun a : ℝ => (if s then 1 else -1) * a) (x := 0) (by fun_prop) (by simp))).tendsto
        simpa [Function.comp_def, hg0] using this
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds hδG))
      exact ⟨min r (1 / 4), lt_min hr (by norm_num), min_le_right _ _, fun a ha =>
        hball (by simpa [Real.dist_eq] using ha.trans_le (min_le_left _ _))⟩
    have hK : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {a | η₀ ≤ |a|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    obtain ⟨δ₁, hδ₁, hfar⟩ : ∃ δ₁ > (0 : ℝ), ∀ a ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {a | η₀ ≤ |a|},
        ∀ b w, |b| < δ₁ → ‖w‖ < δ₁ → C (⟨a, b⟩, w) ∉ G := by
      have key : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, 0), ∀ a ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {a | η₀ ≤ |a|},
          C ((a : ℂ) + q.1 * I, q.2) ∉ G := by
        refine hK.eventually_forall_of_forall_eventually fun a ha => ?_
        refine ((hC.contMDiff.continuous.comp (by fun_prop :
          Continuous fun r : (ℝ × ℂ) × ℝ => ((r.2 : ℂ) + r.1.1 * I, r.1.2))).continuousAt
            (x := ((0, 0), a))).eventually_mem (hGc.isOpen_compl.mem_nhds fun hm => ?_)
        obtain ⟨n, hn⟩ := hcross a (by simpa using hm)
        have h1 : |a| ≤ 1 / 2 := abs_le.2 ha.1
        rcases eq_or_ne n 0 with rfl | hne
        · simp [hn] at ha
          linarith
        · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [← hn] at this
          linarith
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 key
      refine ⟨δ₁, hδ₁, fun a ha b w hb hw => ?_⟩
      have := hball (y := (b, w)) (by rw [Prod.dist_eq, max_lt_iff]; simp [hb, hw]) a ha
      rwa [show ((a : ℂ) + b * I) = ⟨a, b⟩ from Complex.ext (by simp) (by simp)] at this
    refine ⟨min δ₁ δG, lt_min hδ₁ hδG, fun z w hz hw => ?_⟩
    set n := round z.re
    set a := z.re - n
    have hper : C (z, w) = C (⟨a, z.im⟩, w) := by
      rw [← hC.apply_add (mem_circlePeriods.2 ⟨n, rfl⟩) ⟨a, z.im⟩ w]
      exact congrArg C (Prod.ext (Complex.ext (by simp [a]) (by simp)) rfl)
    have hint : (∃ m : ℤ, z.re = m) ↔ a = 0 := by
      refine ⟨fun ⟨m, hm⟩ => ?_, fun h => ⟨n, by linarith [h]⟩⟩
      simp only [a, n, hm, round_intCast, sub_self]
    rw [hper, hint]
    by_cases ha : |a| < η₀
    · rw [hCdef, T.socket_not_apply s pq (z := ⟨a, z.im⟩) (show |a| < 1 / 4 by linarith) w,
        hflat _ _ (hsymm a ha) (by rw [norm_neg]; exact hw.trans_le (min_le_right _ _))]
      have hzero : g.symm ((if s then 1 else -1) * a) = 0 ↔ a = 0 := by
        refine ⟨fun h => ?_, fun h => by simp [h, hg0]⟩
        have hmem : (if s then 1 else -1) * a ∈ g.target := by
          rw [hgt, mem_ball_zero_iff, Real.norm_eq_abs]
          cases s <;> simp <;> linarith
        have := g.right_inv hmem
        rw [h, OpenPartialHomeomorph.univBall_apply_zero] at this
        cases s <;> simpa using this.symm
      simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero, neg_nonneg]
      rw [hzero]
    · refine ⟨fun hm => absurd hm (hfar a ⟨abs_le.1 (abs_sub_round z.re), not_lt.1 ha⟩ _ _
        (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))), fun h => ?_⟩
      simp [h.1, hη₀] at ha
  obtain ⟨δ₂, hδ₂, hG⟩ := hGtube
  obtain ⟨δ₃, hδ₃, hZ⟩ := hZ
  -- the radius
  obtain ⟨ε, hε, hεδ, hεsmall, hεg⟩ : ∃ ε > (0 : ℝ), ε < δ ∧ 4 * ε < min δ₂ δ₃ ∧
      ∀ t : ℝ, |t| < ε → |g t| < δ := by
    have hgc : Tendsto (fun t : ℝ => |g t|) (𝓝 0) (𝓝 0) :=
      (continuous_abs.comp (OpenPartialHomeomorph.contDiff_univBall (n := 0) (c := (0 : ℝ))
        (r := 1 / 4)).continuous).tendsto' _ _ (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hgc.eventually (gt_mem_nhds hδ))
    have hm : 0 < min (min δ (min δ₂ δ₃)) r := lt_min (lt_min hδ (lt_min hδ₂ hδ₃)) hr
    refine ⟨min (min δ (min δ₂ δ₃)) r / 5, by positivity, ?_, ?_, fun t ht => hball ?_⟩
    · linarith [min_le_left (min δ (min δ₂ δ₃)) r, min_le_left δ (min δ₂ δ₃)]
    · linarith [min_le_left (min δ (min δ₂ δ₃)) r, min_le_right δ (min δ₂ δ₃)]
    · rw [Real.dist_eq, sub_zero]
      linarith [min_le_right (min δ (min δ₂ δ₃)) r]
  set R := circleTorus C ε with hRdef
  have hR : IsTube J gaussLattice R := hC.circleTorus hε
  -- where the torus is
  have hRapply : ∀ a b : ℝ, ∀ v : ℂ, R ((b : ℂ) + ((a + 1 / 2 : ℝ) : ℂ) * I, v) =
      C ((b : ℂ) + (circleRadii ε v).im * I,
        ((circleRadii ε v).re : ℂ) * circlePoint (a + 1 / 2)) := fun a b v => by
    simp [hRdef, circleTorus, circleTurn, polarPoint]
  have hsmall : ∀ (b θ : ℝ) (v : ℂ), |((b : ℂ) + (circleRadii ε v).im * I).im| < min δ₂ δ₃ ∧
      ‖((circleRadii ε v).re : ℂ) * circlePoint θ‖ < min δ₂ δ₃ := fun b θ v => by
    obtain ⟨h1, h2, h3⟩ := circleRadii_mem hε v
    refine ⟨by simpa using h3.trans (show ε < min δ₂ δ₃ by linarith), ?_⟩
    rw [norm_mul, norm_circlePoint, mul_one, norm_real, Real.norm_of_nonneg h1.le]
    linarith
  have hRG : ∀ a b : ℝ, ∀ v : ℂ,
      R ((b : ℂ) + ((a + 1 / 2 : ℝ) : ℂ) * I, v) ∈ G ↔ (a : ℂ) + b * I ∈ gaussLattice := by
    intro a b v
    obtain ⟨h1, h2⟩ := hsmall b (a + 1 / 2) v
    rw [hRapply, hG _ _ (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)),
      mem_gaussLattice]
    obtain ⟨hpos, -, -⟩ := circleRadii_mem hε v
    constructor
    · rintro ⟨⟨n, hn⟩, him, hre⟩
      obtain ⟨m, hm⟩ := exists_int_of_circlePoint hpos him hre
      exact ⟨⟨m, by simp at hm ⊢; linarith⟩, n, by simpa using hn⟩
    · rintro ⟨⟨m, hm⟩, n, hn⟩
      have hcp : circlePoint (a + 1 / 2) = -1 := by
        rw [← circlePoint_half]
        refine circlePoint_eq_circlePoint_iff.2 ⟨-m, ?_⟩
        simp at hm
        push_cast
        linarith
      rw [hcp]
      refine ⟨⟨n, by simpa using hn⟩, by simp, ?_⟩
      simp
      linarith
  set y₀ := (circleRadii ε I).im with hy₀
  have hy₀ne : y₀ ≠ 0 := by
    intro h
    have h' : circleRadii ε I = circleRadii ε 0 :=
      Complex.ext (by simp [circleRadii]) (by simpa [hy₀, circleRadii] using h)
    exact Complex.I_ne_zero (circleRadii_injective hε h')
  have hRZ : ∀ (a b : ℝ) (v : ℂ), (circleRadii ε v).im ≠ 0 →
      R ((b : ℂ) + ((a + 1 / 2 : ℝ) : ℂ) * I, v) ∉ Z := fun a b v hv hm => by
    obtain ⟨h1, h2⟩ := hsmall b (a + 1 / 2) v
    rw [hRapply] at hm
    obtain h | ⟨h, -⟩ := hZ _ _ (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) hm
    · exact mul_ne_zero (ofReal_ne_zero.2 (circleRadii_mem hε v).1.ne') (circlePoint_ne_zero _) h
    · exact hv (by simpa using h)
  -- the torus at the offset `y₀`, read with the two directions exchanged
  set f₀ : ℂ → M := fun z => R ((z.im : ℂ) + ((z.re + 1 / 2 : ℝ) : ℂ) * I, I) with hf₀
  set Y : Set M := (J.interior M \ Z) \ G
  have hW : IsOpen (J.interior M \ Z) := (J.isOpen_interior (n := ∞) (by simp)).sdiff hZc
  have hfW : ∀ z, f₀ z ∈ J.interior M \ Z := fun z => ⟨hR.mem_interior _, hRZ _ _ _ hy₀ne⟩
  have hfY : ∀ {r : ℝ}, 0 < r → ∀ z ∈ puncturedPlane r, f₀ z ∈ Y := fun {r} hr z hz =>
    ⟨hfW z, fun hm => by
      have := hz z (by simpa [re_add_im] using (hRG z.re z.im I).1 hm)
      simp at this
      linarith⟩
  -- its line along the socket dies
  obtain ⟨η, hη, hη0, hγ⟩ : ∃ η : ℝ, |η| < ε ∧ η ≠ 0 ∧
      IsNullIn (J.interior M \ (Z ∪ G)) C 0 1 ((η : ℂ) * I) :=
    (((show ∀ᶠ η : ℝ in 𝓝[≠] 0, |η| < ε from nhdsWithin_le_nhds
      ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds hε))).and
        eventually_mem_nhdsWithin).and hnull).exists.imp fun η h => ⟨h.1.1, h.1.2, h.2⟩
  have hline : IsNullIn Y (fun p : ℂ × ℂ => f₀ p.1) (-(1 + I) / 2) I 0 := by
    obtain ⟨γ, hγ, hγn⟩ := hγ
    refine (show IsNullIn Y C 0 1 ((η : ℂ) * I) from ⟨(ContinuousMap.inclusion
      (show J.interior M \ (Z ∪ G) ⊆ Y from fun y hy =>
        ⟨⟨hy.1, fun h => hy.2 (Or.inl h)⟩, fun h => hy.2 (Or.inr h)⟩)).comp γ,
      fun t => hγ t, hγn.comp_right _⟩).of_homotopy
      (fun p : ℝ × ℝ => C (((p.2 - p.1 / 2 : ℝ) : ℂ) + ((p.1 * y₀ : ℝ) : ℂ) * I,
        ((p.1 * ε : ℝ) : ℂ) + (((1 - p.1) * η : ℝ) : ℂ) * I)) ?_ ?_ ?_ ?_ ?_
    · exact (hC.contMDiff.continuous.comp (by fun_prop)).continuousOn
    · intro t ht u
      have hy₀ε : |y₀| < ε := (circleRadii_mem hε I).2.2
      have h1 : |(((u - t / 2 : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * I).im| < min δ₂ δ₃ := by
        rw [show (((u - t / 2 : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * I).im = t * y₀ by simp, abs_mul,
          abs_of_nonneg ht.1]
        nlinarith [ht.1, ht.2, abs_nonneg y₀]
      have h2 : ‖((t * ε : ℝ) : ℂ) + (((1 - t) * η : ℝ) : ℂ) * I‖ < min δ₂ δ₃ := by
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_ofReal_mul_I, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1,
          abs_of_pos hε, abs_of_nonneg (sub_nonneg.2 ht.2)]
        nlinarith [ht.1, ht.2, abs_nonneg η]
      refine ⟨⟨hC.mem_interior _, fun hm => ?_⟩, fun hm => ?_⟩
      · obtain h | ⟨h, hw⟩ :=
          hZ _ _ (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _)) hm
        · have e := congrArg Complex.re h
          have e' := congrArg Complex.im h
          simp [hε.ne'] at e e'
          subst e
          simp [hη0] at e'
        · simp [hy₀ne] at h hw
          subst h
          simp [hη0] at hw
      · obtain ⟨-, hw, hre⟩ :=
          (hG _ _ (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))).1 hm
        simp [hη0] at hw hre
        have ht1 : t = 1 := by linarith
        subst ht1
        linarith
    · intro t _ u
      have := hC.apply_add (mem_circlePeriods.2 ⟨1, rfl⟩)
        (((u - t / 2 : ℝ) : ℂ) + ((t * y₀ : ℝ) : ℂ) * I)
        (((t * ε : ℝ) : ℂ) + (((1 - t) * η : ℝ) : ℂ) * I)
      refine Eq.trans ?_ this
      refine congrArg C (Prod.ext (Complex.ext ?_ ?_) rfl) <;> simp
      ring
    · intro u
      simp
    · intro u
      rw [hf₀]
      dsimp only
      rw [hRapply]
      refine congrArg C (Prod.ext ?_ ?_)
      · refine Complex.ext ?_ ?_ <;> simp [hy₀]
        ring
      · have : ((-(1 + I) / 2 + (u : ℂ) * I).re + 1 / 2 : ℝ) = 0 := by
          simp; ring
        rw [this]
        simp [circleRadii, Real.sigmoid_zero, circlePoint]
        ring
  -- the puncture loop
  set w₀ : ℂ × ℂ := ((1 / 2 : ℂ) * I, I) with hw₀
  obtain ⟨e, hp, -, he⟩ := exists_openPartialHomeomorph isOpen_univ hR.contMDiff.contMDiffOn
    (mem_univ w₀) (hR.bijective_mfderiv _) (hR.mem_interior _)
  let A : ℂ × ℂ ≃ₜ ℂ × ℂ :=
    { toFun := fun q => ((q.1.im : ℂ) + ((q.1.re + 1 / 2 : ℝ) : ℂ) * I, I + q.2)
      invFun := fun q => (((q.1.im - 1 / 2 : ℝ) : ℂ) + (q.1.re : ℂ) * I, q.2 - I)
      left_inv := fun q => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      right_inv := fun q => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set e' := (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1 ×ˢ univ)
    (isOpen_ball.prod isOpen_univ)).trans (A.toOpenPartialHomeomorph.trans e)
  have he' : ∀ q ∈ e'.source, e' q = R (A q) := fun q hq => he hq.2.2
  have hplane : ∀ q ∈ e'.source, e' q ∈ G ↔ q.1 = 0 := by
    intro q hq
    rw [he' q hq, show R (A q) = R ((q.1.im : ℂ) + ((q.1.re + 1 / 2 : ℝ) : ℂ) * I, I + q.2)
      from rfl,
      hRG, re_add_im]
    refine ⟨fun hl => ?_, fun h => h ▸ zero_mem _⟩
    by_contra h0
    linarith [one_le_norm_of_mem_gaussLattice hl h0, mem_ball_zero_iff.1 hq.1.1]
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ e'.source := by
    refine ⟨⟨mem_ball_self one_pos, trivial⟩, trivial, ?_⟩
    show A (0, 0) ∈ e.source
    convert hp using 1
    simp [A, hw₀]
  obtain ⟨δe, hδe, hball⟩ := Metric.isOpen_iff.1 e'.open_source _ h0
  set r := min (δe / 2) (1 / 4) with hrdef
  have hr : 0 < r := lt_min (half_pos hδe) (by norm_num)
  have hf₀e : ∀ a : ℂ, ‖a‖ ≤ r → (a, (0 : ℂ)) ∈ e'.source ∧ e' (a, 0) = f₀ a := fun a ha => by
    have hs : (a, (0 : ℂ)) ∈ e'.source := hball (by
      rw [mem_ball, dist_eq_norm, Prod.norm_def]
      simp [(ha.trans (min_le_left _ _)).trans_lt (half_lt_self hδe)])
    refine ⟨hs, (he' _ hs).trans ?_⟩
    simp [A, hf₀]
  obtain ⟨v, hv, hvn⟩ := hline
  set f : ℂ → ↥Y := fun z => if hz : z ∈ puncturedPlane r then ⟨f₀ z, hfY hr z hz⟩ else v 1
  have hf : ∀ z, z ∈ puncturedPlane r → (f z : M) = f₀ z := fun z hz => by simp [f, hz]
  have hfc : ContinuousOn f (puncturedPlane r) := by
    rw [continuousOn_iff_continuous_domRestrict, IsInducing.subtypeVal.continuous_iff]
    exact (hR.contMDiff.continuous.comp (by fun_prop :
      Continuous fun z : puncturedPlane r =>
        (((z : ℂ).im : ℂ) + (((z : ℂ).re + 1 / 2 : ℝ) : ℂ) * I, I))).congr
          fun z => (hf z.1 z.2).symm
  have hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z := fun z hz l hl => by
    have hz' : z + l ∈ puncturedPlane r := fun m hm => by
      simpa [sub_sub_eq_add_sub] using hz (m - l) (sub_mem hm hl)
    refine Subtype.ext ?_
    rw [hf _ hz', hf _ hz, hf₀]
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    dsimp only
    rw [← hR.apply_add (mem_gaussLattice.2 ⟨⟨n, by simp⟩, m, by simp⟩ :
      (n : ℂ) + (m : ℂ) * I ∈ gaussLattice) ((z.im : ℂ) + ((z.re + 1 / 2 : ℝ) : ℂ) * I) I]
    refine congrArg (fun u => R (u, I)) (Complex.ext ?_ ?_) <;> simp [hm, hn]
    ring
  have hlineP : ∀ u : ℝ, -(1 + I) / 2 + (u : ℂ) * I ∈ puncturedPlane r := fun u l hl => by
    obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hre : (-(1 + I) / 2 + (u : ℂ) * I - l).re = -(1 / 2) - (m : ℝ) := by
      simp [hm]; norm_num
    rw [hre]
    rcases le_or_gt 0 m with h | h
    · have : (0 : ℝ) ≤ m := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith [min_le_right (δe / 2) (1 / 4 : ℝ)]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_pos (by linarith)]; linarith [min_le_right (δe / 2) (1 / 4 : ℝ)]
  have hcircle : ∀ u : Circle, (r : ℂ) * u ∈ puncturedPlane r := fun u => by
    refine mem_puncturedPlane (min_le_right _ _) ?_ ?_ <;>
      rw [norm_mul, norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    linarith [min_le_right (δe / 2) (1 / 4 : ℝ)]
  let circ : C(Circle, ↥Y) := ⟨fun u => f ((r : ℂ) * u), hfc.comp_continuous (by fun_prop) hcircle⟩
  have hcirc : circ.Nullhomotopic := nullhomotopic_puncture hr (min_le_right _ _) hfc hper
    (fun u => Subtype.ext ((hv u).trans (hf _ (hlineP u)).symm))
    (fun u => congrArg (fun w => f ((r : ℂ) * w)) (by rw [Circle.coe_exp]; rfl)) hvn
  -- the point on the collar
  set π : ℝ := if s then 1 else -1
  refine ⟨-π * g y₀, (circleRadii ε I).re, ?_, (circleRadii_mem hε I).1, ?_, ?_⟩
  · rw [abs_mul, show |(-π)| = 1 by cases s <;> simp [π], one_mul]
    exact hεg _ (circleRadii_mem hε I).2.2
  · simpa [circleRadii, Real.sigmoid_zero] using (show 2 * ε * (2 : ℝ)⁻¹ < δ by linarith)
  · have hpt : f₀ 0 = T.socket s pq (((-π * g y₀ : ℝ) : ℂ), ((circleRadii ε I).re : ℂ)) := by
      rw [hf₀]
      dsimp only
      rw [hRapply, Complex.zero_im, Complex.zero_re, zero_add, circlePoint_half, hCdef,
        T.socket_not_apply s pq (by simp)]
      refine congrArg _ (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [π, g, hy₀]
    have := hasNullMeridianAt_of_circle e' hplane (w := 0) hr hW (fun a ha =>
      ⟨(hf₀e a ha).1, (hf₀e a ha).2 ▸ hfW a⟩) circ (fun u => by
        show (f ((r : ℂ) * u) : M) = _
        rw [hf _ (hcircle u), (hf₀e _ (by
          rw [norm_mul, norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le])).2]) hcirc
    rwa [(hf₀e 0 (by simpa using hr.le)).2, hpt] at this

end TubedDiscs

end DiscEmbedding
