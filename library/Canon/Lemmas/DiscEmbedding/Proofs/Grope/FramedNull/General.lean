import Canon.Lemmas.DiscEmbedding.Good.ImmersedGeneric
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarOrientation

/-!
# Immersed discs with turned collar, made plumbed

A thickened immersed disc with the collar of a framed circle, turned any number of times, and
open disc in an open set missing the circle becomes, after a small change away from the rim, a
plumbed disc on that circle.  It preserves the orientation for which the straight collar of the
circle is positive.

## Main results

* `DiscEmbedding.exists_plumbedDisc_turned`: the plumbed disc.
-/

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

omit [FiniteDimensional ℝ EM] in
/-- The points at which a map is a local diffeomorphism form an open set. -/
theorem isOpen_setOf_isLocalDiffeomorphAt_target (g : ℂ × ℂ → M) :
    IsOpen {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ g q} := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  obtain ⟨Φ, hqΦ, heq⟩ := hq
  exact mem_of_superset (Φ.open_source.mem_nhds hqΦ) fun x hx => ⟨Φ, hx, heq⟩

omit [FiniteDimensional ℝ EM] in
/-- A thickened disc is a local diffeomorphism on a thin product with the open disc of radius
two. -/
theorem exists_thin_isLocalDiffeomorphAt {g : ℂ × ℂ → M}
    (hg : ∀ x : ℂ, ‖x‖ ≤ 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ g (x, 0)) :
    ∃ r > (0 : ℝ), ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ g q := by
  obtain ⟨r, hr, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 2).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
    (isOpen_setOf_isLocalDiffeomorphAt_target g) (fun p ⟨hp1, hp2⟩ => by
      obtain ⟨x, v⟩ := p
      obtain rfl : v = 0 := hp2
      exact hg x (mem_closedBall_zero_iff.1 hp1))
  refine ⟨r, hr, fun q hq => hsub (mem_thickening_iff.2
    ⟨(q.1, 0), ⟨ball_subset_closedBall hq.1, rfl⟩, ?_⟩)⟩
  simpa [Prod.dist_eq, hr] using hq.2

variable [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- **A thickened immersed disc with turned collar becomes a plumbed disc.** -/
theorem exists_plumbedDisc_turned (hdim : finrank ℝ EM = 4) {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C)
    (hpos : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C ∘ collarSwap) 0)
    {O X : Set M} (hO : IsOpen O) (hOX : Disjoint O X) (hCX : ∀ s : ℝ, C ((s : ℂ), 0) ∈ X)
    {j : ℤ} {h : ℂ × ℂ → M}
    (hloc : ∀ x : ℂ, ‖x‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (x, 0))
    (hcol : ∃ η > 0, ∀ (s ρ : ℝ) (v : ℂ), |ρ| < η → ‖v‖ < η →
      h ((1 - ρ : ℝ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
        turnCircle j C (⟨s, v.re⟩, ⟨ρ, v.im⟩))
    (hopen : ∀ x : ℂ, ‖x‖ < 1 → h (x, 0) ∈ O) :
    ∃ D : PlumbedDiscs J M Unit, D.PreservesOrientation ν o ∧ D.AttachedTo X ∧
      D.HasCollar () (turnCircle j C) ∧ ∀ x : ℂ, ‖x‖ < 1 → D.toFun () (x, 0) ∈ O := by
  classical
  obtain ⟨η₀, hη₀, hcol⟩ := hcol
  set η := min η₀ (1 / 2) with hη_def
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set F := rimModel j (3 * η) C with hF
  -- near the rim both are the turned collar
  have hnear : ∀ x v : ℂ, |1 - ‖x‖| < η → ‖v‖ < η → h (x, v) = F (x, v) := fun x v hx hv => by
    set q : ℂ × ℂ := (⟨Complex.arg x / (2 * Real.pi), 1 - ‖x‖⟩, v)
    have hq : rimExp q = (x, v) := by
      refine Prod.ext ?_ rfl
      show ((1 - (1 - ‖x‖) : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * (Complex.arg x / (2 * Real.pi)) : ℝ) * Complex.I) = x
      rw [sub_sub_cancel, show 2 * Real.pi * (Complex.arg x / (2 * Real.pi)) = Complex.arg x by
        field_simp, Complex.norm_mul_exp_arg_mul_I]
    have hle := le_abs_self (1 - ‖x‖)
    conv_rhs => rw [← hq]
    rw [hF, hC.rimModel_of_le j (by positivity)
      (show q.1.im ≤ 3 * η / 3 by show 1 - ‖x‖ ≤ _; linarith)
      (show 1 - ‖x‖ < 1 by linarith)]
    conv_lhs => rw [← hq]
    exact hcol _ _ _ (hx.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
  set g : ℂ × ℂ → M := fun q => if ‖q.1‖ < 1 then h q else F q
  have hg_near : ∀ x v : ℂ, |1 - ‖x‖| < η → ‖v‖ < η → g (x, v) = h (x, v) := fun x v hx hv => by
    simp only [g]
    split_ifs
    · rfl
    · exact (hnear x v hx hv).symm
  have hcn : Continuous fun q : ℂ × ℂ => ‖q.1‖ := continuous_fst.norm
  have hgloc : ∀ x : ℂ, ‖x‖ ≤ 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ g (x, 0) := by
    intro x hx
    rcases lt_trichotomy ‖x‖ 1 with h1 | h1 | h1
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hloc x (by linarith)) ?_
      filter_upwards [(hcn.continuousAt (x := (x, (0 : ℂ)))).eventually_lt_const h1] with q hq
      exact (if_pos hq).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hloc x (by linarith)) ?_
      filter_upwards [(((continuous_const.sub continuous_fst.norm).abs).continuousAt
          (x := (x, (0 : ℂ)))).eventually_lt_const (show |1 - ‖x‖| < η by simpa [h1]),
        (continuous_snd.norm.continuousAt (x := (x, (0 : ℂ)))).eventually_lt_const
          (show ‖(0 : ℂ)‖ < η by simpa)] with q hq1 hq2
      exact (hg_near q.1 q.2 hq1 hq2).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hC.isLocalDiffeomorphAt_rimModel hdim (j := j) (ε := 3 * η) (by positivity)
          (norm_pos_iff.1 (by linarith))) ?_
      filter_upwards [(hcn.continuousAt (x := (x, (0 : ℂ)))).eventually_const_lt h1] with q hq
      exact (if_neg hq.not_gt).symm
  obtain ⟨r, hr, hgr⟩ := exists_thin_isLocalDiffeomorphAt hgloc
  have hS : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r) := isOpen_ball.prod isOpen_ball
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ g (ball 0 2 ×ˢ ball 0 r) :=
    fun q hq => (hgr q hq).contMDiffAt.contMDiffWithinAt
  have hbij : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J g q) := fun q hq =>
    ((hgr q hq).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hint : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r, g q ∈ J.interior M := fun q hq =>
    ((hgr q hq).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hgor : ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o g q := by
    have h1 : ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r :=
      ⟨by simp, mem_ball_self hr⟩
    refine fun q hq => Manifold.Orientation.PreservesAt.of_isPreconnected
      ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) r)).isPreconnected
      (fun p hp => ((hgr p hp).contMDiffAt).of_le (by simp)) hbij h1 ?_ hq
    refine (hC.preservesAt_rimModel hdim (j := j) (ε := 3 * η) (by positivity) o hpos
      one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [(((continuous_const.sub continuous_fst.norm).abs).continuousAt
        (x := ((1 : ℂ), (0 : ℂ)))).eventually_lt_const (show |1 - ‖(1 : ℂ)‖| < η by simpa),
      (continuous_snd.norm.continuousAt (x := ((1 : ℂ), (0 : ℂ)))).eventually_lt_const
        (show ‖(0 : ℂ)‖ < η by simpa)] with q hq1 hq2
    exact ((hg_near q.1 q.2 hq1 hq2).trans (hnear q.1 q.2 hq1 hq2)).symm
  -- the core
  have hcore : ∀ x : ℂ, ‖x‖ < 1 → g (x, 0) ∈ O := fun x hx => by
    simpa [g, hx] using hopen x hx
  have hrimC : ∀ x : ℂ, ‖x‖ = 1 →
      g (x, 0) = C (((Complex.arg x / (2 * Real.pi) : ℝ) : ℂ), 0) := fun x hx => by
    rw [hg_near x 0 (by simpa [hx]) (by simpa)]
    have := hcol (Complex.arg x / (2 * Real.pi)) 0 0 (by simpa) (by simpa)
    rw [show ((1 - 0 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi *
        (Complex.arg x / (2 * Real.pi)) : ℝ) * Complex.I) = x by
      rw [show 2 * Real.pi * (Complex.arg x / (2 * Real.pi)) = Complex.arg x by field_simp,
        sub_zero, ← hx, Complex.norm_mul_exp_arg_mul_I]] at this
    rw [this]
    simp only [turnCircle, Complex.zero_re, Complex.zero_im]
    have e0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [e0, mul_zero]
    rfl
  have hgX : ∀ x : ℂ, ‖x‖ ≤ 1 → (g (x, 0) ∈ X ↔ ‖x‖ = 1) := fun x hx =>
    ⟨fun hm => hx.lt_or_eq.resolve_left fun hlt => disjoint_left.1 hOX (hcore x hlt) hm,
      fun he => hrimC x he ▸ hCX _⟩
  -- the rim is simple
  have hrim : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x ≠ y → g (x, 0) = g (y, 0) → ‖x‖ < 1 := by
    intro x y hx hy hne he
    refine hx.lt_or_eq.resolve_right fun hx1 => hne ?_
    have hy1 : ‖y‖ = 1 := (hgX y hy).1 (he ▸ (hgX x hx).2 hx1)
    rw [hrimC x hx1, hrimC y hy1] at he
    obtain ⟨-, hl⟩ := (hC.eq_iff _ _).1 he
    obtain ⟨n, hn⟩ := mem_circlePeriods.1 hl
    have hn' : Complex.arg y = Complex.arg x + n * (2 * Real.pi) := by
      simp only [← Complex.ofReal_sub] at hn
      have h2 : (n : ℝ) = Complex.arg y / (2 * Real.pi) - Complex.arg x / (2 * Real.pi) := by
        exact_mod_cast hn
      rw [h2]
      field_simp
      ring
    calc x = (‖x‖ : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I x).symm
      _ = (‖y‖ : ℂ) * Complex.exp ((Complex.arg y : ℂ) * Complex.I) := by
          rw [hx1, hy1, hn']
          push_cast
          rw [add_mul, Complex.exp_add,
            show (n : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
              (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
            Complex.exp_int_mul_two_pi_mul_I, mul_one]
      _ = y := Complex.norm_mul_exp_arg_mul_I y
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁ < (1 : ℝ), ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x ≠ y →
      g (x, 0) = g (y, 0) → ‖x‖ < r₁ := by
    set K := closedBall (0 : ℂ) 1
    have hcont : ∀ z ∈ K, ContinuousAt (fun x : ℂ => g (x, 0)) z := fun z hz =>
      (hgloc z ((mem_closedBall_zero_iff.1 hz).trans one_le_two)).contMDiffAt.continuousAt.comp
        (f := fun x : ℂ => (x, (0 : ℂ))) (by fun_prop)
    -- pairs of equal values off a neighbourhood of the diagonal
    set W : Set (ℂ × ℂ) := {z | ∃ V : Set ℂ, IsOpen V ∧ z.1 ∈ V ∧ z.2 ∈ V ∧
      InjOn (fun x : ℂ => g (x, 0)) V}
    have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun z ⟨V, hV, h1, h2, hi⟩ =>
      mem_of_superset ((hV.prod hV).mem_nhds ⟨h1, h2⟩) fun w hw => ⟨V, hV, hw.1, hw.2, hi⟩
    set E : Set (ℂ × ℂ) := (K ×ˢ K ∩ (fun z => (g (z.1, 0), g (z.2, 0))) ⁻¹' diagonal M) \ W
    have hKK : IsCompact (K ×ˢ K) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hE : IsCompact E := by
      refine IsCompact.diff (hKK.of_isClosed_subset ?_ inter_subset_left) hW
      refine ContinuousOn.preimage_isClosed_of_isClosed (fun z hz => ?_) hKK.isClosed
        isClosed_diagonal
      exact (((hcont _ hz.1).comp (f := Prod.fst) continuousAt_fst).prodMk
        ((hcont _ hz.2).comp (f := Prod.snd) continuousAt_snd)).continuousWithinAt
    have hE1 : ∀ z ∈ E, ‖z.1‖ < 1 := by
      rintro ⟨x, y⟩ ⟨⟨⟨hx, hy⟩, he⟩, hW'⟩
      refine hrim x y (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy) (fun e => ?_) he
      subst e
      obtain ⟨V, hV, hi⟩ :=
        (hgloc x ((mem_closedBall_zero_iff.1 hx).trans one_le_two)).exists_injOn
      obtain ⟨V', hV'V, hV'o, hxV'⟩ := _root_.mem_nhds_iff.1
        ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (x := x) hV)
      exact hW' ⟨V', hV'o, hxV', hxV', fun a ha b hb hab =>
        (Prod.ext_iff.1 (hi (hV'V ha) (hV'V hb) hab)).1⟩
    obtain ⟨m, hm, hEm⟩ : ∃ m < (1 : ℝ), ∀ z ∈ E, ‖z.1‖ ≤ m := by
      rcases E.eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, by simp [he]⟩
      · obtain ⟨z, hz, hmax⟩ := hE.exists_isMaxOn hne
          (continuous_fst.norm.continuousOn (s := E))
        exact ⟨‖z.1‖, hE1 z hz, hmax⟩
    refine ⟨(m + 1) / 2, by linarith, fun x y hx hy hne he => ?_⟩
    have hxy : (x, y) ∈ E := by
      refine ⟨⟨⟨mem_closedBall_zero_iff.2 hx, mem_closedBall_zero_iff.2 hy⟩, he⟩, ?_⟩
      rintro ⟨V, -, h1, h2, hi⟩
      exact hne (hi h1 h2 he)
    linarith [hEm _ hxy]
  obtain ⟨D, -, ⟨r', hr', hDg⟩, hDO, hDor, -⟩ := exists_plumbedDiscs_near (ι := Unit)
    (h := fun _ => g) hdim hr (fun _ => hsm) (fun _ => hbij) (fun _ => hint) (fun _ => hgor) hr₁
    (fun z hz => hr₁' z.1.2 z.2.2 hz.2.1 hz.2.2.1
      (fun e => hz.1 (Prod.ext rfl e)) hz.2.2.2) hO (fun _ => hcore)
  refine ⟨D, hDor, fun u x hx => ?_, ⟨min η (1 - r'), lt_min hη (by linarith),
    fun s ρ v hρ hv => ?_⟩, fun x hx => hDO () x hx⟩
  · rw [mem_closedBall_zero_iff] at hx
    rcases hx.lt_or_eq with hlt | he
    · exact ⟨fun hm => absurd hm (disjoint_left.1 hOX (hDO u x hlt)), fun he => absurd he hlt.ne⟩
    · rw [hDg u x 0 (he ▸ hr'.le), hgX x hx]
  · have hρ' : |ρ| < η ∧ |ρ| < 1 - r' := lt_min_iff.1 hρ
    have hn : ‖((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)‖ = 1 - ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [le_abs_self ρ])]
    rw [hDg () _ v (by rw [hn]; linarith [le_abs_self ρ]),
      hg_near _ v (by rw [hn, sub_sub_cancel]; exact hρ'.1) (hv.trans_le (min_le_left _ _))]
    exact hcol s ρ v (hρ'.1.trans_le (min_le_left _ _))
      (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))

end DiscEmbedding
