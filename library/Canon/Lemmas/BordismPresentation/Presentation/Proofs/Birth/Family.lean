/-
Paths of Morse functions from the two sides of a birth to an inserted birth.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Blend
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Defs
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Local

/-!
# The two sides of a birth

Let the value of a birth be taken by no other critical point of its member.  At a small scale the
family is blended in a normal chart with the models.  This gives smooth paths, near the family and
equal to it on a given open set, from two members on opposite sides of the birth to two functions
which differ by an inserted birth.  All functions on the paths have only non-degenerate critical
points.

## Main definitions

* `BordismPresentation.birthParameters`: the parameters of the three paths.

## Main results

* `BordismPresentation.IsBirthPointOn.exists_isBirthOn`: the paths and the inserted birth.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Canon Canon.BirthJet Canon.BirthModel

noncomputable section

namespace BordismPresentation

/-- The parameters of three paths of blends, from the limit at the time one to the model without
critical points, from the blend with the bump to the model with a birth, and from that blend to
the limit at the time minus one. -/
def birthParameters : Set (ℝ × ℝ × ℝ) :=
  (fun m => (m, 0, 1)) '' Icc 0 1 ∪ ((fun m => (m, 1, 1)) '' Icc 0 1 ∪
    (fun m => (0, 1 - m, 1 - 2 * m)) '' Icc 0 1)

/-- The parameters form a compact set. -/
theorem isCompact_birthParameters : IsCompact birthParameters :=
  (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))

/-- At each parameter the limit is a model. -/
theorem isModel_of_mem_birthParameters (s s' : ℝ) {q : ℝ × ℝ × ℝ} (hq : q ∈ birthParameters) :
    IsModel s s' q := by
  rcases hq with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  exacts [isModel_flat s s' m, isModel_height_zero s s' m, isModel_height s s' hm]

/-- The times of the parameters lie between minus one and one. -/
theorem abs_time_le_one {q : ℝ × ℝ × ℝ} (hq : q ∈ birthParameters) : |q.2.2| ≤ 1 := by
  rcases hq with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;>
    simp only [mem_Icc] at hm ⊢ <;> rw [abs_le] <;> constructor <;> linarith [hm.1, hm.2]

/-- The model without critical points has none. -/
theorem fderiv_flat_ne_zero (s s' : ℝ) (p : Space) : fderiv ℝ (flat s s') p ≠ 0 := fun h0 => by
  have := DFunLike.congr_fun h0 (basisVector 0)
  rw [flat_eq_cubic, (hasFDerivAt_cubic s s' 1 p).fderiv] at this
  simp [cubicD] at this
  nlinarith [sq_nonneg (p 0)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Space H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : ℝ → M → ℝ} {t₀ : ℝ} {z : M} {U : Set M}

/-- Where a function is an affine function of `g` in a smooth chart, `g` says whether it has a
critical point and whether that is non-degenerate. -/
theorem IsSmoothChart.critical_of_eq_affine {φ : OpenPartialHomeomorph M Space}
    (hφ : IsSmoothChart I φ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hx : x ∈ φ.source) {g : Space → ℝ} {a c : ℝ} (ha : a ≠ 0)
    (hg : ContDiffAt ℝ ∞ g (φ x))
    (he : f ∘ φ.symm =ᶠ[𝓝 (φ x)] fun p => a * g p + c)
    (hc : Manifold.IsCriticalPoint I f x) :
    fderiv ℝ g (φ x) = 0 ∧ (Injective (fderiv ℝ (fderiv ℝ g) (φ x)) →
      Manifold.IsNondegenerateCriticalPointB I f x) := by
  have hg2 : ContDiffAt ℝ 2 g (φ x) := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have e1 : fderiv ℝ (f ∘ φ.symm) =ᶠ[𝓝 (φ x)] fun p => a • fderiv ℝ g p := by
    filter_upwards [he.eventuallyEq_nhds, hg2.eventually (by simp)] with p hp hd
    rw [hp.fderiv_eq]
    exact (((hd.differentiableAt (by simp)).hasFDerivAt.const_mul a).add_const c).fderiv
  have e2 : fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ x) = a • fderiv ℝ (fderiv ℝ g) (φ x) := by
    rw [e1.fderiv_eq, fderiv_fun_const_smul
      ((hg2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)) a]
  have h0 := (hφ.isCriticalPoint_iff hf hx).1 hc
  refine ⟨(smul_eq_zero.1 (e1.self_of_nhds ▸ h0 :)).resolve_left ha, fun hi =>
    (hφ.isNondegenerateCriticalPoint_iff hf hx).2 ⟨h0, fun u v huv => hi ?_⟩⟩
  rw [e2] at huv
  exact smul_right_injective _ ha huv

/-- Away from the birth there is a bound below which nearby members have no degenerate critical
point and no critical value near that of the birth. -/
theorem IsBirthPointOn.exists_eventually_forall_band [CompactSpace M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    {C : Set M} (hC : IsClosed C) (hint : ∀ x ∈ C, I.IsInteriorPoint x)
    (hnd : ∀ x ∈ C, Manifold.IsCriticalPoint I (F t₀) x →
      Manifold.IsNondegenerateCriticalPointB I (F t₀) x ∧ F t₀ x ≠ F t₀ z) :
    ∃ η > (0 : ℝ), ∀ᶠ t in 𝓝 t₀, ∀ x ∈ C, Manifold.IsCriticalPoint I (F t) x →
      Manifold.IsNondegenerateCriticalPointB I (F t) x ∧ η < |F t x - F t₀ z| := by
  have h : ∀ᶠ a in 𝓝 ((0, t₀) : ℝ × ℝ), ∀ x ∈ C, Manifold.IsCriticalPoint I (F a.2) x →
      Manifold.IsNondegenerateCriticalPointB I (F a.2) x ∧ a.1 < |F a.2 x - F t₀ z| := by
    refine hC.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have ht : Tendsto (fun w : (ℝ × ℝ) × M => (w.1.2, w.2)) (𝓝 ((0, t₀), x)) (𝓝 (t₀, x)) :=
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ rfl
    by_cases hc : Manifold.IsCriticalPoint I (F t₀) x
    · have hv : ∀ᶠ w in 𝓝 (((0, t₀), x) : (ℝ × ℝ) × M), w.1.1 < |F w.1.2 w.2 - F t₀ z| :=
        (continuous_fst.comp continuous_fst).continuousAt.eventually_lt
          (((hF.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
            continuous_snd)).sub continuous_const).abs.continuousAt)
          (by simpa [sub_eq_zero] using (hnd x hx hc).2)
      filter_upwards [ht.eventually ((isOpen_setOf_interior_imp_nondegenerate hF).mem_nhds
        (x := (t₀, x)) ⟨hint x hx, fun h => (hnd x hx h).1⟩), hv] with w hw hwv hwc
      exact ⟨hw.2 hwc, hwv⟩
    · filter_upwards [ht.eventually ((isOpen_setOf_interior_not_critical hF).mem_nhds
        (x := (t₀, x)) ⟨hint x hx, hc⟩)] with w hw hwc
      exact absurd hwc hw.2
  rw [nhds_prod_eq] at h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h
  obtain ⟨η, hη, hη0⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨η, hη0, hQ.mono fun t ht => hPQ hη ht⟩

/-- **The two sides of a birth.**  Let the other critical points at the time `t₀` of a birth `z`
be non-degenerate, with other values, and `z` lie outside the closure of an open set `U` without
critical points.  A family `Φ` of blends, near the family and equal to it on `U`, joins members
at times on opposite sides of `t₀` to two functions which differ by an inserted birth, through
functions with only non-degenerate critical points. -/
theorem IsBirthPointOn.exists_isBirthOn [T2Space M] [CompactSpace M]
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) (hU : IsOpen U)
    (hint : ∀ x ∉ U, I.IsInteriorPoint x)
    (hreg : ∀ t, ∀ x ∈ U, ¬Manifold.IsCriticalPoint I (F t) x) (hzU : z ∉ closure U)
    (hb : IsBirthPointOn I F t₀ z)
    (hnd : ∀ x, x ≠ z → Manifold.IsCriticalPoint I (F t₀) x →
      Manifold.IsNondegenerateCriticalPointB I (F t₀) x ∧ F t₀ x ≠ F t₀ z)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ (Φ : ℝ × ℝ × ℝ → M → ℝ) (t₁ t₂ s s' α c η : ℝ) (ψ : OpenPartialHomeomorph M Space),
      |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      (∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
        ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun w : ℝ × M => Φ (γ w.1) w.2) ∧
      Φ (0, 0, 1) = F t₁ ∧ Φ (0, 0, -1) = F t₂ ∧
      (∀ q, ∃ t, ∀ x ∈ U, Φ q x = F t x) ∧
      (∀ q ∈ birthParameters, (∃ t, |t - t₀| < δ ∧ ∀ x, |Φ q x - F t x| < ξ) ∧
        ∀ x, Manifold.IsCriticalPoint I (Φ q) x →
          Manifold.IsNondegenerateCriticalPointB I (Φ q) x) ∧
      IsBirthOn I (Φ (1, 0, 1)) (Φ (1, 1, 1)) s s' α c η ψ ∧
      0 < η ∧ η < ξ ∧ |c - F t₀ z| < ξ := by
  obtain ⟨s, s', A, κ, φ, hs, hs', hA, hκ, hφ, hzφ, hφz, hn⟩ := hb.exists_isNormalBirth hF
  set h : ℝ × Space → ℝ := fun q => A * F (t₀ + κ * q.1) (φ.symm q.2) with hh
  have hz0 : φ.symm 0 = z := by rw [← hφz, φ.left_inv hzφ]
  obtain ⟨ρ, hρ, r, hr, hne⟩ := exists_forall_fderiv_ne_zero hn hs hs'
  -- the part away from the birth
  set N₀ := φ.source ∩ φ ⁻¹' {y | weightNorm y < r}
  have hN₀ : IsOpen N₀ :=
    φ.isOpen_inter_preimage (isOpen_lt continuous_weightNorm continuous_const)
  have hzN : z ∈ N₀ := ⟨hzφ, by simpa [hφz, weightNorm] using hr⟩
  obtain ⟨η₁, hη₁, hband⟩ := IsBirthPointOn.exists_eventually_forall_band hF (t₀ := t₀) (z := z)
    (hU.isClosed_compl.sdiff hN₀) (fun x hx => hint x hx.1)
    (fun x hx => hnd x fun e => hx.2 (e ▸ hzN))
  set ηf := min (η₁ / 4) (ξ / 4)
  have hηf : 0 < ηf := by positivity
  obtain ⟨e, he, hband⟩ := Metric.eventually_nhds_iff.1 hband
  -- the small scale
  set R : ℝ := max 512 (2 + 2 / ρ)
  have hR : 512 ≤ R := le_max_left _ _
  have hρR : 1 ≤ ρ * (R / 2) := by
    have : 2 + 2 / ρ ≤ R := le_max_right _ _
    calc 1 ≤ ρ * ((2 + 2 / ρ) / 2) := by field_simp; linarith
      _ ≤ ρ * (R / 2) := by gcongr
  have hN : φ.target ∩ φ.symm ⁻¹' (closure U)ᶜ ∈ 𝓝 (0 : Space) :=
    (φ.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl).mem_nhds
      ⟨hn.zero_mem, by simpa [hz0] using hzU⟩
  have hκd : ∀ b > (0 : ℝ), ∀ᶠ d in 𝓝[>] (0 : ℝ), |κ| * |d| ^ 4 < b := fun b hb =>
    ((by fun_prop : Continuous fun d : ℝ => |κ| * |d| ^ 4).tendsto' 0 0 (by simp)
      |>.eventually (eventually_lt_nhds hb)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hd, hblend, hfar, hsmall, hdδ, hde⟩ : ∃ d, 0 < d ∧
      (∀ q ∈ birthParameters, ∀ p ∈ closedBall (0 : Space) R, scale d p ∈ φ.target ∧
        (fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2)) p = 0 →
          Injective (fderiv ℝ (fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2))) p))) ∧
      (∀ q ∈ birthParameters, ∀ p ∈ closedBall (0 : Space) R, 256 ≤ ‖p‖ →
        fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2)) p ≠ 0) ∧
      (∀ q ∈ birthParameters, ∀ p ∈ closedBall (0 : Space) R,
        scale d p ∈ φ.target ∩ φ.symm ⁻¹' (closure U)ᶜ ∧
          |(h (d ^ 4 * q.2.2, scale d p) - h (0, 0)) / A| < ηf ∧
            |blendTerm h A s s' d q p| < ηf) ∧
      |κ| * |d| ^ 4 < δ ∧ |κ| * |d| ^ 4 < e := by
    have hQm := fun q => isModel_of_mem_birthParameters s s' (q := q)
    obtain ⟨d, hd⟩ := ((hn.eventually_forall_blend hs hs' isCompact_birthParameters hQm R).and
      ((eventually_forall_fderiv_blend_ne_zero hn hs hs' isCompact_birthParameters hQm R).and
        ((eventually_forall_blendTerm_small hn hA.ne' isCompact_birthParameters R hN hηf).and
          ((hκd δ hδ).and (hκd e he))))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>.exists
    exact ⟨d, hd.2, hd.1⟩
  have hmemQ : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ birthParameters :=
    .inl ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have hmemQ' : ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ birthParameters :=
    .inr (.inl ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
  -- the chart at that scale and the blends
  set T : ℝ → ℝ := fun τ => t₀ + κ * (d ^ 4 * τ)
  have hT : ∀ τ : ℝ, |τ| ≤ 1 → |T τ - t₀| ≤ |κ| * |d| ^ 4 := fun τ hτ => by
    simp only [T, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hτ) (abs_nonneg κ)
  set ψ := φ.transHomeomorph (scaleHomeomorph hd.ne')
  have hψ : IsSmoothChart I ψ :=
    hφ.transHomeomorph _ (scale d⁻¹).contDiff (scale d).contDiff
  have hψs : ∀ p, ψ.symm p = φ.symm (scale d p) := fun p => rfl
  have hψx : ∀ x, scale d (ψ x) = φ x := fun x => (scaleHomeomorph hd.ne').left_inv (φ x)
  have hball : closedBall (0 : Space) R ⊆ ψ.target := fun p hp => (hblend _ hmemQ p hp).1
  set a := d ^ 6 / A
  have ha : 0 < a := by positivity
  set Φ : ℝ × ℝ × ℝ → M → ℝ := fun q x =>
    F (T q.2.2) x + ψ.source.indicator (fun y => blendTerm h A s s' d q (ψ y)) x
  have hsmooth : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun w : ℝ × M => Φ (γ w.1) w.2 := fun γ hγ => by
    refine ContMDiff.add ?_ (hψ.contMDiff_indicator
      (X := fun w => blendTerm h A s s' d (γ w.1) w.2)
      (contDiffOn_blendTerm hn.zero_mem hn.smooth A s s' d hγ)
      (isCompact_closedBall (0 : Space) R) hball fun m p _ hp => blendTerm_eq_zero _ ?_)
    · exact hF.comp (((by fun_prop : ContDiff ℝ ∞ fun m => T (γ m).2.2).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
    · rw [mem_closedBall_zero_iff, not_le] at hp
      linarith
  have hm : ∀ q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Φ q) := fun q =>
    contMDiff_member (K := fun _ : ℝ => Φ q) (hsmooth (fun _ => q) contDiff_const) (0 : ℝ)
  have hval : ∀ q, ∀ x ∈ ψ.source,
      Φ q x = a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) (ψ x) + F (T q.2.2) z := by
    intro q x hx
    have e : φ.symm (scale d (ψ x)) = x := by rw [hψx, φ.left_inv hx]
    simp only [Φ, indicator_of_mem hx, blendTerm]
    rw [show F (T q.2.2) x = a * rescaled h d q.2.2 (ψ x) + F (T q.2.2) z by
      simp only [rescaled, hh, a, T, hz0, e]; field_simp; ring]
    simp only [a]
    ring
  have hout : ∀ q, ∀ x ∉ ψ.symm '' closedBall 0 R, Φ q x = F (T q.2.2) x := by
    intro q x hx
    by_cases hxs : x ∈ ψ.source
    · simp only [Φ, indicator_of_mem hxs, add_eq_left]
      refine blendTerm_eq_zero _ ?_
      by_contra! hlt
      exact hx ⟨ψ x, by rw [mem_closedBall_zero_iff]; linarith, ψ.left_inv hxs⟩
    · simp [Φ, indicator_of_notMem hxs]
  have hcl : IsClosed (ψ.symm '' closedBall 0 R) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hball)).isClosed
  -- critical points in the ball
  have hin : ∀ q ∈ birthParameters, ∀ p ∈ closedBall (0 : Space) R,
      Manifold.IsCriticalPoint I (Φ q) (ψ.symm p) → ‖p‖ < 256 ∧
        fderiv ℝ (blend s s' q.1 q.2.1 (rescaled h d q.2.2)) p = 0 ∧
        Manifold.IsNondegenerateCriticalPointB I (Φ q) (ψ.symm p) := fun q hq p hp hc => by
    have hpt := hball hp
    have hxs := ψ.map_target hpt
    have hr' := hn.contDiffAt_rescaled (τ := q.2.2) (hblend q hq p hp).1
    have hg : ContDiffAt ℝ ∞ (blend s s' q.1 q.2.1 (rescaled h d q.2.2)) p :=
      (hr'.add (contDiffAt_const.mul (contDiff_blendCutoff.contDiffAt.mul
        ((contDiff_flat s s').contDiffAt.sub hr')))).sub
        (contDiffAt_const.mul contDiff_birthBump.contDiffAt)
    have := hψ.critical_of_eq_affine (hm q) hxs (a := a) (c := F (T q.2.2) z)
      (g := blend s s' q.1 q.2.1 (rescaled h d q.2.2)) ha.ne' (by rwa [ψ.right_inv hpt])
      (eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hxs)) fun w hw => by
        show Φ q (ψ.symm w) = _
        rw [hval q _ (ψ.map_target hw), ψ.right_inv hw]) hc
    rw [ψ.right_inv hpt] at this
    refine ⟨?_, this.1, this.2 ((hblend q hq p hp).2 this.1)⟩
    by_contra! hfarp
    exact hfar q hq p hp hfarp this.1
  -- critical points outside it
  have hrest : ∀ q ∈ birthParameters, ∀ x ∉ ψ.symm '' closedBall 0 R,
      Manifold.IsCriticalPoint I (Φ q) x →
        Manifold.IsNondegenerateCriticalPointB I (Φ q) x ∧
          η₁ < |Φ q x - F t₀ z| := fun q hq x hx hc => by
    have heq : Φ q =ᶠ[𝓝 x] F (T q.2.2) :=
      (hcl.isOpen_compl.eventually_mem hx).mono fun y hy => hout q y hy
    rw [Manifold.isCriticalPoint_congr_of_eventuallyEq heq] at hc
    rw [Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq heq, hout q x hx]
    refine hband (lt_of_le_of_lt (by rw [Real.dist_eq]; exact hT _ (abs_time_le_one hq)) hde) x
      ⟨fun hxU => hreg _ x hxU hc, fun hxN => ?_⟩ hc
    obtain ⟨hxs, hxr⟩ := hxN
    have hp : R ≤ ‖ψ x‖ := by
      by_contra! hlt
      exact hx ⟨ψ x, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hxs⟩
    have hy : φ x ≠ 0 := fun h0 => by
      have h1 : ψ x = 0 := by
        show scale d⁻¹ (φ x) = 0
        rw [h0, map_zero]
      rw [h1, norm_zero] at hp
      linarith
    have hw : weightNorm (φ x) = d ^ 12 * weightNorm (ψ x) := by rw [← weightNorm_scale, hψx]
    refine (hne (d ^ 4 * q.2.2) (φ x) hy hxr ?_).2 ?_
    · rw [hw]
      calc |d ^ 4 * q.2.2| ^ 3 ≤ (d ^ 4) ^ 3 := by
            gcongr
            rw [abs_mul, abs_of_pos (pow_pos hd 4)]
            exact mul_le_of_le_one_right (by positivity) (abs_time_le_one hq)
        _ = d ^ 12 * 1 := by ring
        _ ≤ d ^ 12 * (ρ * (R / 2)) := by gcongr
        _ ≤ d ^ 12 * (ρ * weightNorm (ψ x)) := by
            gcongr
            exact le_weightNorm (by linarith) hp
        _ = ρ * (d ^ 12 * weightNorm (ψ x)) := by ring
    · show fderiv ℝ (fun w => A * (F (T q.2.2) ∘ φ.symm) w) (φ x) = 0
      rw [fderiv_const_mul ((hφ.contDiffAt_comp (contMDiff_member hF _)
        (φ.map_source hxs)).differentiableAt (by simp)),
        (hφ.isCriticalPoint_iff (contMDiff_member hF _) hxs).1 hc, smul_zero]
  -- nearness
  have hnear : ∀ q ∈ birthParameters, ∀ x, |Φ q x - F (T q.2.2) x| < ηf := fun q hq x => by
    by_cases hx : x ∈ ψ.symm '' closedBall 0 R
    · obtain ⟨p, hp, rfl⟩ := hx
      simpa [Φ, indicator_of_mem (ψ.map_target (hball hp)), ψ.right_inv (hball hp)] using
        (hsmall q hq p hp).2.2
    · simpa [hout q x hx] using hηf
  have hFz : ∀ q ∈ birthParameters, ∀ p ∈ closedBall (0 : Space) R,
      |F (T q.2.2) (ψ.symm p) - F t₀ z| < ηf := fun q hq p hp => by
    have := (hsmall q hq p hp).2.1
    simpa [hh, T, hz0, hψs, ← mul_sub, hA.ne'] using this
  have hFU : ∀ q, ∀ x ∈ U, Φ q x = F (T q.2.2) x := fun q x hxU => hout q x fun hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hsmall _ hmemQ p hp).1.2 (by simpa [hψs] using subset_closure hxU)
  -- the inserted birth
  set B := ψ.source ∩ ψ ⁻¹' ball 0 200
  have hB : IsOpen B := ψ.isOpen_inter_preimage isOpen_ball
  have hsrc : ∀ x, x ∈ (ψ.restr B).source ↔ x ∈ ψ.source ∧ ‖ψ x‖ < 200 := fun x => by
    rw [ψ.restr_source' _ hB]
    simp [B]
  have hηξ : 4 * ηf ≤ ξ := by linarith [min_le_right (η₁ / 4) (ξ / 4)]
  have hηη : 4 * ηf ≤ η₁ := by linarith [min_le_left (η₁ / 4) (ξ / 4)]
  have hc0 : |F (T 1) z - F t₀ z| < ηf := by
    simpa [hψs, hz0] using hFz _ hmemQ 0 (mem_closedBall_self (by linarith))
  have hmem : ∀ q ∈ birthParameters, q.2.2 = 1 → ∀ x ∈ (ψ.restr B).source,
      Φ q x ∈ Ioo (F (T 1) z - 3 * ηf) (F (T 1) z + 3 * ηf) := fun q hq hq1 x hx => by
    obtain ⟨hxs, hxn⟩ := (hsrc x).1 hx
    have h1 := hnear q hq x
    have h2 := hFz q hq (ψ x) (mem_closedBall_zero_iff.2 (by linarith))
    rw [ψ.left_inv hxs] at h2
    rw [hq1] at h1 h2
    rw [abs_lt] at h1 h2 hc0
    constructor <;> linarith
  refine ⟨Φ, T 1, T (-1), s, s', a, F (T 1) z, 3 * ηf, ψ.restr B,
    (hT 1 (by norm_num)).trans_lt hdδ, (hT (-1) (by norm_num)).trans_lt hdδ, ?_, hsmooth,
    funext fun x => by simp [Φ, blendTerm, blend], funext fun x => by simp [Φ, blendTerm, blend],
    fun q => ⟨_, hFU q⟩, fun q hq => ⟨⟨T q.2.2, (hT _ (abs_time_le_one hq)).trans_lt hdδ,
      fun x => (hnear q hq x).trans (by linarith)⟩, fun x hx => ?_⟩,
    ⟨hs, hs', ha, hψ.restr B, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ⟨hmem _ hmemQ rfl x hx, hmem _ hmemQ' rfl x hx⟩, fun x hx hG hc => ?_⟩,
    by linarith, by linarith, hc0.trans (by linarith)⟩
  · simp only [T]
    nlinarith [mul_self_pos.2 (mul_ne_zero hκ (pow_ne_zero 4 hd.ne'))]
  · by_cases h : x ∈ ψ.symm '' closedBall 0 R
    · obtain ⟨p, hp, rfl⟩ := h
      exact (hin q hq p hp hx).2.2
    · exact (hrest q hq x h hx).1
  · have hp' : ‖p‖ < 200 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by norm_num)
    have hpt : p ∈ ψ.target := hball (mem_closedBall_zero_iff.2 (by linarith))
    rw [OpenPartialHomeomorph.restr_target, hB.interior_eq]
    exact ⟨hpt, ψ.map_target hpt, by simpa [ψ.right_inv hpt] using hp'⟩
  · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
    rw [hval _ x hx]
    simp [blend, blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
  · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
    rw [hval _ x hx]
    simp [blend, height, coeff, flat, birthBump,
      blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
    left
    ring
  · by_cases hxs : x ∈ ψ.source
    · have hb0 : cutoff (ψ x) = 0 := cutoff_eq_zero (by
        have := not_lt.1 fun hlt => hx ((hsrc x).2 ⟨hxs, hlt⟩)
        nlinarith)
      simp [Φ, indicator_of_mem hxs, blendTerm, blend, birthBump, hb0]
    · simp [Φ, indicator_of_notMem hxs]
  · by_cases h : x ∈ ψ.symm '' closedBall 0 R
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨hp', h0, -⟩ := hin _ hmemQ p hp hc
      have hev : blend s s' 1 0 (rescaled h d 1) =ᶠ[𝓝 p] flat s s' :=
        ((continuous_norm.tendsto p).eventually (eventually_lt_nhds hp')).mono fun w hw => by
          simp [blend, blendCutoff_eq_one hw.le]
      refine fderiv_flat_ne_zero s s' p ?_
      rw [← hev.fderiv_eq (𝕜 := ℝ)]
      exact h0
    · have h1 := (hrest _ hmemQ x h hc).2
      rcases lt_abs.1 h1 with h2 | h2 <;> rw [abs_lt] at hc0 <;> linarith [hG.1, hG.2]

end BordismPresentation
