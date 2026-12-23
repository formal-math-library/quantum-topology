/-
Cancelling a minimum inside a band.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Band

/-!
# Cancelling a minimum inside a band

A minimum and a saddle of index one in a band, whose other branch comes from a lower minimum
anywhere in the manifold, are cancelled without changing the function off a compact part of the
band.  The tube of the cancellation is pushed down by the flow below the upper level, and cut
short on the far side of the saddle before it reaches the lower level.

## Main results

* `HandleCalculus.IsHeightBand.exists_cancel_minimum`: the cancellation.
-/

noncomputable section

open Set Function Filter Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace HandleCalculus.IsHeightBand

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {f : M → ℝ} {O : Set M} {b c : ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M}
  {p p' q x x' : M}

/-- A minimum `p` and a saddle `q` of index one in a band, the branches of the saddle coming from
`p` and from a lower minimum, are cancelled by a change in a compact part of the band. -/
theorem exists_cancel_minimum (hband : IsHeightBand (n + 1) f O b c) (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 (n + 1)) f) (hF : IsFlowOf φ X) (hp : IsLinearZero X p 0)
    (hp' : IsLinearZero X p' 0) (hq : IsLinearZero X q 1)
    (hxp : Tendsto (fun t => φ t x) atBot (𝓝 p)) (hxq : Tendsto (fun t => φ t x) atTop (𝓝 q))
    (hx'p : Tendsto (fun t => φ t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => φ t x') atTop (𝓝 q)) (hval : f p' < f p) (hpO : p ∈ O)
    (hqO : q ∈ O) :
    ∃ (g : M → ℝ) (K : Set M), IsMorseFunction (𝓡 (n + 1)) g ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ z ∉ K, g =ᶠ[𝓝 z] f) ∧
      (∀ z, IsCriticalPoint (𝓡 (n + 1)) g z ↔
        IsCriticalPoint (𝓡 (n + 1)) f z ∧ z ≠ p ∧ z ≠ q) ∧
      ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z → g =ᶠ[𝓝 z] f := by
  classical
  obtain ⟨e, a, d, he, ha, had, hd, hseg, hep, heq, hlow, hlt, hfield⟩ :=
    exists_branchTube hF h.1 hf.1.continuous hp hq (fun e => zero_ne_one ((e ▸ hp).unique hq))
      (fun e => zero_ne_one ((e ▸ hp').unique hq)) hxp hxq hx'p hx'q hval
  have hfix : ∀ {z}, IsCriticalPoint (𝓡 (n + 1)) f z → ∀ t, φ t z = z := fun hz t =>
    h.flow_eq_self hF hz t
  have hpcr := h.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
  have hqcr := h.isCriticalPoint_of_field_eq_zero hq.field_eq_zero
  have hpv := hband.mem_Ioo p hpO
  have hqv := hband.mem_Ioo q hqO
  -- below the upper level after flowing back
  obtain ⟨L, hL, hLc⟩ := exists_between (max_lt hpv.2 hqv.2)
  rw [max_lt_iff] at hL
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ ≤ (0 : ℝ), ∀ s ∈ Icc (-3) d,
      f (φ τ (e.symm (EuclideanSpace.single 0 s))) < L := by
    have hall : ∀ᶠ τ in atBot, ∀ s ∈ Icc (-3) d,
        f (φ τ (e.symm (EuclideanSpace.single 0 s))) < L := by
      refine (isCompact_Icc (a := (-3 : ℝ)) (b := d)).induction_on
        (p := fun S => ∀ᶠ τ in atBot, ∀ s ∈ S, f (φ τ (e.symm (EuclideanSpace.single 0 s))) < L)
        (by simp) (fun S S' hS h' => h'.mono fun T hT r hr => hT r (hS hr))
        (fun S S' h1 h2 => by
          filter_upwards [h1, h2] with T hT hT' r hr
          exact hr.elim (hT r) (hT' r))
        fun s hs => ?_
      obtain ⟨τ₀, hτ₀⟩ := (HandleCalculus.Cerf.eventually_lt_branchTube h hf hF he ha had hd hseg
        hep heq hfield hL.1 hL.2 hs).exists
      have hc : ContinuousAt (fun r : ℝ => f (φ τ₀ (e.symm (EuclideanSpace.single 0 r)))) s :=
        (hf.1.continuous.comp (hF.contMDiff_time τ₀).continuous).continuousAt.comp
          ((e.continuousAt_symm (hseg s hs)).comp
            (f := fun r : ℝ => (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin (n + 1))))
            ((PiLp.continuous_toLp 2 _).comp (continuous_single 0)).continuousAt)
      refine ⟨{r | f (φ τ₀ (e.symm (EuclideanSpace.single 0 r))) < L},
        mem_nhdsWithin_of_mem_nhds (hc.eventually_lt continuousAt_const hτ₀), ?_⟩
      filter_upwards [eventually_le_atBot τ₀] with T hT r hr
      exact (h.monotone_height hF hf.1 _ hT).trans_lt hr
    obtain ⟨τ, hτ, hτ'⟩ := (hall.and (eventually_le_atBot 0)).exists
    exact ⟨τ, hτ', hτ⟩
  set fτ : M → ℝ := fun z => f (φ τ z)
  have hfτs : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ fτ := hf.1.comp (hF.contMDiff_time τ)
  have hpos' : ∀ z, ¬IsCriticalPoint (𝓡 (n + 1)) f z →
      0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) fτ z (X z) := fun z hz => by
    refine lt_of_lt_of_eq (h.2.1 (φ τ z) (h.not_isCriticalPoint_flow hF hz τ))
      (hF.differential_eq_of_hasDerivAt hfτs ?_).symm
    have hd := hF.hasDerivAt_comp (hf.1.mdifferentiable (by simp)) (φ τ z) 0
    rw [hF.map_zero] at hd
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show f (φ τ (φ s z)) = f (φ s (φ τ z))
    rw [← hF.map_add, ← hF.map_add, add_comm]
  set F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fτ ∘ e.symm
  have hFs : ContDiffOn ℝ ∞ F e.target :=
    contMDiffOn_iff_contDiffOn.1
      (hfτs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hends : ∀ y ∈ e.target, IsCriticalPoint (𝓡 (n + 1)) f (e.symm y) →
      y = EuclideanSpace.single 0 (-1) ∨ y = 0 := fun y hy hc => by
    have hv := hfield y hy
    rw [h.field_eq_zero hc] at hv
    have h0 : tubeField y = 0 := by
      have := differential_mfderiv_symm he hy (tubeField y)
      rwa [hv, map_zero, eq_comm] at this
    have hw : perp y = 0 := by simpa [tubeField, perp_add] using congrArg perp h0
    have hs : tubeSpeed (y 0) = 0 := by
      simpa [tubeField, hw] using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w 0) h0
    have hy0 : y = EuclideanSpace.single 0 (y 0) := by
      conv_lhs => rw [← smul_single_add_perp y, hw, add_zero, smul_single_one]
    rcases lt_trichotomy (y 0) 0 with h1 | h1 | h1
    · left
      rcases lt_trichotomy (y 0) (-1) with h2 | h2 | h2
      · exact absurd hs (tubeSpeed_neg_of_lt h2).ne
      · rwa [h2] at hy0
      · exact absurd hs (tubeSpeed_pos_of_mem ⟨h2, h1⟩).ne'
    · right
      rw [hy0, h1]
      ext l
      simp
    · exact absurd hs (tubeSpeed_neg_of_mem ⟨h1, hlt y hy⟩).ne
  have hFkey : ∀ y ∈ e.target, fderiv ℝ F y (tubeField y) =
      differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) fτ (e.symm y) (X (e.symm y)) := fun y hy => by
    rw [← hfield y hy, ← mfderiv_eq_fderiv]
    simp only [F, differential]
    rw [mfderiv_comp y (hfτs.mdifferentiable (by simp) _)
      ((mdifferentiable_chart he).mdifferentiableAt_symm hy)]
    rfl
  -- the height along the axis
  set P : ℝ → ℝ := fun r => F (EuclideanSpace.single 0 r)
  have hP : ∀ r ∈ Icc (-3) d, ∃ v, HasDerivAt P v r ∧ 0 ≤ tubeSpeed r * v := fun r hr => by
    have hl : HasDerivAt (fun u : ℝ => (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin (n + 1))))
        (EuclideanSpace.single 0 1) r := by
      simpa only [smul_single_one, id, one_smul] using
        (hasDerivAt_id r).smul_const (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
    refine ⟨fderiv ℝ F (EuclideanSpace.single 0 r) (EuclideanSpace.single 0 1),
      (((hFs.contDiffAt (e.open_target.mem_nhds (hseg r hr))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt r hl), ?_⟩
    have hk := hFkey _ (hseg r hr)
    rw [tubeField_single, map_smul, smul_eq_mul] at hk
    rw [hk]
    by_cases hz : IsCriticalPoint (𝓡 (n + 1)) f (e.symm (EuclideanSpace.single 0 r))
    · rw [h.field_eq_zero hz, map_zero]
    · exact (hpos' _ hz).le
  have hPc : ContinuousOn P (Icc (-3) d) := fun r hr =>
    let ⟨_, hv, _⟩ := hP r hr
    hv.continuousAt.continuousWithinAt
  have hanti : ∀ {u v : ℝ}, -3 ≤ u → v ≤ d → (∀ r ∈ Ioo u v, tubeSpeed r < 0) →
      AntitoneOn P (Icc u v) := fun {u v} hu hv hneg => by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv P) (convex_Icc u v)
      (hPc.mono (Icc_subset_Icc hu hv)) (fun r hr => ?_) (fun r hr => ?_) <;>
      rw [interior_Icc] at hr <;>
      obtain ⟨w, hw, hw'⟩ := hP r ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · exact (hw.deriv.symm ▸ hw).hasDerivWithinAt
    · rw [hw.deriv]
      nlinarith [hneg r hr]
  have hmono : MonotoneOn P (Icc (-1) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv P) (convex_Icc (-1 : ℝ) 0)
      (hPc.mono (Icc_subset_Icc (by norm_num) (by linarith))) (fun r hr => ?_) (fun r hr => ?_) <;>
      rw [interior_Icc] at hr <;>
      obtain ⟨w, hw, hw'⟩ := hP r ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · exact (hw.deriv.symm ▸ hw).hasDerivWithinAt
    · rw [hw.deriv]
      exact nonneg_of_mul_nonneg_right hw' (tubeSpeed_pos_of_mem hr)
  have hP1 : P (-1) = f p := by simp only [P, F, fτ, Function.comp_apply, hep, hfix hpcr]
  have hPa : P a < f p := by
    refine lt_of_le_of_lt ?_ hlow
    have := h.monotone_height hF hf.1 (e.symm (EuclideanSpace.single 0 a)) hτ0
    simpa [P, F, fτ, hF.map_zero] using this
  have hleft : ∀ s ∈ Icc (-3) 0, f p ≤ P s := fun s hs => by
    rw [← hP1]
    rcases le_or_gt s (-1) with h1 | h1
    · exact hanti (u := -3) (v := -1) le_rfl (by linarith) (fun r hr => tubeSpeed_neg_of_lt hr.2)
        ⟨hs.1, h1⟩ (right_mem_Icc.2 (by norm_num)) h1
    · exact hmono (left_mem_Icc.2 (by norm_num)) ⟨h1.le, hs.2⟩ h1.le
  have hright : AntitoneOn P (Icc 0 d) :=
    hanti (by norm_num) le_rfl fun r hr => tubeSpeed_neg_of_mem ⟨hr.1, hr.2.trans hd⟩
  -- the axis is cut short before the lower level
  obtain ⟨a', d', ha', had', hd'd, hPa', hPd'⟩ : ∃ a' d', 0 < a' ∧ a' < d' ∧ d' ≤ d ∧
      P a' < f p ∧ b < P d' := by
    obtain ⟨a', ha', hPa', hPb'⟩ : ∃ a' ∈ Ioc 0 a, P a' < f p ∧ b < P a' := by
      by_cases hab : b < P a
      · exact ⟨a, ⟨ha, le_rfl⟩, hPa, hab⟩
      obtain ⟨l, hl1, hl2⟩ := exists_between hpv.1
      have hl : l ∈ Icc (P a) (P 0) :=
        ⟨(not_lt.1 hab).trans hl1.le, hl2.le.trans (hleft 0 ⟨by norm_num, le_rfl⟩)⟩
      obtain ⟨a', ha', e'⟩ := intermediate_value_Icc' ha.le
        (hPc.mono (Icc_subset_Icc (by norm_num) had.le)) hl
      refine ⟨a', ⟨lt_of_le_of_ne ha'.1 fun h0 => ?_, ha'.2⟩, e' ▸ hl2, e' ▸ hl1⟩
      subst h0
      linarith [hleft 0 ⟨by norm_num, le_rfl⟩]
    have ha'd : a' < d := ha'.2.trans_lt had
    obtain ⟨d', hd', hPd'⟩ : ∃ d' ∈ Ioo a' d, b < P d' := by
      obtain ⟨v, hv, -⟩ := hP a' ⟨by linarith [ha'.1], ha'd.le⟩
      obtain ⟨d', h1, h2⟩ := ((hv.continuousAt.tendsto.eventually (eventually_gt_nhds hPb')).filter_mono
        nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT ha'd)).exists
      exact ⟨d', h2, h1⟩
    exact ⟨a', d', ha'.1, hd'.1, hd'.2.le, hPa', hPd'⟩
  have hd'1 : d' < 1 := hd'd.trans_lt hd
  have hI : Icc (-3) d' ⊆ Icc (-3) d := Icc_subset_Icc le_rfl hd'd
  -- the cut axis lies in the band
  set V : Set (EuclideanSpace ℝ (Fin (n + 1))) := e.target ∩ (fun y => φ τ (e.symm y)) ⁻¹' O
  have hV : IsOpen V := ((hF.contMDiff_time τ).continuous.comp_continuousOn
    e.continuousOn_symm).isOpen_inter_preimage e.open_target hband.isOpen
  have hsegV : ∀ s ∈ Icc (-3) d',
      (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin (n + 1))) ∈ V := by
    set γ : ℝ → M := fun s => φ τ (e.symm (EuclideanSpace.single 0 s))
    have hγ : ContinuousOn γ (Icc (-3) d') := fun s hs =>
      ((hF.contMDiff_time τ).continuous.continuousAt.comp
        ((e.continuousAt_symm (hseg s (hI hs))).comp
          (f := fun r : ℝ => (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin (n + 1))))
          ((PiLp.continuous_toLp 2 _).comp (continuous_single 0)).continuousAt)).continuousWithinAt
    have hsub := hband.subset_of_isPreconnected (isPreconnected_Icc.image γ hγ) (by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨?_, (hτ s (hI hs)).trans hLc⟩
        show b < P s
        rcases le_or_gt s 0 with h0 | h0
        · exact hpv.1.trans_le (hleft s ⟨hs.1, h0⟩)
        · exact hPd'.trans_le (hright ⟨h0.le, hs.2.trans hd'd⟩ ⟨(ha'.trans had').le, hd'd⟩ hs.2))
      ⟨p, ⟨-1, ⟨by norm_num, by linarith⟩, by simp only [γ, hep, hfix hpcr]⟩, hpO⟩
    exact fun s hs => ⟨hseg s (hI hs), hsub ⟨s, hs, rfl⟩⟩
  have hpos : ∀ y ∈ V, y ≠ EuclideanSpace.single 0 (-1) → y ≠ 0 →
      0 < fderiv ℝ F y (tubeField y) := fun y hy h1 h2 =>
    (hFkey y hy.1).symm ▸ hpos' _ fun hc => (hends y hy.1 hc).elim h1 h2
  have hFlow : F (EuclideanSpace.single 0 a') < F (EuclideanSpace.single 0 (-1)) :=
    show P a' < P (-1) from hP1.symm ▸ hPa'
  obtain ⟨g₀, K, hK, hKV, hpK, hqK, hg₀, hg₀F, hg₀d⟩ :=
    exists_forall_fderiv_ne_zero hV (hFs.mono inter_subset_left) hpos ha' had' hd'1 hsegV hFlow
  set S : Set M := e.source ∩ φ τ ⁻¹' O
  have hS : IsOpen S := e.open_source.inter (hband.isOpen.preimage (hF.contMDiff_time τ).continuous)
  have heS : ∀ z ∈ S, e z ∈ V := fun z hz => ⟨e.map_source hz.1, by
    show φ τ (e.symm (e z)) ∈ O
    rw [e.left_inv hz.1]; exact hz.2⟩
  set g₁ : M → ℝ := fun z => if z ∈ S then g₀ (e z) else fτ z
  set C : Set M := e.symm '' K
  have hCc : IsCompact C :=
    hK.image_of_continuousOn (e.continuousOn_symm.mono fun y hy => (hKV hy).1)
  have hCS : C ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨e.map_target (hKV hy).1, (hKV hy).2⟩
  have hg₁out : ∀ z ∉ C, g₁ z = fτ z := fun z hz => by
    by_cases hzS : z ∈ S
    · simp only [g₁, if_pos hzS]
      rw [hg₀F fun hK' => hz ⟨e z, hK', e.left_inv hzS.1⟩]
      simp [F, e.left_inv hzS.1]
    · exact if_neg hzS
  have hg₁eq : ∀ z, z ∉ C → g₁ =ᶠ[𝓝 z] fτ := fun z hz =>
    eventuallyEq_of_mem (hCc.isClosed.isOpen_compl.mem_nhds hz) hg₁out
  have hg₁s : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ g₁ := fun z => by
    by_cases hzS : z ∈ S
    · refine (((hg₀.contDiffAt (hV.mem_nhds (heS z hzS))).contMDiffAt).comp z
        (contMDiffAt_of_mem_maximalAtlas he hzS.1)).congr_of_eventuallyEq ?_
      filter_upwards [hS.mem_nhds hzS] with w hw
      exact if_pos hw
    · exact hfτs.contMDiffAt.congr_of_eventuallyEq (hg₁eq z fun hz => hzS (hCS hz))
  have hg₁c : ∀ z ∈ S, ¬IsCriticalPoint (𝓡 (n + 1)) g₁ z := fun z hz hc => by
    refine hg₀d (e z) (heS z hz) ?_
    have hev : g₁ ∘ e.symm =ᶠ[𝓝 (e z)] g₀ := by
      filter_upwards [hV.mem_nhds (heS z hz)] with w hw
      simp only [g₁, Function.comp_apply]
      rw [if_pos ⟨e.map_target hw.1, hw.2⟩, e.right_inv hw.1]
    rw [← hev.fderiv_eq, ← mfderiv_eq_fderiv,
      mfderiv_comp (e z) (by rw [e.left_inv hz.1]; exact hc.1)
      ((mdifferentiable_chart he).mdifferentiableAt_symm (e.map_source hz.1))]
    rw [e.left_inv hz.1, hc.2]
    exact ContinuousLinearMap.ext fun _ => rfl
  set g : M → ℝ := fun z => g₁ (φ (-τ) z)
  have hgeq : ∀ z, φ (-τ) z ∉ C → g =ᶠ[𝓝 z] f := fun z hz => by
    have h1 := (hg₁eq _ hz).comp_tendsto ((hF.contMDiff_time (-τ)).continuous.tendsto z)
    filter_upwards [h1] with w hw
    show g₁ (φ (-τ) w) = f w
    refine Eq.trans hw ?_
    simp only [Function.comp_apply, fτ, hF.apply_neg]
  have hcrit : ∀ {z}, IsCriticalPoint (𝓡 (n + 1)) g z → φ (-τ) z ∉ C := fun {z} hc hz =>
    hg₁c _ (hCS hz) ((MorseTransfer.isCriticalPoint_comp_iff
      (hF.isLocalDiffeomorph_time (-τ) z) (hg₁s.mdifferentiable (by simp) _)).1 hc)
  have hiff : ∀ z, IsCriticalPoint (𝓡 (n + 1)) g z ↔
      IsCriticalPoint (𝓡 (n + 1)) f z ∧ z ≠ p ∧ z ≠ q := fun z => by
    by_cases hz : φ (-τ) z ∈ C
    · refine iff_of_false (fun hc => hcrit hc hz) fun ⟨hcr, h1, h2⟩ => ?_
      rw [hfix hcr] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rcases hends _ (hKV hy).1 hcr with h3 | h3 <;> rw [h3] at h1 h2
      exacts [h1 hep, h2 heq]
    · rw [isCriticalPoint_iff_of_eventuallyEq (hgeq z hz)]
      refine ⟨fun hc => ⟨hc, ?_, ?_⟩, fun hc => hc.1⟩ <;> intro heq' <;> subst heq'
      · exact hz (by rw [hfix hc]; exact ⟨_, hpK, hep⟩)
      · exact hz (by rw [hfix hc]; exact ⟨_, hqK, heq⟩)
  refine ⟨g, φ τ '' C, ⟨hg₁s.comp (hF.contMDiff_time (-τ)), fun z hc =>
    (hf.2 z ((hiff z).1 hc).1).congr_of_eventuallyEq (hgeq z (hcrit hc))⟩,
    hCc.image (hF.contMDiff_time τ).continuous, ?_, fun z hz => hgeq z fun hzC => hz ?_, hiff,
    fun z hc => hgeq z (hcrit hc)⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hCS hw).2
  · exact ⟨_, hzC, hF.apply_neg τ z⟩

end HandleCalculus.IsHeightBand
