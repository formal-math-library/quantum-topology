/-
A trajectory between two linear zeros as part of a smooth arc.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# An arc through a trajectory

A trajectory that runs from a linear zero to another one lies in both ends on straight rays.  With
the parameter `u = eᵗ / (1 + eᵗ)` it is therefore part of a smooth embedded arc, which begins at
the first zero along the ray and goes on beyond the second one inside any given neighbourhood.

## Main results

* `FloerAnalysis.SpinClass.exists_arc`: the arc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- The velocity of a curve which is, near a point of an interval, a function followed by a map
with non-zero derivative along it. -/
theorem contMDiffWithinAt_velocity_ne_zero {N : Type*} [TopologicalSpace N] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace E' N] {γ : ℝ → M} {a b v : ℝ}
    (hab : a < b) (hv : v ∈ Icc a b) {F : N → M} {g : ℝ → N}
    (heq : γ =ᶠ[𝓝[Icc a b] v] F ∘ g) (hγv : γ v = F (g v))
    (hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ g v) (hF : ContMDiffAt 𝓘(ℝ, E') (𝓡 3) ∞ F (g v))
    (hne : mfderiv 𝓘(ℝ, E') (𝓡 3) F (g v) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') g v (1 : ℝ)) ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ (Icc a b) v ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc a b) v ≠ 0 := by
  refine ⟨(hF.comp v hg).contMDiffWithinAt.congr_of_eventuallyEq heq hγv, fun h0 => hne ?_⟩
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc a b) v
      ((mfderiv 𝓘(ℝ, E') (𝓡 3) F (g v)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') g v)) :=
    ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt).hasMFDerivWithinAt.congr_of_eventuallyEq
      heq hγv
  rw [hd.mfderivWithin ((uniqueDiffOn_Icc hab).uniqueMDiffOn v hv)] at h0
  exact congrArg (fun T => T (1 : ℝ)) h0

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]

/-- **The arc.** -/
theorem exists_arc (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    {c : ℝ → M} (hc : IsMIntegralCurve c w) (hne : ∀ t, w (c t) ≠ 0) (hinj : Injective c)
    {p q : M} (hpq : p ≠ q) (hwp : w p = 0) (hwq : w q = 0)
    {ep eq : OpenPartialHomeomorph M R3} {εp εq : Fin 3 → ℝ}
    (hep : IsLinearIn w ep εp) (hεp : ∀ i, εp i = 1 ∨ εp i = -1) (hp : p ∈ ep.source)
    (hp0 : ep p = 0) (hlp : Tendsto c atBot (𝓝 p))
    (heq : IsLinearIn w eq εq) (hεq : ∀ i, εq i = 1 ∨ εq i = -1) (hq : q ∈ eq.source)
    (hq0 : eq q = 0) (hlq : Tendsto c atTop (𝓝 q)) {W : Set M} (hW : IsOpen W) (hqW : q ∈ W) :
    ∃ (γ : ℝ → M) (τ : ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ (Icc (-1) 1) ∧
      (∀ v ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc (-1) 1) v ≠ 0) ∧
      InjOn γ (Icc (-1) 1) ∧ γ (-1) = p ∧ τ ∈ Ioo (-1 : ℝ) 1 ∧ γ τ = q ∧
      closure (range c) ⊆ γ '' Icc (-1) τ ∧
      γ '' Icc (-1) 1 ⊆ insert p (range c) ∪ W ∧
      ∃ (ξ : R3) (h : ℝ → ℝ) (v₀ : ℝ), ξ ≠ 0 ∧ v₀ ∈ Ioo (-1 : ℝ) τ ∧ MonotoneOn h (Icc (-1) v₀) ∧
        h (-1) = 0 ∧ (∀ v ∈ Ioc (-1) v₀, 0 < h v) ∧
        ∀ v ∈ Icc (-1) v₀, γ v ∈ ep.source ∧ ep (γ v) = h v • ξ := by
  classical
  obtain ⟨T, -, hT⟩ := exists_ray_atBot hep hεp hp hp0 hc hlp
  obtain ⟨T', -, hT'⟩ := exists_ray_atTop heq hεq hq hq0 hc hlq
  set ξ := ep (c T)
  set ξ' := eq (c T')
  have hcp : ∀ t, c t ≠ p := fun t e => hne t (e ▸ hwp)
  have hcq : ∀ t, c t ≠ q := fun t e => hne t (e ▸ hwq)
  have hξ : ξ ≠ 0 := fun e => hcp T (ep.injOn (hT T le_rfl).1 hp (e.trans hp0.symm))
  have hξ' : ξ' ≠ 0 := fun e => hcq T' (eq.injOn (hT' T' le_rfl).1 hq (e.trans hq0.symm))
  have hep0 : (0 : R3) ∈ ep.target := hp0 ▸ ep.map_source hp
  have heq0 : (0 : R3) ∈ eq.target := hq0 ▸ eq.map_source hq
  have hep1 : ep.symm 0 = p := by rw [← hp0, ep.left_inv hp]
  have heq1 : eq.symm 0 = q := by rw [← hq0, eq.left_inv hq]
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  -- the parameters
  set L : ℝ → ℝ := fun u => Real.log (u / (1 - u))
  set A : ℝ → R3 := fun u => (Real.exp (-T) * (u / (1 - u))) • ξ
  set B : ℝ → R3 := fun u => (Real.exp T' * ((1 - u) / u)) • ξ'
  set uT := Real.exp T / (1 + Real.exp T)
  set uT' := Real.exp T' / (1 + Real.exp T')
  have hu01 : ∀ t, 0 < Real.exp t / (1 + Real.exp t) ∧ Real.exp t / (1 + Real.exp t) < 1 := fun t =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hLexp : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → Real.exp (L u) = u / (1 - u) := fun hu =>
    Real.exp_log (div_pos hu.1 (by linarith [hu.2]))
  have hLle : ∀ {u t : ℝ}, u ∈ Ioo (0 : ℝ) 1 →
      (L u ≤ t ↔ u ≤ Real.exp t / (1 + Real.exp t)) := fun {u t} hu => by
    rw [← Real.exp_le_exp, hLexp hu, div_le_iff₀ (by linarith [hu.2]),
      le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hA : ∀ {u}, u ∈ Ioo (0 : ℝ) 1 → A u = Real.exp (L u - T) • ξ := fun {u} hu => by
    simp only [A]
    rw [sub_eq_add_neg (L u), Real.exp_add, hLexp hu, mul_comm]
  have hB : ∀ {u}, u ∈ Ioo (0 : ℝ) 1 → B u = Real.exp (T' - L u) • ξ' := fun {u} hu => by
    simp only [B]
    rw [Real.exp_sub, hLexp hu]
    field_simp
  have hcA : ∀ {u}, u ∈ Ioo (0 : ℝ) 1 → u ≤ uT → A u ∈ ep.target ∧ c (L u) = ep.symm (A u) :=
    fun {u} hu hle => by
      obtain ⟨hs, he⟩ := hT _ ((hLle hu).2 hle)
      rw [hA hu, ← he]
      exact ⟨ep.map_source hs, (ep.left_inv hs).symm⟩
  have hcB : ∀ {u}, u ∈ Ioo (0 : ℝ) 1 → uT' ≤ u → B u ∈ eq.target ∧ c (L u) = eq.symm (B u) :=
    fun {u} hu hle => by
      have hT'' : T' ≤ L u := by
        by_contra hlt
        have h1 := (hLle hu).1 (not_le.1 hlt).le
        rw [le_antisymm h1 hle] at hlt
        exact hlt (Real.exp_le_exp.1 (by
          rw [hLexp (hu01 T'), div_eq_mul_inv]
          field_simp
          ring_nf
          rfl))
      obtain ⟨hs, he⟩ := hT' _ hT''
      rw [hB hu, ← he]
      exact ⟨eq.map_source hs, (eq.left_inv hs).symm⟩
  set G : ℝ → M := fun u => if u ∈ Ioo (0 : ℝ) 1 then c (L u)
    else if u ≤ 0 then ep.symm (A u) else eq.symm (B u)
  have hGc : ∀ {u}, u ∈ Ioo (0 : ℝ) 1 → G u = c (L u) := fun hu => if_pos hu
  have hGA : ∀ {u}, 0 ≤ u → u ≤ uT → A u ∈ ep.target ∧ G u = ep.symm (A u) := fun {u} h0 hle => by
    rcases h0.eq_or_lt with rfl | h
    · refine ⟨by simpa [A] using hep0, ?_⟩
      show (if _ then _ else if _ then _ else _) = _
      rw [if_neg (by simp), if_pos le_rfl]
    · have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨h, hle.trans_lt (hu01 T).2⟩
      rw [hGc hu]
      exact hcA hu hle
  have hGB : ∀ {u}, uT' ≤ u → G u = eq.symm (B u) := fun {u} hle => by
    rcases lt_or_ge u 1 with h | h
    · rw [hGc ⟨(hu01 T').1.trans_le hle, h⟩]
      exact (hcB ⟨(hu01 T').1.trans_le hle, h⟩ hle).2
    · show (if _ then _ else if _ then _ else _) = _
      rw [if_neg (fun hu => not_le.2 hu.2 h), if_neg (by linarith)]
  have hG1 : G 1 = q := by rw [hGB (hu01 T').2.le, show B 1 = 0 by simp [B], heq1]
  have hAc : ∀ {u}, u < 1 → ContDiffAt ℝ ∞ A u := fun hu =>
    (contDiffAt_const.mul (contDiffAt_id.div ((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_id)
      (sub_ne_zero.2 hu.ne'))).smul contDiffAt_const
  have hBc : ∀ {u}, 0 < u → ContDiffAt ℝ ∞ B u := fun hu =>
    (contDiffAt_const.mul (((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_id).div contDiffAt_id
      hu.ne')).smul contDiffAt_const
  -- the short extension
  have hearly : IsCompact (G '' Icc 0 uT') := by
    refine isCompact_Icc.image_of_continuousOn fun u hu => ?_
    rcases lt_or_ge u uT with h | h
    · have hev : G =ᶠ[𝓝[Icc 0 uT'] u] fun u => ep.symm (A u) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h)] with a ha ha'
        exact (hGA ha.1 (le_of_lt ha')).2
      refine ((ep.continuousAt_symm (hGA hu.1 h.le).1).comp
        (hAc (h.trans (hu01 T).2)).continuousAt).continuousWithinAt.congr_of_eventuallyEq hev ?_
      exact (hGA hu.1 h.le).2
    · have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨(hu01 T).1.trans_le h, hu.2.trans_lt (hu01 T').2⟩
      have hev : G =ᶠ[𝓝 u] fun u => c (L u) :=
        eventually_of_mem (Ioo_mem_nhds hu'.1 hu'.2) fun a ha => hGc ha
      have h1u : (1 : ℝ) - u ≠ 0 := by linarith [hu'.2]
      exact ((hcc.continuousAt.comp (f := L) ((continuousAt_id.div
        ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id) h1u).log
          (div_ne_zero hu'.1.ne' h1u))).congr hev.symm).continuousWithinAt
  have hqearly : q ∉ G '' Icc 0 uT' := by
    rintro ⟨u, hu, e⟩
    rcases hu.1.eq_or_lt with rfl | h
    · rw [(hGA le_rfl (hu01 T).1.le).2, show A 0 = 0 by simp [A], hep1] at e
      exact hpq e
    · rw [hGc ⟨h, hu.2.trans_lt (hu01 T').2⟩] at e
      exact hcq _ e
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ > (0 : ℝ), ∀ u ∈ Icc 1 (1 + δ),
      B u ∈ eq.target ∧ eq.symm (B u) ∈ W ∧ eq.symm (B u) ∉ G '' Icc 0 uT' := by
    have hev : ∀ᶠ u in 𝓝 (1 : ℝ),
        B u ∈ eq.target ∧ eq.symm (B u) ∈ W ∧ eq.symm (B u) ∉ G '' Icc 0 uT' := by
      have hB1 : B 1 = 0 := by simp [B]
      have h0 := (hBc one_pos).continuousAt
      have h1 : ∀ᶠ y in 𝓝 (0 : R3), y ∈ eq.target ∧ eq.symm y ∈ W ∧ eq.symm y ∉ G '' Icc 0 uT' :=
        ((eq.open_target.eventually_mem heq0).and
          ((eq.continuousAt_symm heq0).eventually_mem
            ((hW.inter hearly.isClosed.isOpen_compl).mem_nhds
              (show eq.symm 0 ∈ _ by rw [heq1]; exact ⟨hqW, hqearly⟩))))
      exact h0.eventually (hB1.symm ▸ h1)
    obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r / 2, half_pos hr, fun u hu => hrsub (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])⟩
  -- the affine change of parameter
  set ℓ : ℝ → ℝ := fun v => (1 + δ) * (v + 1) / 2
  have hℓc : ContDiff ℝ ∞ ℓ := by fun_prop
  have hℓd : ∀ v, HasDerivAt ℓ ((1 + δ) / 2) v := fun v => by
    have h := (((hasDerivAt_id v).add_const (1 : ℝ)).const_mul (1 + δ)).div_const 2
    simpa using h
  have hℓmem : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → ℓ v ∈ Icc 0 (1 + δ) := fun {v} hv =>
    ⟨div_nonneg (mul_nonneg (by linarith) (by linarith [hv.1])) zero_le_two, by
      simp only [ℓ]; nlinarith [hv.2]⟩
  have hℓinv : ∀ u, ℓ (2 * u / (1 + δ) - 1) = u := fun u => by
    simp only [ℓ]; field_simp; ring
  have hinvmem : ∀ {u}, u ∈ Icc (0 : ℝ) (1 + δ) → 2 * u / (1 + δ) - 1 ∈ Icc (-1 : ℝ) 1 :=
    fun {u} hu => by
      constructor
      · linarith [div_nonneg (mul_nonneg zero_le_two hu.1) (by linarith : (0:ℝ) ≤ 1 + δ)]
      · rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        linarith [hu.2]
  set γ : ℝ → M := G ∘ ℓ
  -- the velocity
  have hsmooth : ∀ v ∈ Icc (-1 : ℝ) 1, ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ (Icc (-1) 1) v ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc (-1) 1) v ≠ 0 := by
    intro v hv
    have hℓt : Tendsto ℓ (𝓝[Icc (-1) 1] v) (𝓝 (ℓ v)) := hℓc.continuous.continuousWithinAt.tendsto
    have hchain : ∀ {e : OpenPartialHomeomorph M R3},
        e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M → ∀ {k : ℝ → R3},
        k (ℓ v) ∈ e.target → ContDiffAt ℝ ∞ k (ℓ v) →
        ∀ {d : R3}, HasDerivAt k d (ℓ v) → d ≠ 0 →
        γ =ᶠ[𝓝[Icc (-1) 1] v] e.symm ∘ (k ∘ ℓ) → γ v = e.symm (k (ℓ v)) →
        ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ (Icc (-1) 1) v ∧
          mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) γ (Icc (-1) 1) v ≠ 0 := by
      intro e he k hk hkc d hkd hd0 hev hval
      refine contMDiffWithinAt_velocity_ne_zero (E' := R3) (by norm_num) hv hev hval
        (hkc.comp v hℓc.contDiffAt).contMDiffAt
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hk)) ?_
      rw [mfderiv_eq_fderiv]
      have hder : fderiv ℝ (k ∘ ℓ) v (1 : ℝ) = ((1 + δ) / 2) • d := by
        rw [(hkd.scomp v (hℓd v)).hasFDerivAt.fderiv]
        simp
      intro h0
      refine smul_ne_zero (show (1 + δ) / 2 ≠ 0 by positivity) hd0 (hder.symm.trans ?_)
      have hmd : e.MDifferentiable (𝓡 3) (𝓡 3) :=
        ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
          (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
      exact hmd.symm.mfderiv_injective hk (h0.trans (map_zero _).symm)
    by_cases h1 : ℓ v ≤ 0
    · have hv0 : ℓ v = 0 := le_antisymm h1 (hℓmem hv).1
      refine hchain (e := ep) hep.1 (by simp [hv0, A, hep0]) (hAc (by linarith))
        (k := A) (d := Real.exp (-T) • ξ) ?_ (smul_ne_zero (Real.exp_ne_zero _) hξ)
        ?_ ((hGA (hℓmem hv).1 (h1.trans (hu01 T).1.le)).2)
      · rw [hv0]
        have hd := (((hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          (hasDerivAt_id 0)) (by simp)).const_mul (Real.exp (-T))).smul_const ξ
        simpa [A] using hd
      · filter_upwards [self_mem_nhdsWithin,
          hℓt.eventually (Iio_mem_nhds (show ℓ v < uT by linarith [(hu01 T).1]))] with a ha ha'
        exact (hGA (hℓmem ha).1 (le_of_lt ha')).2
    rcases lt_or_ge (ℓ v) 1 with h2 | h2
    · have hu : ℓ v ∈ Ioo (0 : ℝ) 1 := ⟨not_le.1 h1, h2⟩
      have h1u : (1 : ℝ) - ℓ v ≠ 0 := by linarith
      have hev : γ =ᶠ[𝓝[Icc (-1) 1] v] c ∘ (L ∘ ℓ) := by
        filter_upwards [hℓt.eventually (Ioo_mem_nhds hu.1 hu.2)] with a ha
        exact hGc ha
      have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := by
        obtain ⟨Θ, hΘ, -, -, -, huniq⟩ := exists_flow hw
        rw [show c = fun t => Θ t (c 0) from funext (huniq c hc)]
        exact hΘ.comp (contMDiff_id.prodMk contMDiff_const)
      refine contMDiffWithinAt_velocity_ne_zero (E' := ℝ) (by norm_num) hv hev (hGc hu)
        ((((contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) h1u).log
          (div_ne_zero hu.1.ne' h1u)).comp v hℓc.contDiffAt).contMDiffAt) hcs.contMDiffAt ?_
      have hd : HasDerivAt L (1 / (ℓ v * (1 - ℓ v))) (ℓ v) := by
        refine (((hasDerivAt_id (ℓ v)).div ((hasDerivAt_const (ℓ v) (1 : ℝ)).sub
          (hasDerivAt_id _)) h1u).log (div_ne_zero hu.1.ne' h1u)).congr_deriv ?_
        simp only [id, Pi.sub_apply, Pi.div_apply]
        field_simp
        ring
      rw [mfderiv_eq_fderiv, (hd.comp v (hℓd v)).hasFDerivAt.fderiv, (hc _).mfderiv]
      show (_ : ℝ) • w _ ≠ 0
      refine smul_ne_zero
        (show (1 : ℝ) • (1 / (ℓ v * (1 - ℓ v)) * ((1 + δ) / 2)) ≠ 0 from ?_) (hne _)
      rw [one_smul]
      exact mul_ne_zero (one_div_ne_zero (mul_ne_zero hu.1.ne' h1u)) (by positivity)
    · have hBt : B (ℓ v) ∈ eq.target := (hδB _ ⟨h2, (hℓmem hv).2⟩).1
      have hl0 : ℓ v ≠ 0 := by linarith
      refine hchain (e := eq) heq.1 (k := B) hBt (hBc (by linarith))
        (d := (Real.exp T' * (-1 / (ℓ v) ^ 2)) • ξ') ?_ ?_ ?_ (hGB ((hu01 T').2.le.trans h2))
      · refine ((((hasDerivAt_const (ℓ v) (1 : ℝ)).sub (hasDerivAt_id _)).div (hasDerivAt_id _)
          hl0).const_mul (Real.exp T')).smul_const ξ' |>.congr_deriv ?_
        simp only [id, Pi.sub_apply]
        field_simp
        ring_nf
      · exact smul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (div_ne_zero (by norm_num)
          (pow_ne_zero 2 hl0))) hξ'
      · filter_upwards [hℓt.eventually (Ioi_mem_nhds ((hu01 T').2.trans_le h2))] with a ha
        exact hGB (le_of_lt ha)
  set τ := 2 * 1 / (1 + δ) - 1
  have hτ : τ ∈ Ioo (-1 : ℝ) 1 := by
    simp only [τ, mul_one]
    constructor
    · linarith [div_pos two_pos (by linarith : (0:ℝ) < 1 + δ)]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
      linarith
  have hγτ : γ τ = q := by
    show G (ℓ τ) = q
    rw [hℓinv 1, hG1]
  have hℓinj : ∀ {a b : ℝ}, ℓ a = ℓ b → a = b := fun {a b} e => by
    simp only [ℓ] at e
    nlinarith
  have hγ0 : γ (-1) = p := by
    show G (ℓ (-1)) = p
    rw [show ℓ (-1) = 0 by simp [ℓ], (hGA le_rfl (hu01 T).1.le).2, show A 0 = 0 by simp [A], hep1]
  have hcont : ContinuousOn γ (Icc (-1) 1) := fun v hv => (hsmooth v hv).1.continuousWithinAt
  refine ⟨γ, τ, fun v hv => (hsmooth v hv).1, fun v hv => (hsmooth v hv).2, fun a ha b hb e => ?_,
    hγ0, hτ, hγτ, ?_, ?_, ?_⟩
  · refine hℓinj ?_
    have hmem : ∀ {u}, u ∈ Icc (0 : ℝ) (1 + δ) →
        (u = 0 ∧ G u = p) ∨ (u ∈ Ioo (0 : ℝ) 1 ∧ G u = c (L u)) ∨ (u = 1 ∧ G u = q) ∨
          (1 < u ∧ G u ∉ G '' Icc 0 uT' ∧ G u ∈ eq.source ∧ eq (G u) = B u) := fun {u} hu => by
      rcases hu.1.eq_or_lt with rfl | h0
      · exact Or.inl ⟨rfl, by rw [(hGA le_rfl (hu01 T).1.le).2, show A 0 = 0 by simp [A], hep1]⟩
      rcases lt_trichotomy u 1 with h | rfl | h
      · exact Or.inr (Or.inl ⟨⟨h0, h⟩, hGc ⟨h0, h⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hG1⟩))
      · obtain ⟨h3, -, h4⟩ := hδB u ⟨h.le, hu.2⟩
        rw [← hGB ((hu01 T').2.trans h).le] at h4
        refine Or.inr (Or.inr (Or.inr ⟨h, h4, ?_⟩))
        rw [hGB ((hu01 T').2.trans h).le]
        exact ⟨eq.map_target h3, eq.right_inv h3⟩
    have hLinj : ∀ {x y}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → L x = L y → x = y :=
      fun {x y} hx hy h => by
        have h' := congrArg Real.exp h
        rw [hLexp hx, hLexp hy, div_eq_div_iff (by linarith [hx.2]) (by linarith [hy.2])] at h'
        linarith
    have hBneg : ∀ {x}, 1 < x → ∀ {r : ℝ}, 0 ≤ r → B x ≠ r • ξ' := fun {x} hx {r} hr h => by
      have := smul_left_injective ℝ hξ' h
      have : Real.exp T' * ((1 - x) / x) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (by linarith) (by linarith))
      linarith
    have hext : ∀ {x y}, y ∈ Icc (0 : ℝ) (1 + δ) → y ≤ 1 →
        1 < x → G x ∉ G '' Icc 0 uT' → G x ∈ eq.source → eq (G x) = B x → G x ≠ G y :=
      fun {x y} hy hy1 hx h4 hs he' h => by
        rcases le_or_gt y uT' with hle | hgt
        · exact h4 ⟨y, ⟨hy.1, hle⟩, h.symm⟩
        · rw [hGB hgt.le] at h
          have hyt : B y ∈ eq.target := by
            rcases hy1.eq_or_lt with rfl | h1
            · simpa [B] using heq0
            · exact (hcB ⟨(hu01 T').1.trans hgt, h1⟩ hgt.le).1
          refine hBneg hx (r := Real.exp T' * ((1 - y) / y)) (mul_nonneg (Real.exp_pos _).le
            (div_nonneg (by linarith) ((hu01 T').1.trans hgt).le)) ?_
          rw [← he', h, eq.right_inv hyt]
    rcases hmem (hℓmem ha) with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2, ha3, ha4⟩ <;>
      rcases hmem (hℓmem hb) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3, hb4⟩
    all_goals first
      | linarith
      | exact absurd (ha2.symm.trans (e.trans hb2)) hpq
      | exact absurd (hb2.symm.trans (e.symm.trans ha2)) hpq
      | exact absurd (ha2.symm.trans (e.trans hb2)) (hcp _)
      | exact absurd (hb2.symm.trans (e.symm.trans ha2)) (hcp _)
      | exact absurd (ha2.symm.trans (e.trans hb2)) (hcq _)
      | exact absurd (hb2.symm.trans (e.symm.trans ha2)) (hcq _)
      | exact hLinj ha1 hb1 (hinj (ha2.symm.trans (e.trans hb2)))
      | exact absurd e (hext (hℓmem hb) (by first | linarith | linarith [hb1.2]) ha1 ha2 ha3 ha4)
      | exact absurd e.symm (hext (hℓmem ha) (by first | linarith | linarith [ha1.2]) hb1 hb2 hb3 hb4)
      | skip
    have h' : B (ℓ a) = B (ℓ b) := by rw [← ha4, ← hb4]; exact congrArg eq e
    have h'' := mul_left_cancel₀ (Real.exp_ne_zero T') (smul_left_injective ℝ hξ' h')
    rw [div_eq_div_iff (by linarith) (by linarith)] at h''
    linarith
  · refine closure_minimal ?_ ((isCompact_Icc.image_of_continuousOn
      (hcont.mono (Icc_subset_Icc le_rfl hτ.2.le))).isClosed)
    rintro _ ⟨t, rfl⟩
    refine ⟨2 * (Real.exp t / (1 + Real.exp t)) / (1 + δ) - 1,
      ⟨(hinvmem ⟨(hu01 t).1.le, by linarith [(hu01 t).2]⟩).1, ?_⟩, ?_⟩
    · simp only [τ]
      gcongr
      exact (hu01 t).2.le
    · show G (ℓ _) = c t
      rw [hℓinv, hGc (hu01 t)]
      congr 1
      refine Real.exp_injective ?_
      rw [hLexp (hu01 t)]
      field_simp
      ring
  · rintro _ ⟨v, hv, rfl⟩
    show G (ℓ v) ∈ _
    rcases lt_or_ge (ℓ v) 1 with h | h
    · rcases (hℓmem hv).1.eq_or_lt with h0 | h0
      · exact Or.inl (Or.inl (by
          rw [← h0, (hGA le_rfl (hu01 T).1.le).2, show A 0 = 0 by simp [A], hep1]))
      · exact Or.inl (Or.inr ⟨L (ℓ v), (hGc ⟨h0, h⟩).symm⟩)
    · rw [hGB ((hu01 T').2.le.trans h)]
      exact Or.inr (hδB _ ⟨h, (hℓmem hv).2⟩).2.1
  · set m := min uT (1 / 2)
    have hm0 : 0 < m := lt_min (hu01 T).1 one_half_pos
    have hm1 : m ≤ uT := min_le_left _ _
    have hm2 : m < 1 := (min_le_right _ _).trans_lt one_half_lt_one
    refine ⟨ξ, fun v => Real.exp (-T) * (ℓ v / (1 - ℓ v)), 2 * m / (1 + δ) - 1, hξ, ⟨?_, ?_⟩, ?_,
      by simp [ℓ], ?_, ?_⟩
    · linarith [div_pos (mul_pos two_pos hm0) (by linarith : (0:ℝ) < 1 + δ)]
    · simp only [τ]
      gcongr
    all_goals
      have hℓle : ∀ v ≤ 2 * m / (1 + δ) - 1, ℓ v ≤ m := fun v hv => by
        rw [← hℓinv m]
        simp only [ℓ]
        gcongr
    · intro a ha b hb hab
      have h1 : ℓ a ≤ ℓ b := by
        simp only [ℓ]
        gcongr
      have h2 := hℓle b hb.2
      show Real.exp (-T) * _ ≤ Real.exp (-T) * _
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    · intro v hv
      have h0 : 0 < ℓ v := div_pos (mul_pos (by linarith) (by linarith [hv.1])) two_pos
      exact mul_pos (Real.exp_pos _) (div_pos h0 (by linarith [hℓle v hv.2]))
    · intro v hv
      obtain ⟨h1, h2⟩ := hGA (show 0 ≤ ℓ v from div_nonneg (mul_nonneg (by linarith)
        (by linarith [hv.1])) zero_le_two) ((hℓle v hv.2).trans hm1)
      show G (ℓ v) ∈ _ ∧ _
      rw [show γ v = G (ℓ v) from rfl, h2]
      exact ⟨ep.map_target h1, ep.right_inv h1⟩

end FloerAnalysis.SpinClass
