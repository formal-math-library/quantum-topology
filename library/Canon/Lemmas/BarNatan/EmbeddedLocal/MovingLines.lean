/-
Isotopies that keep a surface and move an arc which crosses it.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.AlongLine
import Canon.Lemmas.BarNatan.EmbeddedLocal.SameCore
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface
import Canon.Lemmas.Manifold.GermExtension

/-!
# Moving lines

Let a smooth family of embedded curves in space be given, each of which crosses a surface at every
common point and has its ends on it.  Then there is an isotopy which keeps the surface and carries
the first curve to the last one.  In the window along a curve of the family the curves near it are
nearly parallel to the axis, and a shear that keeps the planes carries the axis to them; the
interval of the parameters is connected.  So the sum along a line does not change when the line
moves in this way.

## Main definitions

* `RefinedNotions.EmbeddedLocal.AxisIsotopic Ω U f f' m m'`: an isotopy of `Ω` that keeps `U` carries
  the axis of the window `f` to that of `f'`.

## Main results

* `RefinedNotions.EmbeddedLocal.AlongOn.axisIsotopic`: windows along the first and the last curve.
* `RefinedNotions.EmbeddedLocal.AxisIsotopic.exists_window`: what is put in by the one window may be
  put in by a window with the axis of the other.
* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_of_family`: the sums along the first and the
  last curve agree.
-/

open Set Function Metric Topology Filter Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {f f' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}

/-- An increasing function that takes integer values at the integers only, and the ends of one
interval to the ends of the other, does not move the integers. -/
theorem eq_natCast_of_strictMonoOn {X : ℝ → ℝ} (hX : StrictMonoOn X (Icc 1 (m' + 1)))
    (hc : ContinuousOn X (Icc 1 (m' + 1))) (h1 : X 1 = 1) (h2 : X (m' + 1) = m + 1)
    (hZ : ∀ x ∈ Icc (1 : ℝ) (m' + 1),
      (∃ i : Fin (m + 1), X x = i + 1) ↔ ∃ i : Fin (m' + 1), x = i + 1) :
    m' = m ∧ ∀ i : ℕ, i ≤ m → X (i + 1) = i + 1 := by
  have key : ∀ i : ℕ, i ≤ m' → X (i + 1) = i + 1 := by
    intro i
    induction i with
    | zero => intro _; simpa using h1
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      have hm : ((i : ℝ) + 1) + 1 ≤ m' + 1 := by
        have : ((i + 1 : ℕ) : ℝ) ≤ m' := Nat.cast_le.2 hi
        push_cast at this
        linarith
      have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
      have hI1 : (i : ℝ) + 1 ∈ Icc (1 : ℝ) (m' + 1) := ⟨by linarith, by linarith⟩
      have hI2 : ((i : ℝ) + 1) + 1 ∈ Icc (1 : ℝ) (m' + 1) := ⟨by linarith, hm⟩
      obtain ⟨j, hj⟩ := (hZ _ hI2).2 ⟨⟨i + 1, by omega⟩, by push_cast; ring⟩
      have hlt := hX hI1 hI2 (by linarith)
      rw [hi', hj] at hlt
      have hij : i < (j : ℕ) := by exact_mod_cast (by linarith : (i : ℝ) < (j : ℕ))
      push_cast
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
      · rw [hj, ← h]
        push_cast
        ring
      · exfalso
        have h3 : ((i + 1 : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
        push_cast at h3
        obtain ⟨x, hx, hxX⟩ := intermediate_value_Ioo (by linarith : (i : ℝ) + 1 ≤ (i + 1) + 1)
          (hc.mono (Icc_subset_Icc hI1.1 hI2.2))
          (show ((i : ℝ) + 1) + 1 ∈ Ioo (X (i + 1)) (X ((i + 1) + 1)) by
            rw [hi', hj]
            constructor <;> linarith)
        have hjm := j.2
        obtain ⟨k, hk⟩ := (hZ x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
          ⟨⟨i + 1, by omega⟩, by rw [hxX]; push_cast; ring⟩
        have h4 : (i : ℝ) < (k : ℕ) := by linarith [hx.1]
        have h5 : ((k : ℕ) : ℝ) < (i + 1 : ℕ) := by push_cast; linarith [hx.2]
        have h6 := Nat.cast_lt.1 h4
        have h7 := Nat.cast_lt.1 h5
        omega
  have hmm : m' = m := by
    have := (key m' le_rfl).symm.trans h2
    exact_mod_cast (by linarith : (m' : ℝ) = m)
  exact ⟨hmm, fun i hi => key i (hmm ▸ hi)⟩

/-- An isotopy of space which keeps the planes `re z = 1, …, m + 1` and moves the axis between them
by a given displacement. -/
theorem exists_supportedFamily_axis {D : ℝ → ℂ × ℝ} {α β : ℝ} (hα : α < 1) (hβ : m + 1 < β)
    (hD : ContDiffOn ℝ ∞ D (Ioo α β)) (hd : ∀ x ∈ Ioo α β, 0 < 1 + (deriv D x).1.re)
    (h0 : ∀ i : ℕ, i ≤ m → (D (i + 1)).1.re = 0) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily univ Θ ∧
      (∀ t q, Θ t q ∈ planes (m + 1) ↔ q ∈ planes (m + 1)) ∧
      ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)), Θ 1 ((x : ℂ), 0) = ((x : ℂ), 0) + D x := by
  set W : Set (ℂ × ℝ) := {q | q.1.re ∈ Ioo α β} with hWdef
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have hW : IsOpen W := isOpen_Ioo.preimage hre
  set a : ℝ → ℂ × ℝ := fun x => ((x : ℂ), 0) with ha
  have hac : Continuous a := by fun_prop
  set K : Set (ℂ × ℝ) := a '' Icc (1 : ℝ) (m + 1) with hK
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hI : Icc (1 : ℝ) (m + 1) ⊆ Ioo α β := fun x hx => ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩
  have hKW : K ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hI hx
  let F : ℝ → ℂ × ℝ → ℂ × ℝ := fun s q => q + s • D q.1.re
  have hDd : ∀ x ∈ Ioo α β, HasDerivAt D (deriv D x) x := fun x hx =>
    ((hD.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hDr : ∀ x ∈ Ioo α β, HasDerivAt (fun y => (D y).1.re) (deriv D x).1.re x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := D x)).comp_hasDerivAt x (hDd x hx))
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x => x + s * (D x).1.re) (Ioo α β) := by
    intro s hs
    have h1 : ∀ x ∈ Ioo α β,
        HasDerivAt (fun x => x + s * (D x).1.re) (1 + s * (deriv D x).1.re) x := fun x hx =>
      (hasDerivAt_id x).add ((hDr x hx).const_mul s)
    refine strictMonoOn_of_deriv_pos (convex_Ioo α β)
      (fun x hx => (h1 x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(h1 x hx).deriv]
    have h2 := hd x hx
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [hs.2]
  have hFre : ∀ s q, (F s q).1.re = q.1.re + s * (D q.1.re).1.re := fun s q => by simp [F]
  obtain ⟨Θ, τ, hΘ, hΘs, -, -, hτ1, -, hΘK⟩ := exists_supportedFamily_extending
    (K := K) (W := W) (O := univ) (V := ∅) (f := F) (isCompact_Icc.image hac) hW hKW
    (by
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℂ × ℝ) => D p.2.1.re) (univ ×ˢ W) :=
        hD.comp (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
          fun p hp => hp.2
      exact contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul h1))
    (fun y _ => by simp [F]) isOpen_univ isOpen_empty (fun _ y hy => hy.1.elim)
    (by
      rintro s hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      have h1 := congrArg (fun q : ℂ × ℝ => q.1.re) h
      simp only [hFre] at h1
      exact congrArg a ((hmono s hs).injOn (hI hx) (hI hy) h1))
    (by
      intro s hs q hq
      have hq' := hKW hq
      have h1 : HasFDerivAt (F s) (ContinuousLinearMap.id ℝ (ℂ × ℝ) + s •
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv D q.1.re)).comp
            (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))) q := by
        refine (hasFDerivAt_id q).add (HasFDerivAt.const_smul ?_ s)
        exact (hDd _ hq').hasFDerivAt.comp q
          (Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_fst)
      rw [h1.fderiv]
      set L := ContinuousLinearMap.id ℝ (ℂ × ℝ) + s •
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv D q.1.re)).comp
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) with hL
      have hLv : ∀ v, L v = v + s • v.1.re • deriv D q.1.re := fun v => by simp [hL]
      have h2 : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
        rw [hLv] at hv
        have h3 := congrArg (fun q : ℂ × ℝ => q.1.re) hv
        simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.real_smul,
          Complex.re_ofReal_mul, Prod.fst_zero, Complex.zero_re] at h3
        have h4 := hd _ hq'
        have h5 : 0 < 1 + s * (deriv D q.1.re).1.re := by
          rcases hs.1.eq_or_lt with h | h
          · rw [← h]; norm_num
          · nlinarith [hs.2]
        have h6 : v.1.re = 0 := by
          have : v.1.re * (1 + s * (deriv D q.1.re).1.re) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right h5.ne'
        simpa [h6] using hv
      exact ⟨h2, LinearMap.injective_iff_surjective.1
        (show Injective (L : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) from h2)⟩)
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, hΘ, fun t q => ?_, ?_⟩
  · have key : ∀ i : ℕ, i ≤ m → ((Θ t q).1.re = i + 1 ↔ q.1.re = i + 1) := fun i hi => by
      have hi' : (i : ℝ) + 1 ∈ Icc (1 : ℝ) (m + 1) :=
        ⟨by linarith [i.cast_nonneg (α := ℝ)], by linarith [Nat.cast_le (α := ℝ).2 hi]⟩
      have h1 := hΘs (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (i + 1) (1, 0) (by simp)
        ?_ (fun r hr y hy => ?_) t q
      · have h2 := congrArg (fun x => x = 0) h1
        simpa [sign_eq_zero_iff, sub_eq_zero] using h2
      · have h3 : ‖Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]
            exact (Complex.abs_re_le_norm v.1).trans (norm_fst_le v)
        simpa [Prod.norm_def] using h3
      · change (F r y).1.re = i + 1 ↔ y.1.re = i + 1
        rw [hFre]
        have h3 : (i : ℝ) + 1 + r * (D (i + 1)).1.re = i + 1 := by rw [h0 i hi]; ring
        conv_lhs => rw [← h3]
        exact ((hmono r hr).injOn.eq_iff hy (hI hi'))
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (key i (by omega)).1 hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (key i (by omega)).2 hi⟩
  · rw [hK] at hΘK
    filter_upwards [(hac.tendsto_nhdsSet (mapsTo_image a _)).eventually hΘK] with x hx
    rw [hx 1, hτ1]
    simp [F, a]

/-- A window whose axis runs in another window nearly along the axis there is, up to an isotopy that
keeps the surface, that window. -/
theorem exists_supportedFamily_of_near (hf : IsWindow Ω f) (hf' : IsWindow Ω f')
    (hU : f ⁻¹' U = planes (m + 1)) (hU' : f' ⁻¹' U = planes (m' + 1)) {g : ℂ × ℝ → ℂ × ℝ}
    (hg : ContDiffOn ℝ ∞ g (range f)) (hgf : ∀ q, g (f q) = q)
    (hr : ∀ x ∈ Icc (1 : ℝ) (m' + 1), f' ((x : ℂ), 0) ∈ range f)
    (hd : ∀ x ∈ Icc (1 : ℝ) (m' + 1), 0 < (deriv (fun x : ℝ => g (f' ((x : ℂ), 0))) x).1.re)
    (h1 : (g (f' (1, 0))).1.re = 1) (h2 : (g (f' ((m' + 1 : ℝ), 0))).1.re = m + 1) :
    m' = m ∧ ∃ R : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily Ω R ∧ (∀ t p, R t p ∈ U ↔ p ∈ U) ∧
      ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)), R 1 (f ((x : ℂ), 0)) = f' ((x : ℂ), 0) := by
  have hro : IsOpen (range f) := hf.isOpenEmbedding.isOpen_range
  have hfg : ∀ p ∈ range f, f (g p) = p := by
    rintro _ ⟨q, rfl⟩
    rw [hgf]
  set V : ℝ → ℂ × ℝ := fun x => g (f' ((x : ℂ), 0)) with hV
  set N : Set ℝ := {x | f' ((x : ℂ), 0) ∈ range f} with hN
  have ha : ContDiff ℝ ∞ fun x : ℝ => f' ((x : ℂ), 0) :=
    hf'.contDiff.comp (Complex.ofRealCLM.contDiff.prodMk contDiff_const)
  have hNo : IsOpen N := hro.preimage ha.continuous
  have hVs : ContDiffOn ℝ ∞ V N := hg.comp ha.contDiffOn fun x hx => hx
  have hVd : ∀ x ∈ N, HasDerivAt V (deriv V x) x := fun x hx =>
    ((hVs.contDiffAt (hNo.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hXd : ∀ x ∈ N, HasDerivAt (fun y => (V y).1.re) (deriv V x).1.re x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := V x)).comp_hasDerivAt x (hVd x hx))
  have hm' : (0 : ℝ) ≤ m' := m'.cast_nonneg
  -- the ends may be prolonged
  have hnear : ∀ x ∈ Icc (1 : ℝ) (m' + 1), ∀ᶠ y in 𝓝 x, y ∈ N ∧ 0 < (deriv V y).1.re := by
    intro x hx
    refine (hNo.eventually_mem (hr x hx)).and ?_
    have h3 : ContinuousAt (deriv V) x :=
      (hVs.continuousOn_deriv_of_isOpen hNo (by simp)).continuousAt (hNo.mem_nhds (hr x hx))
    exact (Complex.continuous_re.continuousAt.comp
      (continuousAt_fst.comp h3)).eventually_const_lt (hd x hx)
  obtain ⟨α, hα, hαN⟩ := exists_Ioc_subset_of_mem_nhds (hnear 1 ⟨le_rfl, by linarith⟩)
    (exists_lt 1)
  obtain ⟨β, hβ, hβN⟩ := exists_Ico_subset_of_mem_nhds (hnear (m' + 1) ⟨by linarith, le_rfl⟩)
    (exists_gt _)
  have hI : ∀ x ∈ Ioo α β, x ∈ N ∧ 0 < (deriv V x).1.re := fun x hx => by
    rcases le_total x 1 with h | h
    · exact hαN ⟨hx.1, h⟩
    rcases le_total x (m' + 1) with h' | h'
    · exact (hnear x ⟨h, h'⟩).self_of_nhds
    · exact hβN ⟨h', hx.2⟩
  have hII : Icc (1 : ℝ) (m' + 1) ⊆ Ioo α β := fun x hx => ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩
  have hmono : StrictMonoOn (fun x => (V x).1.re) (Ioo α β) :=
    strictMonoOn_of_deriv_pos (convex_Ioo α β)
      (fun x hx => (hXd x (hI x hx).1).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hXd x (hI x hx).1).deriv]
        exact (hI x hx).2
  obtain ⟨rfl, hj⟩ := eq_natCast_of_strictMonoOn (m := m) (hmono.mono hII)
    (fun x hx => (hXd x (hI x (hII hx)).1).continuousAt.continuousWithinAt)
    (by simpa [hV] using h1) (by simpa [hV] using h2) fun x hx => by
      have h3 : V x ∈ planes (m + 1) ↔ ((x : ℂ), (0 : ℝ)) ∈ planes (m' + 1) := by
        rw [← hU, ← hU', mem_preimage, mem_preimage, hfg _ (hr x hx)]
      simpa [planes] using h3
  obtain ⟨Θ, hΘ, hΘp, hΘa⟩ := exists_supportedFamily_axis (m := m')
    (D := fun x => V x - ((x : ℂ), 0)) hα hβ
    ((hVs.mono fun x hx => (hI x hx).1).sub
      (Complex.ofRealCLM.contDiff.prodMk contDiff_const).contDiffOn)
    (fun x hx => by
      have h3 : HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) (1, 0) x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ))
      have h4 : deriv (fun x : ℝ => V x - ((x : ℂ), (0 : ℝ))) x = deriv V x - (1, 0) :=
        ((hVd x (hI x hx).1).sub h3).deriv
      rw [h4]
      simpa using (hI x hx).2)
    (fun i hi => by
      have := hj i hi
      simp only [Prod.fst_sub, Complex.sub_re]
      push_cast
      simpa [sub_eq_zero] using this)
  obtain ⟨R, hR, hRf⟩ := hΘ.exists_conj isOpen_univ hf.contDiff.contDiffOn hf.injective.injOn
    fun x _ => hf.bijective_fderiv x
  rw [image_univ] at hR
  refine ⟨rfl, R, hR.mono hf.range_subset, fun t p => ?_, ?_⟩
  · by_cases hp : p ∈ range f
    · obtain ⟨q, rfl⟩ := hp
      rw [hRf t q (mem_univ q)]
      have := hΘp t q
      rwa [← hU] at this
    · rw [hR.eq_of_notMem t hp]
  · filter_upwards [hΘa, hNo.mem_nhdsSet.2 fun x hx => hr x hx] with x hx hxN
    rw [hRf 1 _ (mem_univ _), hx, add_sub_cancel, hfg _ hxN]

variable {a b : ℝ} {F : ℂ × ℝ → ℂ × ℝ}

/-- An embedded curve lies on the axis of a window along it. -/
theorem AlongOn.exists_eq_axis {γ : ℝ → ℂ × ℝ} (h : AlongOn Ω U γ a b F m)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    ∃ ξ : ℝ → ℝ, MonotoneOn ξ (Icc a b) ∧ (a ≤ b → ξ a = 1 ∧ ξ b = m + 1) ∧
      ∀ t ∈ Icc a b, γ t = F ((ξ t : ℂ), 0) := by
  obtain ⟨φ, hφ, h1, hm, hF⟩ := h.exists_param
  have hF' : ∀ x ∈ Icc (1 : ℝ) (m + 1), F ((x : ℂ), (0 : ℝ)) = γ (φ x) := fun x hx =>
    hF.self_of_nhdsSet x hx
  have hφI : ∀ x ∈ Icc (1 : ℝ) (m + 1), φ x ∈ Icc a b := fun x hx =>
    ⟨h1 ▸ hφ.monotone hx.1, hm ▸ hφ.monotone hx.2⟩
  have he : IsClosedEmbedding fun t : Icc a b => γ t :=
    (continuousOn_iff_continuous_domRestrict.1 hγ).isClosedEmbedding (injOn_iff_injective.1 hinj)
  have hφc : ContinuousOn φ (Icc 1 (m + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun x : Icc (1 : ℝ) (m + 1) => (⟨φ x, hφI x x.2⟩ : Icc a b) := by
      refine he.isInducing.continuous_iff.2 ?_
      have h3 : Continuous fun x : Icc (1 : ℝ) (m + 1) => F (((x : ℝ) : ℂ), (0 : ℝ)) :=
        h.isWindow.contDiff.continuous.comp (by fun_prop)
      exact h3.congr fun x => hF' x x.2
    exact continuous_subtype_val.comp h2
  have hs : ∀ t ∈ Icc a b, ∃ x ∈ Icc (1 : ℝ) (m + 1), φ x = t := fun t ht => by
    have := intermediate_value_Icc (by linarith [m.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ m + 1) hφc
    rw [h1, hm] at this
    exact this ht
  choose! ξ hξ hφξ using hs
  refine ⟨ξ, fun t ht t' ht' htt => hφ.le_iff_le.1 ?_,
    fun hab => ⟨hφ.injective ?_, hφ.injective ?_⟩, fun t ht => ?_⟩
  · rwa [hφξ t ht, hφξ t' ht']
  · rw [h1, hφξ a ⟨le_rfl, hab⟩]
  · rw [hm, hφξ b ⟨hab, le_rfl⟩]
  · rw [hF' _ (hξ t ht), hφξ t ht]

/-- If a curve is run through in the direction of a curve that advances, then it advances. -/
theorem re_deriv_pos_of_comp {G V : ℝ → ℂ × ℝ} {w : ℝ → ℂ × ℝ} {v : ℂ × ℝ} {φ : ℝ → ℝ} {c d x : ℝ}
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (w t) t) (hw : ContinuousOn w (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < (w t).1.re) (hφ : MonotoneOn φ (Icc c d))
    (hφI : MapsTo φ (Icc c d) (Icc a b)) (hV : ∀ y ∈ Icc c d, V y = G (φ y)) (hcd : c < d)
    (hx : x ∈ Icc c d) (hVd : HasDerivAt V v x) (hv : v ≠ 0) : 0 < v.1.re := by
  have hwr : ContinuousOn (fun t => (w t).1.re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn (continuous_fst.comp_continuousOn hw)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hw.norm.div hwr fun t ht => (hpos t ht).ne')
  have hC' : ∀ t ∈ Icc a b, ‖w t‖ ≤ C * (w t).1.re := fun t ht => by
    have h1 : ‖w t‖ / (w t).1.re ≤ C := (le_abs_self _).trans (hC t ht)
    rwa [div_le_iff₀ (hpos t ht)] at h1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (hφI hx))
  obtain ⟨l, hl, hlv⟩ := exists_dual_vector'' ℝ v
  -- this combination of the coordinates grows along the first curve, so along the second one
  let r : ℂ × ℝ →L[ℝ] ℝ := C • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) - l
  have hr : ∀ q, r q = C * q.1.re - l q := fun q => by simp [r]
  have hmono : MonotoneOn (fun t => r (G t)) (Icc a b) := by
    have h1 : ∀ t ∈ Icc a b, HasDerivAt (fun t => r (G t)) (r (w t)) t := fun t ht =>
      r.hasFDerivAt.comp_hasDerivAt t (hG t ht)
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(h1 t (interior_subset ht)).deriv, hr, sub_nonneg]
    calc l (w t) ≤ ‖l (w t)‖ := le_abs_self _
      _ ≤ 1 * ‖w t‖ := l.le_of_opNorm_le hl _
      _ ≤ C * (w t).1.re := by rw [one_mul]; exact hC' t (interior_subset ht)
  have hmono' : MonotoneOn (fun y => r (V y)) (Icc c d) := fun y hy z hz hyz => by
    simp only [hV y hy, hV z hz]
    exact hmono (hφI hy) (hφI hz) (hφ hy hz hyz)
  have h2 : 0 ≤ r v := by
    have h3 : HasDerivWithinAt (fun y => r (V y)) (r v) (Icc c d) x :=
      (r.hasFDerivAt.comp_hasDerivAt x hVd).hasDerivWithinAt
    rw [← h3.derivWithin (uniqueDiffOn_Icc hcd x hx)]
    exact hmono'.derivWithin_nonneg
  rw [hr, hlv, sub_nonneg] at h2
  have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv
  by_contra h4
  have h5 : C * v.1.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0 (not_lt.1 h4)
  exact absurd (h3.trans_le (by simpa using h2)) h5.not_gt

/-- The windows `f` and `f'` see the same planes, and an isotopy that keeps the surface carries the
axis of the one to that of the other. -/
def AxisIsotopic (Ω U : Set (ℂ × ℝ)) (f f' : ℂ × ℝ → ℂ × ℝ) (m m' : ℕ) : Prop :=
  m' = m ∧ ∃ R : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily Ω R ∧ (∀ t p, R t p ∈ U ↔ p ∈ U) ∧
    ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)), R 1 (f ((x : ℂ), 0)) = f' ((x : ℂ), 0)

/-- Windows along curves that differ little see the same planes. -/
theorem AlongOn.eventually_axisIsotopic {γ : ℝ → ℝ → ℂ × ℝ} {s₀ : ℝ}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) (hab : a < b) (hinj : InjOn (γ s₀) (Icc a b))
    (h0 : ∀ t ∈ Icc a b, deriv (γ s₀) t ≠ 0) (h : AlongOn Ω U (γ s₀) a b f m) :
    ∀ᶠ s in 𝓝 s₀, ∀ f' m', AlongOn Ω U (γ s) a b f' m' → AxisIsotopic Ω U f f' m m' := by
  obtain ⟨hro, g, hg, hgf, hgd⟩ := h.isWindow.exists_inverse
  set Γ : ℝ × ℝ → ℂ × ℝ := fun p => γ p.1 p.2 with hΓ
  have hΓc : Continuous Γ := hγ.continuous
  have hγs : ∀ s, Continuous (γ s) := fun s => hΓc.comp (Continuous.prodMk_right s)
  have hγd : ∀ s t, HasDerivAt (γ s) (fderiv ℝ Γ (s, t) (0, 1)) t := fun s t =>
    (hγ.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hgF : ∀ p ∈ range f, HasFDerivAt g (fderiv ℝ g p) p := fun p hp =>
    ((hg.contDiffAt (hro.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hgi : ∀ p ∈ range f, Injective (fderiv ℝ g p) := fun p hp =>
    LinearMap.injective_iff_surjective.2 (show Surjective (fderiv ℝ g p : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) from
      hgd p hp)
  -- the velocity in the window
  set w : ℝ × ℝ → ℂ × ℝ := fun p => fderiv ℝ g (Γ p) (fderiv ℝ Γ p (0, 1)) with hw
  have hwd : ∀ s t, γ s t ∈ range f → HasDerivAt (fun t => g (γ s t)) (w (s, t)) t := fun s t hst =>
    (hgF _ hst).comp_hasDerivAt t (hγd s t)
  have hwc : ∀ p, Γ p ∈ range f → ContinuousAt w p := fun p hp => by
    have h1 : ContinuousAt (fun p => fderiv ℝ g (Γ p)) p :=
      ((hg.continuousOn_fderiv_of_isOpen hro (by simp)).continuousAt (hro.mem_nhds hp)).comp
        hΓc.continuousAt
    exact h1.clm_apply ((hγ.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const)
  obtain ⟨ξ, hξ, hξe, hξγ⟩ := h.exists_eq_axis (hγs s₀).continuousOn hinj
  obtain ⟨hξa, hξb⟩ := hξe hab.le
  have hr0 : ∀ t ∈ Icc a b, γ s₀ t ∈ range f := fun t ht => (hξγ t ht).symm ▸ mem_range_self _
  have hg0 : ∀ t ∈ Icc a b, g (γ s₀ t) = ((ξ t : ℂ), 0) := fun t ht => by rw [hξγ t ht, hgf]
  have hpos : ∀ t ∈ Icc a b, 0 < (w (s₀, t)).1.re := fun t ht => by
    have hu := uniqueDiffOn_Icc hab t ht
    have h1 := (hwd s₀ t (hr0 t ht)).hasDerivWithinAt (s := Icc a b)
    have hcomp : ∀ l : ℂ × ℝ →L[ℝ] ℝ,
        HasDerivWithinAt (fun t => l (g (γ s₀ t))) (l (w (s₀, t))) (Icc a b) t := fun l =>
      l.hasFDerivAt.comp_hasDerivWithinAt t h1
    have h2 : (w (s₀, t)).1.im = 0 := by
      refine hu.eq_deriv _ (hcomp (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))
        ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr (fun y hy => ?_) ?_)
      · simp [hg0 y hy]
      · simp [hg0 t ht]
    have h3 : (w (s₀, t)).2 = 0 := by
      refine hu.eq_deriv _ (hcomp (ContinuousLinearMap.snd ℝ ℂ ℝ))
        ((hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr (fun y hy => ?_) ?_)
      · simp [hg0 y hy]
      · simp [hg0 t ht]
    have h4 : 0 ≤ (w (s₀, t)).1.re := by
      have h5 := hcomp (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
      refine (h5.derivWithin hu).symm.trans_ge ?_
      refine MonotoneOn.derivWithin_nonneg fun y hy z hz hyz => ?_
      simpa [hg0 y hy, hg0 z hz] using hξ hy hz hyz
    refine h4.lt_of_ne fun h5 => h0 t ht ?_
    rw [(hγd s₀ t).deriv]
    refine (map_eq_zero_iff _ (hgi _ (hr0 t ht))).1 ?_
    exact Prod.ext (Complex.ext h5.symm h2) h3
  -- the same for the curves near this one
  have hnear : ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Icc a b, γ s t ∈ range f ∧ 0 < (w (s, t)).1.re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun s t => γ s t ∈ range f ∧ 0 < (w (s, t)).1.re) fun t ht => ?_
    refine (hΓc.continuousAt.eventually_mem (hro.mem_nhds (hr0 t ht))).and ?_
    exact (Complex.continuous_re.continuousAt.comp (continuousAt_fst.comp
      (hwc (s₀, t) (hr0 t ht)))).eventually_const_lt (hpos t ht)
  have hend : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝 s₀, |(g (γ s t)).1.re - ξ t| < 1 / 2 := fun t ht => by
    have h1 : ContinuousAt (fun s => |(g (γ s t)).1.re - ξ t|) s₀ := by
      have h2 : ContinuousAt (fun s => g (γ s t)) s₀ :=
        (hg.continuousOn.continuousAt (hro.mem_nhds (hr0 t ht))).comp
          (f := fun s => γ s t) (hΓc.comp (Continuous.prodMk_left t)).continuousAt
      exact ((Complex.continuous_re.continuousAt.comp (continuousAt_fst.comp h2)).sub
        continuousAt_const).abs
    refine h1.eventually_lt continuousAt_const ?_
    simp [hg0 t ht]
  filter_upwards [hnear, hend a ⟨le_rfl, hab.le⟩, hend b ⟨hab.le, le_rfl⟩]
    with s hs hsa hsb f' m' h'
  obtain ⟨φ, hφ, h1, hm, hF⟩ := h'.exists_param
  have hF' : ∀ x ∈ Icc (1 : ℝ) (m' + 1), f' ((x : ℂ), (0 : ℝ)) = γ s (φ x) := fun x hx =>
    hF.self_of_nhdsSet x hx
  have hφI : MapsTo φ (Icc (1 : ℝ) (m' + 1)) (Icc a b) := fun x hx =>
    ⟨h1 ▸ hφ.monotone hx.1, hm ▸ hφ.monotone hx.2⟩
  have hm0 : (0 : ℝ) ≤ m' := m'.cast_nonneg
  have h11 : (1 : ℝ) < m' + 1 := by
    refine (le_add_of_nonneg_left hm0).lt_of_ne fun h2 => hab.ne ?_
    rw [← h1, ← hm, ← h2]
  have hI1 : (1 : ℝ) ∈ Icc (1 : ℝ) (m' + 1) := ⟨le_rfl, h11.le⟩
  have hIm : (m' + 1 : ℝ) ∈ Icc (1 : ℝ) (m' + 1) := ⟨h11.le, le_rfl⟩
  have hplane : ∀ p ∈ range f, p ∈ U → ∃ i : Fin (m + 1), (g p).1.re = i + 1 := by
    rintro _ ⟨q, rfl⟩ hq
    rw [hgf]
    have : q ∈ f ⁻¹' U := hq
    rwa [h.preimage_eq] at this
  obtain ⟨haU, hbU⟩ := h'.apply_mem
  refine exists_supportedFamily_of_near h.isWindow h'.isWindow h.preimage_eq h'.preimage_eq hg hgf
    (fun x hx => ?_) (fun x hx => ?_) ?_ ?_
  · rw [hF' x hx]
    exact (hs _ (hφI hx)).1
  · have hx' : f' ((x : ℂ), (0 : ℝ)) ∈ range f := by
      rw [hF' x hx]
      exact (hs _ (hφI hx)).1
    have h2 : HasDerivAt (fun x : ℝ => f' ((x : ℂ), (0 : ℝ))) (fderiv ℝ f' ((x : ℂ), 0) (1, 0)) x :=
      (h'.isWindow.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
        ((Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ)))
    have h3 := (hgF _ hx').comp_hasDerivAt x h2
    rw [show deriv (fun x : ℝ => g (f' ((x : ℂ), (0 : ℝ)))) x = _ from h3.deriv]
    refine re_deriv_pos_of_comp (G := fun t => g (γ s t)) (w := fun t => w (s, t))
      (fun t ht => hwd s t (hs t ht).1)
      (fun t ht => ((hwc (s, t) (hs t ht).1).comp
        (Continuous.prodMk_right s).continuousAt).continuousWithinAt)
      (fun t ht => (hs t ht).2) (hφ.monotone.monotoneOn _) hφI
      (fun y hy => congrArg g (hF' y hy)) h11 hx h3 fun h4 => ?_
    have h5 := (map_eq_zero_iff _ (hgi _ hx')).1 h4
    have h6 := (map_eq_zero_iff _ (h'.isWindow.bijective_fderiv _).1).1 h5
    simpa using congrArg Prod.fst h6
  · have h2 := hF' 1 hI1
    rw [h1, Complex.ofReal_one] at h2
    rw [h2]
    obtain ⟨i, hi⟩ := hplane _ (hs a ⟨le_rfl, hab.le⟩).1 haU
    rw [hi, hξa, add_sub_cancel_right, abs_of_nonneg (i : ℕ).cast_nonneg] at hsa
    have h3 : (i : ℕ) < 1 := by exact_mod_cast hsa.trans (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hi, Nat.lt_one_iff.1 h3]
    simp
  · have h2 := hF' (m' + 1) hIm
    rw [hm] at h2
    rw [h2]
    obtain ⟨i, hi⟩ := hplane _ (hs b ⟨hab.le, le_rfl⟩).1 hbU
    rw [hi, hξb, add_sub_add_right_eq_sub] at hsb
    have h3 : (i : ℕ) = m := by
      have h4 := abs_lt.1 hsb
      have h5 : (m : ℝ) < (i : ℕ) + 1 := by linarith
      have h6 : ((i : ℕ) : ℝ) < m + 1 := by linarith
      have h7 : m < (i : ℕ) + 1 := by exact_mod_cast h5
      have h8 : (i : ℕ) < m + 1 := i.2
      omega
    rw [hi, h3]

theorem AxisIsotopic.symm (h : AxisIsotopic Ω U f f' m m') : AxisIsotopic Ω U f' f m' m := by
  obtain ⟨rfl, R, hR, hU, hx⟩ := h
  obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
  refine ⟨rfl, R', hR', fun t p => ?_, ?_⟩
  · rw [← hU t, (hinv t p).2]
  · filter_upwards [hx] with x hx
    rw [← hx, (hinv 1 _).1]

theorem AxisIsotopic.trans {f'' : ℂ × ℝ → ℂ × ℝ} {m'' : ℕ} (h : AxisIsotopic Ω U f f' m m')
    (h' : AxisIsotopic Ω U f' f'' m' m'') : AxisIsotopic Ω U f f'' m m'' := by
  obtain ⟨rfl, R, hR, hU, hx⟩ := h
  obtain ⟨rfl, R', hR', hU', hx'⟩ := h'
  refine ⟨rfl, _, hR'.comp hR, fun t p => (hU' t _).trans (hU t p), ?_⟩
  filter_upwards [hx, hx'] with x hx hx'
  rw [hx, hx']

/-- **Moving lines.**  Let a family of embedded curves be given each of which has a window along it.
Then an isotopy that keeps the surface carries the axis of any window along the first curve to the
axis of any window along the last one. -/
theorem AlongOn.axisIsotopic {γ : ℝ → ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (hab : a < b) (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (γ s) (Icc a b))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, deriv (γ s) t ≠ 0)
    (hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ F m, AlongOn Ω U (γ s) a b F m)
    (h : AlongOn Ω U (γ 0) a b f m) (h' : AlongOn Ω U (γ 1) a b f' m') :
    AxisIsotopic Ω U f f' m m' := by
  let P : ℝ → ℝ → Prop := fun s s' => ∀ F m F' m', AlongOn Ω U (γ s) a b F m →
    AlongOn Ω U (γ s') a b F' m' → AxisIsotopic Ω U F F' m m'
  refine isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1) P (fun s hs => ?_)
    (fun x y z _ hy _ hxy hyz F m F' m' hF hF' => ?_)
    (fun x y _ _ hxy F m F' m' hF hF' => (hxy F' m' F m hF' hF).symm)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ f m f' m' h h'
  · obtain ⟨F₀, m₀, hF₀⟩ := hex s hs
    have h1 := hF₀.eventually_axisIsotopic hγ hab (hinj s hs) (h0 s hs)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y hy F m F' m' hF hF'
    exact (h1.self_of_nhds F m hF).symm.trans (hy F' m' hF')
  · obtain ⟨G, n, hG⟩ := hex y hy
    exact (hxy F m G n hF hG).trans (hyz G n F' m' hG hF')

/-- The window may be replaced by one with the other axis, which puts in the same sets up to
isotopy. -/
theorem AxisIsotopic.exists_window (h : AxisIsotopic Ω U f f' m m') (hf : IsWindow Ω f) :
    ∃ f₁, IsWindow Ω f₁ ∧ f₁ ⁻¹' U = f ⁻¹' U ∧
      (∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)), f₁ ((x : ℂ), 0) = f' ((x : ℂ), 0)) ∧
      ∀ M, IsotopicIn Ω (implant f U M) (implant f₁ U M) := by
  obtain ⟨-, R, hR, hU, hx⟩ := h
  refine ⟨R 1 ∘ f, ⟨(hR.contDiff 1).comp hf.contDiff, (hR.bijective 1).1.comp hf.injective,
    fun q => ?_, ?_⟩, Set.ext fun q => hU 1 (f q), hx, fun M => ⟨R, hR, fun p => ?_⟩⟩
  · rw [fderiv_comp q ((hR.contDiff 1).differentiable (by simp) _)
      (hf.contDiff.differentiable (by simp) _), ContinuousLinearMap.coe_comp]
    exact (hR.bijective_fderiv 1 _).comp (hf.bijective_fderiv q)
  · rintro _ ⟨q, rfl⟩
    exact (hR.mem_iff 1 _).2 (hf.range_subset ⟨q, rfl⟩)
  · by_cases hp : p ∈ range f
    · obtain ⟨q, rfl⟩ := hp
      rw [mem_implant hf.injective]
      exact mem_implant (e := R 1 ∘ f) ((hR.bijective 1).1.comp hf.injective)
    · rw [mem_implant_of_notMem hp, mem_implant_of_notMem, hU]
      rintro ⟨q, hq⟩
      exact hp ⟨q, (hR.bijective 1).1 hq⟩

/-- Windows whose axes are carried to each other by an isotopy that keeps the surface give the same
sum along the line. -/
theorem TubeTheory.lineSum_eq_of_axisIsotopic {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)
    (hU : L.IsSurface U) (hf : IsWindow Ω f) (hf' : IsWindow Ω f') (h : f ⁻¹' U = planes (m + 1))
    (h' : f' ⁻¹' U = planes (m' + 1)) (hA : AxisIsotopic Ω U f f' m m') :
    L.lineSum f U m = L.lineSum f' U m' := by
  obtain ⟨f₁, hf₁, hf₁U, hx, himp⟩ := hA.exists_window hf
  obtain ⟨rfl, -⟩ := hA
  rw [h] at hf₁U
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have him : (i : ℝ) + 1 ≤ m' := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hx' := hx.filter_mono (nhdsSet_mono (Icc_subset_Icc (by linarith : (1 : ℝ) ≤ i + 1)
    (by linarith : (i : ℝ) + 2 ≤ m' + 1)))
  have h1 := hx'.self_of_nhdsSet (i + 1) ⟨le_rfl, by linarith⟩
  have h2 := hx'.self_of_nhdsSet (i + 2) ⟨by linarith, le_rfl⟩
  push_cast at h1 h2
  congr 1
  · exact L.cls_eq_of_isotopicIn (L.isSurface_implant_tubedPlanes hU hf h (by omega))
      (L.isSurface_implant_tubedPlanes hU hf' h' (by omega))
      ((himp _).trans (isotopicIn_implant_tubedPlanes hf₁ hf' hf₁U h' hi hi
        (hx'.mono fun x h => ⟨x, h⟩) h1 h2))
  · refine L.cls_eq_of_isotopicIn (L.isSurface_implant_handledPlanes hU hf h (by omega))
      (L.isSurface_implant_handledPlanes hU hf' h' (by omega)) ((himp _).trans ?_)
    obtain ⟨e, he, he0, heU, hee⟩ := exists_planeWindow_handledPlanes hf₁ hf₁U
      (show i < m' + 1 by omega)
    obtain ⟨e', he', he0', heU', hee'⟩ := exists_planeWindow_handledPlanes hf' h'
      (show i < m' + 1 by omega)
    rw [← hee, ← hee']
    refine isotopicIn_implant_handle L.isOpen (L.isSurfaceAt hU) he he' heU heU' ?_
    rw [he0', ← h1, ← he0]
    exact mem_connectedComponentIn ⟨(heU 0).2 rfl, he.range_subset ⟨0, rfl⟩⟩

/-- **Moving a line.**  Let a smooth family of embedded curves be given, each of which has a window
along it.  Then the sums along the first and the last curve agree. -/
theorem TubeTheory.lineSum_eq_of_family {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)
    (hU : L.IsSurface U) {γ : ℝ → ℝ → ℂ × ℝ} (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    {a b : ℝ} (hab : a < b) (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (γ s) (Icc a b))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, deriv (γ s) t ≠ 0)
    (hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ F m, AlongOn Ω U (γ s) a b F m)
    (h : AlongOn Ω U (γ 0) a b f m) (h' : AlongOn Ω U (γ 1) a b f' m') :
    L.lineSum f U m = L.lineSum f' U m' :=
  L.lineSum_eq_of_axisIsotopic hU h.isWindow h'.isWindow h.preimage_eq h'.preimage_eq
    (AlongOn.axisIsotopic hγ hab hinj h0 hex h h')

end RefinedNotions.EmbeddedLocal
