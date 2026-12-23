/-
Windows along transverse lines, and the line sum of a part of a line.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineGraph
import Canon.Lemmas.BarNatan.EmbeddedLocal.LinePart

/-!
# Windows along lines

A curve that crosses a surface at each common point has windows in which it is the axis and the
surface consists of parallel planes.  A crossing cuts such a window, and its line sum, into two.

## Main definitions

* `RefinedNotions.EmbeddedLocal.AlongOn Ω U γ a b F m`: the window `F` of `Ω` along the curve `γ`
  between the times `a` and `b`, with `m + 1` planes.

## Main results

* `RefinedNotions.EmbeddedLocal.IsLine.exists_alongOn`: lines have windows along them.
* `RefinedNotions.EmbeddedLocal.exists_alongOn_of_deriv_pos`: the same for curves with any speed.
* `RefinedNotions.EmbeddedLocal.AlongOn.exists_lineSum_eq_add`: the line sum is the sum over two parts
  of the curve.
-/

open Set Function Filter Topology FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The window `F` of `Ω` runs along the curve `γ` from a point of the surface `U`, at the time `a`,
to another one, at the time `b`: the surface consists of the planes `re z = 1, …, m + 1`, and the
axis is the curve, from the first plane to the last one and a little beyond. -/
structure AlongOn (Ω U : Set (ℂ × ℝ)) (γ : ℝ → ℂ × ℝ) (a b : ℝ) (F : ℂ × ℝ → ℂ × ℝ) (m : ℕ) :
    Prop where
  isWindow : IsWindow Ω F
  preimage_eq : F ⁻¹' U = planes (m + 1)
  exists_param : ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ 1 = a ∧ φ (m + 1) = b ∧
    ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)), F ((x : ℂ), (0 : ℝ)) = γ (φ x)

variable {Ω U : Set (ℂ × ℝ)} {l : ℂ × ℝ →L[ℝ] ℝ} {a b t : ℝ} {p q : ℂ × ℝ} {γ : ℝ → ℂ × ℝ}
  {F : ℂ × ℝ → ℂ × ℝ} {m : ℕ}

/-- A line between two points of the surface has a window along it. -/
theorem IsLine.exists_alongOn (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) (hab : a ≤ b)
    (h : IsLine U Ω l a b p q γ) (hp : p ∈ U) (hq : q ∈ U) : ∃ F m, AlongOn Ω U γ a b F m := by
  obtain ⟨m, F, hF, hFU, φ, hφ, h1, hm, hFφ⟩ := h.exists_lineWindow hΩ hU hab hp hq
  exact ⟨F, m, hF, hFU, φ, hφ, h1, hm, Eventually.of_forall hFφ⟩

/-- The crossings of a line are the planes of a window along it. -/
theorem AlongOn.exists_param_eq (h : AlongOn Ω U γ a b F m) (hl : ∀ t, l (γ t) = t)
    (ht : t ∈ Icc a b) (htU : γ t ∈ U) :
    ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ 1 = a ∧ φ (m + 1) = b ∧
      (∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)), F ((x : ℂ), (0 : ℝ)) = γ (φ x)) ∧
        ∃ j ≤ m, φ (j + 1) = t := by
  obtain ⟨φ, hφ, h1, hm, hF⟩ := h.exists_param
  have hF' : ∀ x ∈ Icc (1 : ℝ) (m + 1), F ((x : ℂ), (0 : ℝ)) = γ (φ x) := fun x hx =>
    hF.self_of_nhdsSet x hx
  have hc : ContinuousOn φ (Icc 1 (m + 1)) := by
    have h2 : Continuous fun x : ℝ => l (F ((x : ℂ), (0 : ℝ))) :=
      l.continuous.comp (h.isWindow.contDiff.continuous.comp (by fun_prop))
    exact h2.continuousOn.congr fun x hx => by simp only [hF' x hx, hl]
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by linarith [m.cast_nonneg (α := ℝ)]) hc
    (show t ∈ Icc (φ 1) (φ (m + 1)) by rwa [h1, hm])
  have h3 : ((x : ℂ), (0 : ℝ)) ∈ planes (m + 1) := by
    rw [← h.preimage_eq, mem_preimage, hF' x hx]
    exact htU
  obtain ⟨j, hj⟩ := h3
  exact ⟨φ, hφ, h1, hm, hF, j, Nat.lt_succ_iff.1 j.2, congrArg φ (by simpa using hj.symm)⟩

/-- **The line sum is additive along a curve.**  A crossing cuts a window along a curve into two
windows along its parts. -/
theorem AlongOn.exists_lineSum_eq_add {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)
    (h : AlongOn Ω U γ a b F m) (hl : ∀ t, l (γ t) = t) (ht : t ∈ Icc a b) (htU : γ t ∈ U) :
    ∃ G j G' n, AlongOn Ω U γ a t G j ∧ AlongOn Ω U γ t b G' n ∧
      L.lineSum F U m = L.lineSum G U j + L.lineSum G' U n := by
  obtain ⟨φ, hφ, h1, hm, hF, j, hj, rfl⟩ := h.exists_param_eq hl ht htU
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨g, g', ⟨hg, hgU, hgF⟩, ⟨hg', hgU', hgF'⟩, hsum⟩ :=
    L.exists_lineSum_eq_add h.isWindow h.preimage_eq
  have hnear : ∀ k : ℕ, Icc (1 / 2 : ℝ) (k + 3 / 2) ∈ 𝓝ˢ (Icc (1 : ℝ) (k + 1)) := fun k =>
    mem_nhdsSet_iff_forall.2 fun x hx =>
      Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
  refine ⟨g, j, g', n, ⟨hg, hgU, φ, hφ, h1, rfl, ?_⟩, ⟨hg', hgU', fun x => φ (x + j), ?_, ?_, ?_,
    ?_⟩, hsum⟩
  · have h2 : Icc (1 : ℝ) (j + 1) ⊆ Icc (1 : ℝ) ((j + n : ℕ) + 1) := Icc_subset_Icc le_rfl (by
      push_cast
      linarith [n.cast_nonneg (α := ℝ)])
    filter_upwards [hnear j, nhdsSet_mono h2 hF] with x hx hx'
    rw [hgF x hx, hx']
  · exact fun x y hxy => hφ (by linarith)
  · rw [add_comm]
  · rw [← hm]
    push_cast
    ring_nf
  · have h2 : Tendsto (fun x : ℝ => x + j) (𝓝ˢ (Icc 1 (n + 1))) (𝓝ˢ (Icc 1 ((j + n : ℕ) + 1))) := by
      refine (Continuous.tendsto_nhdsSet (by fun_prop) fun x hx => ?_)
      push_cast
      constructor <;> linarith [hx.1, hx.2, j.cast_nonneg (α := ℝ)]
    filter_upwards [hnear n, h2.eventually hF] with x hx hx'
    rw [hgF' x hx, hx']

/-- A curve in the direction of `l` that crosses the surface at each common point, and whose ends
lie on the surface, has a window along it. -/
theorem exists_alongOn_of_deriv_pos (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) (hγ : ContDiff ℝ ∞ γ)
    (hl : ∀ t, 0 < l (deriv γ t)) (hab : a ≤ b) (h : ∀ t ∈ Icc a b, γ t ∈ Ω)
    (h' : ∀ t ∈ Icc a b, γ t ∈ U → CrossesAt U (deriv γ t) (γ t)) (ha : γ a ∈ U) (hb : γ b ∈ U) :
    ∃ F m, AlongOn Ω U γ a b F m := by
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable (by simp) t).hasDerivAt
  set v := (l (deriv γ 0))⁻¹ • deriv γ 0 with hv
  have hlv : l v = 1 := by
    rw [hv, map_smul, smul_eq_mul, inv_mul_cancel₀ (hl 0).ne']
  obtain ⟨u, w, hu, hw, hA⟩ := exists_graphWindow (l := l) (γ := fun t => t • v)
    (contDiff_id.smul contDiff_const) fun t => by rw [map_smul, hlv, smul_eq_mul, mul_one]
  have hz : ∀ y z : ℝ, y • u + z • w = 0 → y = 0 ∧ z = 0 := fun y z hyz => by
    have h1 := @hA.injective ((y : ℂ) * Complex.I, z) (0, 0) (by simpa using hyz)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact ⟨by simpa using h2, h3⟩
  have hlγ : ∀ t, HasDerivAt (fun t => l (γ t)) (l (deriv γ t)) t := fun t =>
    l.hasFDerivAt.comp_hasDerivAt t (hγd t)
  have hm : StrictMono fun t => l (γ t) := strictMono_of_deriv_pos fun t =>
    (hl t).trans_eq (hlγ t).deriv.symm
  set G : ℂ × ℝ → ℂ × ℝ := fun q => γ q.1.re + q.1.im • u + q.2 • w with hG
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hGd : ∀ q, HasFDerivAt G (((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
      (deriv γ q.1.re) + (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight u) +
        (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight w) q := fun q => by
    refine (HasFDerivAt.add ?_ ?_).add ?_
    · refine (HasFDerivAt.comp (f := fun q : ℂ × ℝ => q.1.re) q (hγd q.1.re).hasFDerivAt
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun x => by simp
    · exact ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight u).hasFDerivAt
    · exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight w).hasFDerivAt
  have hGw : IsWindow univ G := by
    refine ⟨((hγ.comp hre).add (him.smul contDiff_const)).add (contDiff_snd.smul contDiff_const),
      fun q q' hq => ?_, fun q => ?_, subset_univ _⟩
    · have h1 : q.1.re = q'.1.re := hm.injective (by simpa [hG, hu, hw] using congrArg l hq)
      have h2 := hz (q.1.im - q'.1.im) (q.2 - q'.2) (by
        simp only [hG, h1] at hq
        rw [add_assoc, add_assoc, add_right_inj] at hq
        rw [sub_smul, sub_smul, sub_add_sub_comm, hq, sub_self])
      exact Prod.ext (Complex.ext h1 (sub_eq_zero.1 h2.1)) (sub_eq_zero.1 h2.2)
    · have h2 : Injective (fderiv ℝ G q) := by
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        rw [(hGd q).fderiv] at hx
        have h3 : x.1.re = 0 := by
          have := congrArg l hx
          simpa [hu, hw, (hl q.1.re).ne'] using this
        have h4 := hz x.1.im x.2 (by simpa [h3] using hx)
        exact Prod.ext (Complex.ext h3 h4.1) h4.2
      exact ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩
  have hGx : ∀ x : ℝ, G ((x : ℂ), (0 : ℝ)) = γ x := fun x => by simp [hG]
  have hGx' : ∀ x : ℝ, fderiv ℝ G ((x : ℂ), (0 : ℝ)) (1, 0) = deriv γ x := fun x => by
    rw [(hGd _).fderiv]
    simp
  obtain ⟨m, F, hF, hFU, φ, hφ, h1, hm, hFφ⟩ := RefinedNotions.EmbeddedLocal.exists_lineWindow hGw hΩ
    hU hab (fun x hx => by rw [hGx]; exact h x hx)
    (fun x hx hxU => by rw [hGx] at hxU ⊢; rw [hGx']; exact h' x hx hxU)
    (by rwa [hGx]) (by rwa [hGx])
  exact ⟨F, m, hF, hFU, φ, hφ, h1, hm, Eventually.of_forall fun x => (hFφ x).trans (hGx _)⟩

/-- A window along a curve runs along the curve with another parameter. -/
theorem AlongOn.comp {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hψs : Surjective ψ)
    (h : AlongOn Ω U γ (ψ a) (ψ b) F m) : AlongOn Ω U (fun t => γ (ψ t)) a b F m := by
  obtain ⟨φ, hφ, h1, hm, hF⟩ := h.exists_param
  set E := hψ.orderIsoOfSurjective ψ hψs
  have hE : ∀ t, E t = ψ t := fun _ => rfl
  refine ⟨h.isWindow, h.preimage_eq, fun x => E.symm (φ x), E.symm.strictMono.comp hφ, ?_, ?_, ?_⟩
  · simp only [h1, ← hE, E.symm_apply_apply]
  · simp only [hm, ← hE, E.symm_apply_apply]
  · filter_upwards [hF] with x hx
    rw [hx, ← hE, E.apply_symm_apply]

/-- A window along a curve runs along the curve with another parameter, which need not take all
values. -/
theorem AlongOn.comp_of_continuous {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hψc : Continuous ψ)
    (hl : ∀ t, l (γ t) = t) (h : AlongOn Ω U γ (ψ a) (ψ b) F m) :
    AlongOn Ω U (fun t => γ (ψ t)) a b F m := by
  obtain ⟨φ, hφ, h1, hm, hF⟩ := h.exists_param
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hab : a ≤ b := hψ.le_iff_le.1 (h1 ▸ hm ▸ hφ.monotone (by linarith))
  -- beyond the interval the parameter is continued with constant speed
  let c : ℝ → ℝ := fun t => max (a - 1) (min t (b + 1))
  let Ψ : ℝ → ℝ := fun t => ψ (c t) + (t - c t)
  have hc : Continuous c := by fun_prop
  have hcI : ∀ t, c t ∈ Icc (a - 1) (b + 1) := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hΨ' : ∀ t ∈ Icc (a - 1) (b + 1), Ψ t = ψ t := fun t ht => by
    simp only [Ψ, c, min_eq_left ht.2, max_eq_right ht.1, sub_self, add_zero]
  have hΨ : StrictMono Ψ := fun s t hst => by
    have h2 : c s ≤ c t := max_le_max_left _ (min_le_min_right _ hst.le)
    have h3 : c t ≤ c s + (t - s) := by
      refine max_le (by linarith [(hcI s).1]) ?_
      rcases le_total s (b + 1) with h | h
      · have : s ≤ c s := (le_max_right _ _).trans' (le_min le_rfl h)
        exact (min_le_left _ _).trans (by linarith)
      · have : b + 1 ≤ c s := (le_max_right _ _).trans' (le_min h le_rfl)
        exact (min_le_right _ _).trans (by linarith)
    simp only [Ψ]
    rcases h2.eq_or_lt with h4 | h4
    · rw [h4]
      linarith
    · linarith [hψ h4]
  have hΨs : Surjective Ψ := by
    refine Continuous.surjective ((hψc.comp hc).add (continuous_id.sub hc)) ?_ ?_
    · refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_left _ (ψ (a - 1) - (b + 1))
        tendsto_id)
      have := hψ.monotone (hcI t).1
      simp only [Ψ, id]
      linarith [(hcI t).2]
    · refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_left _ (ψ (b + 1) - (a - 1))
        tendsto_id)
      have := hψ.monotone (hcI t).2
      simp only [Ψ, id]
      linarith [(hcI t).1]
  obtain ⟨φ', hφ', h1', hm', hF'⟩ := (AlongOn.comp (a := a) (b := b) hΨ hΨs (by
    rwa [hΨ' a ⟨by linarith, by linarith⟩, hΨ' b ⟨by linarith, by linarith⟩])).exists_param
  refine ⟨h.isWindow, h.preimage_eq, φ', hφ', h1', hm', ?_⟩
  have hlF : Continuous fun x : ℝ => l (F ((x : ℂ), (0 : ℝ))) :=
    l.continuous.comp (h.isWindow.contDiff.continuous.comp (by fun_prop))
  have hO : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)),
      l (F ((x : ℂ), (0 : ℝ))) ∈ Ioo (Ψ (a - 1)) (Ψ (b + 1)) := by
    refine (isOpen_Ioo.preimage hlF).mem_nhdsSet.2 fun x hx => ?_
    rw [mem_preimage, hF'.self_of_nhdsSet x hx, hl]
    have h2 := hφ'.monotone hx.1
    have h3 := hφ'.monotone hx.2
    exact ⟨hΨ (by linarith), hΨ (by linarith)⟩
  filter_upwards [hF', hO] with x hx hx'
  rw [hx, hl] at hx'
  rw [hx, hΨ' _ ⟨(hΨ.lt_iff_lt.1 hx'.1).le, (hΨ.lt_iff_lt.1 hx'.2).le⟩]

/-- The ends of the curve lie on the surface. -/
theorem AlongOn.apply_mem (h : AlongOn Ω U γ a b F m) : γ a ∈ U ∧ γ b ∈ U := by
  obtain ⟨φ, -, rfl, rfl, hF⟩ := h.exists_param
  have hF' : ∀ x ∈ Icc (1 : ℝ) (m + 1), ((x : ℂ), (0 : ℝ)) ∈ planes (m + 1) → γ (φ x) ∈ U :=
    fun x hx hxp => by
      rw [← h.preimage_eq, mem_preimage, hF.self_of_nhdsSet x hx] at hxp
      exact hxp
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  exact ⟨hF' 1 ⟨le_rfl, by linarith⟩ ⟨0, by simp⟩, hF' (m + 1) ⟨by linarith, le_rfl⟩
    ⟨Fin.last m, by simp⟩⟩

end RefinedNotions.EmbeddedLocal
