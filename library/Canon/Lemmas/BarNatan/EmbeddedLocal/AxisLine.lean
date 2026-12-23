/-
The axis of a line window is a line if a linear function increases along it.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.AlongLine

/-!
# The axis of a line window

In the window of a line a surface consists of parallel planes, and the axis crosses them.  If a
linear function increases along the axis, then the axis is a line in the sense of `IsLine`: it may
be written as a curve on which this function is the parameter.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_inverse_Icc`: smooth inverses of increasing functions.
* `RefinedNotions.EmbeddedLocal.exists_isLine_alongOn`: the axis is a line.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {p q : ℂ × ℝ} {f f' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}

/-- A smooth function that increases between `a` and `b` increases strictly on a larger interval. -/
theorem exists_strictMonoOn_Ioo {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, 0 < deriv ψ x) :
    ∃ δ > 0, (∀ x ∈ Ioo (a - δ) (b + δ), 0 < deriv ψ x) ∧ StrictMonoOn ψ (Ioo (a - δ) (b + δ)) := by
  have hc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨δ, hδ, hδG⟩ := isCompact_Icc.exists_thickening_subset_open (isOpen_lt continuous_const hc)
    (show Icc a b ⊆ {x | 0 < deriv ψ x} from h)
  have hG : ∀ x ∈ Ioo (a - δ) (b + δ), 0 < deriv ψ x := fun x hx => hδG (mem_thickening_iff.2 (by
    refine ⟨max a (min b x), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hx.1
    have h2 := hx.2
    rcases le_total a x with h3 | h3
    · rcases le_total b x with h4 | h4
      · rw [min_eq_left h4, max_eq_right hab]
        constructor <;> linarith
      · rw [min_eq_right h4, max_eq_right h3]
        constructor <;> linarith
    · rw [max_eq_left ((min_le_right _ _).trans h3)]
      constructor <;> linarith))
  exact ⟨δ, hδ, hG, strictMonoOn_of_deriv_pos (convex_Ioo _ _) hψ.continuous.continuousOn
    fun x hx => hG x (interior_subset hx)⟩

/-- A smooth function that increases between `a` and `b` agrees near this interval with a strictly
increasing function, and it has a smooth inverse near its values there. -/
theorem exists_inverse_Icc {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, 0 < deriv ψ x) :
    (∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ᶠ x in 𝓝ˢ (Icc a b), φ x = ψ x) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ x in 𝓝ˢ (Icc a b), g (ψ x) = x) ∧
        ∀ᶠ t in 𝓝ˢ (Icc (ψ a) (ψ b)), ψ (g t) = t := by
  obtain ⟨δ, hδ, hG, hmono⟩ := exists_strictMonoOn_Ioo hψ hab h
  set G := Ioo (a - δ) (b + δ)
  have hsub : Icc a b ⊆ G := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  constructor
  · set c : ℝ → ℝ := fun x => max (a - δ / 2) (min (b + δ / 2) x)
    have hc : ∀ x, c x ∈ G := fun x => ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))⟩
    have hcm : Monotone c := fun x y hxy => max_le_max le_rfl (min_le_min le_rfl hxy)
    have hcs : ∀ x y, x ≤ y → c y - c x ≤ y - x := fun x y hxy => by
      simp only [c, max_def, min_def]
      split_ifs <;> linarith
    refine ⟨fun x => ψ (c x) + (x - c x), fun x y hxy => ?_, ?_⟩
    · rcases (hcm hxy.le).lt_or_eq with h1 | h1
      · linarith [hmono (hc x) (hc y) h1, hcs x y hxy.le]
      · simp only [h1]
        linarith
    · filter_upwards [isOpen_Ioo.mem_nhdsSet.2 (show Icc a b ⊆ Ioo (a - δ / 2) (b + δ / 2) from
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)] with x hx
      have h1 : c x = x := by
        simp only [c, min_eq_right hx.2.le, max_eq_right hx.1.le]
      rw [h1, sub_self, add_zero]
  obtain ⟨hO, hinv⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo hψ.contDiffOn
    hmono.injOn fun x hx => by
      have h1 : ∀ v, fderiv ℝ ψ x v = v * deriv ψ x := fun v => by
        rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      have h2 := (hG x hx).ne'
      exact ⟨fun v w hvw => by simpa [h1, h2] using hvw,
        fun y => ⟨y / deriv ψ x, by rw [h1, div_mul_cancel₀ _ h2]⟩⟩
  have himg : Icc (ψ a) (ψ b) ⊆ ψ '' G :=
    (intermediate_value_Icc hab hψ.continuous.continuousOn).trans
    (image_mono hsub)
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCO, hχ0⟩ := exists_contDiff_eq_one_near isCompact_Icc hO himg
  refine ⟨fun t => χ t * invFunOn ψ G t, contDiff_iff_contDiffAt.2 fun t => ?_, ?_, ?_⟩
  · by_cases ht : t ∈ ψ '' G
    · exact hχ.contDiffAt.mul (hinv.contDiffAt (hO.mem_nhds ht))
    · have h1 : (fun t => χ t * invFunOn ψ G t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => ht (hCO h)] with s hs
        rw [hχ0 s hs, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h1 : ∀ᶠ t in 𝓝 (ψ x), χ t = 1 := eventually_nhdsSet_iff_forall.1 hχ1 (ψ x)
      ⟨hmono.monotoneOn (hsub ⟨le_rfl, hab⟩) (hsub hx) hx.1,
        hmono.monotoneOn (hsub hx) (hsub ⟨hab, le_rfl⟩) hx.2⟩
    filter_upwards [hψ.continuous.continuousAt.eventually h1, isOpen_Ioo.mem_nhds (hsub hx)]
      with y hy hyG
    rw [hy, one_mul]
    exact hmono.injOn.leftInvOn_invFunOn hyG
  · filter_upwards [hχ1, hO.mem_nhdsSet.2 himg] with t ht htO
    rw [ht, one_mul]
    exact invFunOn_eq htO

/-- A vector that is not parallel to the planes crosses them. -/
theorem crossesAt_of_preimage_eq_planes (hf : IsWindow Ω f) (h : f ⁻¹' U = planes m) {y w : ℂ × ℝ}
    (hy : f y ∈ U) (hw : w.1.re ≠ 0) : CrossesAt U (fderiv ℝ f y w) (f y) := by
  obtain ⟨hro, G, hG, hGf, -⟩ := hf.exists_inverse
  obtain ⟨i, hi⟩ : y ∈ planes m := h ▸ hy
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  refine ⟨range f ∩ G ⁻¹' {x | x.1.re ∈ Ioo (i : ℝ) (i + 2)}, fun p => (G p).1.re - (i + 1),
    hG.continuousOn.isOpen_inter_preimage hro (isOpen_Ioo.preimage hre), ⟨⟨y, rfl⟩, ?_⟩,
    ((Complex.reCLM.contDiff.comp contDiff_fst).comp_contDiffOn
      (hG.mono inter_subset_left)).sub contDiffOn_const, ?_, ?_⟩
  · rw [mem_preimage, hGf, mem_ofPred_eq, hi]
    constructor <;> linarith
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [mem_preimage, hGf, mem_ofPred_eq] at hx
    show f x ∈ U ↔ (G (f x)).1.re - (i + 1) = 0
    rw [hGf, sub_eq_zero, ← mem_preimage, h]
    refine ⟨?_, fun h => ⟨i, h⟩⟩
    rintro ⟨j, hj⟩
    rw [hj] at hx ⊢
    have h1 : (i : ℝ) < j + 1 := hx.1
    have h2 : (j : ℝ) + 1 < i + 2 := hx.2
    norm_cast at h1 h2
    rw [show (j : ℕ) = i by omega]
  · have h1 : HasFDerivAt G (fderiv ℝ G (f y)) (f y) :=
      ((hG.contDiffAt (hro.mem_nhds (mem_range_self y))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℝ f y) y := (hf.contDiff.differentiable (by simp) y).hasFDerivAt
    have h3 : HasFDerivAt (G ∘ f) ((fderiv ℝ G (f y)).comp (fderiv ℝ f y)) y := h1.comp y h2
    rw [show G ∘ f = id from funext hGf] at h3
    have h4 : HasFDerivAt (fun p => (G p).1.re - (i + 1))
        ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).comp (fderiv ℝ G (f y))) (f y) :=
      ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp (f y) h1).sub_const _
    rw [h4.fderiv, ContinuousLinearMap.comp_apply,
      show fderiv ℝ G (f y) (fderiv ℝ f y w) = w from
        DFunLike.congr_fun (h3.unique (hasFDerivAt_id y)) w]
    exact hw

/-- If a linear function increases along the axis of a line window, then the axis is a line. -/
theorem exists_isLine_alongOn (hf : IsWindow Ω f) (h : f ⁻¹' U = planes (m + 1))
    {l : ℂ × ℝ →L[ℝ] ℝ} (hl : ∀ x ∈ Icc (1 : ℝ) (m + 1), 0 < l (fderiv ℝ f (x, 0) (1, 0))) :
    ∃ γ, IsLine U Ω l (l (f (1, 0))) (l (f (m + 1, 0))) (f (1, 0)) (f (m + 1, 0)) γ ∧
      AlongOn Ω U γ (l (f (1, 0))) (l (f (m + 1, 0))) f m := by
  have h1m : (1 : ℝ) ≤ m + 1 := by simp
  have hι : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) ((1 : ℂ), (0 : ℝ)) x := fun x =>
    (Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ))
  have hfx : ∀ x : ℝ, HasDerivAt (fun x : ℝ => f ((x : ℂ), (0 : ℝ)))
      (fderiv ℝ f ((x : ℂ), (0 : ℝ)) (1, 0)) x := fun x =>
    (hf.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (hι x)
  have hfs : ContDiff ℝ ∞ fun x : ℝ => f ((x : ℂ), (0 : ℝ)) :=
    hf.contDiff.comp (Complex.ofRealCLM.contDiff.prodMk contDiff_const)
  set ψ : ℝ → ℝ := fun x => l (f ((x : ℂ), (0 : ℝ))) with hψd
  have hψ : ContDiff ℝ ∞ ψ := l.contDiff.comp hfs
  have hψ' : ∀ x : ℝ, HasDerivAt ψ (l (fderiv ℝ f ((x : ℂ), (0 : ℝ)) (1, 0))) x := fun x =>
    l.hasFDerivAt.comp_hasDerivAt x (hfx x)
  obtain ⟨⟨φ, hφ, hφψ⟩, g, hg, hgψ, hψg⟩ := exists_inverse_Icc hψ h1m fun x hx => by
    rw [(hψ' x).deriv]
    exact hl x hx
  obtain ⟨u, hu⟩ : ∃ u, l u = 1 := by
    have h1 := (hl 1 ⟨le_rfl, h1m⟩).ne'
    exact ⟨(l (fderiv ℝ f ((1 : ℝ), (0 : ℝ)) (1, 0)))⁻¹ • fderiv ℝ f ((1 : ℝ), (0 : ℝ)) (1, 0), by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h1]⟩
  have h1' : ψ 1 = l (f (1, 0)) := by simp [ψ]
  have hm' : ψ (m + 1) = l (f (m + 1, 0)) := by simp [ψ]
  rw [← h1', ← hm']
  have hγ : ∀ᶠ t in 𝓝ˢ (Icc (ψ 1) (ψ (m + 1))), f (g t, 0) + (t - ψ (g t)) • u = f (g t, 0) := by
    filter_upwards [hψg] with t ht
    rw [ht, sub_self, zero_smul, add_zero]
  have hγx : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 (m + 1)),
      f (g (ψ x), 0) + (ψ x - ψ (g (ψ x))) • u = f (x, 0) := by
    filter_upwards [hgψ] with x hx
    rw [hx, sub_self, zero_smul, add_zero]
  have hγx' := fun x hx => (eventually_nhdsSet_iff_forall.1 hγx x hx).self_of_nhds
  have hφψ' := fun x hx => (eventually_nhdsSet_iff_forall.1 hφψ x hx).self_of_nhds
  refine ⟨fun t => f (g t, 0) + (t - ψ (g t)) • u, ⟨?_, fun t => ?_, ?_, ?_, fun t ht => ?_,
    fun t ht hU => ?_⟩, hf, h, ?_⟩
  · exact (hfs.comp hg).add ((contDiff_id.sub (hψ.comp hg)).smul contDiff_const)
  · rw [map_add, map_smul, hu, smul_eq_mul, mul_one]
    show ψ (g t) + (t - ψ (g t)) = t
    ring
  · simpa using hγx' 1 ⟨le_rfl, h1m⟩
  · simpa using hγx' (m + 1) ⟨h1m, le_rfl⟩
  · rw [(eventually_nhdsSet_iff_forall.1 hγ t ht).self_of_nhds]
    exact hf.range_subset ⟨_, rfl⟩
  · have h1 := eventually_nhdsSet_iff_forall.1 hγ t ht
    have h2 : (fun t => f (g t, 0) + (t - ψ (g t)) • u) =ᶠ[𝓝 t] fun t => f (g t, 0) := h1
    rw [h1.self_of_nhds] at hU ⊢
    have hgt := (hg.differentiable (by simp) t).hasDerivAt
    have h3 : deriv g t ≠ 0 := by
      intro h0
      have h4 : HasDerivAt (fun t => ψ (g t)) (l (fderiv ℝ f (g t, 0) (1, 0)) * deriv g t) t :=
        (hψ' (g t)).comp t hgt
      have h5 : (fun t => ψ (g t)) =ᶠ[𝓝 t] id := eventually_nhdsSet_iff_forall.1 hψg t ht
      have h6 := (h4.congr_of_eventuallyEq h5.symm).unique (hasDerivAt_id t)
      rw [h0, mul_zero] at h6
      exact zero_ne_one h6
    have h7 : HasDerivAt (fun t => f (g t, 0))
        (fderiv ℝ f (g t, 0) (((deriv g t : ℝ) : ℂ), 0)) t := by
      have h8 := (hfx (g t)).scomp t hgt
      refine h8.congr_deriv ?_
      rw [← map_smul]
      simp
    rw [h2.deriv_eq, h7.deriv]
    exact crossesAt_of_preimage_eq_planes hf h hU (by simpa using h3)
  · refine ⟨φ, hφ, hφψ' 1 ⟨le_rfl, h1m⟩, hφψ' _ ⟨h1m, le_rfl⟩, ?_⟩
    filter_upwards [hγx, hφψ] with x hx hxφ
    rw [hxφ, hx]

end RefinedNotions.EmbeddedLocal
