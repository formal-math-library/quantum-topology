/-
Double points of generic families of periodic curves are finite in number.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact

/-!
# Finiteness of the double points of a generic family of closed curves

Let `f i : ℝ → F`, for `i` in a finite index set, be periodic curves of class `C¹` with nowhere
vanishing derivative, such that any two distinct parameter points with the same image have
linearly independent tangent vectors.  Then the set of points of `F` through which the curves pass
twice is finite (`Diagram.finite_doublePoints`).

The proof is the usual compactness argument: on the compact square of parameters, a pair of
parameters with the same image is isolated among such pairs, by the inverse function theorem if the
two parameter points are distinct and transversal, and by the local injectivity of an immersion if
they are the same point of the circle.
-/

open Set Filter Topology

namespace Diagram

/-- A map between real normed spaces, with finite-dimensional source, that has an injective strict
derivative at a point is injective on a neighbourhood of that point. -/
theorem exists_injOn_nhds_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {a : E} (hf : HasStrictFDerivAt f f' a)
    (hinj : Function.Injective f') : ∃ s ∈ 𝓝 a, InjOn f s := by
  obtain ⟨K, hK0, hK⟩ := (f' : E →ₗ[ℝ] F).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hinj)
  have hc : (0 : NNReal) < K⁻¹ / 2 := by positivity
  obtain ⟨s, hs, happ⟩ := hf.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨s, hs, fun x hx y hy hxy => ?_⟩
  have h1 := happ x hx y hy
  rw [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖x - y‖ ≤ K * ‖f' (x - y)‖ := by
    have := hK.le_mul_dist (x - y) 0
    simpa [dist_eq_norm] using this
  have hK' : (0 : ℝ) < K := hK0
  have h3 : ‖x - y‖ ≤ K * ((K⁻¹ / 2 : NNReal) * ‖x - y‖) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 hK'.le)
  have h4 : (K : ℝ) * ((K⁻¹ / 2 : NNReal) * ‖x - y‖) = ‖x - y‖ / 2 := by
    push_cast
    field_simp
  rw [h4] at h3
  have h5 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- Two curves with strict derivatives at `s₀` and `t₀` that are linearly independent: near
`(s₀, t₀)` there is at most one pair of parameters at which the two curves meet. -/
theorem exists_nhds_subsingleton_of_linearIndependent {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : ℝ → F} {f' g' : F} {s₀ t₀ : ℝ} (hf : HasStrictDerivAt f f' s₀)
    (hg : HasStrictDerivAt g g' t₀) (hli : LinearIndependent ℝ ![f', g']) :
    ∃ U ∈ 𝓝 (s₀, t₀), ∀ z ∈ U, ∀ w ∈ U, f z.1 = g z.2 → f w.1 = g w.2 → z = w := by
  have h1 := hf.hasStrictFDerivAt.comp (s₀, t₀) (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h2 := hg.hasStrictFDerivAt.comp (s₀, t₀) (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h3 := h1.sub h2
  have hinj : Function.Injective (ContinuousLinearMap.toSpanSingleton ℝ f' ∘L
      ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.toSpanSingleton ℝ g' ∘L
      ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h4 : a • f' + (-b) • g' = 0 := by
      simpa [sub_eq_add_neg] using hab
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 hli a (-b) h4
    rw [neg_eq_zero] at hb
    rw [ha, hb]
    rfl
  obtain ⟨U, hU, hUinj⟩ := exists_injOn_nhds_of_injective_fderiv h3 hinj
  refine ⟨U, hU, fun z hz w hw hzz hww => hUinj hz hw ?_⟩
  simp only [Pi.sub_apply, hzz, hww, sub_self]

/-- A curve with a nonzero strict derivative at `s₀` is injective near `s₀`. -/
theorem exists_nhds_injOn_of_deriv_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {s₀ : ℝ} (hf : HasStrictDerivAt f f' s₀) (hf' : f' ≠ 0) :
    ∃ V ∈ 𝓝 s₀, InjOn f V := by
  refine exists_injOn_nhds_of_injective_fderiv hf.hasStrictFDerivAt ?_
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a • f' = 0 := by simpa using ha
  exact (smul_eq_zero.1 this).resolve_right hf'

variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near any pair of parameters, there is at most one pair of distinct parameter points at which
the `i`-th and the `j`-th curve of a generic family of periodic curves meet. -/
theorem exists_nhds_subsingleton_doubleParams {f : ι → ℝ → F} {T : ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hper : ∀ i, Function.Periodic (f i) T)
    (hd : ∀ i t, deriv (f i) t ≠ 0)
    (htr : ∀ i j s t, f i s = f j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ ![deriv (f i) s, deriv (f j) t]) (i j : ι) (z₀ : ℝ × ℝ) :
    ∃ U ∈ 𝓝 z₀, (U ∩ {z : ℝ × ℝ | f i z.1 = f j z.2 ∧
      ¬ (i = j ∧ ∃ k : ℤ, z.1 - z.2 = k * T)}).Subsingleton := by
  obtain ⟨s₀, t₀⟩ := z₀
  have hsd : ∀ i t, HasStrictDerivAt (f i) (deriv (f i) t) t := fun i t =>
    (hf i).hasStrictDerivAt one_ne_zero
  by_cases heq : f i s₀ = f j t₀
  · by_cases hsame : i = j ∧ ∃ k : ℤ, s₀ - t₀ = k * T
    · obtain ⟨rfl, k, hk⟩ := hsame
      obtain ⟨V, hV, hVinj⟩ := exists_nhds_injOn_of_deriv_ne_zero (hsd i s₀) (hd i s₀)
      have hcont : Continuous fun z : ℝ × ℝ => (z.1, z.2 + k * T) := by fun_prop
      have hU : (fun z : ℝ × ℝ => (z.1, z.2 + k * T)) ⁻¹' (V ×ˢ V) ∈ 𝓝 (s₀, t₀) := by
        refine hcont.continuousAt.preimage_mem_nhds ?_
        have h1 : t₀ + k * T = s₀ := by linarith
        simp only [h1]
        exact prod_mem_nhds hV hV
      refine ⟨_, hU, ?_⟩
      rintro z ⟨hz, hz1, hz2⟩
      exfalso
      apply hz2
      refine ⟨rfl, k, ?_⟩
      have h2 : f i z.1 = f i (z.2 + k * T) := by
        rw [hz1]
        exact ((hper i).int_mul k z.2).symm
      have h3 := hVinj hz.1 hz.2 h2
      linarith
    · obtain ⟨U, hU, hUs⟩ := exists_nhds_subsingleton_of_linearIndependent (hsd i s₀) (hsd j t₀)
        (htr i j s₀ t₀ heq hsame)
      exact ⟨U, hU, fun z hz w hw => hUs z hz.1 w hw.1 hz.2.1 hw.2.1⟩
  · have hcont : Continuous fun z : ℝ × ℝ => (f i z.1, f j z.2) :=
      ((hf i).continuous.comp continuous_fst).prodMk ((hf j).continuous.comp continuous_snd)
    have hopen : IsOpen {z : ℝ × ℝ | f i z.1 ≠ f j z.2} :=
      isOpen_ne_fun (hcont.fst) (hcont.snd)
    refine ⟨_, hopen.mem_nhds heq, ?_⟩
    rintro z ⟨hz, hz1, -⟩
    exact absurd hz1 hz

/-- **Finiteness of double points.**  Let `f i : ℝ → F`, for `i` in a finite index set, be curves
of class `C¹`, periodic with the same period `T > 0`, whose derivatives vanish nowhere, and such
that two distinct parameter points (two parameters on different curves, or two parameters of one
curve that do not differ by a multiple of `T`) with the same image always have linearly independent
derivatives there.  Then only finitely many points of `F` are the common image of two distinct
parameter points. -/
theorem finite_doublePoints [Finite ι] {f : ι → ℝ → F} {T : ℝ} (hT : 0 < T)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hper : ∀ i, Function.Periodic (f i) T)
    (hd : ∀ i t, deriv (f i) t ≠ 0)
    (htr : ∀ i j s t, f i s = f j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ ![deriv (f i) s, deriv (f j) t]) :
    {p | ∃ i j s t, f i s = p ∧ f j t = p ∧ ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T)}.Finite := by
  set A : ι → ι → Set (ℝ × ℝ) := fun i j => {z : ℝ × ℝ | f i z.1 = f j z.2 ∧
      ¬ (i = j ∧ ∃ k : ℤ, z.1 - z.2 = k * T)} with hA
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hfin : ∀ i j, ((Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) ∩ A i j).Finite := by
    intro i j
    choose U hU hUs using exists_nhds_subsingleton_doubleParams hf hper hd htr i j
    obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U (fun z _ => hU z)
    refine ((t.finite_toSet).biUnion fun z _ => (hUs z).finite).subset ?_
    rintro z ⟨hzK, hzA⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzK)
    exact mem_iUnion₂.2 ⟨w, hw, hzw, hzA⟩
  have hfin' : (⋃ i, ⋃ j, (fun z : ℝ × ℝ => f i z.1) ''
      ((Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) ∩ A i j)).Finite :=
    finite_iUnion fun i => finite_iUnion fun j => (hfin i j).image _
  refine hfin'.subset ?_
  rintro p ⟨i, j, s, t, hs, ht, hne⟩
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, (toIcoMod hT 0 s, toIcoMod hT 0 t), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · have := toIcoMod_mem_Ico hT 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · have := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · show f i (toIcoMod hT 0 s) = f j (toIcoMod hT 0 t)
    rw [← self_sub_toIcoDiv_zsmul hT 0 s, ← self_sub_toIcoDiv_zsmul hT 0 t,
      (hper i).sub_zsmul_eq, (hper j).sub_zsmul_eq, hs, ht]
  · rintro ⟨hij, k, hk⟩
    apply hne
    refine ⟨hij, k + toIcoDiv hT 0 s - toIcoDiv hT 0 t, ?_⟩
    have h1 := self_sub_toIcoDiv_zsmul hT 0 s
    have h2 := self_sub_toIcoDiv_zsmul hT 0 t
    simp only [zsmul_eq_mul] at h1 h2
    have hk' : toIcoMod hT 0 s - toIcoMod hT 0 t = k * T := hk
    push_cast
    linarith
  · show f i (toIcoMod hT 0 s) = p
    rw [← self_sub_toIcoDiv_zsmul hT 0 s, (hper i).sub_zsmul_eq, hs]

end Diagram
