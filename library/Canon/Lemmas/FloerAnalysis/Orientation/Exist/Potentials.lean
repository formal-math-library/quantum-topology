/-
The convex sets of potentials of normal forms and uniformly continuous paths in them.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Potentials with given ends

The potentials with given ends form a convex set of bounded fields, which has static members; two
of them are joined by the segment, a path continuous uniformly on the strip.

## Main results

* `FloerAnalysis.Orientation.convex_isPotential`: the set is convex.
* `FloerAnalysis.Orientation.IsPotential.exists_bound`: its members are bounded.
* `FloerAnalysis.Orientation.exists_static_potential`: it has static members.
* `FloerAnalysis.Orientation.isSupContinuous_segment`: segments are continuous paths.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A combination of two functions with constant limits has the combined limit. -/
theorem convergesAtEnd_combination {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} {l m : F} {σ : ℤˣ} (hf : ContDiffOn ℝ ∞ f strip)
    (hg : ContDiffOn ℝ ∞ g strip) (hl : ConvergesAtEnd f (fun _ => l) σ)
    (hm : ConvergesAtEnd g (fun _ => m) σ) (u v : ℝ) :
    ConvergesAtEnd (fun p => u • f p + v • g p) (fun _ => u • l + v • m) σ := by
  intro n
  obtain ⟨δ₁, hδ₁, C₁, R₁, h₁⟩ := hl n
  obtain ⟨δ₂, hδ₂, C₂, R₂, h₂⟩ := hm n
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, |u| * |C₁| + |v| * |C₂|, max R₁ R₂, fun p hp hR => ?_⟩
  have hU : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have e : (fun q => u • f q + v • g q - (u • l + v • m)) =
      (fun q => u • (f q - l)) + fun q => v • (g q - m) := by
    funext q
    simp only [Pi.add_apply, smul_sub]
    abel
  have hf' : ContDiffWithinAt ℝ n (fun q => f q - l) strip p :=
    ((hf p hp).sub contDiffWithinAt_const).of_le (by exact_mod_cast le_top)
  have hg' : ContDiffWithinAt ℝ n (fun q => g q - m) strip p :=
    ((hg p hp).sub contDiffWithinAt_const).of_le (by exact_mod_cast le_top)
  rw [e, iteratedFDerivWithin_add_apply (hf'.const_smul u) (hg'.const_smul v) hU hp,
    show (fun q => u • (f q - l)) = u • fun q => f q - l from rfl,
    show (fun q => v • (g q - m)) = v • fun q => g q - m from rfl,
    iteratedFDerivWithin_const_smul_apply hf' hU hp,
    iteratedFDerivWithin_const_smul_apply hg' hU hp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_assoc, mul_assoc]
  have hexp : ∀ {δ : ℝ}, min δ₁ δ₂ ≤ δ → Real.exp (-δ * |p.2|) ≤
      Real.exp (-(min δ₁ δ₂) * |p.2|) := fun h => Real.exp_le_exp.2 (by
    nlinarith [abs_nonneg p.2])
  gcongr
  · exact (h₁ p hp ((le_max_left _ _).trans hR)).trans
      (mul_le_mul (le_abs_self _) (hexp (min_le_left _ _)) (Real.exp_pos _).le (abs_nonneg _))
  · exact (h₂ p hp ((le_max_right _ _).trans hR)).trans
      (mul_le_mul (le_abs_self _) (hexp (min_le_right _ _)) (Real.exp_pos _).le (abs_nonneg _))

/-- The potentials with given ends form a convex set. -/
theorem convex_isPotential (a b : Fin d → ℝ) :
    Convex ℝ {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | IsPotential a b S} := by
  intro S hS S' hS' u v _ _ huv
  refine ⟨(hS.contDiffOn.const_smul u).add (hS'.contDiffOn.const_smul v), ?_, ?_⟩
  · have := convergesAtEnd_combination hS.contDiffOn hS'.contDiffOn hS.left hS'.left u v
    rw [← add_smul, huv, one_smul] at this
    exact this
  · have := convergesAtEnd_combination hS.contDiffOn hS'.contDiffOn hS.right hS'.right u v
    rw [← add_smul, huv, one_smul] at this
    exact this

/-- A potential is bounded on the strip. -/
theorem IsPotential.exists_bound (hS : IsPotential a b S) :
    ∃ C, ∀ p ∈ strip, ‖S p‖ ≤ C := by
  obtain ⟨δ₁, hδ₁, C₁, R₁, h₁⟩ := hS.left 0
  obtain ⟨δ₂, hδ₂, C₂, R₂, h₂⟩ := hS.right 0
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-|R₁|) |R₂|) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hS.contDiffOn.continuousOn.mono (prod_mono le_rfl (subset_univ _)))
  refine ⟨max C (max (|C₁| + ‖diagI a‖) (|C₂| + ‖diagI b‖)), fun p hp => ?_⟩
  have tail : ∀ {δ C' : ℝ} {σ : ℤˣ} {l : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, 0 < δ →
      ‖iteratedFDerivWithin ℝ 0 (fun q => S q - l) strip p‖ ≤ C' * Real.exp (-δ * |p.2|) →
      ‖S p‖ ≤ |C'| + ‖l‖ := by
    intro δ C' σ l hδ h
    rw [norm_iteratedFDerivWithin_zero] at h
    calc ‖S p‖ = ‖(S p - l) + l‖ := by rw [sub_add_cancel]
      _ ≤ ‖S p - l‖ + ‖l‖ := norm_add_le _ _
      _ ≤ |C'| + ‖l‖ := by
        gcongr
        refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
        nlinarith [abs_nonneg p.2]
  by_cases hl : p.2 < -|R₁|
  · refine (tail (σ := -1) hδ₁ (h₁ p hp ?_)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    linarith [le_abs_self R₁]
  by_cases hr : |R₂| < p.2
  · refine (tail (σ := 1) hδ₂ (h₂ p hp ?_)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    simp only [Units.val_one, Int.cast_one]
    linarith [le_abs_self R₂]
  exact (hC p ⟨hp.1, not_lt.1 hl, not_lt.1 hr⟩).trans (le_max_left _ _)

/-- There are potentials with given ends that are constant beyond the time one. -/
theorem exists_static_potential (a b : Fin d → ℝ) :
    ∃ S, IsPotential a b S ∧ IsStatic a b 1 S := by
  let h : ℝ → ℝ := fun t => Real.smoothTransition t
  refine ⟨fun p => (1 - h p.2) • diagI a + h p.2 • diagI b, ⟨?_, ?_, ?_⟩, fun s t => ⟨?_, ?_⟩⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.2 :=
      Real.smoothTransition.contDiff.comp contDiff_snd
    exact (((contDiff_const.sub hc).smul contDiff_const).add
      (hc.smul contDiff_const)).contDiffOn
  · intro n
    refine ⟨1, one_pos, 0, 1, fun p hp hR => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hR
    have hev : (fun q => (1 - h q.2) • diagI a + h q.2 • diagI b - diagI a) =ᶠ[𝓝[strip] p]
        fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show p.2 < 0 by linarith)))] with q hq
      rw [show h q.2 = 0 from Real.smoothTransition.zero_of_nonpos (le_of_lt hq)]
      module
    rw [hev.iteratedFDerivWithin_eq (hev.eq_of_nhdsWithin hp) n]
    simp [iteratedFDerivWithin_fun_zero]
  · intro n
    refine ⟨1, one_pos, 0, 2, fun p hp hR => ?_⟩
    simp only [Units.val_one, Int.cast_one] at hR
    have hev : (fun q => (1 - h q.2) • diagI a + h q.2 • diagI b - diagI b) =ᶠ[𝓝[strip] p]
        fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 < p.2 by linarith)))] with q hq
      rw [show h q.2 = 1 from Real.smoothTransition.one_of_one_le (le_of_lt hq)]
      module
    rw [hev.iteratedFDerivWithin_eq (hev.eq_of_nhdsWithin hp) n]
    simp [iteratedFDerivWithin_fun_zero]
  · intro ht
    show (1 - h t) • diagI a + h t • diagI b = _
    rw [show h t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
    module
  · intro ht
    show (1 - h t) • diagI a + h t • diagI b = _
    rw [show h t = 1 from Real.smoothTransition.one_of_one_le ht]
    module

/-- The segment between two bounded fields is continuous uniformly on the strip, also when it
is run through by a continuous function of the parameter. -/
theorem isSupContinuous_segment {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set P} {c : P → ℝ} (hc : ContinuousOn c K) {S S' : ℝ × ℝ → F} {C : ℝ}
    (hS : ∀ p ∈ strip, ‖S' p - S p‖ ≤ C) :
    IsSupContinuous (fun τ p => (1 - c τ) • S p + c τ • S' p) K := by
  intro τ₀ hτ₀ ε hε
  filter_upwards [(hc τ₀ hτ₀).eventually
    (Metric.ball_mem_nhds (c τ₀) (show 0 < ε / (|C| + 1) by positivity))] with τ hτ p hp
  replace hτ : |c τ - c τ₀| < ε / (|C| + 1) := hτ
  rw [show (1 - c τ) • S p + c τ • S' p - ((1 - c τ₀) • S p + c τ₀ • S' p) =
    (c τ - c τ₀) • (S' p - S p) by simp only [sub_smul, smul_sub]; abel, norm_smul, Real.norm_eq_abs]
  calc |c τ - c τ₀| * ‖S' p - S p‖ ≤ ε / (|C| + 1) * (|C| + 1) :=
        mul_le_mul hτ.le ((hS p hp).trans (by linarith [le_abs_self C])) (norm_nonneg _)
          (by positivity)
    _ = ε := by field_simp

/-- A combination of two uniformly continuous families, with continuous coefficients, of bounded
fields is uniformly continuous. -/
theorem IsSupContinuous.combination {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set P} {u v : P → ℝ} (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    {S S' : P → ℝ × ℝ → F} (hS : IsSupContinuous S K) (hS' : IsSupContinuous S' K)
    (hb : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖S τ p‖ ≤ C)
    (hb' : ∀ τ ∈ K, ∃ C, ∀ p ∈ strip, ‖S' τ p‖ ≤ C) :
    IsSupContinuous (fun τ p => u τ • S τ p + v τ • S' τ p) K := by
  intro τ₀ hτ₀ ε hε
  obtain ⟨C, hC⟩ := hb τ₀ hτ₀
  obtain ⟨C', hC'⟩ := hb' τ₀ hτ₀
  set k := |u τ₀| + |v τ₀| + |C| + |C'| + 2 with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨η, hη, hη1, hηk⟩ : ∃ η > 0, η ≤ 1 ∧ η * (4 * k) ≤ ε :=
    ⟨min 1 (ε / (4 * k)), lt_min one_pos (by positivity), min_le_left _ _, by
      calc min 1 (ε / (4 * k)) * (4 * k) ≤ ε / (4 * k) * (4 * k) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := by field_simp [hk0.ne']⟩
  filter_upwards [hS τ₀ hτ₀ η hη, hS' τ₀ hτ₀ η hη,
    (hu τ₀ hτ₀).eventually (Metric.ball_mem_nhds (u τ₀) hη),
    (hv τ₀ hτ₀).eventually (Metric.ball_mem_nhds (v τ₀) hη)] with τ h1 h2 h3 h4 p hp
  replace h3 : |u τ - u τ₀| < η := h3
  replace h4 : |v τ - v τ₀| < η := h4
  have key : ∀ {x x₀ : ℝ} {s s₀ : F} {B : ℝ}, |x - x₀| ≤ η → ‖s - s₀‖ ≤ η → ‖s₀‖ ≤ B →
      ‖x • s - x₀ • s₀‖ ≤ η * (|x₀| + |B| + 1) := by
    intro x x₀ s s₀ B hx hs hs₀
    have e : x • s - x₀ • s₀ = (x - x₀) • (s - s₀) + x₀ • (s - s₀) + (x - x₀) • s₀ := by
      simp only [sub_smul, smul_sub]
      abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    calc |x - x₀| * ‖s - s₀‖ + |x₀| * ‖s - s₀‖ + |x - x₀| * ‖s₀‖
        ≤ η * 1 + |x₀| * η + η * |B| := by
          gcongr
          · exact hs.trans hη1
          · exact hs₀.trans (le_abs_self B)
      _ = η * (|x₀| + |B| + 1) := by ring
  calc ‖u τ • S τ p + v τ • S' τ p - (u τ₀ • S τ₀ p + v τ₀ • S' τ₀ p)‖
      = ‖(u τ • S τ p - u τ₀ • S τ₀ p) + (v τ • S' τ p - v τ₀ • S' τ₀ p)‖ := by
        congr 1; abel
    _ ≤ η * (|u τ₀| + |C| + 1) + η * (|v τ₀| + |C'| + 1) :=
        (norm_add_le _ _).trans
          (add_le_add (key h3.le (h1 p hp) (hC p hp)) (key h4.le (h2 p hp) (hC' p hp)))
    _ = η * k := by rw [hk]; ring
    _ ≤ ε := by nlinarith [show 0 < η * k by positivity]

/-- Uniform continuity on two closed sets gives it on the union. -/
theorem IsSupContinuous.union {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    {K K' : Set P} (hK : IsClosed K) (hK' : IsClosed K') {S : P → ℝ × ℝ → F}
    (h : IsSupContinuous S K) (h' : IsSupContinuous S K') : IsSupContinuous S (K ∪ K') := by
  intro τ₀ hτ₀ ε hε
  have aux : ∀ {A : Set P}, IsClosed A → IsSupContinuous S A →
      ∀ᶠ τ in 𝓝[A] τ₀, ∀ p ∈ strip, ‖S τ p - S τ₀ p‖ ≤ ε := by
    intro A hA hS
    by_cases hm : τ₀ ∈ A
    · exact hS τ₀ hm ε hε
    · filter_upwards [inter_mem_nhdsWithin A (hA.isOpen_compl.mem_nhds hm)] with τ hτ
      exact absurd hτ.1 hτ.2
  rw [nhdsWithin_union, eventually_sup]
  exact ⟨aux hK h, aux hK' h'⟩

/-- A uniformly continuous family stays so after a continuous change of the parameter. -/
theorem IsSupContinuous.comp {P P' F : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [NormedAddCommGroup F] {K : Set P} {K' : Set P'} {S : P → ℝ × ℝ → F}
    (h : IsSupContinuous S K) {g : P' → P} (hg : ContinuousOn g K') (hm : MapsTo g K' K) :
    IsSupContinuous (fun τ => S (g τ)) K' := fun τ₀ hτ₀ ε hε =>
  ((hg τ₀ hτ₀).tendsto_nhdsWithin hm).eventually (h (g τ₀) (hm hτ₀) ε hε)

/-- The family depends only on its values on the strip. -/
theorem IsSupContinuous.congr {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    {K : Set P} {S S' : P → ℝ × ℝ → F} (h : IsSupContinuous S K)
    (he : ∀ τ ∈ K, EqOn (S' τ) (S τ) strip) : IsSupContinuous S' K := fun τ₀ hτ₀ ε hε => by
  filter_upwards [h τ₀ hτ₀ ε hε, self_mem_nhdsWithin] with τ hτ hτK p hp
  rw [he τ hτK hp, he τ₀ hτ₀ hp]
  exact hτ p hp

/-- A family that does not depend on the parameter. -/
theorem isSupContinuous_const {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F] {K : Set P}
    (S : ℝ × ℝ → F) : IsSupContinuous (fun _ : P => S) K :=
  fun _ _ ε hε => Filter.Eventually.of_forall fun _ p _ => by simpa using hε.le

end FloerAnalysis.Orientation
