/-
Continuous logarithms of nowhere vanishing complex functions: algebra, gluing over closed
sets, invariance under homotopy, existence on compact star-shaped sets.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Continuous logarithms

A complex function `f` has a continuous logarithm on a set `s` when `f = exp ∘ φ` on `s` for some
`φ` that is continuous on `s`.  The nowhere vanishing continuous functions on a space modulo
those with a continuous logarithm form a group (the first cohomotopy group, or Bruschlinsky
group), which for reasonable compact spaces is the first integral cohomology group.  This file
contains the elementary theory needed to compute it for explicit spaces, without paths,
coverings or homology.

## Main results

* `ContinuousLog.HasLogOn`: the predicate.
* `ContinuousLog.HasLogOn.union`: logarithms on two closed sets with preconnected intersection
  can be glued.
* `ContinuousLog.exists_log_of_homotopy`: along a homotopy of nowhere vanishing functions on a
  compact set, the quotient of the two ends has a continuous logarithm.
* `ContinuousLog.hasLogOn_of_isCompact_starConvex`: every nowhere vanishing continuous function
  on a compact star-shaped set has a continuous logarithm.
-/

open Set Complex

namespace ContinuousLog

section Basic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The function `f` has a continuous logarithm on `s`: there is a function `φ`, continuous on
`s`, with `f x = exp (φ x)` for all `x ∈ s`. -/
def HasLogOn (f : X → ℂ) (s : Set X) : Prop :=
  ∃ φ : X → ℂ, ContinuousOn φ s ∧ ∀ x ∈ s, f x = Complex.exp (φ x)

/-- A function with a continuous logarithm on `s` has one on every subset of `s`. -/
theorem HasLogOn.mono {f : X → ℂ} {s t : Set X} (h : HasLogOn f s) (hts : t ⊆ s) :
    HasLogOn f t := by
  obtain ⟨φ, hφ, hf⟩ := h
  exact ⟨φ, hφ.mono hts, fun x hx => hf x (hts hx)⟩

/-- Having a continuous logarithm on `s` depends only on the values on `s`. -/
theorem HasLogOn.congr {f g : X → ℂ} {s : Set X} (h : HasLogOn f s)
    (hfg : ∀ x ∈ s, g x = f x) : HasLogOn g s := by
  obtain ⟨φ, hφ, hf⟩ := h
  exact ⟨φ, hφ, fun x hx => (hfg x hx).trans (hf x hx)⟩

/-- A function with a continuous logarithm on `s` does not vanish on `s`. -/
theorem HasLogOn.ne_zero {f : X → ℂ} {s : Set X} (h : HasLogOn f s) {x : X} (hx : x ∈ s) :
    f x ≠ 0 := by
  obtain ⟨φ, -, hf⟩ := h
  rw [hf x hx]
  exact Complex.exp_ne_zero _

/-- The exponential of a function continuous on `s` has a continuous logarithm on `s`. -/
theorem hasLogOn_exp {φ : X → ℂ} {s : Set X} (hφ : ContinuousOn φ s) :
    HasLogOn (fun x => Complex.exp (φ x)) s :=
  ⟨φ, hφ, fun _ _ => rfl⟩

/-- A nonzero constant has a continuous logarithm on every set. -/
theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) (s : Set X) : HasLogOn (fun _ : X => c) s :=
  ⟨fun _ => Complex.log c, continuousOn_const, fun _ _ => (Complex.exp_log hc).symm⟩

/-- The product of two functions with continuous logarithms on `s` has one. -/
theorem HasLogOn.mul {f g : X → ℂ} {s : Set X} (hf : HasLogOn f s) (hg : HasLogOn g s) :
    HasLogOn (fun x => f x * g x) s := by
  obtain ⟨φ, hφ, hf⟩ := hf
  obtain ⟨ψ, hψ, hg⟩ := hg
  exact ⟨fun x => φ x + ψ x, hφ.add hψ, fun x hx => by
    simp only [hf x hx, hg x hx, Complex.exp_add]⟩

/-- The inverse of a function with a continuous logarithm on `s` has one. -/
theorem HasLogOn.inv {f : X → ℂ} {s : Set X} (hf : HasLogOn f s) :
    HasLogOn (fun x => (f x)⁻¹) s := by
  obtain ⟨φ, hφ, hf⟩ := hf
  exact ⟨fun x => -φ x, hφ.neg, fun x hx => by simp only [hf x hx, Complex.exp_neg]⟩

/-- The quotient of two functions with continuous logarithms on `s` has one. -/
theorem HasLogOn.div {f g : X → ℂ} {s : Set X} (hf : HasLogOn f s) (hg : HasLogOn g s) :
    HasLogOn (fun x => f x / g x) s := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- Integer powers of a function with a continuous logarithm on `s` have one. -/
theorem HasLogOn.zpow {f : X → ℂ} {s : Set X} (hf : HasLogOn f s) (n : ℤ) :
    HasLogOn (fun x => f x ^ n) s := by
  obtain ⟨φ, hφ, hf⟩ := hf
  refine ⟨fun x => n * φ x, continuousOn_const.mul hφ, fun x hx => ?_⟩
  simp only [hf x hx, ← Complex.exp_int_mul]

/-- A finite product of functions with continuous logarithms on `s` has one. -/
theorem hasLogOn_prod {ι : Type*} (t : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ t, HasLogOn (f i) s) : HasLogOn (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasLogOn_const (X := X) one_ne_zero s
  | insert i t hi ih =>
    have h1 := (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine h1.congr fun x _ => ?_
    rw [Finset.prod_insert hi]

/-- Continuous logarithms pull back along maps that are continuous on the source set. -/
theorem HasLogOn.comp {f : Y → ℂ} {t : Set Y} (hf : HasLogOn f t) {g : X → Y} {s : Set X}
    (hg : ContinuousOn g s) (hst : MapsTo g s t) : HasLogOn (fun x => f (g x)) s := by
  obtain ⟨φ, hφ, hf⟩ := hf
  exact ⟨fun x => φ (g x), hφ.comp hg hst, fun x hx => hf (g x) (hst hx)⟩

/-- A function with a continuous logarithm on `s` is continuous on `s`. -/
theorem HasLogOn.continuousOn {f : X → ℂ} {s : Set X} (h : HasLogOn f s) : ContinuousOn f s := by
  obtain ⟨φ, hφ, hf⟩ := h
  exact (Complex.continuous_exp.comp_continuousOn hφ).congr hf

/-- Two continuous logarithms of the same function on a preconnected set differ by a constant
integer multiple of `2 π i`. -/
theorem exists_int_of_exp_eq {s : Set X} (hs : IsPreconnected s) {φ ψ : X → ℂ}
    (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s)
    (h : ∀ x ∈ s, Complex.exp (φ x) = Complex.exp (ψ x)) {x₀ : X} (hx₀ : x₀ ∈ s) :
    ∃ n : ℤ, ∀ x ∈ s, φ x = ψ x + n * (2 * Real.pi * Complex.I) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x₀ hx₀)
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x hx)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  -- the real function `x ↦ re ((φ x - ψ x) / (2 π i))` is continuous with integer values
  let δ : X → ℝ := fun y => ((φ y - ψ y) / (2 * Real.pi * Complex.I)).re
  have hδc : ContinuousOn δ s :=
    Complex.continuous_re.comp_continuousOn ((hφ.sub hψ).div_const _)
  have hδ : MapsTo δ s (Set.range ((↑) : ℤ → ℝ)) := by
    intro y hy
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h y hy)
    refine ⟨k, ?_⟩
    simp only [δ]
    rw [hk, add_sub_cancel_left, mul_div_assoc, div_self h2pi, mul_one]
    simp
  have hconst : δ x = δ x₀ :=
    hs.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range hδc hδ
      hx hx₀
  have hx' : δ x = m := by
    simp only [δ]
    rw [hm, add_sub_cancel_left, mul_div_assoc, div_self h2pi, mul_one]
    simp
  have hx₀' : δ x₀ = n := by
    simp only [δ]
    rw [hn, add_sub_cancel_left, mul_div_assoc, div_self h2pi, mul_one]
    simp
  have hmn : m = n := by
    have : (m : ℝ) = n := by rw [← hx', ← hx₀', hconst]
    exact_mod_cast this
  rw [hm, hmn]

/-- **Gluing.** If `f` has continuous logarithms on two closed sets whose intersection is
preconnected, then it has one on their union. -/
theorem HasLogOn.union {f : X → ℂ} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : IsPreconnected (A ∩ B)) (h₁ : HasLogOn f A) (h₂ : HasLogOn f B) :
    HasLogOn f (A ∪ B) := by
  classical
  obtain ⟨φ, hφ, hf₁⟩ := h₁
  obtain ⟨ψ, hψ, hf₂⟩ := h₂
  rcases (A ∩ B).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · -- disjoint closed sets: take `φ` on `A` and `ψ` elsewhere
    refine ⟨fun x => if x ∈ A then φ x else ψ x, ?_, ?_⟩
    · refine ContinuousOn.union_of_isClosed (hφ.congr fun x hx => by simp [hx])
        (hψ.congr fun x hx => ?_) hA hB
      have : x ∉ A := fun hxA => by
        have : x ∈ A ∩ B := ⟨hxA, hx⟩
        rw [hempty] at this
        exact this
      simp [this]
    · rintro x (hx | hx)
      · simp [hx, hf₁ x hx]
      · have : x ∉ A := fun hxA => by
          have : x ∈ A ∩ B := ⟨hxA, hx⟩
          rw [hempty] at this
          exact this
        simp [this, hf₂ x hx]
  · obtain ⟨n, hn⟩ := exists_int_of_exp_eq hAB (hφ.mono inter_subset_left)
      (hψ.mono inter_subset_right)
      (fun x hx => by rw [← hf₁ x hx.1, ← hf₂ x hx.2]) hx₀
    refine ⟨fun x => if x ∈ A then φ x else ψ x + n * (2 * Real.pi * Complex.I), ?_, ?_⟩
    · refine ContinuousOn.union_of_isClosed (hφ.congr fun x hx => by simp [hx])
        ((hψ.add (continuousOn_const (c := (n : ℂ) * (2 * Real.pi * Complex.I)))).congr
          fun x hx => ?_) hA hB
      by_cases hxA : x ∈ A
      · simp [hxA, hn x ⟨hxA, hx⟩]
      · simp [hxA]
    · rintro x (hx | hx)
      · simp [hx, hf₁ x hx]
      · by_cases hxA : x ∈ A
        · simp [hxA, hf₁ x hxA]
        · simp only [hxA, if_false]
          rw [Complex.exp_add, ← hf₂ x hx, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Basic

section Homotopy

variable {X : Type*} [PseudoMetricSpace X]

/-- **Homotopy invariance.** Let `s` be compact and let `H` be continuous and nowhere zero on
`s × [0, 1]`.  Then `H (x, 1) = H (x, 0) * exp (ψ x)` on `s` for some `ψ` continuous on `s`. -/
theorem exists_log_of_homotopy {s : Set X} (hs : IsCompact s) (H : X × ℝ → ℂ)
    (hH : ContinuousOn H (s ×ˢ Icc (0 : ℝ) 1)) (h0 : ∀ z ∈ s ×ˢ Icc (0 : ℝ) 1, H z ≠ 0) :
    ∃ ψ : X → ℂ, ContinuousOn ψ s ∧ ∀ x ∈ s, H (x, 1) = H (x, 0) * Complex.exp (ψ x) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ => 0, continuousOn_empty _, fun x hx => (notMem_empty x hx).elim⟩
  have hK : IsCompact (s ×ˢ Icc (0 : ℝ) 1) := hs.prod isCompact_Icc
  have hKne : (s ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(x₀, 0), hx₀, by simp⟩
  -- a positive lower bound for `‖H‖`
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hH)
  set δ : ℝ := ‖H z₀‖ with hδ
  have hδpos : 0 < δ := norm_pos_iff.2 (h0 z₀ hz₀)
  have hδle : ∀ z ∈ s ×ˢ Icc (0 : ℝ) 1, δ ≤ ‖H z‖ := fun z hz => hmin hz
  -- uniform continuity
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hH) δ hδpos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let t : ℕ → ℝ := fun k => (k : ℝ) / ((N : ℝ) + 1)
  have ht_mem : ∀ k, k ≤ N + 1 → t k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    exact_mod_cast hk
  let R : ℕ → X → ℂ := fun k x => H (x, t (k + 1)) / H (x, t k)
  have hRcont : ∀ k, k < N + 1 → ContinuousOn (R k) s := by
    intro k hk
    have h1 : ContinuousOn (fun x : X => H (x, t (k + 1))) s :=
      hH.comp (by fun_prop) fun x hx => ⟨hx, ht_mem (k + 1) (by omega)⟩
    have h2 : ContinuousOn (fun x : X => H (x, t k)) s :=
      hH.comp (by fun_prop) fun x hx => ⟨hx, ht_mem k (by omega)⟩
    exact h1.div h2 fun x hx => h0 (x, t k) ⟨hx, ht_mem k (by omega)⟩
  have hRslit : ∀ k, k < N + 1 → ∀ x ∈ s, R k x ∈ Complex.slitPlane := by
    intro k hk x hx
    have hk1 : (x, t (k + 1)) ∈ s ×ˢ Icc (0 : ℝ) 1 := ⟨hx, ht_mem (k + 1) (by omega)⟩
    have hk0 : (x, t k) ∈ s ×ˢ Icc (0 : ℝ) 1 := ⟨hx, ht_mem k (by omega)⟩
    have hdist : dist (x, t (k + 1)) (x, t k) < η := by
      have : t (k + 1) - t k = 1 / ((N : ℝ) + 1) := by
        simp only [t]
        push_cast
        field_simp
        ring
      rw [Prod.dist_eq]
      refine max_lt (by simpa using hη) ?_
      rw [Real.dist_eq, this, abs_of_pos (by positivity)]
      exact hN
    have hlt : ‖H (x, t (k + 1)) - H (x, t k)‖ < δ := by
      simpa [dist_eq_norm] using hunif _ hk1 _ hk0 hdist
    have hne : H (x, t k) ≠ 0 := h0 _ hk0
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm]
    have : R k x - 1 = (H (x, t (k + 1)) - H (x, t k)) / H (x, t k) := by
      simp only [R]
      field_simp
    rw [this, norm_div, div_lt_one (norm_pos_iff.2 hne)]
    exact lt_of_lt_of_le hlt (hδle _ hk0)
  refine ⟨fun x => ∑ k ∈ Finset.range (N + 1), Complex.log (R k x), ?_, fun x hx => ?_⟩
  · refine continuousOn_finsetSum _ fun k hk => ?_
    have hk' : k < N + 1 := Finset.mem_range.1 hk
    exact (hRcont k hk').clog (hRslit k hk')
  · rw [Complex.exp_sum]
    have hprod : ∏ k ∈ Finset.range (N + 1), Complex.exp (Complex.log (R k x))
        = ∏ k ∈ Finset.range (N + 1), H (x, t (k + 1)) / H (x, t k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k < N + 1 := Finset.mem_range.1 hk
      exact Complex.exp_log (Complex.slitPlane_ne_zero (hRslit k hk' x hx))
    have htel : ∀ n, n ≤ N + 1 →
        ∏ k ∈ Finset.range n, H (x, t (k + 1)) / H (x, t k) = H (x, t n) / H (x, t 0) := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [Finset.prod_range_zero, div_self (h0 _ ⟨hx, ht_mem 0 (by omega)⟩)]
      | succ n ih =>
        intro hn
        rw [Finset.prod_range_succ, ih (by omega)]
        have h1 : H (x, t n) ≠ 0 := h0 _ ⟨hx, ht_mem n (by omega)⟩
        have h2 : H (x, t 0) ≠ 0 := h0 _ ⟨hx, ht_mem 0 (by omega)⟩
        field_simp
    rw [hprod, htel (N + 1) le_rfl]
    have ht0 : t 0 = 0 := by simp [t]
    have ht1 : t (N + 1) = 1 := by
      simp only [t]
      push_cast
      exact div_self hNpos.ne'
    rw [ht0, ht1]
    have hne : H (x, 0) ≠ 0 := h0 _ ⟨hx, by simp⟩
    field_simp

/-- If `H` is a homotopy of nowhere vanishing functions on the compact set `s` and its end
`H (·, 0)` has a continuous logarithm on `s`, so has its end `H (·, 1)`. -/
theorem HasLogOn.of_homotopy {s : Set X} (hs : IsCompact s) (H : X × ℝ → ℂ)
    (hH : ContinuousOn H (s ×ˢ Icc (0 : ℝ) 1)) (h0 : ∀ z ∈ s ×ˢ Icc (0 : ℝ) 1, H z ≠ 0)
    (hlog : HasLogOn (fun x => H (x, 0)) s) : HasLogOn (fun x => H (x, 1)) s := by
  obtain ⟨ψ, hψ, hH1⟩ := exists_log_of_homotopy hs H hH h0
  exact (hlog.mul (hasLogOn_exp hψ)).congr hH1

end Homotopy

section StarConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every continuous nowhere vanishing function on a compact star-shaped set has a continuous
logarithm. -/
theorem hasLogOn_of_isCompact_starConvex {s : Set E} (hs : IsCompact s) {x₀ : E}
    (hstar : StarConvex ℝ x₀ s) (hx₀ : x₀ ∈ s) {f : E → ℂ} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, f x ≠ 0) : HasLogOn f s := by
  have hmem : ∀ z ∈ s ×ˢ Icc (0 : ℝ) 1, x₀ + z.2 • (z.1 - x₀) ∈ s := by
    rintro ⟨x, t⟩ ⟨hx, ht0, ht1⟩
    exact hstar.add_smul_sub_mem hx ht0 ht1
  have hH : ContinuousOn (fun z : E × ℝ => f (x₀ + z.2 • (z.1 - x₀))) (s ×ˢ Icc (0 : ℝ) 1) :=
    hf.comp (by fun_prop) hmem
  have h := HasLogOn.of_homotopy hs (fun z : E × ℝ => f (x₀ + z.2 • (z.1 - x₀))) hH
    (fun z hz => h0 _ (hmem z hz))
    ((hasLogOn_const (h0 x₀ hx₀) s).congr fun x _ => by simp)
  exact h.congr fun x _ => by simp

/-- Every continuous nowhere vanishing function on a compact convex set has a continuous
logarithm. -/
theorem hasLogOn_of_isCompact_convex {s : Set E} (hs : IsCompact s) (hconv : Convex ℝ s)
    {f : E → ℂ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) : HasLogOn f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ => 0, continuousOn_empty _, fun x hx => (notMem_empty x hx).elim⟩
  · exact hasLogOn_of_isCompact_starConvex hs (hconv.starConvex hx₀) hx₀ hf h0

end StarConvex

end ContinuousLog
