/-
Functions on the strip with all derivatives bounded, and their action on decaying sections.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bounded derivatives on the strip

## Main definitions

* `FloerAnalysis.Orientation.HasBoundedDeriv f s`: `f` is smooth on `s` with every derivative
  bounded there.

## Main results

* `FloerAnalysis.Orientation.HasBoundedDeriv.bilinear`,
  `FloerAnalysis.Orientation.HasBoundedDeriv.inverse`: products and inverses.
* `FloerAnalysis.Orientation.clm_apply_mem_stripTargets`: such a field of linear maps carries
  decaying sections to decaying sections.
-/

open Set HeegaardFloer
open scoped ContDiff Topology Pointwise

noncomputable section

namespace FloerAnalysis.Orientation

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The function is smooth on `s` and each of its derivatives within `s` is bounded there. -/
def HasBoundedDeriv (f : ℝ × ℝ → F) (s : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ ∞ f s ∧ ∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ s, ‖iteratedFDerivWithin ℝ n f s p‖ ≤ C

/-- Equal functions on a set have the same bounds. -/
theorem HasBoundedDeriv.congr {f g : ℝ × ℝ → F} {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s)
    (h : EqOn g f s) : HasBoundedDeriv g s := by
  refine ⟨hf.1.congr h, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 n
  exact ⟨C, fun p hp => by rw [iteratedFDerivWithin_congr h hp]; exact hC p hp⟩

/-- Sums have bounded derivatives. -/
theorem HasBoundedDeriv.add {f g : ℝ × ℝ → F} {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s)
    (hg : HasBoundedDeriv g s) (hs : UniqueDiffOn ℝ s) : HasBoundedDeriv (f + g) s := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 n
  obtain ⟨C', hC'⟩ := hg.2 n
  refine ⟨C + C', fun p hp => ?_⟩
  rw [iteratedFDerivWithin_add_apply ((hf.1 p hp).of_le (by exact_mod_cast le_top))
    ((hg.1 p hp).of_le (by exact_mod_cast le_top)) hs hp]
  exact (norm_add_le _ _).trans (add_le_add (hC p hp) (hC' p hp))

/-- Finitely many bounds have a common bound. -/
theorem exists_bound_le {f : ℝ × ℝ → F} {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ p ∈ s, ‖iteratedFDerivWithin ℝ i f s p‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := hf.2 0
    refine ⟨max C 1, le_max_right _ _, fun i hi p hp => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact (hC p hp).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C, hC1, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hf.2 (n + 1)
    refine ⟨max C C', hC1.trans (le_max_left _ _), fun i hi p hp => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · exact (hC i (Nat.le_of_lt_succ h) p hp).trans (le_max_left _ _)
    · obtain rfl : i = n + 1 := le_antisymm hi h
      exact (hC' p hp).trans (le_max_right _ _)

/-- Bilinear combinations have bounded derivatives. -/
theorem HasBoundedDeriv.bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : ℝ × ℝ → F} {g : ℝ × ℝ → G}
    {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s) (hg : HasBoundedDeriv g s)
    (hs : UniqueDiffOn ℝ s) : HasBoundedDeriv (fun p => B (f p) (g p)) s := by
  refine ⟨((B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1), fun n => ?_⟩
  obtain ⟨C, hC1, hC⟩ := exists_bound_le hf n
  obtain ⟨C', hC'1, hC'⟩ := exists_bound_le hg n
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C * C', fun p hp => ?_⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hf.1 hg.1 hs hp
    (by exact_mod_cast le_top)).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg B)
  gcongr
  · exact hC i (Finset.mem_range_succ_iff.1 hi) p hp
  · exact hC' _ (Nat.sub_le _ _) p hp

/-- A field of invertible maps with bounded derivatives and values in a compact set of invertible
maps has an inverse with bounded derivatives. -/
theorem HasBoundedDeriv.inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E →L[ℝ] E} {s : Set (ℝ × ℝ)} (hf : HasBoundedDeriv f s)
    (hs : UniqueDiffOn ℝ s) {K : Set (E →L[ℝ] E)} (hK : IsCompact K)
    (hKu : K ⊆ {a | IsUnit a}) (hfK : MapsTo f s K) :
    HasBoundedDeriv (fun p => Ring.inverse (f p)) s := by
  have hU : IsOpen {a : E →L[ℝ] E | IsUnit a} := Units.isOpen
  have hinv : ContDiffOn ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → _) {a | IsUnit a} := fun a ha => by
    obtain ⟨u, rfl⟩ := ha
    exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt
  refine ⟨hinv.comp hf.1 fun p hp => hKu (hfK hp), fun n => ?_⟩
  have hb : ∀ i : ℕ, ∃ C, ∀ a ∈ K,
      ‖iteratedFDerivWithin ℝ i (Ring.inverse : (E →L[ℝ] E) → _) {a | IsUnit a} a‖ ≤ C :=
    fun i => hK.exists_bound_of_continuousOn
      ((hinv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKu)
  choose c hc using hb
  obtain ⟨D, hD1, hD⟩ := exists_bound_le hf n
  refine ⟨n.factorial * (∑ i ∈ Finset.range (n + 1), |c i|) * D ^ n, fun p hp => ?_⟩
  refine norm_iteratedFDerivWithin_comp_le hinv hf.1 (by exact_mod_cast le_top) hU.uniqueDiffOn
    hs (fun q hq => hKu (hfK hq)) hp (fun i hi => ?_) fun i hi1 hi => ?_
  · exact ((hc i _ (hfK hp)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun j _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 hi))
  · exact (hD i hi p hp).trans (le_self_pow₀ hD1 (by omega))

/-- The end `t → +∞` or `t → -∞` beyond `R`, in the strip. -/
def endRegion (σ : ℤˣ) (R : ℝ) : Set (ℝ × ℝ) :=
  HeegaardFloer.strip ∩ {p | R < ((σ : ℤ) : ℝ) * p.2}

/-- An end region is cut out of the strip by an open set. -/
theorem isOpen_end (σ : ℤˣ) (R : ℝ) : IsOpen {p : ℝ × ℝ | R < ((σ : ℤ) : ℝ) * p.2} :=
  isOpen_lt continuous_const (continuous_const.mul continuous_snd)

/-- An end region has unique derivatives. -/
theorem uniqueDiffOn_endRegion (σ : ℤˣ) (R : ℝ) : UniqueDiffOn ℝ (endRegion σ R) :=
  uniqueDiffOn_strip.inter (isOpen_end σ R)

/-- Derivatives within an end region are those within the strip. -/
theorem iteratedFDerivWithin_endRegion {σ : ℤˣ} {R : ℝ} {p : ℝ × ℝ} (hp : p ∈ endRegion σ R)
    (f : ℝ × ℝ → F) (n : ℕ) : iteratedFDerivWithin ℝ n f (endRegion σ R) p =
      iteratedFDerivWithin ℝ n f HeegaardFloer.strip p :=
  iteratedFDerivWithin_inter_open (isOpen_end σ R) hp.2

/-- A smooth function with bounded derivatives at both ends has bounded derivatives. -/
theorem hasBoundedDeriv_of_ends {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip)
    {R R' : ℝ} (h₁ : HasBoundedDeriv f (endRegion 1 R))
    (h₂ : HasBoundedDeriv f (endRegion (-1) R')) : HasBoundedDeriv f HeegaardFloer.strip := by
  refine ⟨hf, fun n => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁.2 n
  obtain ⟨C₂, hC₂⟩ := h₂.2 n
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R') R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
      uniqueDiffOn_strip).mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max C₁ (max C₂ C₃), fun p hp => ?_⟩
  by_cases h : R < p.2
  · have hm : p ∈ endRegion 1 R := ⟨hp, by simpa using h⟩
    rw [← iteratedFDerivWithin_endRegion hm]
    exact (hC₁ p hm).trans (le_max_left _ _)
  by_cases h' : R' < -p.2
  · have hm : p ∈ endRegion (-1) R' := ⟨hp, by simpa using h'⟩
    rw [← iteratedFDerivWithin_endRegion hm]
    exact (hC₂ p hm).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hC₃ p ⟨hp.1, by linarith, not_lt.1 h⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Finitely many exponential bounds of a decaying section have a common rate. -/
theorem exists_uniform_decay {d : ℕ} {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) (n : ℕ) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ p ∈ HeegaardFloer.strip,
      ‖iteratedFDerivWithin ℝ i f HeegaardFloer.strip p‖ ≤ C * Real.exp (-δ * |p.2|) := by
  induction n with
  | zero =>
    obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 0
    refine ⟨δ, hδ, |C|, abs_nonneg _, fun i hi p hp => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact exp_bound_mono le_rfl _ (hC p hp)
  | succ n ih =>
    obtain ⟨δ, hδ, C, hC0, hC⟩ := ih
    obtain ⟨δ', hδ', C', hC'⟩ := hf.2.2 (n + 1)
    refine ⟨min δ δ', lt_min hδ hδ', |C| + |C'|, by positivity, fun i hi p hp => ?_⟩
    have h0 := Real.exp_nonneg (-min δ δ' * |p.2|)
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · refine (exp_bound_mono (min_le_left δ δ') _ (hC i (Nat.le_of_lt_succ h) p hp)).trans ?_
      gcongr
      simp
    · obtain rfl : i = n + 1 := le_antisymm hi h
      refine (exp_bound_mono (min_le_right δ δ') _ (hC' p hp)).trans ?_
      gcongr
      simp

open Classical in
/-- A field of linear maps with bounded derivatives carries decaying sections to decaying
sections. -/
theorem clm_apply_mem_stripTargets {d : ℕ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasBoundedDeriv A HeegaardFloer.strip) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) :
    (fun p => A p (f p)) ∈ stripTargets d := by
  refine ⟨fun p hp => by simp [hf.1 p hp], hA.1.clm_apply hf.2.1, fun n => ?_⟩
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_uniform_decay hf n
  obtain ⟨D, hD1, hD⟩ := exists_bound_le hA n
  refine ⟨δ, hδ, ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D * C, fun p hp => ?_⟩
  refine (norm_iteratedFDerivWithin_clm_apply hA.1 hf.2.1 uniqueDiffOn_strip hp
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_assoc, mul_assoc]
  have h1 := hD i (Finset.mem_range_succ_iff.1 hi) p hp
  have h2 := hC (n - i) (Nat.sub_le _ _) p hp
  have h3 : (0 : ℝ) ≤ D := zero_le_one.trans hD1
  rw [← mul_assoc, ← mul_assoc, mul_assoc ((n.choose i : ℝ) * D)]
  gcongr

/-- The strip is invariant under shifts of time. -/
theorem vadd_strip (c : ℝ) : ((0 : ℝ), c) +ᵥ HeegaardFloer.strip = HeegaardFloer.strip := by
  ext ⟨s, t⟩
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp [HeegaardFloer.strip]

/-- Shifts of time keep decaying sections. -/
theorem stripShift_mem_stripTargets {d : ℕ} (c : ℝ) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) : stripShift c f ∈ stripTargets d := by
  have he : stripShift c f = fun p => f (p + ((0 : ℝ), -c)) := by
    funext p
    simp [stripShift, sub_eq_add_neg, Prod.add_def]
  refine ⟨fun p hp => hf.1 _ fun h => hp ⟨h.1, mem_univ _⟩,
    hf.2.1.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩, fun n => ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 n
  refine ⟨δ, hδ, |C| * Real.exp (δ * |c|), fun p hp => ?_⟩
  have hd : iteratedFDerivWithin ℝ n (stripShift c f) HeegaardFloer.strip p =
      iteratedFDerivWithin ℝ n f HeegaardFloer.strip (p + ((0 : ℝ), -c)) := by
    rw [he, iteratedFDerivWithin_comp_add_right n, vadd_strip]
  rw [hd, mul_assoc, ← Real.exp_add]
  refine (hC _ ⟨by simpa using hp.1, mem_univ _⟩).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)).trans ?_
  gcongr
  have h := abs_sub_abs_le_abs_sub p.2 c
  simp only [Prod.snd_add]
  rw [← sub_eq_add_neg]
  nlinarith

end FloerAnalysis.Orientation
