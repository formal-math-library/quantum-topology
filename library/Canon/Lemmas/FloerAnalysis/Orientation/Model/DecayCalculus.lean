/-
Functions on the strip that decay exponentially with their derivatives.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.BoundedDeriv

/-!
# Exponential decay with derivatives

## Main definitions

* `FloerAnalysis.Orientation.IsDecaying m f`: `f` is `C^m` on the strip and its derivatives up to
  order `m` decay exponentially.

## Main results

* `FloerAnalysis.Orientation.IsDecaying.succ`: a function is one order better than its derivative.
-/

open Set HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The function is `C^m` on the strip, with derivatives up to the order `m` decaying
exponentially. -/
def IsDecaying (m : ℕ) (f : ℝ × ℝ → F) : Prop :=
  ContDiffOn ℝ m f HeegaardFloer.strip ∧ ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ p ∈ HeegaardFloer.strip,
    ‖iteratedFDerivWithin ℝ j f HeegaardFloer.strip p‖ ≤ C * Real.exp (-δ * |p.2|)

theorem IsDecaying.mono {m k : ℕ} {f : ℝ × ℝ → F} (hf : IsDecaying m f) (hk : k ≤ m) :
    IsDecaying k f := by
  obtain ⟨hc, δ, hδ, C, hC0, hC⟩ := hf
  exact ⟨hc.of_le (by exact_mod_cast hk), δ, hδ, C, hC0, fun j hj => hC j (hj.trans hk)⟩

theorem IsDecaying.congr {m : ℕ} {f g : ℝ × ℝ → F} (hf : IsDecaying m f)
    (h : EqOn g f HeegaardFloer.strip) : IsDecaying m g := by
  obtain ⟨hc, δ, hδ, C, hC0, hC⟩ := hf
  exact ⟨hc.congr h, δ, hδ, C, hC0, fun j hj p hp => by
    rw [iteratedFDerivWithin_congr h hp]; exact hC j hj p hp⟩

theorem IsDecaying.zero {m : ℕ} : IsDecaying m (fun _ : ℝ × ℝ => (0 : F)) :=
  ⟨contDiffOn_const, 1, one_pos, 0, le_rfl, fun j _ p _ => by
    rw [iteratedFDerivWithin_fun_zero]; simp⟩

theorem IsDecaying.add {m : ℕ} {f g : ℝ × ℝ → F} (hf : IsDecaying m f) (hg : IsDecaying m g) :
    IsDecaying m fun p => f p + g p := by
  obtain ⟨hfc, δ, hδ, C, hC0, hC⟩ := hf
  obtain ⟨hgc, δ', hδ', C', hC0', hC'⟩ := hg
  refine ⟨hfc.add hgc, min δ δ', lt_min hδ hδ', |C| + |C'|, by positivity, fun j hj p hp => ?_⟩
  rw [show (fun p => f p + g p) = f + g from rfl,
    iteratedFDerivWithin_add_apply ((hfc p hp).of_le (by exact_mod_cast hj))
      ((hgc p hp).of_le (by exact_mod_cast hj)) uniqueDiffOn_strip hp, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (exp_bound_mono (min_le_left _ _) _ (hC j hj p hp))
    (exp_bound_mono (min_le_right _ _) _ (hC' j hj p hp)))

theorem IsDecaying.sum {ι : Type*} (s : Finset ι) {m : ℕ} {f : ι → ℝ × ℝ → F}
    (hf : ∀ i ∈ s, IsDecaying m (f i)) : IsDecaying m fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDecaying.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A linear map of the values. -/
theorem IsDecaying.clm_comp {m : ℕ} {f : ℝ × ℝ → F} (L : F →L[ℝ] G) (hf : IsDecaying m f) :
    IsDecaying m fun p => L (f p) := by
  obtain ⟨hc, δ, hδ, C, hC0, hC⟩ := hf
  refine ⟨L.contDiff.comp_contDiffOn hc, δ, hδ, ‖L‖ * C, by positivity, fun j hj p hp => ?_⟩
  refine (L.norm_iteratedFDerivWithin_comp_left (hc p hp) uniqueDiffOn_strip hp
    (by exact_mod_cast hj)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j hj p hp) (norm_nonneg L)

/-- Multiplication by a function with bounded derivatives. -/
theorem IsDecaying.bilinear {m : ℕ} (B : F →L[ℝ] G →L[ℝ] H) {f : ℝ × ℝ → F} {g : ℝ × ℝ → G}
    (hf : HasBoundedDeriv f HeegaardFloer.strip) (hg : IsDecaying m g) :
    IsDecaying m fun p => B (f p) (g p) := by
  obtain ⟨hgc, δ, hδ, C, hC0, hC⟩ := hg
  have hfc : ContDiffOn ℝ m f HeegaardFloer.strip := hf.1.of_le (by exact_mod_cast le_top)
  obtain ⟨D, hD1, hD⟩ := exists_bound_le hf m
  have hD0 : (0 : ℝ) ≤ D := zero_le_one.trans hD1
  refine ⟨(B.contDiff.comp_contDiffOn hfc).clm_apply hgc, δ, hδ,
    ‖B‖ * ((2 : ℝ) ^ m * D * C), by positivity, fun j hj p hp => ?_⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hfc hgc uniqueDiffOn_strip hp
    (by exact_mod_cast hj)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (D * C * Real.exp (-δ * |p.2|)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc, mul_assoc D C]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (hD i ((Finset.mem_range_succ_iff.1 hi).trans hj) p hp)
          (hC (j - i) ((Nat.sub_le _ _).trans hj) p hp) (norm_nonneg _) hD0) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * (D * C * Real.exp (-δ * |p.2|)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
    _ ≤ _ := by
        rw [mul_assoc ((2 : ℝ) ^ m), mul_assoc ((2 : ℝ) ^ m)]
        gcongr
        norm_num

/-- The derivative loses one order. -/
theorem IsDecaying.fderiv {m : ℕ} {f : ℝ × ℝ → F} (hf : IsDecaying (m + 1) f) :
    IsDecaying m (fderivWithin ℝ f HeegaardFloer.strip) := by
  obtain ⟨hc, δ, hδ, C, hC0, hC⟩ := hf
  refine ⟨hc.fderivWithin uniqueDiffOn_strip (by norm_cast), δ, hδ, C, hC0, fun j hj p hp => ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_strip hp]
  exact hC (j + 1) (Nat.succ_le_succ hj) p hp

/-- A differentiable decaying function with derivative decaying to order `m` decays to order
`m + 1`. -/
theorem IsDecaying.succ {m : ℕ} {f : ℝ × ℝ → F} (h0 : IsDecaying 0 f)
    (hd : DifferentiableOn ℝ f HeegaardFloer.strip)
    (h : IsDecaying m (fderivWithin ℝ f HeegaardFloer.strip)) : IsDecaying (m + 1) f := by
  obtain ⟨-, δ, hδ, C, hC0, hC⟩ := h0
  obtain ⟨hc', δ', hδ', C', hC0', hC'⟩ := h
  refine ⟨(contDiffOn_succ_iff_fderivWithin uniqueDiffOn_strip).2 ⟨hd, by simp, hc'⟩,
    min δ δ', lt_min hδ hδ', |C| + |C'|, by positivity, fun j hj p hp => ?_⟩
  rw [add_mul]
  rcases j with _ | i
  · exact (exp_bound_mono (min_le_left _ _) _ (hC 0 le_rfl p hp)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_strip hp]
    exact (exp_bound_mono (min_le_right _ _) _ (hC' i (Nat.le_of_succ_le_succ hj) p hp)).trans
      (le_add_of_nonneg_left (by positivity))

/-- A continuous function with an exponential bound decays to order zero. -/
theorem isDecaying_zero_of_bound {f : ℝ × ℝ → F} (hf : ContinuousOn f HeegaardFloer.strip)
    {δ C : ℝ} (hδ : 0 < δ) (hC : ∀ p ∈ HeegaardFloer.strip, ‖f p‖ ≤ C * Real.exp (-δ * |p.2|)) :
    IsDecaying 0 f := by
  refine ⟨contDiffOn_zero.2 hf, δ, hδ, |C|, abs_nonneg _, fun j hj p hp => ?_⟩
  obtain rfl : j = 0 := Nat.le_zero.1 hj
  rw [norm_iteratedFDerivWithin_zero]
  exact exp_bound_mono le_rfl _ (hC p hp)

/-- The decaying sections are those that decay to every order and vanish off the strip. -/
theorem mem_stripTargets_iff {d : ℕ} {f : ℝ × ℝ → Fin d → ℂ} : f ∈ stripTargets d ↔
    (∀ p ∉ HeegaardFloer.strip, f p = 0) ∧ ∀ m, IsDecaying m f := by
  refine ⟨fun hf => ⟨hf.1, fun m => ?_⟩, fun ⟨h0, h⟩ => ⟨h0, contDiffOn_infty.2 fun m => (h m).1,
    fun n => ?_⟩⟩
  · obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_uniform_decay hf m
    exact ⟨hf.2.1.of_le (by exact_mod_cast le_top), δ, hδ, C, hC0, hC⟩
  · obtain ⟨-, δ, hδ, C, -, hC⟩ := h n
    exact ⟨δ, hδ, C, hC n le_rfl⟩

end FloerAnalysis.Orientation
