/-
General position of curves in dimension at least four.
-/
import Canon.Lemmas.TopologicalFour.Immersion.GenericPush
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# General position of curves

In dimension at least four finitely many curves can be pushed a little so that no chord and no
velocity of them is parallel to the corresponding one of given curves.  So the straight lines
between corresponding points join the given curves to the pushed ones without a double point.

## Main results

* `FieldTheoryResults.FramedCurves.exists_weights_ne_zero`: generic weights remove zeros.
* `FieldTheoryResults.FramedCurves.exists_generic_target`: curves in general position to given ones.
-/

open MeasureTheory Module Set Function
open scoped Topology ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

/-- **Generic weights remove zeros.**  Countably many maps to a space of larger dimension, pushed
with weights along small vectors, vanish at no point where a weight does not. -/
theorem exists_weights_ne_zero {P D : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (hdim : finrank ℝ D < finrank ℝ P) {C : Type*} [Countable C] (f : C → D → P)
    (hf : ∀ c, Differentiable ℝ (f c)) {r : ℕ} (ρ : Fin r → C → D → ℝ)
    (hρ : ∀ k c, Differentiable ℝ (ρ k c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin r → P, (∀ k, ‖a k‖ < ε) ∧
      ∀ c x, (∃ k, ρ k c x ≠ 0) → f c x + ∑ k, ρ k c x • a k ≠ 0 := by
  induction r with
  | zero => exact ⟨0, fun k => k.elim0, fun c x ⟨k, _⟩ => k.elim0⟩
  | succ r ih =>
    obtain ⟨a, ha, hfa⟩ := ih (fun k => ρ k.castSucc) fun k => hρ k.castSucc
    let _ : MeasurableSpace P := borel P
    have : BorelSpace P := ⟨rfl⟩
    let μ : Measure P := MeasureTheory.Measure.addHaar
    have hae : ∀ᵐ b ∂μ, ∀ c x, ρ (Fin.last r) c x ≠ 0 →
        f c x + ∑ k : Fin r, ρ k.castSucc c x • a k + ρ (Fin.last r) c x • b ≠ 0 := by
      refine ae_all_iff.2 fun c => ?_
      have h := TopologicalFour.ae_forall_ne_of_finrank_lt μ (E := D) (F := Fin 0 → ℝ)
        (by rw [finrank_fin_fun]; exact hdim) (U := univ) (V := univ)
        (f := fun x => f c x + ∑ k : Fin r, ρ k.castSucc c x • a k) (g := fun _ => 0)
        (ρ := ρ (Fin.last r) c) (σ := fun _ => 0)
        (fun x _ => (hf c x).add (DifferentiableAt.fun_sum fun k _ =>
          (hρ k.castSucc c x).smul_const _))
        (fun _ _ => differentiableAt_const _) (fun x _ => hρ _ c x)
        fun _ _ => differentiableAt_const _
      filter_upwards [h] with b hb x hx h0
      exact hb x trivial 0 trivial hx (by simpa using h0)
    obtain ⟨b, hb, hbε⟩ := (μ.dense_of_ae hae).exists_mem_open Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hε⟩
    refine ⟨Fin.snoc a b, fun k => ?_, fun c x hx => ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa using hbε
      · simpa using ha k
    · rw [Fin.sum_univ_castSucc, ← add_assoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases h0 : ρ (Fin.last r) c x = 0
      · rw [h0, zero_smul, add_zero]
        obtain ⟨k, hk⟩ := hx
        refine hfa c x ⟨k.castPred fun h => hk (h ▸ h0), ?_⟩
        simpa using hk
      · exact hb c x h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Curves in general position.**  In dimension at least four finitely many curves `C i`, pushed
with two weights on each along small vectors, have no chord parallel to the corresponding chord of
given curves where the weights tell the points apart, and no velocity parallel to the corresponding
one where the weights change. -/
theorem exists_generic_target (hE : 4 ≤ finrank ℝ E) {ι κ : Type*} [Finite ι] [Finite κ]
    {A : κ → ι → ℝ → E} (hA : ∀ m i, ContDiff ℝ ∞ (A m i)) {C : ι → ℝ → E}
    (hC : ∀ i, ContDiff ℝ ∞ (C i)) {u : ι → Bool → ℝ → ℝ} (hu : ∀ i b, ContDiff ℝ ∞ (u i b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ι → Bool → E, (∀ i b, ‖a i b‖ < ε) ∧
      ∀ G : ι → ℝ → E, (∀ i t, G i t = C i t + ∑ b, u i b t • a i b) → ∀ m (r : ℝ),
        (∀ i j t t', i ≠ j → (∃ b, u i b t ≠ 0) → G i t - G j t' ≠ r • (A m i t - A m j t')) ∧
        (∀ i t t', (∃ b, u i b t ≠ u i b t') → G i t - G i t' ≠ r • (A m i t - A m i t')) ∧
        ∀ i t, (∃ b, deriv (u i b) t ≠ 0) → deriv (G i) t ≠ r • deriv (A m i) t := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin (ι × Bool)
  -- the weight of `(i, b)` on the curve `j`
  let w : ι × Bool → ι → ℝ → ℝ := fun k j t => if k.1 = j then u j k.2 t else 0
  have hw : ∀ k j, ContDiff ℝ ∞ (w k j) := fun k j => by
    by_cases h : k.1 = j
    · simpa [w, h] using hu j k.2
    · simpa [w, h] using contDiff_const
  let f : κ × ((ι × ι) ⊕ ι) → ℝ × ℝ × ℝ → E := fun c x => c.2.elim
    (fun p => C p.1 x.2.1 - C p.2 x.2.2 - x.1 • (A c.1 p.1 x.2.1 - A c.1 p.2 x.2.2))
    fun i => deriv (C i) x.2.1 - x.1 • deriv (A c.1 i) x.2.1
  let ρ : ι × Bool → κ × ((ι × ι) ⊕ ι) → ℝ × ℝ × ℝ → ℝ := fun k c x => c.2.elim
    (fun p => w k p.1 x.2.1 - w k p.2 x.2.2) fun i => deriv (w k i) x.2.1
  have h₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  have hf : ∀ c, Differentiable ℝ (f c) := by
    rintro ⟨m, ⟨i, j⟩ | i⟩
    · exact ((((hC i).comp h₁).sub ((hC j).comp h₂)).sub (contDiff_fst.smul
        (((hA m i).comp h₁).sub ((hA m j).comp h₂)))).differentiable (by simp)
    · exact (((contDiff_infty_iff_deriv.1 (hC i)).2.comp h₁).sub (contDiff_fst.smul
        ((contDiff_infty_iff_deriv.1 (hA m i)).2.comp h₁))).differentiable (by simp)
  have hρ : ∀ k c, Differentiable ℝ (ρ k c) := by
    rintro k ⟨m, ⟨i, j⟩ | i⟩
    · exact (((hw k i).comp h₁).sub ((hw k j).comp h₂)).differentiable (by simp)
    · exact ((contDiff_infty_iff_deriv.1 (hw k i)).2.comp h₁).differentiable (by simp)
  obtain ⟨a, ha, hfa⟩ := exists_weights_ne_zero (by simp; omega) f hf (fun k => ρ (e.symm k))
    (fun k => hρ _) hε
  have hsum : ∀ (v : ι → Bool → ℝ) (j : ι),
      ∑ k, (if (e.symm k).1 = j then v j (e.symm k).2 else 0) • a k = ∑ b, v j b • a (e (j, b)) :=
    fun v j => by
      refine ((e.sum_comp fun k => (if (e.symm k).1 = j then v j (e.symm k).2 else 0) •
        a k).symm.trans ?_)
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
  refine ⟨fun i b => a (e (i, b)), fun i b => ha _, fun G hG m r => ?_⟩
  have key : ∀ i j t t', (∃ k, w k i t ≠ w k j t') → G i t - G j t' ≠ r • (A m i t - A m j t') := by
    rintro i j t t' ⟨k, hk⟩ h
    refine hfa (m, .inl (i, j)) (r, t, t') ⟨e k, ?_⟩ ?_
    · simpa [ρ] using sub_ne_zero.2 hk
    · simp only [ρ, f, Sum.elim_inl, sub_smul, Finset.sum_sub_distrib, w]
      rw [hsum fun j b => u j b t, hsum fun j b => u j b t', ← h, hG, hG]
      abel
  refine ⟨fun i j t t' hij ⟨b, hb⟩ => key i j t t' ⟨(i, b), ?_⟩,
    fun i t t' ⟨b, hb⟩ => key i i t t' ⟨(i, b), ?_⟩, fun i t ⟨b, hb⟩ h => ?_⟩
  · simpa [w, hij] using hb
  · simpa [w] using hb
  · refine hfa (m, .inr i) (r, t, 0) ⟨e (i, b), ?_⟩ ?_
    · simpa [ρ, w] using hb
    · have hwk : ∀ k, deriv (w k i) t = if k.1 = i then deriv (u i k.2) t else 0 := fun k => by
        by_cases hk : k.1 = i <;> simp [w, hk]
      have hd : HasDerivAt (G i) (deriv (C i) t + ∑ b, deriv (u i b) t • a (e (i, b))) t :=
        (((hC i).differentiable (by simp) t).hasDerivAt.add (HasDerivAt.fun_sum fun b _ =>
          (((hu i b).differentiable (by simp) t).hasDerivAt.smul_const _))).congr_of_eventuallyEq
            (.of_forall (hG i))
      simp only [ρ, f, Sum.elim_inr, hwk]
      rw [hsum fun j b => deriv (u j b) t, ← h, hd.deriv]
      abel

end FieldTheoryResults.FramedCurves
