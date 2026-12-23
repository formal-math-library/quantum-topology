/-
Flatness and ħ-adic completeness of modules of quantum series.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Flatness and completeness of modules of quantum series

The module of quantum series is torsion free over `ℝ[[ħ]]`, so every module that embeds in it is
flat.  A module embedded in it whose image is stable under division by `ħ` and under limits taken
order by order in `ħ` is `ħ`-adically complete.

## Main statements

* `BVTheory.QuantumSeries.flat_of_injective`: a module that embeds in quantum series is flat.
* `BVTheory.QuantumSeries.isAdicComplete_of_injective`: the criterion for completeness.
-/

open PowerSeries

noncomputable section

universe u v

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

namespace QuantumSeries

theorem X_pow_smul_apply (m : ℕ) (O : QuantumSeries G) (a : ℕ × ℕ) (Φ : Parametrix G)
    (s : Kernel T.bundle a.2) :
    ((X : PowerSeries ℝ) ^ m • O) a Φ s = if m ≤ a.1 then O (a.1 - m, a.2) Φ s else 0 := by
  rw [smul_apply, coeff_X_pow_mul']
  simp

theorem X_pow_smul_add (m i k : ℕ) (O : QuantumSeries G) :
    ((X : PowerSeries ℝ) ^ m • O) (m + i, k) = O (i, k) := by
  funext Φ s
  rw [X_pow_smul_apply, if_pos (by simp)]
  exact congrArg (fun j => O (j, k) Φ s) (Nat.add_sub_cancel_left m i)

theorem X_pow_smul_of_lt {m : ℕ} (O : QuantumSeries G) {a : ℕ × ℕ} (h : a.1 < m) :
    ((X : PowerSeries ℝ) ^ m • O) a = 0 := by
  funext Φ s
  rw [X_pow_smul_apply, if_neg (not_le.2 h)]
  rfl

/-- A series that vanishes below order `m` is `ħ ^ m` times a series. -/
theorem exists_eq_X_pow_smul {m : ℕ} {O : QuantumSeries G}
    (h : ∀ a : ℕ × ℕ, a.1 < m → O a = 0) :
    ∃ O' : QuantumSeries G, O = (X : PowerSeries ℝ) ^ m • O' := by
  refine ⟨fun a => O (m + a.1, a.2), funext fun ⟨i, k⟩ => ?_⟩
  rcases lt_or_ge i m with hi | hi
  · exact (h (i, k) hi).trans (X_pow_smul_of_lt _ (a := (i, k)) hi).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (X_pow_smul_add m j k fun a => O (m + a.1, a.2)).symm

instance : Module.IsTorsionFree (PowerSeries ℝ) (QuantumSeries G) :=
  Module.IsTorsionFree.of_smul_eq_zero fun c O h => by
    refine or_iff_not_imp_left.2 fun hc => funext fun ⟨i, k⟩ => funext fun Φ => funext fun s => ?_
    have hprod : c * PowerSeries.mk (fun j => O (j, k) Φ s) = 0 := by
      ext j
      have := congrFun (congrFun (congrFun h (j, k)) Φ) s
      rw [smul_apply] at this
      rw [map_zero]
      exact this
    have := congrArg (PowerSeries.coeff i) ((mul_eq_zero.1 hprod).resolve_left hc)
    rw [coeff_mk, map_zero] at this
    exact this

variable {N : Type v} [AddCommGroup N] [Module (PowerSeries ℝ) N]
  {e : N →ₗ[PowerSeries ℝ] QuantumSeries G}

/-- A module that embeds in quantum series is flat over `ℝ[[ħ]]`. -/
theorem flat_of_injective (he : Function.Injective e) : Module.Flat (PowerSeries ℝ) N :=
  haveI : Module.IsTorsionFree (PowerSeries ℝ) N :=
    Module.IsTorsionFree.of_smul_eq_zero fun c x h => by
      have h0 : c • e x = 0 := by rw [← map_smul, h, map_zero]
      rcases smul_eq_zero.1 h0 with hc | hx
      · exact Or.inl hc
      · exact Or.inr (he (hx.trans (map_zero e).symm))
  inferInstance

private theorem mem_span_X_pow_smul_top_iff (m : ℕ) (x : N) :
    x ∈ Ideal.span {(X : PowerSeries ℝ)} ^ m • (⊤ : Submodule (PowerSeries ℝ) N) ↔
      ∃ y, (X : PowerSeries ℝ) ^ m • y = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- A module embedded in quantum series is `ħ`-adically complete when its image is stable under
division by `ħ` and contains, with each sequence of its members, the series that agrees in every
order with the members of high enough index, if there is one. -/
theorem isAdicComplete_of_injective (he : Function.Injective e)
    (hdiv : ∀ O : QuantumSeries G, (X : PowerSeries ℝ) • O ∈ Set.range e → O ∈ Set.range e)
    (hlim : ∀ f : ℕ → QuantumSeries G, (∀ m, f m ∈ Set.range e) →
      (∀ (a : ℕ × ℕ) (m : ℕ), a.1 < m → f m a = f (a.1 + 1) a) →
        (fun a => f (a.1 + 1) a : QuantumSeries G) ∈ Set.range e) :
    IsAdicComplete (Ideal.span {(X : PowerSeries ℝ)}) N := by
  have hdivPow : ∀ (m : ℕ) (O : QuantumSeries G),
      (X : PowerSeries ℝ) ^ m • O ∈ Set.range e → O ∈ Set.range e := by
    intro m
    induction m with
    | zero => intro O hO; simpa using hO
    | succ m ih =>
      intro O hO
      rw [pow_succ, mul_smul] at hO
      exact hdiv O (ih _ hO)
  have hH : IsHausdorff (Ideal.span {(X : PowerSeries ℝ)}) N := by
    refine ⟨fun x hx => he ?_⟩
    rw [map_zero]
    funext a
    obtain ⟨y, hy⟩ := (mem_span_X_pow_smul_top_iff (a.1 + 1) x).1
      (by simpa [SModEq.zero] using hx (a.1 + 1))
    rw [← hy, map_smul, X_pow_smul_of_lt _ (Nat.lt_succ_self _)]
    rfl
  have hP : IsPrecomplete (Ideal.span {(X : PowerSeries ℝ)}) N := by
    refine ⟨fun f hf => ?_⟩
    have key : ∀ {m m' : ℕ}, m ≤ m' → ∀ a : ℕ × ℕ, a.1 < m → e (f m') a = e (f m) a := by
      intro m m' h a ha
      obtain ⟨y, hy⟩ := (mem_span_X_pow_smul_top_iff m _).1 (SModEq.sub_mem.1 (hf h))
      have h0 := congrFun (congrArg e hy) a
      rw [map_smul, map_sub, X_pow_smul_of_lt _ ha] at h0
      exact (sub_eq_zero.1 h0.symm).symm
    obtain ⟨L, hL⟩ := hlim (fun m => e (f m)) (fun m => ⟨f m, rfl⟩)
      fun a m ha => key (Nat.succ_le_of_lt ha) a (Nat.lt_succ_self _)
    refine ⟨L, fun m => SModEq.sub_mem.2 ((mem_span_X_pow_smul_top_iff m _).2 ?_)⟩
    obtain ⟨O', hO'⟩ := exists_eq_X_pow_smul (O := e (f m - L)) (m := m) fun a ha => by
      rw [map_sub]
      show e (f m) a - e L a = 0
      rw [congrFun hL a, sub_eq_zero]
      exact key (Nat.succ_le_of_lt ha) a (Nat.lt_succ_self _)
    obtain ⟨y, hy⟩ := hdivPow m O' ⟨f m - L, hO'⟩
    exact ⟨y, he (by rw [map_smul, hy, hO'])⟩
  exact IsAdicComplete.mk

end QuantumSeries

end BVTheory
