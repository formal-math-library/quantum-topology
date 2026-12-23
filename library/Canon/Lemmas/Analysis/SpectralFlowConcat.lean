/-
The spectral flow of a concatenation of two paths of bounded self-adjoint operators.
-/
import Canon.Analysis.InnerProductSpace.PhillipsFlow
import Mathlib.Topology.Path

/-!
# Spectral flows add under concatenation

The spectral flow of a path of bounded self-adjoint operators
(`ContinuousLinearMap.IsSpectralFlow`) is counted on a subdivision of `[0, 1]` with windows.  The
same count over a part `[u, v]` of the interval is `ContinuousLinearMap.IsSpectralFlow.IsCountOn`;
counts over adjacent parts add up, and a count is carried along a monotone change of the
parameter.  So the concatenation of two paths has the sum of their spectral flows.

## Main results

* `ContinuousLinearMap.IsSpectralFlow.IsCountOn.append`: counts over `[u, v]` and `[v, w]` add up
  to a count over `[u, w]`.
* `ContinuousLinearMap.IsSpectralFlow.IsCountOn.trans`: if `n` is counted for the path `γ` from
  `x` to `y` and `m` for the path `γ'` from `y` to `z`, then `n + m` is counted for the
  concatenation `γ.trans γ'`.
-/

open Set

namespace ContinuousLinearMap

variable {𝕜 𝓗 : Type*} [RCLike 𝕜] [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]
  [CompleteSpace 𝓗]

/-- The integer `n` is counted for the family `B` over the part `[u, v]` of the unit interval:
there are a subdivision `u = t 0 ≤ t 1 ≤ ⋯ ≤ t k = v` and positive levels `a 0, …, a (k - 1)`,
the level `a i` with a window all along `[t i, t (i + 1)]`, such that `n` is the sum over
`i < k` of the changes of the number of eigenvalues in `[0, a i)` from `t i` to `t (i + 1)`.
For `u = 0` and `v = 1` this is the count of `ContinuousLinearMap.IsSpectralFlow`. -/
def IsSpectralFlow.IsCountOn (B : unitInterval → 𝓗 →L[𝕜] 𝓗) (u v : unitInterval) (n : ℤ) :
    Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → unitInterval) (a : Fin k → ℝ),
    t 0 = u ∧ t (Fin.last k) = v ∧ Monotone t ∧
    (∀ i, 0 < a i ∧
      ∀ s ∈ Icc (t i.castSucc) (t i.succ), IsSpectralFlow.IsWindow (B s) (a i)) ∧
    n = ∑ i, ((IsSpectralFlow.count (B (t i.succ)) (a i) : ℤ) -
      IsSpectralFlow.count (B (t i.castSucc)) (a i))

namespace IsSpectralFlow

variable {B C : unitInterval → 𝓗 →L[𝕜] 𝓗} {u v w : unitInterval} {n m : ℤ}

/-- The spectral flow of a path is its count over the whole interval. -/
theorem _root_.ContinuousLinearMap.isSpectralFlow_iff_isCountOn :
    IsSpectralFlow B n ↔
      Continuous B ∧ (∀ t, IsSelfAdjoint (B t)) ∧ IsSpectralFlow.IsCountOn B 0 1 n :=
  Iff.rfl

omit [CompleteSpace 𝓗] in
/-- Over a part reduced to a point the empty subdivision counts zero. -/
theorem IsCountOn.refl (B : unitInterval → 𝓗 →L[𝕜] 𝓗) (u : unitInterval) : IsCountOn B u u 0 :=
  ⟨0, fun _ => u, Fin.elim0, rfl, rfl, monotone_const, fun i => i.elim0, by simp⟩

omit [CompleteSpace 𝓗] in
/-- One more piece at the end of a subdivision. -/
theorem IsCountOn.snoc (h : IsCountOn B u v n) (hvw : v ≤ w) {a₀ : ℝ} (ha : 0 < a₀)
    (hw : ∀ s ∈ Icc v w, IsWindow (B s) a₀) :
    IsCountOn B u w (n + ((count (B w) a₀ : ℤ) - count (B v) a₀)) := by
  obtain ⟨k, t, a, rfl, rfl, hmono, hwin, rfl⟩ := h
  refine ⟨k + 1, (Fin.snoc t w : Fin (k + 1 + 1) → unitInterval),
    (Fin.snoc a a₀ : Fin (k + 1) → ℝ), ?_, Fin.snoc_last _ _, ?_, ?_, ?_⟩
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  · refine Fin.monotone_iff_le_succ.2 fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
      exact hvw
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono (Fin.castSucc_le_succ j)
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
      exact ⟨ha, hw⟩
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hwin j
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

omit [CompleteSpace 𝓗] in
/-- Counts over adjacent parts of the interval add up. -/
theorem IsCountOn.append (h₁ : IsCountOn B u v n) (h₂ : IsCountOn B v w m) :
    IsCountOn B u w (n + m) := by
  obtain ⟨k, t, a, ht0, rfl, hmono, hwin, rfl⟩ := h₂
  have key : ∀ (k : ℕ) (t : Fin (k + 1) → unitInterval) (a : Fin k → ℝ), t 0 = v →
      Monotone t →
      (∀ i, 0 < a i ∧ ∀ s ∈ Icc (t i.castSucc) (t i.succ), IsWindow (B s) (a i)) →
      IsCountOn B u (t (Fin.last k)) (n + ∑ i, ((count (B (t i.succ)) (a i) : ℤ) -
        count (B (t i.castSucc)) (a i))) := by
    intro k
    induction k with
    | zero =>
      intro t a ht0 _ _
      rw [show t (Fin.last 0) = v from ht0]
      simpa using h₁
    | succ k ih =>
      intro t a ht0 hmono hwin
      have h := ih (fun j => t j.castSucc) (fun i => a i.castSucc) ht0
        (hmono.comp Fin.strictMono_castSucc.monotone)
        (fun i => by simpa only [Fin.succ_castSucc] using hwin i.castSucc)
      have hlast := hwin (Fin.last k)
      have h2 := h.snoc (hmono (Fin.castSucc_le_succ (Fin.last k))) hlast.1 hlast.2
      rw [Fin.sum_univ_castSucc, ← add_assoc, ← Fin.succ_last]
      simp only [Fin.succ_castSucc]
      exact h2
  exact key k t a ht0 hmono hwin

omit [CompleteSpace 𝓗] in
/-- A count is carried along a monotone change of the parameter: if `C` is `B ∘ ψ` over
`[φ u, φ v]`, for monotone maps `φ` and `ψ` of the unit interval with `ψ ∘ φ = id`, then a count
of `B` over `[u, v]` is a count of `C` over `[φ u, φ v]`. -/
theorem IsCountOn.comp (h : IsCountOn B u v n) {φ ψ : unitInterval → unitInterval}
    (hφ : Monotone φ) (hψ : Monotone ψ) (hψφ : ∀ s, ψ (φ s) = s)
    (hC : ∀ s ∈ Icc (φ u) (φ v), C s = B (ψ s)) : IsCountOn C (φ u) (φ v) n := by
  obtain ⟨k, t, a, rfl, rfl, hmono, hwin, rfl⟩ := h
  have hCφ : ∀ j, C (φ (t j)) = B (t j) := fun j => by
    rw [hC _ ⟨hφ (hmono (Fin.zero_le j)), hφ (hmono (Fin.le_last j))⟩, hψφ]
  refine ⟨k, fun j => φ (t j), a, rfl, rfl, hφ.comp hmono,
    fun i => ⟨(hwin i).1, fun s hs => ?_⟩, ?_⟩
  · have hs' : s ∈ Icc (φ (t 0)) (φ (t (Fin.last k))) :=
      ⟨(hφ (hmono (Fin.zero_le _))).trans hs.1, hs.2.trans (hφ (hmono (Fin.le_last _)))⟩
    rw [hC s hs']
    refine (hwin i).2 _ ⟨?_, ?_⟩
    · have := hψ hs.1
      rwa [hψφ] at this
    · have := hψ hs.2
      rwa [hψφ] at this
  · simp only [hCφ]

omit [CompleteSpace 𝓗] in
/-- **Concatenation.**  If `n` is counted over the whole interval for a path `γ` from `x` to `y`
and `m` for a path `γ'` from `y` to `z`, then `n + m` is counted over the whole interval for the
concatenation of `γ` and `γ'`: the subdivision of `γ` is carried to `[0, 1 / 2]` and that of
`γ'` to `[1 / 2, 1]`. -/
theorem IsCountOn.trans {x y z : 𝓗 →L[𝕜] 𝓗} {γ : Path x y} {γ' : Path y z} {n m : ℤ}
    (hc : IsCountOn γ 0 1 n) (hc' : IsCountOn γ' 0 1 m) :
    IsCountOn (γ.trans γ') 0 1 (n + m) := by
  have hmem₁ : ∀ s : unitInterval, (s : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hmem₂ : ∀ s : unitInterval, ((s : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have h1 := hc.comp (C := γ.trans γ') (φ := fun s => ⟨(s : ℝ) / 2, hmem₁ s⟩)
    (ψ := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ)))
    (fun s s' hss' => Subtype.mk_le_mk.2 (by
      have : (s : ℝ) ≤ s' := hss'
      linarith))
    (fun s s' hss' => monotone_projIcc _ (by
      have : (s : ℝ) ≤ s' := hss'
      linarith))
    (fun s => by
      have : 2 * ((s : ℝ) / 2) = s := by ring
      simp only [this, projIcc_val])
    (fun s hs => by
      have hs2 : (s : ℝ) ≤ 1 / 2 := by
        have : (s : ℝ) ≤ ((1 : unitInterval) : ℝ) / 2 := hs.2
        simpa using this
      rw [Path.trans_apply, dif_pos hs2]
      congr 1
      exact (projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩).symm)
  have h2 := hc'.comp (C := γ.trans γ') (φ := fun s => ⟨((s : ℝ) + 1) / 2, hmem₂ s⟩)
    (ψ := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1))
    (fun s s' hss' => Subtype.mk_le_mk.2 (by
      have : (s : ℝ) ≤ s' := hss'
      linarith))
    (fun s s' hss' => monotone_projIcc _ (by
      have : (s : ℝ) ≤ s' := hss'
      linarith))
    (fun s => by
      have : 2 * (((s : ℝ) + 1) / 2) - 1 = s := by ring
      simp only [this, projIcc_val])
    (fun s hs => by
      have hs2 : 1 / 2 ≤ (s : ℝ) := by
        have : (((0 : unitInterval) : ℝ) + 1) / 2 ≤ (s : ℝ) := hs.1
        simpa using this
      rw [Path.trans_apply]
      split_ifs with hle
      · have hs3 : (s : ℝ) = 1 / 2 := le_antisymm hle hs2
        have e1 : (⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2
            ⟨s.2.1, hle⟩⟩ : unitInterval) = 1 := Subtype.ext (by simp [hs3])
        have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1) = 0 :=
          Subtype.ext (by simp [hs3, projIcc])
        rw [e1, e2, γ.target, γ'.source]
      · congr 1
        exact (projIcc_of_mem _ ⟨by linarith, by linarith [s.2.2]⟩).symm)
  have e0 : (⟨((0 : unitInterval) : ℝ) / 2, hmem₁ 0⟩ : unitInterval) = 0 :=
    Subtype.ext (by simp)
  have e1 : (⟨((1 : unitInterval) : ℝ) / 2, hmem₁ 1⟩ : unitInterval) =
      ⟨(((0 : unitInterval) : ℝ) + 1) / 2, hmem₂ 0⟩ := Subtype.ext (by simp)
  have e2 : (⟨(((1 : unitInterval) : ℝ) + 1) / 2, hmem₂ 1⟩ : unitInterval) = 1 :=
    Subtype.ext (by simp)
  rw [e0, e1] at h1
  rw [e2] at h2
  exact h1.append h2

end IsSpectralFlow

end ContinuousLinearMap
