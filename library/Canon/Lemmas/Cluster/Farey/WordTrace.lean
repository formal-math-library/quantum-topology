/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Variable

/-!
# The traces of closed words

A closed word of a chart acts linearly on the plane, and its trace is, up to one sign and one
monomial, unchanged when the word is conjugated or inverted.  So the normalised value of a
positive multiple of the trace depends only on the free homotopy class of the closed curve of
the word, with no regard to its direction.

## Main definitions

* `Cluster.Farey.Chart.wordTrace`: the trace of the action of a word.

## Main results

* `Cluster.Farey.Chart.exists_wordTrace_eq_of_sim`: conjugation.
* `Cluster.Farey.Chart.exists_wordTrace_wordInv`: inversion.
* `Cluster.Farey.Chart.Evaluation.normalized_eq_of_eq_mul`: on positive elements the sign is one.
-/

namespace Cluster.Farey

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The trace of the action of a word from a dart. -/
def wordTrace (d : D) (w : List Move) : L :=
  (C.act d w (1, 0)).1 + (C.act d w (0, 1)).2

/-- A linear map times a determinant: the trace of the action of a word. -/
theorem det₂_act_add (d : D) (w : List Move) (u v : L × L) :
    det₂ (C.act d w u) v + det₂ u (C.act d w v) = C.wordTrace d w * det₂ u v := by
  have hu := C.act_linear d w u.1 u.2 (1, 0) (0, 1)
  have hv := C.act_linear d w v.1 v.2 (1, 0) (0, 1)
  simp only [mul_one, mul_zero, add_zero, zero_add] at hu hv
  rw [hu, hv]
  simp only [det₂, wordTrace]
  ring

/-- **Conjugate closed words have traces equal up to a sign and a monomial.** -/
theorem exists_wordTrace_eq_of_sim {d : D} {γ B w : List Move} (hγ : C.dest d γ = d)
    (h : C.Sim d (γ ++ B) (B ++ w)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
      C.wordTrace d γ = (ε : L) * m * C.wordTrace (C.dest d B) w := by
  obtain ⟨-, ε, hε, m, hm, ha, -⟩ := h
  refine ⟨ε, hε, m, hm, ?_⟩
  set e := C.dest d B
  set u := C.act d B (1, 0) with hu
  set v := C.act d B (0, 1) with hv
  have hX : ∀ z : L × L, C.act d γ (C.act d B z) =
      ((ε : L) * m * (C.act d B (C.act e w z)).1, (ε : L) * m * (C.act d B (C.act e w z)).2) :=
    fun z => by rw [← act_append, ← ha, C.act_append d γ, hγ]
  have hdet : det₂ u v ≠ 0 := by
    rw [hu, hv, C.det₂_act]
    simp [det₂, C.x_ne_zero, C.mono_ne_zero (C.weight_mem d B)]
  refine mul_right_cancel₀ hdet ?_
  rw [← C.det₂_act_add, hu, hv, hX, hX, mul_assoc]
  have hB := fun z : L × L => C.act_linear d B z.1 z.2 (1, 0) (0, 1)
  have h1 := hB (C.act e w (1, 0))
  have h2 := hB (C.act e w (0, 1))
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  simp only [Prod.mk.eta] at h1 h2
  rw [h1, h2]
  simp only [det₂, wordTrace]
  ring

/-- **The inverse of a closed word has the trace up to a monomial.** -/
theorem exists_wordTrace_wordInv {d : D} {γ γ' : List Move} (hγ : C.dest d γ = d)
    (h : C.Sim d (γ ++ γ') []) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ C.mono,
      C.wordTrace d γ' = (ε : L) * m * C.wordTrace d γ := by
  obtain ⟨-, ε, hε, m, hm, ha, -⟩ := h
  refine ⟨ε, hε, m * (C.weight d γ)⁻¹, C.mono.mul_mem hm (C.mono_inv (C.weight_mem d γ)), ?_⟩
  have hdet : ∀ u v, det₂ (C.act d γ u) (C.act d γ v) = C.weight d γ * det₂ u v := fun u v => by
    rw [C.det₂_act, hγ, div_self (C.x_ne_zero d), one_mul]
  have hX : ∀ z : L × L, C.act d γ (C.act d γ' z) = ((ε : L) * m * z.1, (ε : L) * m * z.2) :=
    fun z => by
      rw [← congrArg (fun e => C.act d γ (C.act e γ' z)) hγ, ← act_append, ha]
      rfl
  have hw : C.weight d γ ≠ 0 := C.mono_ne_zero (C.weight_mem d γ)
  have key := C.det₂_act_add d γ' (1, 0) (0, 1)
  have e1 := hdet (C.act d γ' (1, 0)) (0, 1)
  have e2 := hdet (1, 0) (C.act d γ' (0, 1))
  rw [hX] at e1 e2
  field_simp
  simp only [det₂, wordTrace] at e1 e2 key ⊢
  linear_combination -e1 - e2

end Chart

namespace Chart.Evaluation

variable {D L : Type*} [Field L] {C : Chart D L} {P F : Type*}
  [ClusterAlgebra.CoefficientSemifield P] [Field F] (E : C.Evaluation P F)

/-- Positive elements equal up to a sign and a monomial have one normalised value. -/
theorem normalized_eq_of_eq_mul {a b m : L} {ε : ℤ} (ha : a ∈ C.pos) (hb : b ∈ C.pos)
    (hm : m ∈ C.mono) (hε : ε = 1 ∨ ε = -1) (h : a = (ε : L) * m * b) :
    E.normalized a = E.normalized b := by
  rcases hε with rfl | rfl
  · rw [h, Int.cast_one, one_mul, E.normalized_mul (C.mono_le hm) hb, E.normalized_mono hm,
      one_mul]
  · refine absurd ?_ (C.pos.ne_zero (C.pos.add_mem ha (C.pos.mul_mem (C.mono_le hm) hb)))
    rw [h]
    push_cast
    ring

end Chart.Evaluation

end Cluster.Farey
