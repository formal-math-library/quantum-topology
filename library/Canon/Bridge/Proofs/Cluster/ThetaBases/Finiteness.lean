/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Chambers
import Canon.Lemmas.Cluster.ExchangeType

/-!
# Finiteness of the series in the chambers of all seeds

An exponent whose series is finite in the positive chamber has a finite series in the chamber of
every seed, and conversely: at an exchange the exchanged exponent has a finite series in the
positive chamber of the exchanged matrix, and a shear carries the one series to the other.

## Main statements

* `Cluster.finite_support_lineSum_exchangePoint`;
* `Cluster.IsChamberVectors.finite_support_lineSum_iff`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

open ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+}
  {B : Matrix ι ex ℤ}

/-- Exchanging twice gives the exponent back. -/
theorem exchangePoint_exchangePoint (h : IsScaledFullRank d B) (k : ex) {f : ℤ}
    (hf : f = 1 ∨ f = -1) (g : ι → ℤ) :
    exchangePoint (Cluster.matrixMutation (fun j : ex => (j : ι)) B k) k (-f)
      (exchangePoint B k f g) = g :=
  dualBasisHom_injective d (show dualBasisPoint d _ = dualBasisPoint d _ by
    rw [dualBasisPoint_exchangePoint (h.matrixMutation k), dualBasisPoint_exchangePoint h,
      h.scaledMatrix_mutation k hf, mutationPoint_mutationPoint h.skew h.multipliers
        (isMultiplierExponent_dualBasisPoint d g)])

/-- A series is finite in the positive chamber exactly if it is so after an exchange. -/
theorem finite_support_lineSum_exchangePoint (hB : IsScaledFullRank d B) (k : ex)
    {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ} (h : 𝔇.IsClusterDiagram d)
    {𝔇' : ScatteringDiagram (scaledMatrix d
      (Cluster.matrixMutation (fun j : ex => (j : ι)) B k)) ℚ} (h' : 𝔇'.IsClusterDiagram d)
    (g : ι → ℤ) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQpos : ∀ i ∈ ex, 0 < Q i) :
    (Function.support ((𝔇'.rescale d).lineSum 1
        (dualBasisPoint d (exchangePoint B k (-1) g)) Q)).Finite ↔
      (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q)).Finite := by
  classical
  -- only the finiteness is used, so any exchange relation in any field will do
  have hstep : ∀ {B : Matrix ι ex ℤ} (_ : IsScaledFullRank d B)
      {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ} (_ : 𝔇.IsClusterDiagram d)
      {𝔇' : ScatteringDiagram (scaledMatrix d
        (Cluster.matrixMutation (fun j : ex => (j : ι)) B k)) ℚ} (_ : 𝔇'.IsClusterDiagram d)
      (g : ι → ℤ), (Function.support ((𝔇'.rescale d).lineSum 1
        (dualBasisPoint d (exchangePoint B k (-1) g)) Q)).Finite →
        (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) Q)).Finite :=
    fun hB _ h _ h' g hfin => (finsum_exchange hB k h h' g hQ hQpos hfin (F := ℚ)
      (x := fun _ => 1) (fun _ => one_ne_zero) (y := 2) two_ne_zero (by norm_num)).1
  refine ⟨hstep hB h h' g, fun hfin => ?_⟩
  set B' := Cluster.matrixMutation (fun j : ex => (j : ι)) B k with hB'def
  have hB' : IsScaledFullRank d B' := hB.matrixMutation k
  have hinv : Cluster.matrixMutation (fun j : ex => (j : ι)) B' k = B :=
    matrixMutation_matrixMutation _ B k
  have hback : exchangePoint B' k (-1) (exchangePoint B k (-1) g) = g := by
    rw [exchangePoint_eq hB' k (Or.inr rfl) (Or.inl rfl)]
    simpa using exchangePoint_exchangePoint hB k (Or.inr rfl) g
  obtain ⟨𝔇'', h'', hfin''⟩ : ∃ 𝔇'' : ScatteringDiagram (scaledMatrix d
      (Cluster.matrixMutation (fun j : ex => (j : ι)) B' k)) ℚ, 𝔇''.IsClusterDiagram d ∧
      (Function.support ((𝔇''.rescale d).lineSum 1
        (dualBasisPoint d (exchangePoint B' k (-1) (exchangePoint B k (-1) g))) Q)).Finite := by
    rw [hinv, hback]
    exact ⟨𝔇, h, hfin⟩
  exact hstep hB' h' h'' _ hfin''

/-- **The series of an exponent is finite in the chamber of a seed exactly if it is finite in the
positive chamber.** -/
theorem IsChamberVectors.finite_support_lineSum_iff {F : Type*} [Field F] {S x : ι → F}
    {v : ι → ι → ℤ} (hv : IsChamberVectors S x B v) (hB : IsScaledFullRank d B)
    {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ} (h : 𝔇.IsClusterDiagram d) (g : ι → ℤ)
    {z : ι → ℝ} (hz : IsGenericOn 0 z) (hzv : z ∈ chamberCone ex d v) {P : ι → ℝ}
    (hP : IsGenericOn 0 P) (hPpos : ∀ i ∈ ex, 0 < P i) :
    (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) z)).Finite ↔
      (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d g) P)).Finite := by
  classical
  induction hv generalizing g z with
  | refl B =>
    rw [funext (lineSum_eq_of_pos h hP hPpos hz (mem_chamberCone_single.1 hzv) _)]
  | @step x B v k f hf hx y hy0 hy hv' hsign ih =>
    obtain ⟨𝔇', h'⟩ := (hB.matrixMutation k).exists_isClusterDiagram
    obtain ⟨hzk, hfz⟩ := hv'.mem_chamberCone_and_pos hB hf hsign hz hzv
    set c := mutationShift (scaledMatrix d B) d k f
    set s := mutationExponent d k f (dualBasisPoint d g)
    have hG := isMultiplierExponent_dualBasisPoint d g
    have hc := mutationShift_self hB.skew d k f
    rw [← finite_support_lineSum_exchangePoint hB k h h' g hP hPpos,
      ← exchangePoint_eq hB k hf (Or.inr rfl), ← ih (hB.matrixMutation k) h' _
        (hz.shear_zero _ c) hzk]
    -- a shear carries the one series to the other
    constructor <;> refine fun hfin => (hfin.image (shearDegree k c s)).subset fun ν hν => ?_
    · rw [Function.mem_support, dualBasisPoint_exchangePoint hB,
        lineSum_mutationPoint_eq_shear h h' hB.multipliers hf (hB.scaledMatrix_mutation k hf) hG hz
          hfz] at hν
      split_ifs at hν with hle
      · exact ⟨_, hν, shearDegree_shearDegree hc hle⟩
      · exact absurd rfl hν
    · rw [Function.mem_support, lineSum_eq_shear h h' hf (hB.scaledMatrix_mutation k hf) hG hz
        hfz] at hν
      split_ifs at hν with hle
      · refine ⟨shearDegree k c s ν, ?_, shearDegree_shearDegree hc hle⟩
        rwa [Function.mem_support, dualBasisPoint_exchangePoint hB]
      · exact absurd rfl hν

end Cluster
