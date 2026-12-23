/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.ColourParts

/-!
# Larger pits

A sheet over a surface is also a sheet with larger pits, if its lines run outside them.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b : ℕ} {Z Z' : Stack b} {X X' : Site a}

/-- **A sheet with larger pits**, over any surface that agrees with the given one. -/
theorem Stack.isSurface_of_subset {c : (∀ i : Fin 3, Fin (steps a (b + 1) i + 1) → ℝ × ℝ) ×
    (ℝ × ℝ → ℝ)} (hc : (Z.over X).IsSurface c) (hX : X.pit ⊆ X'.pit) (hg : X'.ground ⊆ X.ground)
    (hR : X.R ≤ X'.R) (hd : X'.IsBetween (c.1 0)) (hZ : Z'.c = Z.c)
    (hM : Agree X.pit Z'.M (Z.c 0) (Z.c (Fin.last b) + 1) Z.M) (hin : Z'.IsInside X.pit) :
    (Z'.over X').IsSurface c := by
  obtain ⟨m, r, hr, hm, hn, hs, hl⟩ := hc.sheet
  have hlev (j : Fin (b + 1)) := hc.level j.castSucc
  have hlow := (hl (Fin.last (b + 1))).1
  have hhigh := (hl (Fin.last b).castSucc).2
  have hlast := hc.level (Fin.last (b + 1))
  simp only [over_level_castSucc] at hlev
  rw [over_low_last] at hlow
  rw [over_high_castSucc] at hhigh
  rw [over_level_last] at hlast
  have hc₁ (j : Fin (b + 1)) : (c.1 1 j.castSucc).1 = Z.c j := (hlev j).1
  have hc₂ : (c.1 1 (Fin.last b).castSucc).2 = Z.c (Fin.last b) + 1 :=
    (hc.one _).trans (congrArg (· + 1) (hc₁ _))
  have hA : Agree X'.pit Z'.M (Z.c 0) (Z.c (Fin.last b) + 1) c.2 := by
    have h : Agree X.pit Z'.M (Z.c 0) (Z.c (Fin.last b) + 1) c.2 := hM.trans (hlev 0).2
    have hq {q : ℝ × ℝ} (hq : Z'.M q ≤ Z.c (Fin.last b) + 1) : q ∈ X.pit :=
      interior_subset (hin q (hq.trans_eq (by rw [hZ])))
    refine ⟨fun q _ h' => h.eq q (hq h'.2) h', fun q _ h' => h.hasFDerivAt q (hq h'.2) h',
      fun q _ h' => h.lt q (hq (h'.trans Z.c_lt).le) h', fun q hq' h' => ?_⟩
    by_cases h₁ : q ∈ X.pit
    · exact h.gt q h₁ h'
    · exact hc₂.symm.trans_lt ((hhigh q (hg (X'.subset hq'))).trans_eq (hs q h₁).symm)
  have h₁ (j : Fin (b + 2)) : (∀ q ∈ (Z'.over X').low j, m - r * q.1 < (c.1 1 j).1) ∧
      ∀ q ∈ (Z'.over X').high j, (c.1 1 j).2 < m - r * q.1 := by
    induction j using Fin.lastCases with
    | last =>
      rw [over_low_last, over_high_last]
      exact ⟨fun q hq => hlow q (hg hq), fun q hq => hq.elim⟩
    | cast j =>
      have h : ∀ q ∈ (Z.over X).high j.castSucc, (c.1 1 j.castSucc).2 < m - r * q.1 :=
        (hl j.castSucc).2
      rw [over_high_castSucc] at h
      rw [over_low_castSucc, over_high_castSucc]
      exact ⟨fun q hq => hq.elim, fun q hq => h q (hg hq)⟩
  have h₂ (j : Fin (b + 2)) : ((c.1 1 j).1, c.2) ∈ ((Z'.over X').level j).carrier := by
    induction j using Fin.lastCases with
    | last =>
      rw [over_level_last]
      intro q hq
      by_cases h : q ∈ X.pit
      · exact hlast q h
      · exact (hs q h).trans_lt (hlow q (hg (X'.subset hq)))
    | cast j =>
      rw [over_level_castSucc]
      exact ⟨(hc₁ j).trans (congrFun hZ j).symm, by rw [hZ]; exact hA⟩
  exact
    { contDiff := hc.contDiff
      lt := hc.lt
      mono := hc.mono
      two := hc.two
      one := hc.one
      mono_one := hc.mono_one
      left := hd.left
      right := hd.right
      sheet := ⟨m, r, hr, hm.trans (mul_le_mul_of_nonneg_right hR hr.le),
        hn.trans (mul_le_mul_of_nonneg_right hR hr.le), fun q hq => hs q fun h => hq (hX h), h₁⟩
      level := h₂ }

end AdditionalLemmas.CircleCore

end
