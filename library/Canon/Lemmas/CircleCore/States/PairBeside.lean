/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.PairFrames
import Canon.Lemmas.CircleCore.States.PairLines

/-!
# Pairs of surfaces beside each other

States in two colours are multiplied in a sheet with a middle level between the colours. There is
such a sheet if the surfaces of the first colour lie at smaller `x` than those of the second one,
and this is so if the discs above them lie beside each other.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsSideBySide`: the colours of a chain of surfaces lie beside each other.
* `AdditionalLemmas.CircleCore.isSideBySide_of_pair`: pairs of states on discs beside each other.
* `AdditionalLemmas.CircleCore.isSideBySide_of_raised`: the lower parts of a pair of surfaces.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

variable {b : ℕ}

/-- The first colour of a chain of surfaces lies at smaller `x` than the second one. -/
def IsSideBySide (N : (Bord 2 b).Obj) : Prop :=
  ∃ (S : Stack b) (Y : Colouring S 2) (c : ℝ), Y.bordism 0 = N ∧
    (∀ q ∈ Y.part 0, q.1 < c) ∧ ∀ q ∈ Y.part 1, c < q.1

/-- **A pair of colours beside each other.** -/
theorem isSideBySide_of_isColour {N : (Bord 2 b).Obj} {S₁ S₂ S : Stack b}
    (h₁ : S₁.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N) 0)
    (h₂ : S₂.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N) 0)
    (h : S.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N) 0)
    (i₁ : S₁.IsInside plate) (i₂ : S₂.IsInside plate) (i : S.IsInside plate)
    {D₁ D₂ : Set ((ℝ × ℝ) × ℝ × ℝ)} (hD : IsLeftOf D₁ D₂)
    (r₁ : ∀ q, S₁.M q ≤ S₁.c (Fin.last b) + 1 → q ∈ region D₁)
    (r₂ : ∀ q, S₂.M q ≤ S₂.c (Fin.last b) + 1 → q ∈ region D₂) : IsSideBySide N := by
  obtain ⟨c, c', hc, hd₁, hd₂⟩ := hD
  rw [objMap_fold] at h₁ h₂ h
  have hH : ∀ β, (![S₁, S₂] β).IsColour N β := Fin.forall_fin_two.2
    ⟨(Stack.isColour_gamma_iff (by decide)).1 h₁, (Stack.isColour_gamma_iff (by decide)).1 h₂⟩
  obtain ⟨A, hA, hA'⟩ := exists_between hc
  obtain ⟨B, hB, hB'⟩ := exists_between hA'
  have hd : Disjoint (plate ∩ {q | q.1 ≤ A}) (plate ∩ {q | B ≤ q.1}) :=
    disjoint_left.2 fun q hq hq' => (hB.trans_le hq'.2).not_ge hq.2
  have hP₁ (q) (hq : S₁.M q ≤ S₁.c (Fin.last b) + 1) : q ∈ interior (plate ∩ {q | q.1 ≤ A}) :=
    interior_inter.superset ⟨i₁ q hq, mem_interior_iff_mem_nhds.2
      (continuous_fst.continuousAt.preimage_mem_nhds
        (Iic_mem_nhds ((hd₁ q (r₁ q hq)).trans_lt hA)))⟩
  have hP₂ (q) (hq : S₂.M q ≤ S₂.c (Fin.last b) + 1) : q ∈ interior (plate ∩ {q | B ≤ q.1}) :=
    interior_inter.superset ⟨i₂ q hq, mem_interior_iff_mem_nhds.2
      (continuous_fst.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds (hB'.trans_le (hd₂ q (r₂ q hq)))))⟩
  obtain ⟨Y, -, hP, hY⟩ := Colouring.exists_of_isColour i hH (by decide) h
    (P := ![plate ∩ {q | q.1 ≤ A}, plate ∩ {q | B ≤ q.1}]) (Fin.forall_fin_two.2 ⟨hP₁, hP₂⟩)
    (fun β β' hβ => by
      fin_cases β <;> fin_cases β'
      exacts [absurd rfl hβ, hd, hd.symm, absurd rfl hβ])
    (Fin.forall_fin_two.2
      ⟨isCompact_plate.inter_right (isClosed_le continuous_fst continuous_const),
        isCompact_plate.inter_right (isClosed_le continuous_const continuous_fst)⟩)
    (Fin.forall_fin_two.2 ⟨inter_subset_left, inter_subset_left⟩)
  obtain ⟨C, hC, hC'⟩ := exists_between hB
  exact ⟨S, Y, C, hY, fun q hq => (((congrFun hP 0).subset hq).2 : q.1 ≤ A).trans_lt hC,
    fun q hq => hC'.trans_le (((congrFun hP 1).subset hq).2 : B ≤ q.1)⟩

/-- **Pairs of states** on discs beside each other. -/
theorem isSideBySide_of_pair {N : (Bord 2 0).Obj} {Z₁ Z₂ Z : SurfaceFamily 0}
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₁.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N)
    (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₂.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N)
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N)
    (hA : IsLeftOf Z₁.discs Z₂.discs) : IsSideBySide N := by
  obtain ⟨S₁, c₁, i₁, r₁⟩ := exists_lower_end Z₁
  obtain ⟨S₂, c₂, i₂, r₂⟩ := exists_lower_end Z₂
  obtain ⟨S, c, i, -⟩ := exists_lower_end Z
  exact isSideBySide_of_isColour (h₁ ▸ c₁) (h₂ ▸ c₂) (h ▸ c) i₁ i₂ i hA r₁ r₂

/-- **The lower parts of a pair of surfaces** lie beside each other if the discs above them do. -/
theorem isSideBySide_of_raised {N : (Bord 2 1).Obj} {K₁ K₂ K : (Bord 1 2).Obj}
    {Z₁ Z₂ Z Z₁' Z₂' Z' : SurfaceFamily 0}
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K₁ = Z₁.bordism)
    (h₁' : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K₁ = Z₁'.bordism)
    (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K₂ = Z₂.bordism)
    (h₂' : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K₂ = Z₂'.bordism)
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K = Z.bordism)
    (h' : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K = Z'.bordism)
    (e₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K₁ =
      objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N)
    (e₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K₂ =
      objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N)
    (e : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K =
      objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N)
    (hA : IsLeftOf Z₁'.discs Z₂'.discs) : IsSideBySide N := by
  obtain ⟨S₁, c₁, i₁, r₁⟩ := exists_lower_stack h₁ h₁'
  obtain ⟨S₂, c₂, i₂, r₂⟩ := exists_lower_stack h₂ h₂'
  obtain ⟨S, c, i, -⟩ := exists_lower_stack h h'
  exact isSideBySide_of_isColour (e₁ ▸ c₁) (e₂ ▸ c₂) (e ▸ c) i₁ i₂ i hA r₁ r₂

end AdditionalLemmas.CircleCore

end
