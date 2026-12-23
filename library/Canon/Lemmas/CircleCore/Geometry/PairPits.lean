/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Middle

/-!
# Larger pits of sheets with a middle level

A sheet with a middle level is also one with larger pits, as it is plain outside the smaller ones.

## Main results

* `AdditionalLemmas.CircleCore.Stack.isSurface_pair_of_subset`
-/

open HigherBord Set

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b : ℕ} {Z Z' : Stack b} {X X' : Site a}

/-- **A sheet with a middle level and larger pits**, over any surface that agrees with the given
one. -/
theorem Stack.isSurface_pair_of_subset {S : Middle X} {S' : Middle X'}
    {c : (∀ i : Fin 3, Fin (steps a (b + 2) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : (Z.pair S).IsSurface c) (hX : X.pit ⊆ X'.pit) (hg : X'.ground ⊆ X.ground)
    (hR : X.R ≤ X'.R) (hd : X'.IsBetween (c.1 0)) (hZ : Z'.c = Z.c)
    (hM : Agree X.pit Z'.M (Z.c 0) (Z.c (Fin.last b) + 1) Z.M) (hin : Z'.IsInside X.pit)
    (hmid : S'.mid ≤ S.mid) (hhi : S.hi ≤ S'.hi) (hbelow : S'.below ⊆ S.below)
    (hpit : S'.below ⊆ X.pit) (habove : S'.above ⊆ S.above) (hrim : S'.rim ⊆ S.rim) :
    (Z'.pair S').IsSurface c := by
  let X₁ : Site a :=
    { X with
      left := fun j => {q | q.2 < (c.1 0 j).1}
      right := fun j => {q | (c.1 0 j).2 < q.2}
      left_or_right := fun j q hq => (X.left_or_right j q hq).imp (hc.left j q) (hc.right j q) }
  let S₁ : Middle X₁ := { S with }
  have hc₁ : (Z.pair S₁).IsSurface c :=
    { hc with
      left := fun j q hq => hq
      right := fun j q hq => hq }
  have h : Middle.IsPart Z S₁ (fun _ => OrderHom.id) id Z' S' :=
    { castSucc := fun _ => rfl
      middle := rfl
      last := rfl
      c_eq := congrFun hZ
      agree := hZ.symm ▸ hM.subset inter_subset_left
      mem := fun q _ h => ⟨interior_subset (hin q h), interior_mono hX (hin q h)⟩
      isClosed := (sdiff_eq_empty.2 hX : X.pit \ X'.pit = ∅) ▸ isClosed_empty
      le := hR
      ground := hg
      left := fun j q hq => hd.left j q hq
      right := fun j q hq => hd.right j q hq
      mid_le := hmid
      le_hi := hhi
      below := hbelow
      mem_pit := fun q _ _ hq => hpit hq
      above := fun q _ _ hq => habove hq
      rim := hrim }
  have key := h.isPart_pair.isSurface hc₁
  have e : Pits.flatten (Z.pair S₁) ((Z.pair S₁).pit \ (Z'.pair S').pit) c.2 = c.2 :=
    funext fun q => Pits.flatten_of_notMem fun hq => hq.2 (hX hq.1)
  rwa [e] at key

end AdditionalLemmas.CircleCore

end
