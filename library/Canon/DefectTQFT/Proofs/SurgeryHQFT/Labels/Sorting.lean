/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Reorder
import Mathlib.Order.Fin.Basic

/-!
# Sorting the vertices by changes of order

The numbering of a named triangulation is brought into a given order by neighbours changing
places, without changing the order on the pairs where it is already the given one.

## Main results

* `DefectTQFT.NamedTriangulation.exists_sorted`: the chain of changes.
-/

open Finset Function

noncomputable section

namespace DefectTQFT.NamedTriangulation

variable {W : Type} [TopologicalSpace W] {V : Type*} [DecidableEq V]

/-- **Sorting.** Changes of order outside `B` lead to any order that agrees with the numbering on
the pairs in `B`. -/
theorem exists_sorted (r : V → ℕ) (B : Set (Finset V)) (p : NamedTriangulation W V)
    (hr : Injective (r ∘ p.name))
    (hB : ∀ i j, i < j → {p.name i, p.name j} ∈ B → r (p.name i) < r (p.name j)) :
    ∃ q, StrictMono (r ∘ q.name) ∧
      Relation.ReflTransGen (fun p q : NamedTriangulation W V =>
        ∃ a b, a ≠ b ∧ {a, b} ∉ B ∧ p.IsReorderOf q a b) p q := by
  classical
  -- the pairs in the wrong order
  let inv : NamedTriangulation W V → ℕ := fun p => (univ.filter fun e :
    Fin p.T.numVertices × Fin p.T.numVertices =>
      e.1 < e.2 ∧ r (p.name e.2) < r (p.name e.1)).card
  generalize hn : inv p = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hs : ∀ i j : Fin p.T.numVertices, (j : ℕ) = i + 1 → r (p.name i) < r (p.name j)
    · refine ⟨p, fun u v huv => ?_, .refl⟩
      rw [Fin.lt_def] at huv
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt huv
      induction k generalizing v with
      | zero => exact hs u v hk
      | succ k ihk =>
        let w : Fin p.T.numVertices := ⟨u + k + 1, by omega⟩
        have huw : (u : ℕ) < w := by show (u : ℕ) < u + k + 1; omega
        exact (ihk w huw rfl).trans (hs w v (by show (v : ℕ) = u + k + 1 + 1; omega))
    · push Not at hs
      obtain ⟨i, j, hij, hle⟩ := hs
      have hlt : i < j := by rw [Fin.lt_def]; omega
      have hji : r (p.name j) < r (p.name i) :=
        hle.lt_of_ne fun e => hlt.ne' (hr e)
      have hnB : {p.name i, p.name j} ∉ B := fun h => (hB i j hlt h).not_gt hji
      have hre := p.exists_reorder hij
      set σ := Equiv.swap i j with hσ
      set p' : NamedTriangulation W V :=
        ⟨p.T.reindex σ, σ.symm.toEmbedding.trans p.name⟩
      have hname : ∀ w, p'.name w = p.name (σ w) := fun w => by
        show p.name (σ.symm w) = _
        rw [hσ, Equiv.symm_swap]
      have hmono : ∀ u v : Fin p.T.numVertices, u < v → ¬(u = i ∧ v = j) → σ u < σ v := by
        intro u v huv hne
        rw [Fin.lt_def] at huv
        rw [hσ, Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
      have hdrop : inv p' < n := by
        rw [← hn]
        refine lt_of_eq_of_lt (card_image_of_injective _ ((σ.prodCongr σ).injective)).symm
          (card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩)
        · obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 he
          obtain ⟨-, huv, hr'⟩ := mem_filter.1 huv
          rw [hname, hname] at hr'
          refine mem_filter.2 ⟨mem_univ _, hmono u v huv fun h => ?_, hr'⟩
          rw [h.1, h.2, hσ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hr'
          exact hr'.not_gt hji
        · obtain ⟨⟨u, v⟩, huv, e⟩ := mem_image.1
            (hsub (mem_filter.2 ⟨mem_univ (i, j), hlt, hji⟩))
          obtain ⟨-, huv, -⟩ := mem_filter.1 huv
          obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
          have hu : u = j := by
            have he : σ u = i := e₁
            rw [← σ.injective.eq_iff, he, hσ, Equiv.swap_apply_right]
          have hv : v = i := by
            have he : σ v = j := e₂
            rw [← σ.injective.eq_iff, he, hσ, Equiv.swap_apply_left]
          exact (hu ▸ hv ▸ huv : j < i).not_gt hlt
      have hB' : ∀ u v, u < v → {p'.name u, p'.name v} ∈ B →
          r (p'.name u) < r (p'.name v) := fun u v huv h => by
        rw [hname, hname] at h ⊢
        refine hB _ _ (hmono u v huv fun e => hnB ?_) h
        rwa [e.1, e.2, hσ, Equiv.swap_apply_left, Equiv.swap_apply_right, pair_comm] at h
      obtain ⟨q, hq, hch⟩ := ih _ hdrop p' (fun u v e => σ.injective (hr (by
          simpa only [comp_apply, hname] using e))) hB' rfl
      exact ⟨q, hq, Relation.ReflTransGen.head
        ⟨_, _, p.name.injective.ne hlt.ne, hnB, hre⟩ hch⟩

end DefectTQFT.NamedTriangulation

end
