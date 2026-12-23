/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Sheet

/-!
# Planar bordisms beside each other

A planar bordism that does not meet some others with the same cuts forms a tuple of disjoint framed
bordisms with them. The parts of this tuple are the first bordism and the others.

## Main definitions

* `AdditionalLemmas.CircleCore.beside`: the tuple.

## Main results

* `AdditionalLemmas.CircleCore.toTuple_beside_head`, `AdditionalLemmas.CircleCore.toTuple_beside_tail`: its
  parts.
* `AdditionalLemmas.CircleCore.toTuple_beside_fold`: its union.
* `AdditionalLemmas.CircleCore.toTuple_beside_reindex`: where the others are empty.
-/

open HigherBord HigherFusion Set
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {k k' : Fin 3 → ℕ} {l l' m : ℕ}

/-- The first bordism does not meet the others. -/
def IsBeside (P : PlanarFamily 1 k l) (N : PlanarFamily m k l) : Prop :=
  ∀ (β : Fin m) (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily P.I →
    N.h β (s.1, x, t 0) = t 1 → P.h 0 (s.1, x, t 0) ≠ t 1

variable (P : PlanarFamily 1 k l) (N : PlanarFamily m k l) (hI : N.I = P.I) (hN : IsBeside P N)

/-- **A planar bordism beside others**: a tuple of disjoint bordisms. -/
def beside : PlanarFamily (m + 1) k l where
  I := P.I
  h := Fin.cons (P.h 0) N.h
  contDiff := Fin.cases (P.contDiff 0) N.contDiff
  bounded := by
    obtain ⟨R, hR⟩ := P.bounded
    obtain ⟨R', hR'⟩ := N.bounded
    rw [hI] at hR'
    exact ⟨max R R', Fin.cases (fun s x t ht hx => (hR 0 s x t ht hx).trans (le_max_left _ _))
      fun β s x t ht hx => (hR' β s x t ht hx).trans (le_max_right _ _)⟩
  disjoint := by
    refine Fin.cases (Fin.cases (fun _ _ _ _ _ _ => rfl) fun β s x t ht h1 h2 =>
      (hN β s x t ht h2 h1).elim) fun β =>
        Fin.cases (fun s x t ht h1 h2 => (hN β s x t ht h1 h2).elim)
        fun β' s x t ht h1 h2 => congrArg Fin.succ (N.disjoint β β' s x t (hI ▸ ht) h1 h2)
  cut_zero := Fin.cases (P.cut_zero 0) fun β => by
    have h := N.cut_zero β
    rw [hI] at h
    exact h
  cut_one := Fin.cases (P.cut_one 0) fun β => by
    have h := N.cut_one β
    rw [hI] at h
    exact h

theorem graph_beside_succ (β : Fin m) : (beside P N hI hN).graph β.succ = N.graph β := by
  unfold PlanarFamily.graph
  rw [hI]
  rfl

/-- The first part. -/
theorem toTuple_beside_head {f : Fin (m + 2) → Fin 2} (h0 : f 1 = 1)
    (h1 : ∀ β : Fin m, f β.succ.succ = 0) :
    (beside P N hI hN).toTuple.gamma f = P.toTuple :=
  PlanarFamily.toTuple_gamma _ f _ rfl fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    refine Set.ext fun x => ⟨fun hx => mem_iUnion₂.2 ⟨0, h0, hx⟩, fun hx => ?_⟩
    obtain ⟨β, hβ, hy⟩ := mem_iUnion₂.1 hx
    induction β using Fin.cases with
    | zero => exact hy
    | succ β => exact absurd ((h1 β).symm.trans hβ) (by decide)

/-- The other parts. -/
theorem toTuple_beside_tail {f : Fin (m + 2) → Fin (m + 1)} (h0 : f 1 = 0)
    (h1 : ∀ β : Fin m, f β.succ.succ = β.succ) :
    (beside P N hI hN).toTuple.gamma f = N.toTuple :=
  PlanarFamily.toTuple_gamma _ f _ hI.symm fun j => by
    refine Set.ext fun x => ⟨fun hx => mem_iUnion₂.2 ⟨j.succ, h1 j,
      (graph_beside_succ P N hI hN j).symm ▸ hx⟩, fun hx => ?_⟩
    obtain ⟨β, hβ, hy⟩ := mem_iUnion₂.1 hx
    induction β using Fin.cases with
    | zero => exact absurd (h0.symm.trans hβ) (Fin.succ_ne_zero j).symm
    | succ β =>
      obtain rfl : β = j := Fin.succ_injective _ ((h1 β).symm.trans hβ)
      exact graph_beside_succ P N hI hN β ▸ hy

/-- **The union** is any planar bordism that consists of the given ones. -/
theorem toTuple_beside_fold {f : Fin (m + 2) → Fin 2} (hf : ∀ β : Fin (m + 1), f β.succ = 1)
    {U : PlanarFamily 1 k l} (hU : U.I = P.I)
    (h : ∀ (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ), (t, s) ∈ boxFamily P.I →
      (U.h 0 (s.1, x, t 0) = t 1 ↔ P.h 0 (s.1, x, t 0) = t 1 ∨ ∃ β, N.h β (s.1, x, t 0) = t 1)) :
    (beside P N hI hN).toTuple.gamma f = U.toTuple :=
  PlanarFamily.toTuple_gamma _ f _ hU.symm fun j => by
    obtain rfl := Fin.fin_one_eq_zero j
    refine Set.ext fun x => ?_
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hx, hb⟩
      rw [hU] at hb
      rcases (h _ _ _ hb).1 hx with h1 | ⟨β, h1⟩
      · exact ⟨0, hf 0, h1, hb⟩
      · exact ⟨β.succ, hf _, h1, hb⟩
    · rintro ⟨β, -, hx, hb⟩
      refine ⟨(h _ _ _ hb).2 ?_, by rw [hU]; exact hb⟩
      induction β using Fin.cases with
      | zero => exact Or.inl hx
      | succ β => exact Or.inr ⟨β, hx⟩

/-- Between cuts where the other parts are empty there is only the first one. -/
theorem toTuple_beside_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) {f : Fin 2 → Fin (m + 2)}
    (hf : f 1 = 1) (h : ∀ (β : Fin m) (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ),
      (t, s) ∈ boxFamily (fun i => (P.I i).reindex (g i)) → N.h β (s.1, x, t 0) ≠ t 1) :
    (beside P N hI hN).toTuple.reindex g = (P.reindex g).toTuple.gamma f := by
  rw [PlanarFamily.toTuple_reindex]
  refine (PlanarFamily.toTuple_gamma _ f ((beside P N hI hN).reindex g) rfl fun j => ?_).symm
  refine Set.ext fun x => ?_
  simp only [mem_iUnion]
  induction j using Fin.cases with
  | zero =>
    refine ⟨fun hx => ⟨0, hf, hx⟩, ?_⟩
    rintro ⟨β, -, hx⟩
    obtain rfl := Fin.fin_one_eq_zero β
    exact hx
  | succ j =>
    refine ⟨fun hx => (h j _ _ _ hx.2 hx.1).elim, ?_⟩
    rintro ⟨β, hβ, -⟩
    obtain rfl := Fin.fin_one_eq_zero β
    have e : Fin.succ (0 : Fin (m + 1)) = j.succ.succ := hf.symm.trans hβ
    exact absurd (Fin.succ_injective _ e) (Fin.succ_ne_zero j).symm

end AdditionalLemmas.CircleCore

end
