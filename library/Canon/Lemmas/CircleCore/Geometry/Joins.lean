/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Line

/-!
# Planar bordisms with given graphs

Tuples of planar bordisms are determined by their cuts and by the points of the box that lie on
their members. Disjoint planar bordisms with the same cuts form a tuple.

## Main definitions

* `AdditionalLemmas.CircleCore.HasGraph P I E`: between the cuts `I` the members of `P` are given by `E`.
* `AdditionalLemmas.CircleCore.join`: disjoint planar bordisms as a tuple.

## Main results

* `AdditionalLemmas.CircleCore.HasGraph.gamma_eq`, `AdditionalLemmas.CircleCore.HasGraph.toTuple_eq`: tuples
  with the same points are equal.
* `AdditionalLemmas.CircleCore.HasGraph.reindex`: selected cuts.
-/

open HigherBord HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {k k' : Fin 3 → ℕ} {l m m' : ℕ} {I : ∀ i : Fin 3, IntSimplex (k i) l}

/-- The family `P` has the cuts `I`, and a point of the box lies on its member `β` if `E β` holds
there. -/
structure HasGraph (P : PlanarFamily m k l) (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (E : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop) : Prop where
  cuts : P.I = I
  iff (β) (s : ExtSimplex l) (x : ℝ) (t : Fin 3 → ℝ) : (t, s) ∈ boxFamily I →
    (P.h β (s.1, x, t 0) = t 1 ↔ E β s (x, t 0) (t 1))

namespace HasGraph

variable {P : PlanarFamily m k l} {Q : PlanarFamily m' k l}
  {E : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop} {E' : Fin m' → ExtSimplex l → ℝ × ℝ → ℝ → Prop}

/-- The points may be described in another way. -/
theorem congr (h : HasGraph P I E) {E₁ : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop}
    (hE : ∀ β (s : ExtSimplex l) x (t : Fin 3 → ℝ), (t, s) ∈ boxFamily I →
      (E β s (x, t 0) (t 1) ↔ E₁ β s (x, t 0) (t 1))) : HasGraph P I E₁ :=
  ⟨h.cuts, fun β s x t ht => (h.iff β s x t ht).trans (hE β s x t ht)⟩

/-- **Selected cuts.** -/
theorem reindex (h : HasGraph P I E) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    HasGraph (P.reindex g) (fun i => (I i).reindex (g i)) E := by
  obtain ⟨rfl, hP⟩ := h
  exact ⟨rfl, fun β s x t ht => hP β s x t (boxFamily_reindex_subset P.I g ht)⟩

/-- **Faces and degeneracies.** -/
theorem spatial (h : HasGraph P I E) {l' : ℕ} (ι : Fin (l' + 1) → Fin (l + 1)) :
    HasGraph (P.spatial ι) (fun i => (I i).spatial ι) fun β s => E β (ExtSimplex.map ι s) := by
  obtain ⟨rfl, hP⟩ := h
  exact ⟨rfl, fun β s => hP β (ExtSimplex.map ι s)⟩

/-- **Unions of members** are determined by their points. -/
theorem gamma_eq (h : HasGraph P I E) (h' : HasGraph Q I E') {f : Fin (m + 1) → Fin (m' + 1)}
    (hE : ∀ j (s : ExtSimplex l) x (t : Fin 3 → ℝ), (t, s) ∈ boxFamily I →
      (E' j s (x, t 0) (t 1) ↔ ∃ β : Fin m, f β.succ = j.succ ∧ E β s (x, t 0) (t 1))) :
    P.toTuple.gamma f = Q.toTuple := by
  obtain ⟨hI, hP⟩ := h
  obtain ⟨hI', hQ⟩ := h'
  refine PlanarFamily.toTuple_gamma P f Q (hI.trans hI'.symm) fun j => Set.ext fun x => ?_
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hx, hb⟩
    rw [hI'] at hb
    obtain ⟨β, hβ, hx'⟩ := (hE j _ _ _ hb).1 ((hQ j _ _ _ hb).1 hx)
    exact ⟨β, hβ, (hP β _ _ _ hb).2 hx', hI ▸ hb⟩
  · rintro ⟨β, hβ, hx, hb⟩
    rw [hI] at hb
    exact ⟨(hQ j _ _ _ hb).2 ((hE j _ _ _ hb).2 ⟨β, hβ, (hP β _ _ _ hb).1 hx⟩), hI' ▸ hb⟩

/-- **Families with the same points** have the same bordisms. -/
theorem toTuple_eq {Q : PlanarFamily m k l} {E' : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop}
    (h : HasGraph P I E) (h' : HasGraph Q I E')
    (hE : ∀ β (s : ExtSimplex l) x (t : Fin 3 → ℝ), (t, s) ∈ boxFamily I →
      (E β s (x, t 0) (t 1) ↔ E' β s (x, t 0) (t 1))) : P.toTuple = Q.toTuple := by
  rw [← StableStrTuple.gamma_id P.toTuple]
  exact h.gamma_eq h' fun j s x t ht => (hE j s x t ht).symm.trans
    ⟨fun h => ⟨j, rfl, h⟩, fun ⟨β, hβ, h⟩ => Fin.succ_injective _ hβ ▸ h⟩

end HasGraph

/-- **Disjoint planar bordisms** with the same cuts, as a tuple. -/
def join (P : Fin m → PlanarFamily 1 k l) {E : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop}
    (hP : ∀ β, HasGraph (P β) I fun _ => E β)
    (hE : ∀ β β' (s : ExtSimplex l) x (t : Fin 3 → ℝ), β < β' → (t, s) ∈ boxFamily I →
      E β s (x, t 0) (t 1) → ¬ E β' s (x, t 0) (t 1)) : PlanarFamily m k l where
  I := I
  h β := (P β).h 0
  contDiff β := (P β).contDiff 0
  bounded := by
    choose R hR using fun β => (P β).bounded
    exact ⟨∑ β, |R β|, fun β s x t ht hx => (hR β 0 s x t ((hP β).cuts ▸ ht) hx).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun β => |R β|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ β)))⟩
  disjoint β β' s x t ht hx hx' := by
    have h := ((hP β).iff 0 s x t ht).1 hx
    have h' := ((hP β').iff 0 s x t ht).1 hx'
    by_contra hβ
    exact (lt_or_gt_of_ne hβ).elim (fun e => hE β β' s x t e ht h h')
      fun e => hE β' β s x t e ht h' h
  cut_zero β := by
    have h := (P β).cut_zero 0
    rw [(hP β).cuts] at h
    exact h
  cut_one β := by
    have h := (P β).cut_one 0
    rw [(hP β).cuts] at h
    exact h

theorem hasGraph_join (P : Fin m → PlanarFamily 1 k l)
    {E : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop} (hP : ∀ β, HasGraph (P β) I fun _ => E β) (hE) :
    HasGraph (join P hP hE) I E :=
  ⟨rfl, fun β => (hP β).iff 0⟩

/-- A planar bordism beside others. -/
theorem hasGraph_beside {P : PlanarFamily 1 k l} {N : PlanarFamily m k l}
    {E : ExtSimplex l → ℝ × ℝ → ℝ → Prop} {E' : Fin m → ExtSimplex l → ℝ × ℝ → ℝ → Prop} (hI hN)
    (hP : HasGraph P I fun _ => E) (hN' : HasGraph N I E') :
    HasGraph (beside P N hI hN) I (Fin.cons E E' : Fin (m + 1) → _) :=
  ⟨hP.cuts, Fin.cases (hP.iff 0) hN'.iff⟩

end AdditionalLemmas.CircleCore

end
