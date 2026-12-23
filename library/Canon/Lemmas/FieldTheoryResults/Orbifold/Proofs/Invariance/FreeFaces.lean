/-
Replacements keep the free faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# Free faces along replacements

A free face of the system after a replacement is a free face of a tetrahedron that stays or the
image of a face of the first side, free there; and the other way round.  So the set of the maps of
the free faces stays.

## Main results

* `FieldTheoryResults.Orbifold.exists_free_before`, `FieldTheoryResults.Orbifold.exists_free_after`: the faces.
* `FieldTheoryResults.Orbifold.freeFaces_replacement`: the set of maps stays.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.ModelBall (point)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W Z : Type} [TopologicalSpace W] {B : Set W} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z}
  {F : Z → W} {T T' : TetraSystem W B} {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card}
  {new : Fin 5 → Fin T'.card} {outside : Fin T.card → Fin T'.card}

/-- A point with no further zero on a face has none on any other face. -/
theorem card_zero_map_succAbove {j : Fin 4} {w : stdSimplex ℝ (Fin 3)}
    (hy : (Finset.univ.filter fun i => stdSimplex.map j.succAbove w i = 0).card ≤ 1) (k : Fin 4) :
    (Finset.univ.filter fun i => stdSimplex.map k.succAbove w i = 0).card ≤ 1 ∧
      ∀ i, stdSimplex.map k.succAbove w i = 0 → i = k := by
  have hw : ∀ l, w l ≠ 0 := fun l hl => Fin.succAbove_ne j l (Finset.card_le_one.1 hy _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (stdSimplex.map_succAbove_apply _ _ l).trans hl⟩) _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self _ _⟩))
  have only : ∀ i, stdSimplex.map k.succAbove w i = 0 → i = k := fun i hi => by
    by_contra hne
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    exact hw l ((stdSimplex.map_succAbove_apply _ _ l).symm.trans hi)
  exact ⟨Finset.card_le_one.2 fun i hi i' hi' => (only i (Finset.mem_filter.1 hi).2).trans
    (only i' (Finset.mem_filter.1 hi').2).symm, only⟩

/-- A face that is free in one system is free in any system that has it with the same map. -/
theorem mate_eq_none_of_faceMapping_eq {a : Fin T.card × Fin 4} {b : Fin T'.card × Fin 4}
    (e : faceMapping T a = faceMapping T' b) (ha : T.mate a = none) : T'.mate b = none := by
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  obtain ⟨hq', only⟩ := card_zero_map_succAbove hq b.2
  obtain ⟨i, hi, hm⟩ := (T'.mem_boundary _ _ hq').1 (by
    rw [show T'.cell b.1 (stdSimplex.map b.2.succAbove q) = faceMapping T' b q from rfl, ← e]
    exact (T.mem_boundary _ _ hq).2 ⟨a.2, stdSimplex.map_succAbove_apply_self _ _, ha⟩)
  rwa [only i hi] at hm

variable (h : IsReplacement c F T T' P old new outside)

include h in
theorem faceMapping_outside {t : Fin T.card} (ht : t ∉ old '' ↑P) (j : Fin 4) :
    faceMapping T (t, j) = faceMapping T' (outside t, j) :=
  funext fun _ => (DFunLike.congr_fun (h.cell_outside t ht) _).symm

include h in
theorem faceMapping_new {p q : Fin 5} (hp : p ∈ P) (hq : q ∉ P) :
    faceMapping T (old p, place p q) = faceMapping T' (new q, place q p) :=
  funext fun w => (h.cell_new_eq_old hp hq
    (ModelBall.point_face_comm (fun e : p = q => hq (e ▸ hp)) w)).symm

include h in
/-- **A free face after a replacement** comes from one before. -/
theorem exists_free_before {b : Fin T'.card × Fin 4} (hb : T'.mate b = none) :
    (∃ t, t ∉ old '' ↑P ∧ ∃ j, b = (outside t, j) ∧ T.mate (t, j) = none) ∨
      ∃ p ∈ P, ∃ q ∉ P, b = (new q, place q p) ∧ T.mate (old p, place p q) = none := by
  obtain ⟨t', j⟩ := b
  by_cases ht : t' ∈ new '' ↑Pᶜ
  · obtain ⟨q, hq, rfl⟩ := ht
    rw [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at hq
    have hp : q.succAbove j ∈ P := by
      by_contra hp
      have := h.exchange.mate_new q hq _ hp (Fin.succAbove_ne q j).symm
      rw [place_succAbove, hb] at this
      cases this
    refine Or.inr ⟨_, hp, q, hq, by rw [place_succAbove], ?_⟩
    refine mate_eq_none_of_faceMapping_eq (faceMapping_new h hp hq).symm ?_
    rwa [place_succAbove]
  · obtain ⟨t, ht₀, rfl⟩ := h.bijOn_outside.surjOn ht
    exact Or.inl ⟨t, ht₀, j, rfl,
      mate_eq_none_of_faceMapping_eq (faceMapping_outside h ht₀ j).symm hb⟩

include h in
/-- **A free face before a replacement** stays. -/
theorem exists_free_after (hpat : T.IsPattern P old) {a : Fin T.card × Fin 4}
    (ha : T.mate a = none) :
    (∃ t, t ∉ old '' ↑P ∧ ∃ j, a = (t, j) ∧ T'.mate (outside t, j) = none) ∨
      ∃ p ∈ P, ∃ q ∉ P, a = (old p, place p q) ∧ T'.mate (new q, place q p) = none := by
  obtain ⟨t, j⟩ := a
  by_cases ht : t ∈ old '' ↑P
  · obtain ⟨p, hp, rfl⟩ := ht
    have hq : p.succAbove j ∉ P := fun hq => by
      have := hpat.mate_old p hp _ hq (Fin.succAbove_ne p j).symm
      rw [place_succAbove, ha] at this
      cases this
    refine Or.inr ⟨p, hp, _, hq, by rw [place_succAbove], ?_⟩
    refine mate_eq_none_of_faceMapping_eq (faceMapping_new h hp hq) ?_
    rwa [place_succAbove]
  · exact Or.inl ⟨t, ht, j, rfl, mate_eq_none_of_faceMapping_eq (faceMapping_outside h ht j) ha⟩

include h in
/-- **A replacement keeps the maps of the free faces.** -/
theorem freeFaces_replacement (hpat : T.IsPattern P old) : freeFaces T' = freeFaces T := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨a, ha, rfl⟩
  · rcases exists_free_before h ha with ⟨t, ht, j, rfl, hm⟩ | ⟨p, hp, q, hq, rfl, hm⟩
    exacts [⟨_, hm, faceMapping_outside h ht j⟩, ⟨_, hm, faceMapping_new h hp hq⟩]
  · rcases exists_free_after h hpat ha with ⟨t, ht, j, rfl, hm⟩ | ⟨p, hp, q, hq, rfl, hm⟩
    exacts [⟨_, hm, (faceMapping_outside h ht j).symm⟩, ⟨_, hm, (faceMapping_new h hp hq).symm⟩]

end FieldTheoryResults.Orbifold

end
