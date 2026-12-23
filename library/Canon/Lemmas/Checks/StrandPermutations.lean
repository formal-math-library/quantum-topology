/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StrandChord.Completed

/-!
# Permuting the strands of a chord diagram

In the axioms for associators an element of the algebra on three strands appears with its strands
permuted.  The operation `permute` on the completed algebra comes from the liftings of a diagram
along a map of strands; on a diagram, whatever its chords are, it moves every end point from the
strand `a` to the strand `σ a` and keeps its height.

## Main results

* `Checks.StrandPermutations.permute_ofDiagram`: the permuted diagram.
-/

open StrandChord StrandChord.Diagram StrandChord.CompletedChordAlgebra

namespace Checks.StrandPermutations

variable {ι : Type*} [DecidableEq ι]

/-- Moving the strands of a chord diagram along a permutation gives a chord diagram. -/
theorem exists_chords_eq_image (σ : Equiv.Perm ι) (D : Diagram ι) :
    ∃ E : Diagram ι, E.chords = D.chords.image (Sym2.map (Prod.map σ id)) := by
  have hinj : Function.Injective (Prod.map σ (id : ℕ → ℕ)) :=
    σ.injective.prodMap Function.injective_id
  refine ⟨⟨D.chords.image (Sym2.map (Prod.map σ id)), ?_, ?_, ?_⟩, rfl⟩
  · simp only [Finset.forall_mem_image]
    intro c hc
    rw [Sym2.isDiag_map hinj]
    exact D.not_isDiag c hc
  · simp only [Finset.forall_mem_image]
    intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx)
    obtain ⟨z, hz, h⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx')
    rw [hinj h] at hz
    exact Finset.disjoint_left.mp (D.disjoint c hc c' hc' fun e => hne (e ▸ rfl))
      (Sym2.mem_toFinset.mpr hy) (Sym2.mem_toFinset.mpr hz)
  · simp only [Finset.forall_mem_image]
    intro c hc x hx k hk
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hx)
    obtain ⟨c', hc', h⟩ := D.lower c hc y (Sym2.mem_toFinset.mpr hy) k hk
    exact ⟨_, Finset.mem_image_of_mem _ hc', Sym2.mem_map.mpr ⟨_, h, rfl⟩⟩

/-- **Permuting the strands.** The operation of a permutation `σ` sends a diagram to the diagram in
which every end point on a strand `a` lies on the strand `σ a`, at the same height. -/
theorem permute_ofDiagram (R : Type*) [CommRing R] [Fintype ι] (σ : Equiv.Perm ι) (D : Diagram ι) :
    ∃ E : Diagram ι, E.chords = D.chords.image (Sym2.map (Prod.map σ id)) ∧
      permute R σ (ofDiagram R D) = ofDiagram R E := by
  obtain ⟨E, hE⟩ := exists_chords_eq_image σ D
  refine ⟨E, hE, ?_⟩
  have e : rawLifts (fun a => some (σ.symm a)) D.chords = {E.chords} := by
    have hinj : Function.Injective
        (Sym2.map (Prod.map (fun a => some (σ.symm a)) (id : ℕ → ℕ))) :=
      Sym2.map.injective (((Option.some_injective _).comp σ.symm.injective).prodMap
        Function.injective_id)
    have hD : D.chords.image (Sym2.map (Prod.map some id)) =
        E.chords.image (Sym2.map (Prod.map (fun a => some (σ.symm a)) id)) := by
      rw [hE, Raw.image_image_map]
      exact Finset.image_congr fun c _ => Sym2.map_congr fun x _ =>
        Prod.ext (congrArg some (σ.symm_apply_apply x.1).symm) rfl
    ext S
    rw [mem_rawLifts, hD, Finset.mem_singleton, Finset.image_inj hinj]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h, hE, Finset.card_image_of_injective _
      (Sym2.map.injective (σ.injective.prodMap Function.injective_id))]
  unfold permute
  rw [pull_ofDiagram]
  unfold lifts
  rw [e]
  simp [ofRaw_chords]

end Checks.StrandPermutations
