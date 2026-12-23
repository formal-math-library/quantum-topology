/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.SharedStages
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageDegrees

/-!
# The labels of the classes read off the first stage

When every fixed middle of the cut book is the middle of a side of the first stage, a sum over the
labels at these middles and over two ends with one label at every middle is a sum over the two
ends alone, the labels being read off the first.

## Main definitions

* `FieldTheoryResults.CutBook.openColours`: the colours of a triangle with labels of the degrees of its sides.

## Main results

* `FieldTheoryResults.CutBook.sum_shared_ends`: the sum over the ends.
* `FieldTheoryResults.CutBook.cutSide_zero`, `FieldTheoryResults.CutBook.cutSide_flips`: the middles of their sides.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.CutBook

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open FieldTheoryResults.RimSystem

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [T2Space N] {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {S : Set (Fin L.size)}
  {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)} (hf : IsBookMap U μ f)
  (hg : L.IsCutMap S f g)

omit [T2Space M] [T2Space N] in
/-- A middle of a side of a triangle is the point of its map into the cut book. -/
theorem stageMap_middle (k : ℕ) (i : Fin L.size) (m : Fin 3) :
    hg.stageMap hf k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) =
      g (L.tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)),
        L.stageHeight k (L.tri k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)))) :=
  rfl

/-- The middles of the sides are points of the triangles. -/
theorem cutSide_eq_stageMap {k : ℕ} (hk : k ≤ L.flips) (i : Fin L.size) (m : Fin 3) :
    cutSide hf hg k i m = hg.stageMap hf k i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) := by
  rw [← hg.cellMap_atSide hf hk (Or.inl (atStage_sideFace L k i)), map_edgeMiddle]
  rfl

/-- **The middles of the sides of the first stage** are at the start. -/
theorem cutSide_zero (i : Fin L.size) (m : Fin 3) :
    cutSide hf hg 0 i m =
      g (L.tri 0 i (edgeMiddle (m.succAbove 0) (m.succAbove 1)), ⟨0, le_rfl, zero_le_one⟩) :=
  (cutSide_eq_stageMap hf hg (Nat.zero_le _) i m).trans ((stageMap_middle hf hg 0 i m).trans
    (congrArg (fun t => g (_, t))
      (Subtype.ext ((L.stageHeight_coe (Nat.zero_le _) _).trans (L.height_zero _)))))

/-- **The middles of the sides of the last stage** are at the end. -/
theorem cutSide_flips (i : Fin L.size) (m : Fin 3) :
    cutSide hf hg L.flips i m =
      g (L.tri L.flips i (edgeMiddle (m.succAbove 0) (m.succAbove 1)),
        ⟨1, zero_le_one, le_rfl⟩) := by
  refine (cutSide_eq_stageMap hf hg le_rfl i m).trans ((stageMap_middle hf hg _ i m).trans ?_)
  by_cases hU : L.tri L.flips i (edgeMiddle (m.succAbove 0) (m.succAbove 1)) ∈ U
  · exact congrArg (fun t => g (_, t))
      (Subtype.ext ((L.stageHeight_coe le_rfl _).trans (L.height_flips _ hU)))
  · exact hg.collapse _ hU _ _

variable {G : Type w'} [Group G] (ρ : PathDegree N G) {I I₀ : Type*} (col : G → Finset I)
  (st : I → I → I → Finset I₀)

/-- The colours of a triangle of a stage: labels with the degrees of its sides and a state of
them. -/
def openColours (k : ℕ) (i : Fin L.size) : Finset ((Fin 3 → I) × I₀) :=
  faceColours (fun p => col (colourDeg ρ (Layering.cutSystem hf hg) p)) st (cutSide hf hg k i)

variable {ζ : Type*} [Fintype ζ] {e : ζ → N}

omit [Fintype ζ] in
/-- The colours with fixed labels are colours that have them at their middles. -/
theorem mem_cutColours_iff (he : Injective e) {β : ζ → I}
    (hβ : ∀ z, β z ∈ col (colourDeg ρ (Layering.cutSystem hf hg) (e z))) {k : ℕ} {i : Fin L.size}
    {x : (Fin 3 → I) × I₀} :
    x ∈ cutColours hf hg ρ col st e β k i ↔ x ∈ openColours hf hg ρ col st k i ∧
      ∀ m z, cutSide hf hg k i m = e z → x.1 m = β z := by
  simp only [cutColours, openColours, mem_faceColours]
  constructor
  · refine fun h => ⟨⟨fun m => ?_, h.2⟩, fun m z hz => ?_⟩
    · by_cases hm : ∃ z, e z = cutSide hf hg k i m
      · obtain ⟨z, hz⟩ := hm
        have := h.1 m
        rw [← hz, fixColours_apply he, Finset.mem_singleton] at this
        rw [← hz, this]
        exact hβ z
      · push Not at hm
        have := h.1 m
        rwa [fixColours_of_notMem _ _ hm] at this
    · have := h.1 m
      rwa [hz, fixColours_apply he, Finset.mem_singleton] at this
  · refine fun h => ⟨fun m => ?_, h.1.2⟩
    by_cases hm : ∃ z, e z = cutSide hf hg k i m
    · obtain ⟨z, hz⟩ := hm
      rw [← hz, fixColours_apply he, Finset.mem_singleton]
      exact h.2 m z hz.symm
    · push Not at hm
      rw [fixColours_of_notMem _ _ hm]
      exact h.1.1 m

/-- **A sum over fixed labels and shared ends is a sum over the ends**, the labels read off the
first. -/
theorem sum_shared_ends {K : Type*} [AddCommMonoid K] (he : Injective e)
    (rep : ζ → Fin L.size × Fin 3) (hrep : ∀ z, cutSide hf hg 0 (rep z).1 (rep z).2 = e z)
    (F : (ζ → I) → (Fin L.size → (Fin 3 → I) × I₀) → (Fin L.size → (Fin 3 → I) × I₀) → K)
    (hF : ∀ β σ τ, ¬ SharedEnds hf hg σ τ → F β σ τ = 0) :
    ∑ β ∈ Fintype.piFinset (fun z => col (colourDeg ρ (Layering.cutSystem hf hg) (e z))),
        ∑ σ ∈ Fintype.piFinset (cutColours hf hg ρ col st e β 0),
          ∑ τ ∈ Fintype.piFinset (cutColours hf hg ρ col st e β L.flips), F β σ τ =
      ∑ σ ∈ Fintype.piFinset (openColours hf hg ρ col st 0),
        ∑ τ ∈ Fintype.piFinset (openColours hf hg ρ col st L.flips),
          F (fun z => (σ (rep z).1).1 (rep z).2) σ τ := by
  set B := Fintype.piFinset fun z => col (colourDeg ρ (Layering.cutSystem hf hg) (e z)) with hB
  set A := fun k => Fintype.piFinset (openColours hf hg ρ col st k) with hA
  have sub : ∀ β ∈ B, ∀ k, Fintype.piFinset (cutColours hf hg ρ col st e β k) =
      (A k).filter fun σ => ∀ i m z, cutSide hf hg k i m = e z → (σ i).1 m = β z := by
    intro β hβ k
    ext σ
    simp only [A, Fintype.mem_piFinset, Finset.mem_filter,
      mem_cutColours_iff hf hg ρ col st he (Fintype.mem_piFinset.1 hβ)]
    exact forall_and
  rw [Finset.sum_congr rfl fun β hβ => (by
    rw [sub β hβ 0, sub β hβ L.flips, Finset.sum_filter]
    exact Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_filter] :
      _ = ∑ σ ∈ A 0, if ∀ i m z, cutSide hf hg 0 i m = e z → (σ i).1 m = β z then
        ∑ τ ∈ A L.flips, (if ∀ i m z, cutSide hf hg L.flips i m = e z → (τ i).1 m = β z then
          F β σ τ else 0) else 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_congr rfl fun β _ => Finset.ite_sum_zero _ _ _]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases hs : SharedEnds hf hg σ τ
  · rw [Finset.sum_eq_single (fun z => (σ (rep z).1).1 (rep z).2)]
    · rw [if_pos, if_pos]
      · exact fun i m z hz => hs true false i (rep z).1 m (rep z).2 (hz.trans (hrep z).symm)
      · exact fun i m z hz => hs false false i (rep z).1 m (rep z).2 (hz.trans (hrep z).symm)
    · intro β _ hne
      rw [if_neg fun h => hne (funext fun z => (h _ _ z (hrep z)).symm)]
    · intro h
      refine absurd (Fintype.mem_piFinset.2 fun z => ?_) h
      have := (mem_faceColours.1 (Fintype.mem_piFinset.1 hσ (rep z).1)).1 (rep z).2
      rwa [hrep] at this
  · simp [hF _ _ _ hs]

end FieldTheoryResults.CutBook

end
