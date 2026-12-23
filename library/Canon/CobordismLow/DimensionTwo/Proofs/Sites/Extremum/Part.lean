import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Centre

/-!
# The families of one slot and one class of labels with an extremum form

At an index the families with an extremum form of a sign, a centre in each member lying in one
part with given slots of its two times, and the two values of the label at the centre in a given
set, form a subcomplex.  For a convex set of values it is the new part of one slot of the step of
minima, or of one of the four classes of maxima.

## Main definitions

* `CobordismLow.Sites.IsExtremumAt`, `CobordismLow.Sites.extremumPart`.

## Main results

* `CobordismLow.Sites.IsExtremumAt.map`: it is kept by faces and degeneracies.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType HasCriticalPointsIn)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}

/-- An extremum form whose centres lie in the part `β`, with slots `θ` and the normal value and
the second value of the label in `C`. -/
structure IsExtremumAt (ε : ℝ) (C : Set (ℝ × ℝ)) (β : Fin m) (θ : ∀ i, Fin (k i + 1) →o Fin 2)
    (σ : StructuredFamily (fieldStructure labelType) m k a) : Prop where
  /-- The form, with its centres. -/
  isExtremum : IsExtremum σ ε
  /-- The labels at the centres. -/
  label_mem : HasCriticalPointsIn (fun J ↦ (J.normalLabel, J.label.2) ∈ C) σ
  /-- The centres lie in the part. -/
  mem_part : ∀ s, (centre σ s, s) ∈ σ.family.part β
  /-- The slots of their times. -/
  slot_eq : ∀ s i, slot (σ.family.intervals i) ((centre σ s).2 i) s = θ i

variable {ε : ℝ} {C : Set (ℝ × ℝ)} {β : Fin m} {θ : ∀ i, Fin (k i + 1) →o Fin 2}
  {σ : StructuredFamily (fieldStructure labelType) m k b}

/-- Pulling back along a map of simplices keeps the slot and the class of labels, and the
centres. -/
theorem IsExtremumAt.map (h : IsExtremumAt ε C β θ σ) (f : a ⟶ b) :
    IsExtremumAt ε C β θ (σ.reindex some (fun _ ↦ OrderHom.id) f) ∧
      ∀ s, centre (σ.reindex some (fun _ ↦ OrderHom.id) f) s =
        centre σ (Canon.TopologicalSimplex.map f s) := by
  set τ := σ.reindex some (fun _ ↦ OrderHom.id) f
  have hτ := Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f
  have hpart : ∀ s, (centre σ (Canon.TopologicalSimplex.map f s), s) ∈ τ.family.part β := fun s ↦
    (σ.family.mem_reindex_part (fun _ ↦ OrderHom.id) f).2
      ⟨(σ.family.isBordismFamily β).mem_box _ (h.mem_part _), h.mem_part _⟩
  obtain ⟨hτe, hc⟩ := h.isExtremum.piece hτ fun s ↦ τ.family.mem_total_of_mem_part (hpart s)
  refine ⟨⟨hτe, h.label_mem.piece hτ, fun s ↦ ?_, fun s i ↦ ?_⟩, hc⟩
  · rw [hc]
    exact hpart s
  · rw [hc]
    exact (slot_reindex (σ.family.intervals i) OrderHom.id f _ s).trans (h.slot_eq _ i)

/-- The families of one slot and one class of labels with an extremum form. -/
def extremumPart (ε : ℝ) (C : Set (ℝ × ℝ)) (d : Local.Index 2)
    (β : Fin (Bridge.toCanonGamma.obj d.1).card) (θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2) :
    ((fieldBord labelType).obj d).Subcomplex where
  obj L := {σ | IsExtremumAt ε C β θ
    (σ : StructuredFamily (fieldStructure labelType) _ _ L.unop)}
  map f _ h := (h.map f.unop).1

end CobordismLow.Sites
