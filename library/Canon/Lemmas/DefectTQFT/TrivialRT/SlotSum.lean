/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.IndexSum

/-!
# The slots of the indices of the state sum

The indices of the state sum sit at slots named by sets of vertices: a triangle of a surface with
one of its edges, or an edge of a line with one of its vertices.

## Main definitions

* `DefectTQFT.Slot`, `DefectTQFT.slotRank`: the slots and their ranges;
* `DefectTQFT.GraphChoices.summand`: the product that is summed.

## Main results

* `DefectTQFT.GraphChoices.stateSum_eq_sum`: the state sum as one sum over finite index types.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- A place of an index: a triangle and an edge, or an edge and a vertex. -/
abbrev Slot : Type := Finset ℕ × Finset ℕ ⊕ Finset ℕ × ℕ

/-- The dimension that a label gives to the slots at its simplices. -/
def labelRank : (Σ i, trivialRTLabel k i) → ℕ
  | ⟨1, x⟩ => LineMultimodule.rank x
  | ⟨2, σ⟩ => SurfaceAlgebra.rank σ.toSurfaceAlgebra
  | _ => 0

/-- The number of indices at a slot. -/
def slotRank (K : StratifiedComplex (trivialRTLabel k) 0) (i : Slot) : ℕ :=
  (K.label (i.elim Prod.fst Prod.fst)).elim 0 labelRank

variable {K : StratifiedComplex (trivialRTLabel k) 0}

/-- The slot of a flag. -/
def flagSlot (f : Flag K) : Slot := .inl (f.1.cell, f.2.1)

instance : Finite (Flag K) :=
  have : ∀ t : SurfaceCell K, Finite {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2} := fun t =>
    Set.Finite.to_subtype (t.cell.powerset.finite_toSet.subset fun _ he => mem_powerset.2 he.1)
  inferInstanceAs (Finite (Σ t : SurfaceCell K, {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2}))

instance : Fintype (Flag K ⊕ Incidence K) := Fintype.ofFinite _

variable {M N : StratifiedComplex (trivialRTLabel k) 1}

namespace GraphChoices

variable (c : GraphChoices K) (fi fo : ℕ → ℕ) (cin : ObjectColouring M) (cout : ObjectColouring N)

/-- The summand of the state sum. -/
def summand (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank) :
    k :=
  (∏ᶠ t : SurfaceCell K, c.triangleWeight M N fi fo a t) *
    (∏ᶠ q : {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
        q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
        (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
        (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id},
      edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
    (∏ᶠ e : LineCell K, c.lineWeight a x e) *
    (∏ᶠ z : LineVertex K M N fi fo, c.lineVertexWeight M N fi fo x z) *
    (∏ᶠ z : PointVertex K, c.pointWeight x z) *
    surfaceEndWeight a fi True cin * c.lineEndWeight x fi cin *
    surfaceEndWeight a fo False cout * c.lineEndWeight x fo cout

/-- The state sum as a sum of its summands over all families of indices. -/
theorem stateSum_eq_sum [Fintype (∀ f : Flag K, Fin f.1.label.rank)]
    [Fintype (∀ i : Incidence K, Fin i.1.label.rank)] :
    c.stateSum fi fo cin cout = c.regionWeight M N fi fo *
      ∑ a : ∀ f : Flag K, Fin f.1.label.rank, ∑ x : ∀ i : Incidence K, Fin i.1.label.rank,
        c.summand fi fo cin cout a x := by
  rw [stateSum, finsum_eq_sum_of_fintype]
  exact congrArg (c.regionWeight M N fi fo * ·) (sum_congr rfl fun a _ =>
    finsum_eq_sum_of_fintype _)

end GraphChoices

end DefectTQFT
