/-
The loop degree of open Jacobi diagrams, and trivalent graphs of a given loop degree.
-/
import Canon.Jacobi.Algebra
import Canon.Jacobi.MarkedOpenDiagram
import Canon.Lemmas.Jacobi.LoopDegree

/-!
# Loop parts of series of open Jacobi diagrams

The loop degree of a connected open Jacobi diagram is the first Betti number of its graph.  The
relations AS and IHX are homogeneous for it, so a series of open diagrams has a part of every
loop degree: the combination of its connected diagrams with that many loops.  The trivalent graph
that remains when the legs of such a diagram are shaved off has the same loop degree.

## Main definitions

* `Jacobi.loopPart k n`: the part of loop degree `n` of a series of open diagrams.
* `Jacobi.MarkedOpenDiagram.IsLoopGraph M n`: the graph of a marked open diagram is connected,
  trivalent and has first Betti number `n`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [CommRing k]

open Classical in
/-- The map on open diagrams that keeps the class of a connected diagram with first Betti number
`n` and sends the classes of the other diagrams to zero. -/
def loopComponent (n : ℕ) : OpenSpace k →ₗ[k] OpenSpace k :=
  TangleSpace.lift (fun D => if D.HasLoopDegree n then of k _ D else 0)
    (fun D E h => by
      simp only [hasLoopDegree_iso h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      simp only [hasLoopDegree_swapSlots]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      simp only [hasLoopDegree_ihxSwap]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with h | h <;> cases h)
    (fun _ _ _ hs _ => by cases hs)

open Classical in
/-- The value on a diagram. -/
theorem loopComponent_of (n : ℕ) (D : TangleDiagram Unit) :
    loopComponent k n (of k _ D) = if D.HasLoopDegree n then of k _ D else 0 :=
  TangleSpace.lift_of _ _ _ _ _ _ D

/-- The loop component keeps the degree. -/
theorem loopComponent_mem_degreePart (n d : ℕ) (x : OpenSpace k)
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    loopComponent k n x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
  · rintro _ ⟨D, hD, rfl⟩
    rw [loopComponent_of]
    split_ifs
    · exact Submodule.subset_span ⟨D, hD, rfl⟩
    · exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- The **part of loop degree `n`** of a series of open Jacobi diagrams.  The loop degree of a
diagram is the first Betti number of its graph, and the relations AS and IHX are homogeneous for
it.  So it grades the space of the series of connected diagrams, in which the logarithm of the
Kontsevich integral takes its values, and on this space `loopPart k n` is the projection onto the
series of diagrams with `n` loops.  A series that is not in this space is projected onto it
first: in every degree the connected diagrams with `n` loops are kept and all others are dropped.

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.6
See more: cdm-vassiliev-book p.342
Convention: the first Betti number of a connected graph with `a` trivalent vertices and `b` legs is `n` when `a + 2 = b + 2 n`; diagrams that are not connected, for which no loop degree is used, go to zero. -/
def loopPart [Invertible (2 : k)] (n : ℕ) :
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.mapL (loopComponent k n) (fun d x hx => loopComponent_mem_degreePart k n d x hx)

variable {k}

/-- The graph of a marked open diagram is a **connected trivalent graph with `n` loops**: it is
connected and has `2 n - 2` vertices, so that its first Betti number is `n`. With one loop it is a
circle without vertices. Connectedness is read on the graph with one leg on every edge, in which
such a circle is seen.

See more: cdm-vassiliev-book p.343
See more: garoufalidis-rozansky-loop-expansion-kontsevich p.6
Convention: loops and multiple edges are allowed; a circle without vertices counts as a graph with one loop and the empty graph is not connected. -/
def MarkedOpenDiagram.IsLoopGraph (M : MarkedOpenDiagram k) (n : ℕ) : Prop :=
  (M.attachGraph fun _ => 1).Connected ∧ Fintype.card M.V + 2 = 2 * n

end Jacobi

end
