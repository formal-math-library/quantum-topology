import Canon.Jacobi.Wheeling
import Canon.RingTheory.GradedCompletion

/-!
# The diagrammatic differential operator of a series of open diagrams

An open Jacobi diagram `C` with `n` legs acts on the space `B` of open diagrams by gluing all its
legs to legs of the argument. The action is linear in `C`, and a formal series `C = ∑ C_n`, with
`C_n` a combination of diagrams with `n` legs, acts by the sum of the operators of its terms,
which is finite on each diagram.
-/

namespace Jacobi

/-- The combinations of open Jacobi diagrams with exactly `n` legs, a subspace of the space `B`
of open diagrams. -/
noncomputable def OpenSpace.legsPart (k : Type*) [CommRing k] (n : ℕ) : Submodule k (OpenSpace k) :=
  Submodule.span k {x | ∃ D : TangleDiagram Unit, Fintype.card D.L = n ∧ x = TangleSpace.of k _ D}

/-- The operator of the terms `C_0, …, C_N` of a sequence of elements of the space `B` of open
diagrams: the sum of the diagrammatic differential operators `∂_{C_n}` for `n ≤ N`. -/
noncomputable def openDiffOpUpTo (k : Type*) [CommRing k] [Invertible (2 : k)]
    (C : ℕ → OpenSpace k) (N : ℕ) : OpenSpace k →ₗ[k] OpenSpace k :=
  ∑ n ∈ Finset.range (N + 1), diffOp k () (Or.inl rfl) (C n)

/-- The diagrammatic differential operator `∂_C` on the space `B` of open Jacobi diagrams, for a
formal series `C = ∑ C_n` of open diagrams graded by the number of legs: `C_n` is a combination
of diagrams with `n` legs. It is the linear map that sends the class of a diagram `D` to the sum
of `∂_{C_n} D` over `n`, where the operator of a diagram with `n` legs, `Jacobi.diffOp`, glues
all its legs to distinct legs of `D` in each possible way, adds up the results in which every
connected component still has a leg, and is extended linearly. The terms with `n` greater than
the number of legs of `D` vanish, so the sum is taken over `n` up to that number. A single
diagram, or a combination of diagrams, with `n` legs is the series with one term, in place `n`.

See more: cdm-vassiliev-book p.326

Convention: a diagram with `n` legs acts by zero on the diagrams with fewer than `n` legs; the empty diagram acts as the identity, also on the empty diagram. -/
noncomputable def openDiffOp (k : Type*) [CommRing k] [Invertible (2 : k)]
    (C : GradedCompletion.space (OpenSpace.legsPart k)) : OpenSpace k →ₗ[k] OpenSpace k :=
  TangleSpace.lift
    (fun D => openDiffOpUpTo k C.1 (D.numLegs ()) (TangleSpace.of k _ D))
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := id h
      have hn : E.numLegs () = D.numLegs () := by
        have := (SiteKind.SameLegs.perm (hl ())).length_eq
        rwa [List.length_map] at this
      rw [hn, TangleSpace.of_iso h])
    (fun D v i j hij => by
      rw [TangleSpace.of_swapSlots D v hij, map_neg]
      rfl)
    (fun D v w hD hvw => by
      rw [TangleSpace.of_ihx D hD hvw, map_add]
      rfl)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

end Jacobi
