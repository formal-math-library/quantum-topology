import Canon.Jacobi.StrandAlgebra
import Canon.Jacobi.Symmetrization
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Links3.Jacobi.SymmetrizationEquiv
import Canon.RingTheory.GradedCompletion

/-!
# The tree reduction of a series of Jacobi diagrams on strands

The inverse of the symmetrization map carries a series of Jacobi diagrams on `m` strands, such as
the Kontsevich integral of a string link or its logarithm, to a series of diagrams with free legs of
`m` colours. The tree reduction is its class modulo the diagrams that have a cycle.

## Main definitions

* `FurtherNotions.treeReduction z n`: the term of degree `n` of the tree reduction of the series `z`.
-/

noncomputable section

open Jacobi

namespace FurtherNotions

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- The **tree reduction** of a series `z` of Jacobi diagrams on `m` strands, in degree `n`: the
term of degree `n` of `χ⁻¹ z`, modulo the span of the diagrams that have a cycle. Here `χ` is the
symmetrization map, which places the free legs of each of `m` colours on a strand in all orders and
takes the average; it is a bijection, so that `χ⁻¹ z` is a series of diagrams with free legs. Two
series have the same tree reduction in degree `n` exactly when their terms of degree `n` differ by a
combination of diagrams with a cycle: `FurtherNotions.treeReduction_eq_treeReduction_iff`.

See more: chm-functorial-lmo-invariant p.53
Convention: `z` is any series, the source's being the Kontsevich–LMO invariant of a string link; it is taken term by term, over any field of characteristic zero; diagrams with a component without legs are left out, since these have a cycle. -/
def treeReduction
    (z : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval))) (n : ℕ) :
    TangleSpace K (fun _ : Fin m => SiteKind.asterisk) ⧸
      TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.asterisk) :=
  (TangleSpace.cyclePart K _).mkQ <|
    (LinearEquiv.ofBijective
      (symmetrization K (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
        (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht))
      (Published3.symmetrization_bijective _ _ _ fun _ h => nomatch h)).symm
        (GradedCompletion.component _ n z)

end FurtherNotions

end
