/-
The gluing pairing of two series of open diagrams.
-/
import Canon.Aarhus.LensPairing
import Canon.Lemmas.Jacobi.FullOpenOfOpen

/-!
# The pairing of two series of open diagrams

The formulas for the Århus integral of rational surgeries pair series of wheels with the
exponential of a strut.

## Main definitions

* `Aarhus.seriesPairing C D`: the gluing pairing of two series of open diagrams.
* `Aarhus.strutExponential c`: the exponential of `c` times the strut.
-/

noncomputable section

namespace Aarhus

open Jacobi

/-- The gluing pairing of two series of open diagrams, in degree `n` the sum over the pairs of
their terms of the part with `2 n` vertices. It is meant for a first series without struts, where
finitely many pairs contribute to each degree; an infinite sum of non-zero values counts as
zero. -/
def seriesPairing (C D : FullOpenSpace.Completed ℂ) : Space.Completed ℂ :=
  ⟨PowerSeries.mk fun n => ∑ᶠ d : ℕ × ℕ, Space.vertexProj ℂ Empty (2 * n)
      (FullOpenSpace.innerProduct ℂ (GradedCompletion.component _ d.1 C)
        (GradedCompletion.component _ d.2 D)),
    fun n => by
      rw [PowerSeries.coeff_mk]
      exact finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
        fun _ => Space.vertexProj_mem ℂ (2 * n) _⟩

/-- The exponential of `c` times the strut, an edge joining two legs. -/
def strutExponential (c : ℂ) : FullOpenSpace.Completed ℂ :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨c • FullOpenSpace.cls ℂ SmallDiagram.strut.graph,
      Submodule.smul_mem _ _ (FullOpenSpace.cls_mem_degreePart (by decide) _)⟩)

end Aarhus

end
