/-
Finite depth of a subfactor planar algebra, as finiteness of its principal graph.
-/
import Canon.Lemmas.FurtherNotions.FiniteDepth

/-!
# Finite depth as finiteness of the principal graph

A subfactor has finite depth when its principal graph is finite.  For a subfactor planar algebra
`ShadedPlanar.Operations.HasFiniteDepth` asks instead that in some depth the ideal of the last Jones
projection is the whole algebra.  This file states the first condition for the principal graph of
the planar algebra and proves that the two conditions are equivalent.  For the planar algebra of a
subfactor they are equivalent to the finite depth of the subfactor itself, by
`FurtherNotions.FiniteDepth.hasFiniteDepth_iff_isFiniteDepth_of_tower`.

## Main definitions

* `FurtherNotions.HasFinitePrincipalGraph h`: the principal graph of a subfactor planar algebra is
  finite.

## Main results

* `FurtherNotions.hasFiniteDepth_iff_hasFinitePrincipalGraph`: the two conditions are equivalent.
-/

namespace FurtherNotions

open ShadedPlanar ShadedPlanar.Operations

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- **Finite depth**: the principal graph of a subfactor planar algebra is finite, that is, it has
finitely many vertices and finitely many edges.

The condition `ShadedPlanar.Operations.HasFiniteDepth` on the ideals of the Jones projections is
equivalent to it by `hasFiniteDepth_iff_hasFinitePrincipalGraph`.

See more: jones-morrison-snyder-index-5 p.8
Convention: stated for a subfactor planar algebra and its principal graph, in place of a subfactor; an edge is counted once in each of its two directions. -/
def HasFinitePrincipalGraph (h : IsSubfactor O δ) : Prop :=
  Finite O.GraphVertex ∧ Finite (O.principalGraph h).1.Dart

/-- The ideal of the last Jones projection is the whole algebra in some depth exactly when the
principal graph is finite. -/
theorem hasFiniteDepth_iff_hasFinitePrincipalGraph (h : IsSubfactor O δ) :
    O.HasFiniteDepth ↔ HasFinitePrincipalGraph h :=
  FiniteDepth.hasFiniteDepth_iff_finite_principalGraph h

end FurtherNotions
