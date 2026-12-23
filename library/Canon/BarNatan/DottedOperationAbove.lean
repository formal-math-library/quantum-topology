/-
The operation of a planar arc diagram on complexes of dotted cobordisms that are bounded above,
after Sections 5 and 11.2 of Bar-Natan.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.DottedPlanarLaws

/-!
# Planar arc diagrams on complexes bounded above

A planar arc diagram makes a complex of complexes of shifted smoothings and dotted cobordisms of
degree `0`, one in each of its holes, as a tensor product does.  The formula does not need the
complexes to have finite length: when they are bounded above every degree of the result is a
finite sum.  The differentials may all raise the degree by one or all lower it by one.

## Main definitions

* `BarNatan.ArcDiagram.aboveComplexOp`: this operation.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R]

/-- **The operation of a planar arc diagram on complexes bounded above**: for a planar arc diagram
`D` and complexes `Ω i` of formal sums of shifted smoothings in its holes, bounded above, whose
differentials all raise or all lower the degree by one, the complex `D(Ω)`.  In degree `r` it is
the sum, over the choices of a summand in every hole with degrees adding up to `r`, of the
smoothings glued by `D`, the shifts added, and its differential is the signed sum over the holes
of `D` applied to one differential and to identities.

Convention: Bar-Natan's D(Ω₁, …, Ω_d) in the dotted theory of his Section 11.2, which repeats the construction of Section 5 verbatim with Cob³•/l in place of Cob³/l, here with its gradings (degree 0 between shifted smoothings, Section 10.3); the operation over an arbitrary additive planar category is `BarNatan.boundedAboveOperation`. Widened from finite length to bounded above (each degree still a finite sum) and to either direction of the differential; the holes are ordered and the sign counts the degrees in the earlier holes.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def ArcDiagram.aboveComplexOp {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
    {ks : ι → ℕ} (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {c : ComplexShape ℤ}
    (hc : StepsByOne c) (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) : HomologicalComplex (Mat_ (ShiftedDotted R k)) c :=
  boundedAboveOperation (D.shiftedDotOp hD) (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD)
    hc Ω hΩ

end BarNatan
