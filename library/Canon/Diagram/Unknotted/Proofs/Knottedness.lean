/-
Proofs: knottedness is in NP.
-/
import Canon.Diagram.Unknotted.Statements
import Canon.NormalSurfaces.Knottedness.Proofs.PurgeAssembly

/-!
# Knottedness is in NP

A certificate of knottedness lists short vectors of numbers: an orientation of the tetrahedra of the
exterior, and for each step of a hierarchy the weights of a surface with the data of a purge.

## Main results

* `Diagram.knottedness_inNP_proved`.
-/

namespace Diagram

/-- **Knottedness is in NP.**

Route: Lackenby's certificate, a hierarchy of surfaces with short vectors, each cut followed by the
removal of the parallelity bundle, in a form that departs from the paper as follows.  Theorem 1.1
is not drawn from Theorems 1.3 and 1.5: no genus or Thurston norm is certified, but that the
diagram is knotted.  The exterior is that of a lattice layout of the diagram with a triangulation
of polynomial size (`Canon.RunTube.exists_triangulation_exterior`,
`NormalSurfaces.Knottedness.exists_startProgram_isGoodStage`).  For the handle structures of
decorated sutured manifolds and the allowable hierarchies of Theorem 3.1 there are complexes of
cells with marked edges in the boundary, and a stage is useful when every disc crossing the marks
at most three times has trivial boundary
(`NormalSurfaces.Knottedness.PatternedComplex.IsUseful`).  That an accepted certificate shows
knottedness is proved for closed boundary walks and the fundamental group of the complex: a stage
passing the final test is useful in this sense, which replaces the product test of Theorem 12.1
(the test asks that every boundary component with lakes be a sphere, that the marks on it be
connected and that, when at most three marked edges part them, one of the two parts be small,
`NormalSurfaces.Knottedness.PatternedComplex.PassesEndTest.isPiUseful`), a step reflects it, in
place of the pulling back of tautness in Theorem 2.3
(`NormalSurfaces.Knottedness.PatternedComplex.IsSoundStage.isPiUseful_of_isStep`), and the start
of an unknot lacks it (`NormalSurfaces.Knottedness.startProgram_sound`).  Conversely the start of
a knot is useful, by the loop theorem for the boundary torus and counts of Euler characteristics
(`NormalSurfaces.Knottedness.hasOddWalksEssential_of_not_isUnknotInSphere`,
`NormalSurfaces.Knottedness.isUseful_start_of_not_isUnknotInSphere`).  In place of Theorem 2.4
(existence of hierarchies) and Theorem 5.5, a stage that fails the test has a two-sided surface of
non-zero class that is least for crossings plus twice the defect of its double (for a connected
surface with boundary: crossings less four times the Euler characteristic, up to a constant), then
for weights, and then has the greatest sum of squares
(`NormalSurfaces.Knottedness.PatternedComplex.IsGoodStage.exists_isLeastSurface`,
`NormalSurfaces.Knottedness.PatternedComplex.Pattern.exists_isBestSurface`).  In place of regulated
surfaces and Theorem 7.9, the weights of this surface are indecomposable (see
`NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBestSurface.isIndecomposable_carrierWeight`)
and by the bound of Section 8 they have polynomially many bits
(`NormalSurfaces.Knottedness.PatternedComplex.Carrier.IsIndecomposable.apply_le`,
`NormalSurfaces.Knottedness.PatternedComplex.IsGoodStage.exists_short_step`).  The cut is
along the double of the surface and is useful
(`NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsLeastSurface.isUseful_cut`).  The orbit
counting of Agol, Hass and Thurston in Section 9 is done on codes by the step program
(`NormalSurfaces.Knottedness.polyTime_stepTable`).  For the algorithm of Section 10 the
certificate names groups of cells that look like plates from outside, at end balls or over a
layer; these are collapsed and the rest of the bundle is cut off, so no ball is recognised
(`NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble.exists_stepGroups`,
`NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble.IsStepGroups.exists_table`,
`NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble.IsStepGroups.isUseful_restrict`).
The complexity of Section 5 becomes a measure that is polynomial at the start and falls in each
step (`NormalSurfaces.Knottedness.PatternedComplex.IsBoundedStage.of_isLeafList`), so the
certificate is short (`NormalSurfaces.Knottedness.exists_chain_of_potential`).  The torus
decomposition of Section 11, the Seifert fibred case and the reductions of Section 14 are not
used.  These are put together in `NormalSurfaces.Knottedness.inNP_knotDiagram`. -/
theorem knottedness_inNP_proved :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} :=
  NormalSurfaces.Knottedness.inNP_knotDiagram

end Diagram
