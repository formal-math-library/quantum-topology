/-
The minus complex has just one absolute grading.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.ExistsUnique
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.Normalised

/-!
# The absolute grading of the minus complex exists and is unique

Ozsváth and Szabó characterise the absolute grading by its properties: it lifts the relative one,
the maps between the flavours keep it, `ĤF(S³)` is in degree zero, and the map of a cobordism has
degree `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`.  At a vertex of a structure with torsion first Chern class
exactly one function on the pairs `[x, i]` with `i < 0` comes from a grading with these properties.

## Main results

* `AdditionalLemmas.AbsoluteGrading.eq_of_isMinusGrading`: two gradings of the minus complex agree, also
  when they come from different families of degrees.
* `AdditionalLemmas.AbsoluteGrading.existsUnique_minusDegree`: there is exactly one.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

namespace AdditionalLemmas.AbsoluteGrading

variable {X : BasedThreeManifold}

/-- Two gradings of the minus complex at a vertex agree, whatever absolute gradings they come
from. -/
theorem eq_of_isMinusGrading {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {n : FloerVertex X f s} {deg deg' : DegreeFamily}
    {gr gr' : n.diagram.spinGenerators s × f.levels → ℤ} {c c' : ℚ}
    (h : n.IsMinusGrading deg gr c) (h' : n.IsMinusGrading deg' gr' c')
    (p : n.diagram.spinGenerators s × f.levels) : (gr p : ℚ) + c = gr' p + c' := by
  have hdeg : deg n.diagram p.1 = deg' n.diagram p.1 := by
    rcases Nat.eq_zero_or_pos n.diagram.genus with hg | hg
    · rw [h.2.2.2.1 hg _ p.1.2, h'.2.2.2.1 hg _ p.1.2]
    · exact eq_of_isRationalGrading h.2.2.1.toIsRationalGrading h'.2.2.1.toIsRationalGrading hg
        h.2.1 _ p.1.2
  rw [h.2.2.2.2.2 p, h'.2.2.2.2.2 p, FloerVertex.IsMinusGrading.pairDegree,
    FloerVertex.IsMinusGrading.pairDegree, hdeg]

/-- **The minus complex has exactly one absolute grading** at every vertex of a structure with
torsion first Chern class. -/
theorem existsUnique_minusDegree {s : X.SpinClass} (hs : HasTorsionChernClass X.orientation s)
    (n : FloerVertex X .minus s) :
    ∃! d : n.diagram.spinGenerators s × Flavour.minus.levels → ℚ,
      ∃ deg gr c, n.IsMinusGrading deg gr c ∧ ∀ p, d p = gr p + c := by
  obtain ⟨deg, hdeg, -⟩ := exists_isAbsoluteGrading_and_eq
  obtain ⟨gr, c, h⟩ :=
    FloerTheory.InvolutiveCobordism.exists_isMinusGrading_normalised hdeg hs n
  refine ⟨fun p => gr p + c, ⟨_, gr, c, h, fun _ => rfl⟩, ?_⟩
  rintro d ⟨deg', gr', c', h', hd⟩
  exact funext fun p => (hd p).trans (eq_of_isMinusGrading h' h p)

end AdditionalLemmas.AbsoluteGrading
