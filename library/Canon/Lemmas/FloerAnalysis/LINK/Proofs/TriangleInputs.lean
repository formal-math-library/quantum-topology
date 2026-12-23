/-
The inputs about triangles under the squares of link minus complexes hold.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The triangle inputs of the squares

The linearised equation of triangles is Fredholm of the index of the class for all nearly symmetric
paths.  So the linear theory at the complex structure and the ends of the triangles at generators
of top degree hold, and the theorems on squares of link minus complexes lose these two hypotheses.

## Main results

* `FloerAnalysis.Link.triangleFredholmInputs`: the linear theory at the complex structure.
* `FloerAnalysis.Link.triangleEndsInputs`: the triangles at tops count into the minus complexes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

/-- The linearised equation of a triangle of a quadruple at the complex structure is Fredholm
with the index of the class. -/
theorem triangleFredholmInputs : TriangleFredholmInputs := fun _ Δ _ _ _ hij hjl hil =>
  Δ.hasTriangleFredholm_and_index_complexStructurePath (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hij hjl hil 1

/-- For generic paths and families the triangles at a generator of top degree count into the minus
complexes, for any number of basepoints. -/
theorem triangleEndsInputs : TriangleEndsInputs := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  exact triangleEndsInputs_of_fredholm hp ENNReal.ofNat_ne_top fun M Δ J hJ i j l hij hjl T _ =>
    have hab := (hJ i j hij).path
    have hbc := (hJ j l hjl).path
    have hac := (hJ i l (hij.trans hjl)).path
    ⟨Δ.hasTriangleFredholm hij.ne hjl.ne (hij.trans hjl).ne hab hbc hac hp ENNReal.ofNat_ne_top T,
      Δ.hasTriangleFredholmIndex hij.ne hjl.ne (hij.trans hjl).ne hab hbc hac hp
        ENNReal.ofNat_ne_top T⟩

end FloerAnalysis.Link
