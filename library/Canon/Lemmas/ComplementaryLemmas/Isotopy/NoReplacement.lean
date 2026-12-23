import Canon.Lemmas.ComplementaryLemmas.Isotopy.PlaneAction
import Canon.Lemmas.ComplementaryLemmas.Isotopy.Represented

/-!
# Cofibrant replacements of geometric structures with isotopies need not exist

The geometric structure with isotopies that is represented by the plane has no replacement that is
cofibrant as a smooth simplicial set at the plane.
-/

open CategoryTheory Opposite Limits StructuredManifoldSite StructuredManifoldSite.Sanity

noncomputable section

namespace ComplementaryLemmas

/-- If a map to the structure represented by the plane is a weak equivalence at the plane, then the
value of its source at the plane is not cofibrant. -/
theorem not_cofibrant_representedStructure {j : manSite.CartesianEmbedding}
    {A : GeometricStructureBar manSite 2 j} (q : A ⟶ representedStructure j planeOverPoint)
    (hq : SmoothSSet.weakEquivalences (q.app planeOverPoint)) :
    ¬ SmoothSSet.cofibrations (initial.to (A.obj planeOverPoint)) :=
  PlaneFamily.not_cofibrant_of_action (fun φ => A.act φ) A.act_restrict (q.app planeOverPoint)
    q.comm hq

end ComplementaryLemmas
