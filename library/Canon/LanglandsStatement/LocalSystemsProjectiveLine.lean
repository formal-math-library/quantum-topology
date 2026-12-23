import Canon.ClassicalLanglands.ProjectiveLine
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# The projective line as a smooth curve

Over a field the structure map of the projective line is smooth of relative dimension one, so the
canonical bundle of the projective line is defined.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace LanglandsStatement

/-- The projective line over a field is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_projectiveLine (k : Type u) [Field k] :
    SmoothOfRelativeDimension 1 (projectiveLine k).hom :=
  projectiveLine.smoothOfRelativeDimension_hom k

end LanglandsStatement

end
