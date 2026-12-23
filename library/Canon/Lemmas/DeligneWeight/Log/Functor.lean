/-
The logarithmic forms of log pairs.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Projective
import Canon.Lemmas.DeligneWeight.Log.Manifold
import Canon.Lemmas.DeligneWeight.Total.Components

/-!
# The logarithmic forms of log pairs

The logarithmic forms on the components of log pairs are functorial in the maps of log pairs.

## Main definitions

* `FurtherNotions.DeligneWeight.logFunctor`: the functor.
-/

open FurtherNotions.WeightFiltration
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DeligneWeight

/-- The complexes of **logarithmic forms on the components** of log pairs. -/
def logFunctor : ComponentPairFunctor where
  obj P c := logForms (isNormalCrossings_component P.isNormalCrossing c)
  map hf := logForms.pullback _ _ ⟨hf.contMDiff, hf.mfderiv_complexStructure⟩ hf.mem_divisor_iff
  map_comp hg hf a := Subtype.ext <| funext fun k => funext fun x =>
    (Manifold.pullback_pullback_apply (hf.contMDiff.mdifferentiable (by simp) x)
      (hg.contMDiff.mdifferentiable (by simp) _) (a.1 k)).symm

end FurtherNotions.DeligneWeight
