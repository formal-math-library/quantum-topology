/-
The smooth forms off the divisors of log pairs.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Germs
import Canon.Lemmas.DeligneWeight.Forms.Complex
import Canon.Lemmas.DeligneWeight.Log.Functor
import Canon.Lemmas.DeligneWeight.Purity.LogForms
import Canon.Lemmas.DeligneWeight.Total.Truncation

/-!
# The smooth forms of log pairs

The smooth complex valued forms off the divisor, on the components of log pairs, are functorial in
the maps of log pairs.  Complex conjugation acts on them, and the logarithmic forms are among them.

## Main definitions

* `FurtherNotions.DeligneWeight.formsFunctor`: the functor.
* `FurtherNotions.DeligneWeight.formsConj`: the complex conjugation.
* `FurtherNotions.DeligneWeight.logToForms`: the inclusion of the logarithmic forms.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_formsConj`: the conjugation is an automorphism.
-/

open FurtherNotions.WeightFiltration
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DeligneWeight

attribute [local instance] Module.Grassmannian.classicalTopology

/-- The complexes of **smooth forms off the divisor** on the components of log pairs. -/
def formsFunctor : ComponentPairFunctor where
  obj P c := openForms.localComplex (𝓡 (2 * componentDim P.variety c))
    (isNormalCrossings_component P.isNormalCrossing c).compl
  map hf := openForms.pullBack hf.contMDiff fun x => not_congr (hf.mem_divisor_iff x)
  map_comp hg hf a := openForms.pullback_comp hf.contMDiff
    (fun x => not_congr (hf.mem_divisor_iff x)) hg.contMDiff
    (fun x => not_congr (hg.mem_divisor_iff x)) a

/-- The **complex conjugation** of smooth forms. -/
def formsConj : formsFunctor.Hom formsFunctor where
  app _ _ := openForms.conjHom
  app_map _ _ := rfl

/-- The complex conjugation is an automorphism. -/
theorem isLocalQuasiIso_formsConj (P : LogPair) (c : ConnectedComponents P.variety.points)
    (m : ℤ) : (formsConj.truncate.app P c).IsLocalQuasiIso m :=
  .of_inverse (ψ := formsConj.truncate.app P c) openForms.conj_conj openForms.conj_conj

/-- The **logarithmic forms** are smooth forms off the divisor. -/
def logToForms : logFunctor.unfiltered.Hom formsFunctor where
  app _ _ := logForms.toForms _
  app_map _ _ := rfl

end FurtherNotions.DeligneWeight
