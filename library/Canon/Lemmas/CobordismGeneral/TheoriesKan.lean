import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.CoherentFibration

/-!
# The space of field theories is a Kan complex

* `CobordismGeneral.kanComplex_symmMonoidalFun_core`
-/

open CategoryTheory HigherCat

namespace CobordismGeneral

variable {n : ℕ}

/-- Symmetric monoidal functors into a target with Kan complexes as levels form a Kan complex. -/
theorem kanComplex_symmMonoidalFun_core (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C) :
    SSet.KanComplex (symmMonoidalFun A C).core :=
  coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 d.2.unop

end CobordismGeneral
