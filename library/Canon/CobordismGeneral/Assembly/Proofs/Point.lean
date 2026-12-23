import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.Structured.Proofs.Local.Basic

/-!
# Evaluation at the point from a local presentation of the framed bordisms

Maps into a complete target do not see local maps. So evaluation of framed field theories at the
point is a weak equivalence as soon as, for some diagram with a local map to the continuous framed
bordisms, evaluation at a vertex over the positively framed point is one. This holds in every
dimension; the presentation used is that by labelled bordisms with a framed function as last time.

## Main results

* `CobordismGeneral.Assembly.isWeakEquivalence_evalPoint_of_isLocal`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

namespace CobordismGeneral.Assembly

variable {n : ℕ} {F : Local.Diagram n}

/-- **Evaluation at the point from a local presentation.** If `f` is a local map to the continuous
framed bordisms, `x` lies over the point and evaluation at `x` of maps into `C` is a weak
equivalence, so is evaluation of framed field theories at the point. -/
theorem isWeakEquivalence_evalPoint_of_isLocal
    {f : F ⟶ Functor.uncurry.obj (continuousBord n)} (hf : Local.IsLocal f)
    {x : (F.obj (objectIndex n)) _⦋0⦌}
    (hx : (f.app (objectIndex n)).app (op ⦋0⦌) x = continuousPoint n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (heval : IsWeakEquivalence (coherentNat.evalAt (F := F) (G := Functor.uncurry.obj C)
      (objectIndex n) x)) :
    IsWeakEquivalence (PBordFrGamma.evalPoint n C) := by
  obtain ⟨E, hE, hEeval⟩ := exists_coreToContinuousBord n C hC
  refine (hE.comp ?_).of_homotopyClass_eq hEeval.symm
  rw [← hx, ← coherentNat.precomp_evalAt]
  exact (hf C (Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp heval

end CobordismGeneral.Assembly
