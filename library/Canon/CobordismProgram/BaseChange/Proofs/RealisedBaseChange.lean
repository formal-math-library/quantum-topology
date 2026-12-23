import Canon.CobordismProgram.BaseChange.Proofs.TangentialBaseChange
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.Realisation.Proofs.Fibrant

/-!
# The realised bordisms under a change of base

Over a weak homotopy equivalence of bases the realisations of the bordisms with a pulled-back
tangential structure and with the structure itself are weakly equivalent, as `Γ`-spaces.

## Main results

* `CobordismProgram.BaseChange.isWeakEquivalence_realisation_tangentialMap`
* `CobordismProgram.BaseChange.areWeaklyEquivalent_realisation_comp`
-/

open CategoryTheory HigherBord HigherCat

noncomputable section

namespace CobordismProgram.BaseChange

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) {f : C(Y, X)}

/-- Realised, the map of bordisms along a weak homotopy equivalence of bases is a weak equivalence
at every pointed set. -/
theorem isWeakEquivalence_realisation_tangentialMap (hf : f.IsWeakHomotopyEquiv) (m : SegalGamma) :
    HigherCat.IsWeakEquivalence
      ((Functor.whiskerRight (tangentialMap θ f d) (realisation d)).app m) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1 <|
    isWeakEquivalence_realisation_map ((tangentialMap θ f d).app m) fun k =>
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_tangentialMap θ f hf (m, k))

/-- The realised bordisms with a pulled-back structure are weakly equivalent to those with the
structure itself. -/
theorem areWeaklyEquivalent_realisation_comp (hf : f.IsWeakHomotopyEquiv) :
    AreWeaklyEquivalent
      (PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre (θ.comp f)) d d ⋙ realisation d)
      (PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⋙ realisation d) :=
  Relation.EqvGen.rel _ _ ⟨Functor.whiskerRight (tangentialMap θ f d) (realisation d),
    isWeakEquivalence_realisation_tangentialMap θ hf⟩

end CobordismProgram.BaseChange
