import Canon.CobordismProgram.BaseChange.Proofs.ThomInvariance
import Canon.CobordismProgram.CobordismCategory.Proofs.ClassifyingSpace
import Canon.CobordismProgram.InfiniteLoop.Proofs.StableInvariance
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv

/-!
# The classifying space of the cobordism category depends only on the type of the base

Let `θ : X → BO(d)` be a tangential structure and `f : Y → X` a weak homotopy equivalence. The
structures `θ` and `θ ∘ f` have weakly equivalent cobordism categories. So a tangential structure
may be replaced by every Serre fibration over `BO(d)` that is homotopy equivalent to it.

## Main results

* `CobordismProgram.areWeaklyEquivalent_thetaClassifyingSpace_comp`
* `CobordismProgram.areWeaklyEquivalent_thetaClassifyingSpace_of_homotopyEquiv`
-/

open CategoryTheory

namespace CobordismProgram

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Invariance in the base.** The classifying space of the cobordism category of a tangential
structure does not change along a weak homotopy equivalence of bases. -/
theorem areWeaklyEquivalent_thetaClassifyingSpace_comp (hd : 1 ≤ d)
    (θ : C(X, TopCat.infiniteGrassmannian d)) {f : C(Y, X)} (hf : f.IsWeakHomotopyEquiv) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace (θ.comp f)))
      ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ)) :=
  .trans _ _ _ (cobordismClassifyingSpace_areWeaklyEquivalent_infiniteLoop_proved hd (θ.comp f))
    (.trans _ _ _ (.rel _ _ ⟨(Functor.const _).map (infiniteLoop.map
        (MadsenTillmann.pullbackMap θ 1 f)), fun _ ↦ isWeakEquivalence_infiniteLoop_map _
          (MadsenTillmann.weakEquivalences_pullbackMap θ 1 hf)⟩)
      (.symm _ _ (cobordismClassifyingSpace_areWeaklyEquivalent_infiniteLoop_proved hd θ)))

/-- Homotopy equivalent tangential structures have weakly equivalent cobordism categories. -/
theorem areWeaklyEquivalent_thetaClassifyingSpace_of_homotopyEquiv (hd : 1 ≤ d)
    {θ : C(Y, TopCat.infiniteGrassmannian d)} {θ' : C(X, TopCat.infiniteGrassmannian d)}
    (e : ContinuousMap.HomotopyEquiv Y X) (he : θ'.comp e.toFun = θ) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
      ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ')) :=
  he ▸ areWeaklyEquivalent_thetaClassifyingSpace_comp hd θ'
    (Export.isWeakHomotopyEquiv_of_homotopic e.toFun e.invFun e.left_inv e.right_inv)

end CobordismProgram
