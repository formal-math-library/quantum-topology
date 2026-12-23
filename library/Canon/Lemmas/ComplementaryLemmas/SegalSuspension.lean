import Canon.Lemmas.AlgebraicTopology.KanRealization.Extend
import Canon.Lemmas.ComplementaryLemmas.PseudoCircle
import Canon.Lemmas.ComplementaryLemmas.SegalSuspension.Segal
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence

/-!
# Weak equivalences of Segal categories that are not homotopy equivalences on mapping spaces

The realisation of the singular complex of the pseudo-circle is a Hausdorff space with a weak
homotopy equivalence to the pseudo-circle. The suspension of this map is a map of Segal categories
that is a weak homotopy equivalence in every degree, while a mapping space of the source is not
homotopy equivalent to the one of the target.

## Main results

* `ComplementaryLemmas.exists_isSegalCategory_not_homotopyEquiv`: the example.
-/

open CategoryTheory Simplicial DeltaGeneratedQuillen

namespace ComplementaryLemmas

/-- For a map from a Hausdorff space to the pseudo-circle, the mapping spaces of the suspensions are
not homotopy equivalent. -/
theorem isEmpty_homotopyEquiv_homFiber {T : Type} [TopologicalSpace T] [T2Space T]
    (c : C(T, KTheory.PseudoCircle)) :
    IsEmpty (ContinuousMap.HomotopyEquiv
      ((suspension T).homFiber (suspensionObj T 0) (suspensionObj T 1))
      ((suspension KTheory.PseudoCircle).homFiber
        (((suspensionMap c).app _).hom.hom (suspensionObj T 0))
        (((suspensionMap c).app _).hom.hom (suspensionObj T 1)))) := by
  refine ⟨fun e => ?_⟩
  have : T2Space ((suspension T).homFiber (suspensionObj T 0) (suspensionObj T 1)) :=
    .of_injective_continuous ofHomFiber_injective ofHomFiber.continuous
  rw [suspensionMap_suspensionObj, suspensionMap_suspensionObj] at e
  exact (PseudoCircle.isEmpty_homotopyEquiv _).elim
    (e.trans homFiberHomeomorph.symm.toHomotopyEquiv)

/-- A weak homotopy equivalence from a Hausdorff space to the pseudo-circle. -/
theorem exists_isPiBijective_pseudoCircle : ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T)
    (c : C(T, KTheory.PseudoCircle)), IsPiBijective c :=
  ⟨_, _, SSet.t2Space_toTop, (sSetTopAdj.counit.app (TopCat.of KTheory.PseudoCircle)).hom,
    FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit _⟩

/-- **Levelwise weak equivalences need not be homotopy equivalences on mapping spaces.** A map of
Segal categories can be a weak homotopy equivalence in every degree while two mapping spaces are not
homotopy equivalent at all. -/
theorem exists_isSegalCategory_not_homotopyEquiv :
    ∃ (X Y : SimplicialObject DeltaGenerated.{0}) (f : X ⟶ Y) (a b : X _⦋0⦌),
      X.IsSegalCategory ∧ Y.IsSegalCategory ∧
      (∀ n, DeltaGenerated.weakHomotopyEquivalences (f.app n)) ∧
      IsEmpty (ContinuousMap.HomotopyEquiv (X.homFiber a b)
        (Y.homFiber ((f.app _).hom.hom a) ((f.app _).hom.hom b))) := by
  obtain ⟨T, _, _, c, hc⟩ := exists_isPiBijective_pseudoCircle
  exact ⟨_, _, suspensionMap c, suspensionObj T 0, suspensionObj T 1, isSegalCategory_suspension,
    isSegalCategory_suspension, weakHomotopyEquivalences_suspensionMap hc,
    isEmpty_homotopyEquiv_homFiber c⟩

/-- The example for simplicial spaces whose spaces of objects are discrete. -/
theorem exists_weakEquivalence_not_homotopyEquiv :
    ∃ (X Y : SimplicialObject DeltaGenerated.{0}) (f : X ⟶ Y) (a b : X _⦋0⦌),
      DiscreteTopology (X _⦋0⦌) ∧ DiscreteTopology (Y _⦋0⦌) ∧
      (∀ n, DeltaGenerated.weakHomotopyEquivalences (f.app n)) ∧
      IsEmpty (ContinuousMap.HomotopyEquiv (X.homFiber a b)
        (Y.homFiber ((f.app _).hom.hom a) ((f.app _).hom.hom b))) := by
  obtain ⟨X, Y, f, a, b, hX, hY, h⟩ := exists_isSegalCategory_not_homotopyEquiv
  exact ⟨X, Y, f, a, b, hX.1, hY.1, h⟩

end ComplementaryLemmas
