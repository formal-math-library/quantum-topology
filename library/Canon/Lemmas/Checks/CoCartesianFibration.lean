import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.Lifting
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# CoCartesian fibrations through slices, and the Segal condition for every choice of transport

Lurie calls an edge `e : x ⟶ y` of `X` coCartesian for an inner fibration `p : X ⟶ S` if the map of
slices `X_{e/} ⟶ X_{x/} ×_{S_{p x/}} S_{p e/}` is a trivial Kan fibration (Higher Topos Theory,
Definition 2.4.1.1, dualised).  We show that `InfinityCat.IsCoCartesianFibration` is the notion of
coCartesian fibration that rests on this condition.

The Segal condition in the definition of a symmetric monoidal infinity-category (Higher Algebra,
Definition 2.0.0.7) speaks of the functors induced by the maps `ρ^i`, which are determined up to
equivalence only.  We show that the condition does not depend on their choice.

## Main results

* `Checks.CoCartesianFibration.isCoCartesianFibration_iff`
* `Checks.CoCartesianFibration.isSymmetricMonoidal_iff`
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat

namespace Checks.CoCartesianFibration

/-- A map is a coCartesian fibration exactly when it is an inner fibration and every edge of the
base lifts, with a given source `x`, to an edge `e` for which the map of slices
`X_{e/} ⟶ X_{x/} ×_{S_{p x/}} S_{p e/}` is a trivial Kan fibration. -/
theorem isCoCartesianFibration_iff {X S : SSet.{u}} (p : X ⟶ S) :
    IsCoCartesianFibration p ↔ InnerFibration p ∧
      ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), S.δ 1 f = p.app _ x →
        ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = f ∧
          trivialFibrations (FoundationalLemmas.CoCartesianSlice.sliceMap p e) := by
  simp only [FoundationalLemmas.CoCartesianSlice.trivialFibrations_sliceMap_iff]
  exact Iff.rfl

/-- A coCartesian fibration over the nerve of pointed finite sets is a symmetric monoidal
infinity-category exactly when, for every `n` and for **every** choice of functors associated to the
maps `ρ^i`, their product is an equivalence from the fibre over `{*, 1, …, n}` to the `n`-fold
product of the fibre over `{*, 1}`. -/
theorem isSymmetricMonoidal_iff {C : SSet.{u}} (p : C ⟶ NFin.{u}) :
    IsSymmetricMonoidal p ↔ IsCoCartesianFibration p ∧
      ∀ (n : ℕ) (F : Fin n → ((fibre p (NFin.pt n) : SSet.{u}) ⟶ underlying p)),
        (∀ i, IsAssociatedFunctor p (NFin.rho n i) (F i)) → IsEquivalence (Pi.lift F) := by
  constructor
  · intro h
    refine ⟨h.isCoCartesianFibration, fun n F hF => ?_⟩
    obtain ⟨F', hF', he⟩ := h.segal n
    have := h.isCoCartesianFibration.1
    exact he.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
      (hF' i).areNaturallyEquivalent h.isCoCartesianFibration rfl (hF i))
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun n => ?_⟩
    choose F hF using fun i =>
      IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (NFin.rho n i)
    exact ⟨F, hF, h n F hF⟩

end Checks.CoCartesianFibration
