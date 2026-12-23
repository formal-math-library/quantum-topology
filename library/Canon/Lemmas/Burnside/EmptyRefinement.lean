/-
Spatial refinements of diagrams whose correspondences of non-identity morphisms are empty.
-/
import Canon.Lemmas.Burnside.CoherentExists

/-!
# Spatial refinements of diagrams with empty correspondences

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, and
assume that the sequences of composable non-identity morphisms of `C` have length at most `m`.
If the correspondence of the composite of every such sequence is empty, the collections of
little boxes carry no box at all, so that there is exactly one family of them, and it is
coherent. Hence `F` has a spatial refinement of every dimension, also of the dimensions below
`m`, and in particular of dimension `0`.

## Main results

* `Burnside.nonempty_spatialRefinement_of_isEmpty`: the existence of a spatial refinement of
  every dimension.
* `Burnside.nonempty_spatialRefinement_of_isEmpty_obj`: the case of a diagram all of whose
  values are empty.
-/

universe v₁ u₁ u

open CategoryTheory BoxMap

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]

/-- There is at most one collection of little boxes without boxes. -/
theorem subsingleton_config_of_isEmpty (k : ℕ) {A : Type*} {X : Type*} (s : A → X)
    [IsEmpty A] : Subsingleton (Config k s) :=
  ⟨fun e e' => by
    cases e
    cases e'
    congr 1 <;> exact funext fun a => isEmptyElim a⟩

/-- **Spatial refinements of a diagram with empty correspondences.** Let `C` be a category in
which the sequences of composable non-identity morphisms have length at most `m`, and let `F`
be a strictly unitary lax 2-functor from `C` to the Burnside category such that the
correspondence of the composite of every such sequence is empty. Then `F` has a spatial
refinement of every dimension `k`, with no condition on `k`. -/
theorem nonempty_spatialRefinement_of_isEmpty {m : ℕ} (hC : ChainLengthLE C m)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) (k : ℕ)
    (hF : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), IsChain m p →
      IsEmpty (F.map (composePath p).toLoc).carrier) :
    Nonempty (SpatialRefinement F k) := by
  have hsub : ∀ ⦃x y : C⦄ (p : Quiver.Path x y), IsChain m p →
      Subsingleton (Config k (F.map (composePath p).toLoc).source) := fun x y p hp =>
    haveI := hF p hp
    subsingleton_config_of_isEmpty k _
  let E : BoxFamily F k m := fun x y p hp _ =>
    ⟨fun a => ((hF p hp).false a).elim, fun a => ((hF p hp).false a).elim,
      fun a => ((hF p hp).false a).elim, fun a => ((hF p hp).false a).elim,
      fun a => ((hF p hp).false a).elim⟩
  have hE : Coherent F k E :=
    ⟨fun x y p hp => continuous_const,
      fun x y p hp t t' _ => rfl,
      fun x z P hP t e _ => (hsub P hP).elim _ _,
      fun x z P hP t e _ => (hsub P hP).elim _ _⟩
  obtain ⟨R, -⟩ := exists_spatialRefinement_of_coherent hC hE
  exact ⟨R⟩

/-- **Spatial refinements of a diagram with empty values.** Let `C` be a category in which the
sequences of composable non-identity morphisms have length at most `m`. A strictly unitary lax
2-functor from `C` to the Burnside category all of whose values are empty sets has a spatial
refinement of every dimension `k`. -/
theorem nonempty_spatialRefinement_of_isEmpty_obj {m : ℕ} (hC : ChainLengthLE C m)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) (k : ℕ)
    (hF : ∀ c : C, IsEmpty (F.obj ⟨c⟩).carrier) : Nonempty (SpatialRefinement F k) :=
  nonempty_spatialRefinement_of_isEmpty hC F k fun x _ p _ =>
    ⟨fun a => (hF x).false ((F.map (composePath p).toLoc).source a)⟩

end Burnside
