import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Category.CompHaus.Basic

/-!
# Evaluation on compactly generated spaces

The evaluation map of a family of maps out of a compactly generated space is jointly continuous
when the family is parametrised by a locally compact space.

## Main statements

* `ComplementaryLemmas.continuous_uncurry_of_uCompactlyGenerated`: joint continuity of the evaluation.
* `ComplementaryLemmas.uCompactlyGeneratedSpace_prod`: the product of a compactly generated space and a
  locally compact Hausdorff space is compactly generated.
* `ComplementaryLemmas.continuous_iff_forall_family`: continuity for the compact-open topology is tested on
  families over compact Hausdorff spaces.
-/

universe u v w

open Topology

namespace ComplementaryLemmas

variable {G : Type w} {Y : Type v} {Z : Type*} [TopologicalSpace G] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A family of continuous maps `Y → Z`, depending continuously (for the compact-open topology) on
a point of a locally compact space, is jointly continuous when `Y` is compactly generated. -/
theorem continuous_uncurry_of_uCompactlyGenerated [LocallyCompactSpace G]
    [UCompactlyGeneratedSpace.{u} Y] {φ : G → C(Y, Z)} (hφ : Continuous φ) :
    Continuous fun p : G × Y => φ p.1 p.2 := by
  have h1 : ∀ y : Y, Continuous fun g : G => φ g y := fun y =>
    (continuous_eval_const y).comp hφ
  let ψ : Y → C(G, Z) := fun y => ⟨fun g => φ g y, h1 y⟩
  have hψ : Continuous ψ := by
    refine continuous_from_uCompactlyGeneratedSpace ψ fun S s => ?_
    have h2 : Continuous fun g : G => (φ g).comp s := (ContinuousMap.continuous_precomp s).comp hφ
    have h3 : Continuous fun p : G × S => φ p.1 (s p.2) :=
      ContinuousMap.continuous_uncurry_of_continuous ⟨fun g => (φ g).comp s, h2⟩
    exact (ContinuousMap.curry ⟨fun p : S × G => φ p.2 (s p.1), h3.comp continuous_swap⟩).continuous
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨ψ, hψ⟩).comp continuous_swap

/-- The product of a compactly generated space and a locally compact Hausdorff space is compactly
generated. -/
theorem uCompactlyGeneratedSpace_prod (Y C : Type u) [TopologicalSpace Y] [TopologicalSpace C]
    [UCompactlyGeneratedSpace.{u} Y] [LocallyCompactSpace C] [T2Space C] :
    UCompactlyGeneratedSpace.{u} (Y × C) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ g hg => ?_
  have h1 : ∀ y : Y, Continuous fun c : C => g (y, c) := fun y =>
    continuous_from_uCompactlyGeneratedSpace _ fun S s => hg S ⟨fun k => (y, s k), by fun_prop⟩
  let ψ : Y → C(C, Z) := fun y => ⟨fun c => g (y, c), h1 y⟩
  have hψ : Continuous ψ := by
    refine continuous_from_uCompactlyGeneratedSpace ψ fun S s => ?_
    have h2 : Continuous fun p : S × C => g (s p.1, p.2) :=
      continuous_from_uCompactlyGeneratedSpace _ fun T t =>
        hg T ⟨fun k => (s (t k).1, (t k).2), by fun_prop⟩
    exact (ContinuousMap.curry ⟨_, h2⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨ψ, hψ⟩

/-- A map from a compactly generated space to a space of maps out of a compactly generated space is
continuous, for the compact-open topology, if and only if it gives jointly continuous families over
all compact Hausdorff spaces. -/
theorem continuous_iff_forall_family {M : Type*} [TopologicalSpace M]
    [UCompactlyGeneratedSpace.{u} M] [UCompactlyGeneratedSpace.{v} Y] {Φ : M → C(Y, Z)} :
    Continuous Φ ↔ ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] (f : T → M),
      Continuous f → Continuous fun p : T × Y => Φ (f p.1) p.2 :=
  ⟨fun h _ _ _ _ _ hf => continuous_uncurry_of_uCompactlyGenerated (h.comp hf), fun h =>
    continuous_from_uCompactlyGeneratedSpace Φ fun S s =>
      (ContinuousMap.curry ⟨_, h S s s.continuous⟩).continuous⟩

end ComplementaryLemmas
