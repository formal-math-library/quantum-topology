import Canon.AlgebraicGeometry.Spectral.ModuleFunctor
import Mathlib.Analysis.Convex.PathConnected

/-!
# Spaces with their path components made open

Paths, maps of cubes and their homotopies stay continuous if the path components of a space are made
open. So the identity is a weak homotopy equivalence, and an `E∞` ring space does not change up to
equivalence.

## Main results

* `ComplementaryLemmas.ModuleFunctor.isWeakHomotopyEquiv_val`: the identity is a weak equivalence.
* `ComplementaryLemmas.ModuleFunctor.isEquivalence_openComponentsTo`: the same for ring spaces.
-/

universe u v

open scoped unitInterval Topology.Homotopy

namespace ComplementaryLemmas.ModuleFunctor

variable {X : Type u} [TopologicalSpace X]

/-- A continuous map from a path-connected space is continuous for the topology with open path
components. -/
def OpenComponents.lift {D : Type v} [TopologicalSpace D] [PathConnectedSpace D] (f : C(D, X)) :
    C(D, OpenComponents X) :=
  ⟨fun d => .of (f d), continuous_iff.2 ⟨f.continuous, (IsLocallyConstant.iff_exists_open _).2
    fun d => ⟨Set.univ, isOpen_univ, trivial, fun d' _ => ZerothHomotopy.sound
      ((PathConnectedSpace.somePath d' d).map f.continuous)⟩⟩⟩

/-- The identity to a space from the same space with open path components is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquiv_val : ContinuousMap.IsWeakHomotopyEquiv
    ⟨(OpenComponents.val : OpenComponents X → X), OpenComponents.continuous_val⟩ := by
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk a =>
    induction b using ZerothHomotopy.rec with
    | mk b =>
    intro h
    obtain ⟨p⟩ : Joined a.val b.val := Quotient.exact h
    exact ZerothHomotopy.sound
      { toContinuousMap := OpenComponents.lift p.toContinuousMap
        source' := p.source
        target' := p.target }
  · intro c
    induction c using ZerothHomotopy.rec with
    | mk y => exact ⟨ZerothHomotopy.mk (OpenComponents.of y), rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
    intro h
    obtain ⟨H⟩ := Quotient.exact h
    exact Quotient.sound ⟨
      { toContinuousMap := OpenComponents.lift H.toContinuousMap
        map_zero_left := H.map_zero_left
        map_one_left := H.map_one_left
        prop' := H.prop' }⟩
  · intro c
    induction c using Quotient.inductionOn with
    | _ p => exact ⟨Quotient.mk _ ⟨OpenComponents.lift p.1, p.2⟩, rfl⟩

/-- Making the path components of an `E∞` ring space open gives an equivalent one. -/
theorem isEquivalence_openComponentsTo {P : Operad.EInfinityPair.{u}} (R : EInfinityRingSpace P) :
    EInfinityRingSpace.Hom.IsEquivalence (openComponentsTo R) :=
  isWeakHomotopyEquiv_val (X := R.carrier)

end ComplementaryLemmas.ModuleFunctor
