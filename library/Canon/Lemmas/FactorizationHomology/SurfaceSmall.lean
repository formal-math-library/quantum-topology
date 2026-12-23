/-
Surfaces whose set of points is small.
-/
import Mathlib.Data.Countable.Small
import Mathlib.Logic.Small.Set
import Mathlib.Topology.Bases
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding

/-!
# Surfaces with a small set of points

The set of points of a surface of the universe `u` is small in a universe `v` when it is in
bijection with a type of `v`.

## Main results

* `FactorizationHomology.Surface.small_disk`, `FactorizationHomology.Surface.small_plane`: the
  model disks are small in every universe.
* `FactorizationHomology.Surface.small_of_hom`: a surface with a morphism to a small surface
  is small.
* `FactorizationHomology.Surface.IsDiskUnion.small`: the finite disjoint unions of model disks
  are small in every universe.
* `FactorizationHomology.Surface.small_of_secondCountableTopology`: the second countable
  surfaces are small in every universe.
-/

universe u v

open TopologicalSpace

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- The set of points of a model disk is small in every universe. -/
instance small_disk (σ : Finset (Fin 2)) : Small.{v} (Surface.disk.{u} s σ) :=
  small_of_injective (f := ModelDisk.down) fun _ _ h => ULift.ext _ _ h

/-- The set of points of the plane is small in every universe. -/
instance small_plane : Small.{v} (Surface.plane.{u} s) :=
  small_disk ∅

/-- A surface with a morphism to a surface whose set of points is small has a small set of
points: the morphism is injective. -/
theorem small_of_hom {M N : Surface.{u} s} (f : M ⟶ N) [Small.{v} N] : Small.{v} M :=
  small_of_injective (Hom.injective f)

/-- The set of points of a finite disjoint union of model disks is small in every universe. -/
theorem IsDiskUnion.small {b : Bool} {M : Surface.{u} s} (h : M.IsDiskUnion b) :
    Small.{v} M := by
  obtain ⟨k, σ, φ, -, -, -, hcov⟩ := h
  have h1 : Small.{v} (⋃ a, Set.range (Surface.Hom.toContinuousMap (φ a)) : Set M) :=
    inferInstance
  rw [hcov] at h1
  exact small_of_injective (f := fun x : M => (⟨x, trivial⟩ : (Set.univ : Set M)))
    fun _ _ h => congrArg Subtype.val h

/-- The set of points of a second countable surface is small in every universe: a point is
determined by the members of a countable basis that contain it. -/
theorem small_of_secondCountableTopology (M : Surface.{u} s) [SecondCountableTopology M] :
    Small.{v} M := by
  have : Countable (countableBasis M) := (countable_countableBasis M).to_subtype
  refine small_of_injective (f := fun x : M => {B : countableBasis M | x ∈ B.1})
    fun x y hxy => ?_
  by_contra hne
  obtain ⟨B, hB, hxB, hBy⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set M) from hne) isOpen_compl_singleton
  have h2 : (⟨B, hB⟩ : countableBasis M) ∈ {B : countableBasis M | y ∈ B.1} :=
    (Set.ext_iff.1 hxy ⟨B, hB⟩).1 hxB
  exact hBy h2 rfl

end Surface

end FactorizationHomology
