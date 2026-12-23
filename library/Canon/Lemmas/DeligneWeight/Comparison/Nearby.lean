/-
Conditions that hold over a neighbourhood of a set.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Germs
import Canon.Lemmas.DeligneWeight.Comparison.PullBack

/-!
# Conditions near a set

The conditions of a complex with local conditions over an open set that contains `V` are conditions
over `V` of a new complex.  Near the points of the space both complexes have the same conditions.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.nearby F`: the new complex.
* `FurtherNotions.DeligneWeight.LocalComplex.nearbyHom F`: the map from `nearby F` to `F`, which is the
  identity on the elements.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.isLocalQuasiIso_nearbyHom`
-/

open Topology

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' v v'

variable {X : Type u} [TopologicalSpace X] (F : LocalComplex.{u, v} X)

/-- The complex with the conditions of `F` **near a set**: over some open set that contains it. -/
abbrev nearby : LocalComplex.{u, v} X where
  A := F.A
  d := F.d
  P V n m :=
    { carrier := {a | ∃ O, IsOpen O ∧ V ⊆ O ∧ a ∈ F.P O n m}
      zero_mem' := ⟨Set.univ, isOpen_univ, Set.subset_univ V, zero_mem _⟩
      add_mem' := fun ⟨O, hO, hV, ha⟩ ⟨O', hO', hV', hb⟩ => ⟨O ∩ O', hO.inter hO',
        Set.subset_inter hV hV', add_mem (F.anti Set.inter_subset_left ha)
          (F.anti Set.inter_subset_right hb)⟩
      neg_mem' := fun ⟨O, hO, hV, ha⟩ => ⟨O, hO, hV, neg_mem ha⟩ }
  d_d := F.d_d
  anti h _ _ _ := fun ⟨O, hO, hV, ha⟩ => ⟨O, hO, h.trans hV, ha⟩
  mono h _ := fun ⟨O, hO, hV, ha⟩ => ⟨O, hO, hV, F.mono h ha⟩
  d_mem := fun ⟨O, hO, hV, ha⟩ => ⟨O, hO, hV, F.d_mem ha⟩
  mem_empty := fun ⟨_, _, hV, ha⟩ m' =>
    ⟨∅, isOpen_empty, subset_rfl, F.mem_empty (F.anti hV ha) m'⟩

/-- The conditions near a set imply those over the set. -/
def nearbyHom : F.nearby.Hom F where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem := fun ⟨_, _, hV, ha⟩ => F.anti hV ha

/-- Near the points the two complexes are the same. -/
theorem isLocalQuasiIso_nearbyHom (m : ℤ) : F.nearbyHom.IsLocalQuasiIso m := by
  have key {x : X} {n m : ℤ} {a : F.A} (ha : a ∈ (F.germComplex x).weight n m) :
      a ∈ (F.nearby.germComplex x).weight n m := by
    obtain ⟨N, hN, ha⟩ := ha
    exact ⟨interior N, interior_mem_nhds.2 hN, interior N, isOpen_interior, subset_rfl,
      F.anti interior_subset ha⟩
  refine Hom.isLocalQuasiIso_iff.2 fun x => ⟨fun n a _ h => ?_, fun n a ha =>
    ⟨a, ⟨key ha.1, key ha.2⟩, ?_⟩⟩
  · obtain ⟨b, hb, hab⟩ := FilteredComplex.mem_coboundaries.1 h
    exact FilteredComplex.mem_coboundaries.2 ⟨b, key hb, key hab⟩
  · change a - a ∈ _
    rw [sub_self]
    exact zero_mem _

variable {F} {Y : Type u'} [TopologicalSpace Y] {G : LocalComplex.{u', v'} Y} {g : Y → X}

/-- A pull-back along a continuous map respects the conditions near a set. -/
abbrev PullBack.nearby (φ : PullBack g F G) (hg : Continuous g) : PullBack g F.nearby G.nearby where
  f := φ.f
  f_d := φ.f_d
  f_mem := fun ⟨O, hO, hV, ha⟩ => ⟨g ⁻¹' O, hO.preimage hg, Set.preimage_mono hV, φ.f_mem ha⟩

end FurtherNotions.DeligneWeight.LocalComplex
