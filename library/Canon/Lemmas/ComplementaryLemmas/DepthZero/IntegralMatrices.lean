/-
The integral matrices in GL(2) over a local field are a compact open subgroup.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.CartanDecomposition
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Instances.Matrix

/-!
# Compact open subgroups of `GL(2, F)`

Let `F` be a local field. The group `GL(2, 𝒪_F)` is compact and open in `GL(2, F)`, and the compact
open subgroups of `GL(2, F)` are a basis of the neighbourhoods of the identity.

## Main results

* `ComplementaryLemmas.DepthZero.isOpen_range_incl`, `ComplementaryLemmas.DepthZero.isCompact_range_incl`
* `ComplementaryLemmas.DepthZero.compactOpenBasis`
-/

open Matrix ValuativeRel Topology

namespace ComplementaryLemmas.DepthZero

variable {F : Type*} [Field F] [ValuativeRel F]

theorem isUnit_iff {x : 𝒪[F]} : IsUnit x ↔ valuation F x = 1 :=
  (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one

/-- A matrix with integral entries and unit determinant lies in `GL(2, 𝒪_F)`. -/
theorem exists_incl_eq {g : GL (Fin 2) F} (hg : ∀ i j, g i j ∈ 𝒪[F])
    (hd : valuation F (g : Matrix (Fin 2) (Fin 2) F).det = 1) : ∃ k, incl k = g := by
  let M : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨g i j, hg i j⟩
  have hM : (M.det : F) = (g : Matrix (Fin 2) (Fin 2) F).det := (𝒪[F]).subtype.map_det M
  exact ⟨GeneralLinearGroup.mk'' M (isUnit_iff.2 (hM ▸ hd)), Units.ext rfl⟩

variable (F) [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem totallySeparatedSpace : TotallySeparatedSpace F := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy =>
    ⟨{z | (valuation F).restrict (z - x) < (valuation F).restrict (y - x)},
      (Valuation.isClopen_ball _).preimage (continuous_sub_right x), ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, sub_self, map_zero, zero_lt_iff, Ne, Valuation.restrict_eq_zero_iff,
      Valuation.zero_iff, sub_eq_zero]
    exact hxy.symm
  · simp

/-- The group `GL(2, 𝒪_F)` is open in `GL(2, F)`. -/
theorem isOpen_range_incl : IsOpen ((incl (F := F)).range : Set (GL (Fin 2) F)) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have h (i j : Fin 2) : ∀ᶠ g : GL (Fin 2) F in 𝓝 1, g i j ∈ 𝒪[F] := by
    refine (Valuation.isOpen_integer.preimage (Units.continuous_val.matrix_elem i j)).mem_nhds ?_
    rw [Set.mem_preimage, Units.val_one, one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have hd : ∀ᶠ g : GL (Fin 2) F in 𝓝 1,
      valuation F (g : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    have hc : ContinuousAt (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F).det) 1 :=
      Units.continuous_val.matrix_det.continuousAt
    filter_upwards [hc.preimage_mem_nhds (Valuation.locally_const (v := valuation F) (by simp))]
      with g hg
    simpa using hg
  filter_upwards [h 0 0, h 0 1, h 1 0, h 1 1, hd] with g h₀₀ h₀₁ h₁₀ h₁₁ hd
  exact exists_incl_eq (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨h₀₀, h₀₁⟩, Fin.forall_fin_two.2 ⟨h₁₀, h₁₁⟩⟩) hd

/-- The group `GL(2, 𝒪_F)` is compact. -/
theorem isCompact_range_incl : IsCompact ((incl (F := F)).range : Set (GL (Fin 2) F)) := by
  have := totallySeparatedSpace F
  have : CompactSpace (Matrix (Fin 2) (Fin 2) 𝒪[F]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → 𝒪[F]))
  have : CompactSpace (GL (Fin 2) 𝒪[F]) := inferInstance
  exact isCompact_range (Continuous.units_map _ (continuous_id.matrix_map continuous_subtype_val))

/-- The compact open subgroups of `GL(2, F)` are a basis of the neighbourhoods of the identity. -/
theorem compactOpenBasis : Subgroup.CompactOpenBasis (GL (Fin 2) F) := by
  have := totallySeparatedSpace F
  have : CompactSpace (incl (F := F)).range := isCompact_iff_compactSpace.1 (isCompact_range_incl F)
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → F))
  have : TotallyDisconnectedSpace (incl (F := F)).range :=
    ⟨isTotallyDisconnected_of_image (Units.continuous_val.comp continuous_subtype_val).continuousOn
      (Units.val_injective.comp Subtype.val_injective)
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨K, hK, hKt⟩ =>
    Filter.mem_of_superset (hK.1.mem_nhds K.one_mem) hKt⟩⟩
  obtain ⟨U, hUt, hU, h1⟩ := mem_nhds_iff.1 ht
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_subtype_val (p := (· ∈ (incl (F := F)).range)))) h1
  refine ⟨H.toSubgroup.map (Subgroup.subtype _),
    ⟨(isOpen_range_incl F).isOpenMap_subtype_val _ H.isOpen',
      H.isClosed.isCompact.image continuous_subtype_val⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact hUt (hH hh)

end ComplementaryLemmas.DepthZero
