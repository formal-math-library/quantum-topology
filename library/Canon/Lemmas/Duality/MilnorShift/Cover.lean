/-
The shift data of an infinite cyclic cover of a complement.
-/
import Canon.Lemmas.Duality.HeightSupportCover
import Canon.Lemmas.Duality.MilnorShift.HeightSystem

/-!
# The shift data of an infinite cyclic cover of a complement

Let `p : E → X ∖ Z` be an infinite cyclic cover of the complement of a subset `Z` of a compact
Hausdorff space, with a height function `h`.  The generator of the deck group is a shift of the
height system formed by `h` and the preimages of the punctured neighbourhoods of `Z`, so `E` is a
space with a shift (`AlgebraicTopology.MilnorShift.ShiftData`).  Its cochains supported in a
member of the family of supports are the cochains vanishing over a punctured neighbourhood of
`Z`, and its cochains with bounded support are the cochains with compact support.

## Main definitions and statements

* `AlgebraicTopology.isHeightShift_vadd`: the generator of the deck group is a shift of the
  height system of the cover.
* `AlgebraicTopology.MilnorShift.ShiftData.ofCover`: the shift data of an infinite cyclic cover of
  a complement with a height function.
* `AlgebraicTopology.MilnorShift.ShiftData.supports_ofCover`,
  `AlgebraicTopology.MilnorShift.ShiftData.mem_proper_ofCover`,
  `AlgebraicTopology.MilnorShift.ShiftData.bounded_ofCover`: its supports, its cochains with
  support in a member of the family, and its cochains with bounded support.
-/

universe u v w

open Set

namespace AlgebraicTopology

open MilnorShift

variable {E : Type u} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {Z : Set X}
  [AddAction ℤ E] {p : E → ↥Zᶜ} {h : E → ℝ}

/-- The generator of the deck group of an infinite cyclic cover `p` of the complement of `Z` is a
shift of the height system formed by a height function and the preimages of the punctured
neighbourhoods of `Z`. -/
theorem isHeightShift_vadd [ContinuousConstVAdd ℤ E] (hp : IsAddQuotientCoveringMap p ℤ)
    (hh : CyclicCovering.IsHeight h) :
    IsHeightShift h (endNhds p) (Homeomorph.vadd (1 : ℤ)) where
  height_apply := hh.map_one_vadd
  apply_mem_iff _ hG x := vadd_mem_iff_of_mem_endNhds hp hG 1 x

namespace MilnorShift

variable [T2Space X] [CompactSpace X]

/-- The space with a shift given by an infinite cyclic cover `p` of the complement of a subset
`Z` of a compact Hausdorff space and a height function `h`: the shift is the generator of the
deck group, and the supports are the complements of the preimages of the punctured
neighbourhoods of `Z`. -/
def ShiftData.ofCover (hp : IsAddQuotientCoveringMap p ℤ) (hh : CyclicCovering.IsHeight h) :
    ShiftData E :=
  haveI := hp.toContinuousConstVAdd
  (isHeightSystem_endNhds_of_isHeight hp hh).shiftData (isHeightShift_vadd hp hh)

variable (hp : IsAddQuotientCoveringMap p ℤ) (hh : CyclicCovering.IsHeight h)

/-- The supports of the shift data of a cover of the complement of `Z` are the complements of
the preimages of the punctured neighbourhoods of `Z`. -/
theorem ShiftData.supports_ofCover :
    (ShiftData.ofCover hp hh).supports =
      {S | ∃ N : Set X, IsOpen N ∧ Z ⊆ N ∧ S = (p ⁻¹' (Subtype.val ⁻¹' N))ᶜ} := by
  ext S
  constructor
  · rintro ⟨N, hN, hZN, hS⟩
    exact ⟨N, hN, hZN, by rw [← hS, compl_compl]⟩
  · rintro ⟨N, hN, hZN, rfl⟩
    exact ⟨N, hN, hZN, compl_compl _⟩

/-- A cochain is supported in a member of the family of supports of the shift data of a cover of
the complement of `Z` exactly when it vanishes over a punctured neighbourhood of `Z`. -/
theorem ShiftData.mem_proper_ofCover {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A]
    [Module R A] {k : ℕ} {φ : singularCochain E A k} :
    φ ∈ (ShiftData.ofCover hp hh).proper R A k ↔
      ∃ N : Set X, IsOpen N ∧ Z ⊆ N ∧ IsVanishingOn φ (p ⁻¹' (Subtype.val ⁻¹' N)) := by
  rw [ShiftData.mem_proper, ShiftData.supports_ofCover]
  constructor
  · rintro ⟨S, ⟨N, hN, hZN, rfl⟩, hφ⟩
    rw [supportedIn_iff_isVanishingOn_compl, compl_compl] at hφ
    exact ⟨N, hN, hZN, hφ⟩
  · rintro ⟨N, hN, hZN, hφ⟩
    refine ⟨_, ⟨N, hN, hZN, rfl⟩, ?_⟩
    rw [supportedIn_iff_isVanishingOn_compl, compl_compl]
    exact hφ

/-- The rational cochains with bounded support for the shift data of a cover of the complement
of `Z` are the cochains with compact support. -/
theorem ShiftData.bounded_ofCover (k : ℕ) :
    (ShiftData.ofCover hp hh).bounded ℚ ℚ k = compactSupportCochains univ k :=
  (isHeightSystem_endNhds_of_isHeight hp hh).bounded_shiftData _ k

end MilnorShift

end AlgebraicTopology
