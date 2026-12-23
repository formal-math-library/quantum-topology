/-
Milnor's shift for a height system with a shift.
-/
import Canon.Lemmas.Duality.MilnorShift.Sequence
import Canon.Lemmas.Duality.HeightSupport

/-!
# Milnor's shift on a height system

A height system `(h, 𝒩)` on a space `E` (`AlgebraicTopology.IsHeightSystem`) with a
homeomorphism `τ` that raises the height by one and preserves the members of `𝒩`
(`AlgebraicTopology.IsHeightShift`) is a space with a shift in the sense of
`AlgebraicTopology.MilnorShift.ShiftData`: the supports are the complements of the members of
`𝒩`.  This file gives the dictionary between the two sets of families of cochains:

* a set is a support exactly when its complement is a member of `𝒩`
  (`IsHeightSystem.mem_supports_shiftData`);
* the cochains with bounded support are the cochains with compact support
  (`IsHeightSystem.bounded_shiftData`);
* the coboundaries of the cochains with compact support (`coboundariesOf`) are those of
  `AlgebraicTopology.compactSupportCoboundaries`
  (`MilnorShift.coboundariesOf_compactSupportCochains`).
-/

universe u v w

open Set

namespace AlgebraicTopology

open MilnorShift

variable {E : Type u} [TopologicalSpace E]

/-- The coboundaries of the cochains with compact support in `W`, in the two notations. -/
theorem MilnorShift.coboundariesOf_compactSupportCochains (W : Set E) (n : ℕ) :
    coboundariesOf (compactSupportCochains W) n = compactSupportCoboundaries W n := by
  cases n <;> rfl

/-- A **shift** of a height system `(h, 𝒩)`: a homeomorphism that raises the height by one and
maps every neighbourhood of the end in `𝒩` onto itself. -/
structure IsHeightShift (h : E → ℝ) (𝒩 : Set (Set E)) (τ : E ≃ₜ E) : Prop where
  /-- The shift raises the height by one. -/
  height_apply : ∀ x, h (τ x) = h x + 1
  /-- The shift maps every neighbourhood of the end onto itself. -/
  apply_mem_iff : ∀ G ∈ 𝒩, ∀ x, τ x ∈ G ↔ x ∈ G

namespace IsHeightSystem

variable {h : E → ℝ} {𝒩 : Set (Set E)} {τ : E ≃ₜ E}

/-- A height system with a shift is a space with a shift: the supports are the complements of
the neighbourhoods of the end. -/
def shiftData (H : IsHeightSystem h 𝒩) (hτ : IsHeightShift h 𝒩 τ) : ShiftData E where
  τ := τ
  height := h
  continuous_height := H.continuous
  height_τ := hτ.height_apply
  supports := {S | Sᶜ ∈ 𝒩}
  nonempty_supports := by
    obtain ⟨G, hG⟩ := H.nonempty
    exact ⟨Gᶜ, by rw [mem_ofPred_eq, compl_compl]; exact hG⟩
  directed := by
    intro S hS T hT
    obtain ⟨G, hG, hsub⟩ := H.directed _ hS _ hT
    refine ⟨Gᶜ, by rw [mem_ofPred_eq, compl_compl]; exact hG, ?_⟩
    rw [← compl_compl (S ∪ T), compl_union]
    exact compl_subset_compl.2 hsub
  isClosed_of_mem := fun S hS => isOpen_compl_iff.1 (H.isOpen _ hS)
  τ_mem_iff := fun S hS x => not_iff_not.1 (hτ.apply_mem_iff _ hS x)

variable (H : IsHeightSystem h 𝒩) (hτ : IsHeightShift h 𝒩 τ)

/-- The supports of the space with a shift of a height system are the complements of the
neighbourhoods of the end. -/
theorem mem_supports_shiftData {S : Set E} : S ∈ (H.shiftData hτ).supports ↔ Sᶜ ∈ 𝒩 := Iff.rfl

/-- The cochains with bounded support are the cochains with compact support. -/
theorem bounded_shiftData (n : ℕ) :
    (H.shiftData hτ).bounded ℚ ℚ n = compactSupportCochains (univ : Set E) n := by
  ext φ
  constructor
  · rintro ⟨S, hS, m, m', hφ⟩
    have hK : IsCompact ((H.shiftData hτ).slab S m m') := by
      refine (H.isCompact Sᶜ hS (max |m| |m'|)).of_isClosed_subset ?_ ?_
      · rw [← (H.shiftData hτ).upper_inter_lower]
        exact ((H.shiftData hτ).isClosed_upper hS m).inter ((H.shiftData hτ).isClosed_lower hS m')
      · rintro x ⟨hxS, hx₁, hx₂⟩
        refine ⟨by rw [compl_compl]; exact hxS, ?_⟩
        change |h x| ≤ max |m| |m'|
        have h₁ : m ≤ h x := hx₁
        have h₂ : h x ≤ m' := hx₂
        rw [abs_le]
        constructor
        · have := neg_abs_le m
          have := le_max_left |m| |m'|
          linarith
        · have := le_abs_self m'
          have := le_max_right |m| |m'|
          linarith
    exact ⟨_, hK, subset_univ _, supportedIn_iff_isVanishingOn_compl.1 hφ⟩
  · rintro ⟨K, hK, -, hφ⟩
    obtain ⟨G, hG, hKG⟩ := H.exists_disjoint K hK
    obtain ⟨a, ha⟩ := hK.bddAbove_image H.continuous.continuousOn
    obtain ⟨b, hb⟩ := hK.bddBelow_image H.continuous.continuousOn
    refine ⟨Gᶜ, by rw [mem_supports_shiftData, compl_compl]; exact hG, b, a, ?_⟩
    rw [supportedIn_iff_isVanishingOn_compl]
    refine hφ.mono (compl_subset_compl.2 fun x hx => ⟨?_, ?_, ?_⟩)
    · exact fun hxG => Set.disjoint_left.1 hKG hx hxG
    · exact hb (mem_image_of_mem h hx)
    · exact ha (mem_image_of_mem h hx)

end IsHeightSystem

end AlgebraicTopology
