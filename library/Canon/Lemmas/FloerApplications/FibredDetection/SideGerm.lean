/-
Germs of a side along the two parts of its edge.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Germs of the two parts of the edge

For a side `0 ≤ h` with suture function `s` the germ of width `η` along `R₋` is the part of the
open side with `h < η` and `s < η`; the germ along `R₊` is that of `-s`.  The germs are onto when,
for all small widths, each is onto in the open side on fundamental groupoids: this is the
property that is carried down a hierarchy of pieces.

## Main definitions

* `FarFloer.FibredDetection.sideGerm`, `FarFloer.FibredDetection.IsGermOnto`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology

namespace FarFloer.FibredDetection

variable {N : Type*} [TopologicalSpace N] {h s : N → ℝ} {η η' : ℝ}

/-- The germ of width `η` of the open side along the part of the edge where `s ≤ 0`. -/
def sideGerm (h s : N → ℝ) (η : ℝ) : Set N :=
  {x | 0 < h x ∧ h x < η ∧ s x < η}

/-- The small germs along both parts of the edge are onto in the open side. -/
def IsGermOnto (h s : N → ℝ) : Prop :=
  ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidOnto (sideGerm h s η) {x | 0 < h x} ∧
    IsGroupoidOnto (sideGerm h (-s) η) {x | 0 < h x}

omit [TopologicalSpace N] in
/-- The germ lies in the open side. -/
theorem sideGerm_subset (h s : N → ℝ) (η : ℝ) : sideGerm h s η ⊆ {x | 0 < h x} :=
  fun _ hx => hx.1

omit [TopologicalSpace N] in
/-- The germs grow with the width. -/
theorem sideGerm_mono (hη : η ≤ η') : sideGerm h s η ⊆ sideGerm h s η' :=
  fun _ hx => ⟨hx.1, hx.2.1.trans_le hη, hx.2.2.trans_le hη⟩

/-- The germ is open. -/
theorem isOpen_sideGerm (hh : Continuous h) (hs : Continuous s) (η : ℝ) :
    IsOpen (sideGerm h s η) :=
  (isOpen_lt continuous_const hh).inter ((isOpen_lt hh continuous_const).inter
    (isOpen_lt hs continuous_const))

/-- The property is symmetric in the two parts of the edge. -/
theorem IsGermOnto.neg (hg : IsGermOnto h s) : IsGermOnto h (-s) := by
  filter_upwards [hg] with η hη
  exact ⟨hη.2, by rw [neg_neg]; exact hη.1⟩

end FarFloer.FibredDetection
