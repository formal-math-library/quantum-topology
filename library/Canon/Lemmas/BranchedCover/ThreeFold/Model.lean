/-
Three-fold coverings with branch points of index 2 and 1, as a local condition.
-/
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Simple three-fold models

A map `p : M → X` is a simple three-fold model over `K` when it is a covering with three sheets
off `K` and has, over each point of `K`, one point of branching index `2` and one of index `1`.
This is all that the construction of Hilden and Montesinos has to give about its map; the
remaining properties of a simple irregular branched covering follow from it.

## Main definitions

* `BranchedCover.IsThreeFoldModel p K`.

## Main results

* `BranchedCover.IsThreeFoldModel.comp_homeomorph`: the condition is carried by homeomorphisms of
  the covering space.
-/

open Set Topology

noncomputable section

namespace BranchedCover

variable {M M' X X' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  [TopologicalSpace X'] {p : M → X} {K : Set X}

/-- The map `p` is a three-sheeted covering off `K`, and every point of `K` has exactly two
preimages, of branching indices `2` and `1`. -/
structure IsThreeFoldModel (p : M → X) (K : Set X) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous p
  /-- The map is a covering off `K`. -/
  isCoveringMapOn : IsCoveringMapOn p Kᶜ
  /-- The covering has three sheets. -/
  card_fiber : ∀ y ∉ K, Nat.card (p ⁻¹' {y}) = 3
  /-- Over a point of `K` there is one point of index `2` and one of index `1`. -/
  exists_pair : ∀ y ∈ K, ∃ x₁ x₂ : M, x₁ ≠ x₂ ∧ p ⁻¹' {y} = {x₁, x₂} ∧
    HasBranchingIndex ℝ p K x₁ 2 ∧ HasBranchingIndex ℝ p K x₂ 1

/-- A point over `K` has index `2` or `1`. -/
theorem IsThreeFoldModel.hasBranchingIndex (h : IsThreeFoldModel p K) {x : M} (hx : p x ∈ K) :
    HasBranchingIndex ℝ p K x 2 ∨ HasBranchingIndex ℝ p K x 1 := by
  obtain ⟨x₁, x₂, -, hfib, h₁, h₂⟩ := h.exists_pair _ hx
  have hmem : x ∈ p ⁻¹' {p x} := rfl
  rw [hfib] at hmem
  rcases hmem with rfl | rfl
  exacts [.inl h₁, .inr h₂]

/-- The map is onto. -/
theorem IsThreeFoldModel.surjective (h : IsThreeFoldModel p K) : Function.Surjective p :=
    fun y => by
  by_cases hy : y ∈ K
  · obtain ⟨x₁, x₂, -, hfib, -⟩ := h.exists_pair y hy
    have : x₁ ∈ p ⁻¹' {y} := by rw [hfib]; exact mem_insert _ _
    exact ⟨x₁, this⟩
  · have : Nonempty (p ⁻¹' {y}) := (Nat.card_pos_iff.1 (by rw [h.card_fiber y hy]; norm_num)).1
    exact ⟨this.some, this.some.2⟩

/-- All fibres are finite. -/
theorem IsThreeFoldModel.finite_fiber (h : IsThreeFoldModel p K) (y : X) :
    (p ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ K
  · obtain ⟨x₁, x₂, -, hfib, -⟩ := h.exists_pair y hy
    rw [hfib]
    exact (finite_singleton x₂).insert x₁
  · exact finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by rw [h.card_fiber y hy]; norm_num))

/-- A branching index is carried by a homeomorphism of the covering space. -/
theorem _root_.HasBranchingIndex.comp_homeomorph {x : M'} {m : ℕ} (g : M' ≃ₜ M)
    (h : HasBranchingIndex ℝ p K (g x) m) : HasBranchingIndex ℝ (p ∘ g) K x m := by
  obtain ⟨hm, e, f, hx, het, hft, hmaps, hex, hef, hfB⟩ := HasBranchingIndex.iff_charts.1 h
  refine HasBranchingIndex.iff_charts.2
    ⟨hm, g.toOpenPartialHomeomorph.trans e, f, ?_, ?_, hft, ?_, ?_, ?_, hfB⟩
  · simpa using hx
  · simp [het]
  · intro y hy
    exact hmaps (by simpa using hy)
  · simpa using hex
  · intro y hy
    simpa using hef (g y) (by simpa using hy)

/-- The condition is carried by a homeomorphism of the covering space. -/
theorem IsThreeFoldModel.comp_homeomorph (h : IsThreeFoldModel p K) (g : M' ≃ₜ M) :
    IsThreeFoldModel (p ∘ g) K where
  continuous := h.continuous.comp g.continuous
  isCoveringMapOn := h.isCoveringMapOn.comp_homeomorph g
  card_fiber y hy := by
    rw [← h.card_fiber y hy, preimage_comp]
    exact Nat.card_congr (g.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  exists_pair y hy := by
    obtain ⟨x₁, x₂, hne, hfib, h₁, h₂⟩ := h.exists_pair y hy
    refine ⟨g.symm x₁, g.symm x₂, g.symm.injective.ne hne, ?_,
      .comp_homeomorph g (by simpa using h₁), .comp_homeomorph g (by simpa using h₂)⟩
    rw [preimage_comp, hfib, ← g.image_symm]
    simp [image_pair]

end BranchedCover
