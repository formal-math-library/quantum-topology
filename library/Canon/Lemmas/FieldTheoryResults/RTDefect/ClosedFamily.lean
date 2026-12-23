/-
Homeomorphisms between unions of disjoint closed connected sets.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Defs

/-!
# Pieces carried to pieces

A homeomorphism that carries the union of finitely many disjoint closed connected sets onto
another such union carries every piece onto a piece.

## Main results

* `FieldTheoryResults.RTDefect.exists_equiv_of_closedFamilies`.
-/

open Set Function

namespace FieldTheoryResults.RTDefect

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type*}

/-- A preconnected set in the union of finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_closedFamily [Finite ι] {A : ι → Set X} (hA : ∀ i, IsClosed (A i))
    (hd : ∀ i j x, x ∈ A i → x ∈ A j → i = j) {S : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) (hsub : S ⊆ ⋃ i, A i) : ∃ i, S ⊆ A i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  have hrest : IsClosed (⋃ j : {j // j ≠ i}, A j) := isClosed_iUnion_of_finite fun j => hA j
  refine ⟨i, fun y hy => by_contra fun hy' => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hS (A i) (⋃ j : {j // j ≠ i}, A j) (hA i)
    hrest (fun w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hw)
      rcases eq_or_ne k i with rfl | hne
      · exact .inl hk
      · exact .inr (mem_iUnion.2 ⟨⟨k, hne⟩, hk⟩))
    ⟨x, hx, hi⟩ ⟨y, hy, mem_iUnion.2 ⟨⟨j, fun h => hy' (h ▸ hj)⟩, hj⟩⟩
  obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 hz'
  exact hk (hd k i z hzk hz)

/-- A homeomorphism that carries one finite union of disjoint closed connected sets onto another
carries the pieces onto the pieces. -/
theorem exists_equiv_of_closedFamilies [Finite ι] [Finite κ] (g : X ≃ₜ Y) {A : ι → Set X}
    {B : κ → Set Y} (hA : ∀ i, IsClosed (A i)) (hB : ∀ j, IsClosed (B j))
    (hdA : ∀ i i' x, x ∈ A i → x ∈ A i' → i = i') (hdB : ∀ j j' y, y ∈ B j → y ∈ B j' → j = j')
    (hcA : ∀ i, IsConnected (A i)) (hcB : ∀ j, IsConnected (B j))
    (h : ∀ x, g x ∈ ⋃ j, B j ↔ x ∈ ⋃ i, A i) :
    ∃ σ : ι ≃ κ, ∀ i x, g x ∈ B (σ i) ↔ x ∈ A i := by
  have hs : ∀ i, ∃ j, g '' A i ⊆ B j := fun i => exists_subset_of_closedFamily hB hdB
    ((hcA i).isPreconnected.image g g.continuous.continuousOn) ((hcA i).nonempty.image g)
    (image_subset_iff.2 fun x hx => (h x).2 (mem_iUnion.2 ⟨i, hx⟩))
  have ht : ∀ j, ∃ i, g.symm '' B j ⊆ A i := fun j => exists_subset_of_closedFamily hA hdA
    ((hcB j).isPreconnected.image g.symm g.symm.continuous.continuousOn)
    ((hcB j).nonempty.image g.symm)
    (image_subset_iff.2 fun y hy => (h (g.symm y)).1 (by
      rw [g.apply_symm_apply]; exact mem_iUnion.2 ⟨j, hy⟩))
  choose s hs using hs
  choose t ht using ht
  have hts : LeftInverse t s := fun i => by
    obtain ⟨x, hx⟩ := (hcA i).nonempty
    exact hdA _ _ x (ht _ ⟨g x, hs i ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩) hx
  have hst : RightInverse t s := fun j => by
    obtain ⟨y, hy⟩ := (hcB j).nonempty
    exact hdB _ _ y (hs _ ⟨g.symm y, ht j ⟨y, hy, rfl⟩, g.apply_symm_apply y⟩) hy
  refine ⟨⟨s, t, hts, hst⟩, fun i x => ⟨fun hx => ?_, fun hx => hs i ⟨x, hx, rfl⟩⟩⟩
  have := ht (s i) ⟨g x, hx, g.symm_apply_apply x⟩
  rwa [hts i] at this

end FieldTheoryResults.RTDefect
