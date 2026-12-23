/-
Avoiding countably many closed sets without interior.
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Data.ENat.Basic

/-!
# Residual sets of values

If a set `C` in a second countable space is covered, near each of its points, by sets whose
images under `f` are closed without interior, then the complement of `f '' C` contains a dense
intersection of countably many open sets.  This is the step from the local to the global form of
the Sard-Smale theorem.

## Main results

* `FloerAnalysis.exists_dense_sInter_subset_compl_image`: the residual set.
* `FloerAnalysis.exists_nat_order_of_index_lt`: a finite order of differentiability that still
  exceeds the index.
-/

open Set Topology Filter

namespace FloerAnalysis

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace Y]
  [BaireSpace Y]

/-- **Local to global in the theorem of Sard and Smale.**  If each point of `U` has a
neighbourhood `N` such that `f '' (N ∩ C)` is closed and has empty interior, then some countable
family of open sets has dense intersection, disjoint from `f '' (U ∩ C)`. -/
theorem exists_dense_sInter_subset_compl_image {f : X → Y} {U C : Set X}
    (h : ∀ a ∈ U, ∃ N ∈ 𝓝 a, IsClosed (f '' (N ∩ C)) ∧ interior (f '' (N ∩ C)) = ∅) :
    ∃ S : Set (Set Y), S.Countable ∧ (∀ s ∈ S, IsOpen s) ∧ Dense (⋂₀ S) ∧
      ⋂₀ S ⊆ (f '' (U ∩ C))ᶜ := by
  choose! N hN hclosed hint using h
  obtain ⟨t, htU, htc, htcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := N) fun x hx => mem_nhdsWithin_of_mem_nhds (hN x hx)
  refine ⟨(fun x => (f '' (N x ∩ C))ᶜ) '' t, htc.image _,
    forall_mem_image.2 fun x hx => (hclosed x (htU hx)).isOpen_compl,
    dense_sInter_of_isOpen (forall_mem_image.2 fun x hx => (hclosed x (htU hx)).isOpen_compl)
      (htc.image _) (forall_mem_image.2 fun x hx =>
        interior_eq_empty_iff_dense_compl.1 (hint x (htU hx))), ?_⟩
  rintro y hy ⟨z, ⟨hzU, hzC⟩, rfl⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (htcover hzU)
  exact hy _ (mem_image_of_mem _ hx) ⟨z, ⟨hzx, hzC⟩, rfl⟩

/-- If `max n 0 < r`, some natural number `k ≤ r` is positive and exceeds `n`. -/
theorem exists_nat_order_of_index_lt {r : ℕ∞} {n : ℤ} (hn : (n.toNat : ℕ∞) < r) :
    ∃ k : ℕ, 1 ≤ k ∧ n < k ∧ (k : ℕ∞) ≤ r :=
  ⟨n.toNat + 1, by omega, by omega, Order.add_one_le_of_lt hn⟩

end FloerAnalysis
