/-
Matching the components of two sets with the same boundary.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Components with the same boundary

## Main results

* `BarNatan.DiscSystem.exists_matching`: if two sets agree in a set `K` and all their components
  meet `K` in connected sets, then the components are matched by their parts in `K`.
-/

open Set

namespace BarNatan.DiscSystem

variable {M : Type*} [TopologicalSpace M] {X X' K : Set M}

/-- The part in `K` of a component is a component of the part in `K`. -/
theorem connectedComponentIn_inter_eq {x : M} (hx : x ∈ X ∩ K)
    (h : IsPreconnected (connectedComponentIn X x ∩ K)) :
    connectedComponentIn X x ∩ K = connectedComponentIn (X ∩ K) x :=
  Subset.antisymm
    (h.subset_connectedComponentIn ⟨mem_connectedComponentIn hx.1, hx.2⟩
      (inter_subset_inter_left _ (connectedComponentIn_subset X x)))
    (subset_inter (connectedComponentIn_mono x inter_subset_left)
      ((connectedComponentIn_subset _ _).trans inter_subset_right))

theorem exists_matching (h : X ∩ K = X' ∩ K)
    (hX : ∀ x ∈ X, IsConnected (connectedComponentIn X x ∩ K))
    (hX' : ∀ x ∈ X', IsConnected (connectedComponentIn X' x ∩ K))
    (hfin : (connectedComponentIn X '' X).Finite) :
    ∃ (n : ℕ) (x : Fin n → M), (∀ i, x i ∈ X ∩ K) ∧
      (Pairwise fun i j => Disjoint (connectedComponentIn X (x i)) (connectedComponentIn X (x j))) ∧
      (Pairwise fun i j =>
        Disjoint (connectedComponentIn X' (x i)) (connectedComponentIn X' (x j))) ∧
      (⋃ i, connectedComponentIn X (x i)) = X ∧ (⋃ i, connectedComponentIn X' (x i)) = X' ∧
      ∀ i, connectedComponentIn X (x i) ∩ K = connectedComponentIn X' (x i) ∩ K := by
  obtain ⟨n, ⟨e⟩⟩ := @Finite.exists_equiv_fin _ hfin.to_subtype
  have hne : ∀ D : connectedComponentIn X '' X, ∃ x, x ∈ X ∩ K ∧ connectedComponentIn X x = D := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨y, hy, hyK⟩ := (hX x hx).nonempty
    exact ⟨y, ⟨connectedComponentIn_subset _ _ hy, hyK⟩, (connectedComponentIn_eq hy).symm⟩
  choose y hy hyD using hne
  have hrim : ∀ x ∈ X ∩ K, connectedComponentIn X x ∩ K = connectedComponentIn X' x ∩ K := by
    intro x hx
    have hx' : x ∈ X' ∩ K := h ▸ hx
    rw [connectedComponentIn_inter_eq hx (hX x hx.1).isPreconnected,
      connectedComponentIn_inter_eq hx' (hX' x hx'.1).isPreconnected, h]
  refine ⟨n, fun i => y (e.symm i), fun i => hy _, fun i j hij => ?_, fun i j hij => ?_, ?_, ?_,
    fun i => hrim _ (hy _)⟩
  · refine disjoint_left.2 fun z hz hz' => hij (e.symm.injective (Subtype.ext ?_))
    rw [← hyD, ← hyD, connectedComponentIn_eq hz, connectedComponentIn_eq hz']
  · refine disjoint_left.2 fun z hz hz' => hij (e.symm.injective (Subtype.ext ?_))
    have h1 := hrim _ (hy (e.symm i))
    rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq hz', ← hrim _ (hy (e.symm j))] at h1
    rw [← hyD, ← hyD]
    exact (connectedComponentIn_eq
      (h1 ▸ ⟨mem_connectedComponentIn (hy (e.symm i)).1, (hy (e.symm i)).2⟩ :
        y (e.symm i) ∈ connectedComponentIn X (y (e.symm j)) ∩ K).1).symm
  · refine Subset.antisymm (iUnion_subset fun i => connectedComponentIn_subset _ _) fun x hx =>
      mem_iUnion.2 ⟨e ⟨_, mem_image_of_mem _ hx⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, hyD]
    exact mem_connectedComponentIn hx
  · refine Subset.antisymm (iUnion_subset fun i => connectedComponentIn_subset _ _) fun q hq => ?_
    obtain ⟨p, hp, hpK⟩ := (hX' q hq).nonempty
    have hpX : p ∈ X ∩ K := h ▸ ⟨connectedComponentIn_subset _ _ hp, hpK⟩
    let D : connectedComponentIn X '' X := ⟨_, mem_image_of_mem _ hpX.1⟩
    have h1 : p ∈ connectedComponentIn X' (y D) ∩ K := by
      rw [← hrim _ (hy _), hyD]
      exact ⟨mem_connectedComponentIn hpX.1, hpK⟩
    refine mem_iUnion.2 ⟨e D, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [connectedComponentIn_eq h1.1, ← connectedComponentIn_eq hp]
    exact mem_connectedComponentIn hq

end BarNatan.DiscSystem
