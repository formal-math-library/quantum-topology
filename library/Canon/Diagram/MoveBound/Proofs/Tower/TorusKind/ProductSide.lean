/-
The interior part of a parallel product is a product side.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ProductSide
import Canon.Manifold3.TorusDecomposition.Proofs.Parallel

/-!
# The product side of a torus parallel to the boundary

The product from a torus of the interior to a torus of the boundary, taken in the interior, is a
product side of the torus: it is closed there, open off the torus, and the height of a path in it
can be shrunk to zero.

## Main results

* `LowDimensionalTopology.Tower.isProductSide_of_isParallelBy`.
-/

open Set Topology
open scoped unitInterval
open NormalSurfaces.TorusUniqueness

namespace LowDimensionalTopology.Tower

/-- **The product side of a torus parallel to the boundary.** -/
theorem isProductSide_of_isParallelBy {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 X) {F G W : Set X}
    (h : IsParallelBy F G W) (hF : F ⊆ Canon.manifoldInterior 3 X)
    (hG : Disjoint G (Canon.manifoldInterior 3 X)) :
    IsProductSide (Subtype.val ⁻¹' W : Set (Canon.manifoldInterior 3 X))
      (Subtype.val ⁻¹' F) := by
  obtain ⟨Φ, hΦ, rfl, rfl, rfl⟩ := h
  set M := Canon.manifoldInterior 3 X
  have hopen := NormalSurfaces.TorusFamily.isOpen_product_off_ends hΦ hX
  have hne1 : ∀ z, Φ z ∈ M → z.2 ≠ 1 := fun z hz h1 =>
    Set.disjoint_left.1 hG ⟨z.1, by rw [← h1]⟩ hz
  have hlt : ∀ z, z.2 ≠ 1 → Φ z ∈ M := fun z h1 => by
    by_cases h0 : z.2 = 0
    · exact hF ⟨z.1, by rw [← h0]⟩
    · exact hopen.2 ⟨z, ⟨h0, h1⟩, rfl⟩
  refine ⟨preimage_mono (range_subset_iff.2 fun p => mem_range_self _),
    (isCompact_range hΦ.continuous).isClosed.preimage continuous_subtype_val, ?_,
    fun {a b} γ hγ ha hb => ?_⟩
  · convert hopen.1.preimage (continuous_subtype_val (p := (· ∈ M))) using 1
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, hy⟩
      exact ⟨z, ⟨fun h0 => hy ⟨z.1, by show Φ (z.1, 0) = y; rw [← h0]; exact hz⟩,
        hne1 z (hz ▸ y.2)⟩, hz⟩
    · rintro ⟨z, ⟨h0, -⟩, hz⟩
      refine ⟨⟨z, hz⟩, ?_⟩
      rintro ⟨p, hp⟩
      exact h0 (congrArg Prod.snd (hΦ.injective (hp.trans hz.symm))).symm
  -- shrink the height of the path
  choose ℓ hℓ using hγ
  have hℓc : Continuous ℓ := hΦ.continuous_iff.2
    (by simpa only [Function.comp_def, hℓ] using continuous_subtype_val.comp γ.continuous)
  let sh : I × I → (Circle × Circle) × I := fun z =>
    ((ℓ z.2).1, unitInterval.symm z.1 * (ℓ z.2).2)
  have hsh : ∀ z, Φ (sh z) ∈ M := fun z => hlt _ fun h1 => by
    have h2 : (1 : I) ≤ (ℓ z.2).2 := h1 ▸ unitInterval.mul_le_right
    exact hne1 _ ((hℓ z.2).symm ▸ (γ z.2).2) (le_antisymm (ℓ z.2).2.2.2 h2)
  have hend : ∀ (t : I) (e : M), γ t = e → (e : X) ∈ range (fun p => Φ (p, 0)) →
      ∀ l, (⟨Φ (sh (l, t)), hsh _⟩ : M) = e := by
    rintro t e rfl ⟨p, hp⟩ l
    have := hΦ.injective ((hℓ t).trans hp.symm)
    refine Subtype.ext ?_
    show Φ ((ℓ t).1, unitInterval.symm l * (ℓ t).2) = γ t
    rw [this]
    simpa using hp
  have hc : Continuous fun z : I × I => (⟨Φ (sh z), hsh z⟩ : M) :=
    (hΦ.continuous.comp (by fun_prop)).subtype_mk _
  refine ⟨
    { toFun := fun t => ⟨Φ (sh (1, t)), hsh _⟩
      continuous_toFun := hc.comp (by fun_prop)
      source' := hend 0 a γ.source ha 1
      target' := hend 1 b γ.target hb 1 }, fun t => ⟨(ℓ t).1, ?_⟩, ⟨?_⟩⟩
  · show Φ ((ℓ t).1, 0) = Φ ((ℓ t).1, unitInterval.symm 1 * (ℓ t).2)
    simp
  · exact
      { toFun := fun z => ⟨Φ (sh z), hsh z⟩
        continuous_toFun := hc
        map_zero_left := fun t => Subtype.ext (by simpa [sh] using hℓ t)
        map_one_left := fun t => rfl
        prop' := fun l t ht => by
          rcases ht with rfl | rfl
          · exact (hend 0 a γ.source ha l).trans γ.source.symm
          · exact (hend 1 b γ.target hb l).trans γ.target.symm }

end LowDimensionalTopology.Tower
