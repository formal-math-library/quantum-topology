/-
One-chains carried by two open sets whose sum is a boundary in the union.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.EulerStructure.Bijection.CarriedBoundaries
import Canon.Lemmas.Manifold.TorusCubeCycle

/-!
# Mayer–Vietoris for carried chains

If the sum of two chains, each carried by an open set, is a boundary in the union, then up to
boundaries in the two sets the chains are opposite chains carried by the intersection.

## Main results

* `AlgebraicTopology.exists_mem_carriedChains_inter`
-/

universe u

open Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {V W : Set X} {n : ℕ}

/-- A chain is carried by a subset exactly if it is so as a finitely supported function on the
simplices. -/
theorem singularChainLinearEquivFinsupp_mem_singularChainsIn {c : (intChains X).X n} :
    singularChainLinearEquivFinsupp ℤ X n c ∈ singularChainsIn X V n ↔ c ∈ carriedChains V n := by
  have h := lmapDomain_comp_singularChainLinearEquivFinsupp ((ContinuousMap.id X).restrict V) n
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := (singularChainLinearEquivFinsupp ℤ V n).surjective b
    exact ⟨b, (singularChainLinearEquivFinsupp ℤ X n).injective
      ((LinearMap.congr_fun h b).symm.trans hb)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, LinearMap.congr_fun h b⟩

/-- The chains carried by two subsets are carried by their intersection. -/
theorem mem_carriedChains_inter {c : (intChains X).X n} (hV : c ∈ carriedChains V n)
    (hW : c ∈ carriedChains W n) : c ∈ carriedChains (V ∩ W) n :=
  singularChainLinearEquivFinsupp_mem_singularChainsIn.1 (mem_singularChainsIn_inter
    (singularChainLinearEquivFinsupp_mem_singularChainsIn.2 hV)
    (singularChainLinearEquivFinsupp_mem_singularChainsIn.2 hW))

/-- **Mayer–Vietoris for carried chains.**  Let `a` and `b` be one-chains carried by open sets `V`
and `W`.  If `a + b` is the boundary of a chain carried by the union, then there is a chain `t`
carried by the intersection such that `a - t` is a boundary in `V` and `b + t` one in `W`. -/
theorem exists_mem_carriedChains_inter (hV : IsOpen V) (hW : IsOpen W) {a b : (intChains X).X 1}
    (ha : a ∈ carriedChains V 1) (hb : b ∈ carriedChains W 1)
    (hab : a + b ∈ carriedBoundaries (V ∪ W)) :
    ∃ t ∈ carriedChains (V ∩ W) 1, a - t ∈ carriedBoundaries V ∧ b + t ∈ carriedBoundaries W := by
  obtain ⟨z, hz, hd⟩ := hab
  have hcomm (m : ℕ) (c : (intChains X).X (m + 1)) :=
    LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) m) c
  obtain ⟨y, -, x, hx, x', hx', h⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union hV hW
    (singularChainLinearEquivFinsupp_mem_singularChainsIn.2 hz) (by
      refine (hcomm 1 z).symm ▸ ?_
      rw [LinearMap.comp_apply, hd]
      rw [LinearEquiv.coe_coe, map_add]
      exact Submodule.add_mem_sup (singularChainLinearEquivFinsupp_mem_singularChainsIn.2 ha)
        (singularChainLinearEquivFinsupp_mem_singularChainsIn.2 hb))
  obtain ⟨y, rfl⟩ := (singularChainLinearEquivFinsupp ℤ X 3).surjective y
  obtain ⟨x, rfl⟩ := (singularChainLinearEquivFinsupp ℤ X 2).surjective x
  obtain ⟨x', rfl⟩ := (singularChainLinearEquivFinsupp ℤ X 2).surjective x'
  rw [singularChainLinearEquivFinsupp_mem_singularChainsIn] at hx hx'
  -- the boundary of the two-chain is that of the sum of its two parts
  have hy : ((intChains X).d 3 2).hom y = z - x - x' :=
    (singularChainLinearEquivFinsupp ℤ X 2).injective (by
      rw [map_sub, map_sub]
      exact (hcomm 2 y).symm.trans h)
  have hsum : ((intChains X).d 2 1).hom x + ((intChains X).d 2 1).hom x' = a + b := by
    have h0 : ((intChains X).d 2 1).hom (((intChains X).d 3 2).hom y) = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((intChains X).d_comp_d 3 2 1)) y
    rw [hy, map_sub, map_sub, hd, sub_sub, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨a - ((intChains X).d 2 1).hom x, mem_carriedChains_inter
    (sub_mem ha (carriedBoundaries_le_carriedChains ⟨x, hx, rfl⟩)) ?_, ⟨x, hx, by abel⟩,
      ⟨x', hx', ?_⟩⟩
  · rw [sub_eq_sub_iff_add_eq_add.2 (hsum.symm.trans (add_comm _ _))]
    exact sub_mem (carriedBoundaries_le_carriedChains ⟨x', hx', rfl⟩) hb
  · rw [← add_sub_assoc, add_comm b a, ← hsum, add_sub_cancel_left]

end AlgebraicTopology
