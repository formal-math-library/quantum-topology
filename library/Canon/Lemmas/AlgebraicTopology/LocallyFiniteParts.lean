/-
Parts of locally finite cycles near the points of a discrete set.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteLimit
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteSum
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteSmall

/-!
# Parts of locally finite cycles

* `AlgebraicTopology.exists_locallyFiniteSum_near`: up to a boundary and a chain off a closed set
  whose points are isolated, a locally finite cycle is a sum of finite chains near the points.
-/

open CategoryTheory Simplicial Opposite Set Topology

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {k : ℕ}

/-- **Parts of a cycle near a discrete set.**  Let the points `z` of a closed set `Z` be isolated by
neighbourhoods `U z`.  A locally finite cycle is, up to a boundary and a chain off `Z`, the sum of
finite chains in the sets `U z` with boundaries off `z`. -/
theorem exists_locallyFiniteSum_near {Z : Set X} (hZ : IsClosed Z) {U : Z → Set X}
    (hU : ∀ z : Z, U z ∈ 𝓝 z.1) (hUZ : ∀ z : Z, ∀ x ∈ U z, x ∈ Z → x = z)
    {c : locallyFiniteChains X (k + 1)} (hc : locallyFiniteBoundary k c = 0) :
    ∃ (D : locallyFiniteChains X (k + 2)) (b : Z → singularChain X (k + 1))
      (hb : IsLocallyFiniteFamily b),
      (∀ z, b z ∈ singularChainsIn X (U z) (k + 1)) ∧
      (∀ z, succBoundary X k (b z) ∈ singularChainsIn X {z.1}ᶜ k) ∧
      c - locallyFiniteBoundary (k + 1) D - locallyFiniteSum hb ∈
        locallyFiniteChainsIn Zᶜ (k + 1) := by
  obtain ⟨D, hD⟩ := exists_small_locallyFinite (𝒰 := insert Zᶜ (range U))
    (eq_univ_of_forall fun x => by
      by_cases hx : x ∈ Z
      · exact mem_biUnion (mem_insert_of_mem _ (mem_range_self ⟨x, hx⟩))
          (mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩))
      · exact mem_biUnion (mem_insert _ _) (hZ.isOpen_compl.interior_eq.symm ▸ hx)) hc
  set c' := c - locallyFiniteBoundary (k + 1) D with hc'
  have hb' : locallyFiniteBoundary k c' = 0 := by
    rw [hc', map_sub, hc, locallyFiniteBoundary_boundary, sub_zero]
  have hs (s) (hs : c'.1 s ≠ 0) (z : Z) (hz : SimplexMeets s {z.1}) :
      range (SingularSimplex.toMap s) ⊆ U z := by
    obtain ⟨t, ht⟩ := hz
    have hz (W : Set X) (hW : range (SingularSimplex.toMap s) ⊆ W) : z.1 ∈ W :=
      ht ▸ hW (mem_range_self t)
    obtain ⟨_, rfl | ⟨z', rfl⟩, h⟩ := hD s hs
    · exact (hz _ h z.2).elim
    · rwa [Subtype.ext (hUZ z' z (hz _ h) z.2)]
  have hK (z : Z) : IsCompact ({z.1} : Set X) := isCompact_singleton
  have hone (s) (h : c'.1 s ≠ 0) : ({z | SimplexMeets s {z.1}} : Set Z).Subsingleton :=
    fun z hz z' ⟨t, ht⟩ => Subtype.ext (hUZ z z' (ht ▸ hs s h z hz (mem_range_self t)) z'.2).symm
  refine ⟨D, fun z => partOver c' (hK z), isLocallyFiniteFamily_partOver hK hone, fun z => ?_,
    fun z => ?_, ?_⟩
  · refine (mem_singularChainsIn_iff _).2 fun s h t => ?_
    rw [Finsupp.mem_support_iff] at h
    by_cases hz : SimplexMeets s {z.1}
    · rw [partOver_apply c' (hK z) hz] at h
      exact hs s h z hz (mem_range_self t)
    · exact (h (if_neg hz)).elim
  · refine (mem_singularChainsIn_iff _).2 fun s h t ht => Finsupp.mem_support_iff.1 h ?_
    rw [← locallyFiniteBoundary_apply_eq (c := c') (fun s hs => partOver_apply c' (hK z) hs)
      ⟨t, ht⟩, hb']
    rfl
  · have h := sub_locallyFiniteSum_partOver_mem (c := c') hK hone
    rwa [iUnion_of_singleton_coe] at h

end AlgebraicTopology
