/-
Classes in an open piece whose restrictions to it vanish carry the zero form.
-/
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# Classes restricting to zero

The intersection number of a class with one supported in an open `U` only sees the restriction of
the first to `U`.  So a space of classes supported in `U` whose restrictions to `U` vanish, as the
invariant classes of a covering of a rationally acyclic manifold, has signature zero.

## Main results

* `AlgebraicTopology.Oriented.selfPairing_eq_zero_of_map_eq_zero`.
* `AlgebraicTopology.Oriented.signatureOn_eq_zero_of_map_eq_zero`.
-/

open Set

noncomputable section

namespace AlgebraicTopology.Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n i : ℕ}
  {O : singularChain M n → M → Prop}

/-- A class zero on `U` is orthogonal to the classes supported in `U`. -/
theorem selfPairing_eq_zero_of_map_eq_zero (hO : IsOrientation O) (hk : (i + 1) + (i + 1) = n)
    {U : Set M} (hU : IsOpen U) {x y : singularCohomologyB ℚ M ℚ (i + 1)}
    (hy : y ∈ classesIn U (i + 1))
    (hx : singularCohomologyB.map ℚ ℚ (i + 1) (subsetInclusion U) x = 0) :
    selfPairing hO hk x y = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_mk_eq_of_mem_classesIn hy
  rw [selfPairing_mk, ← cupPairing_eq_of_subset hO hk hU isOpen_univ (subset_univ U)
    (by rw [cocyclesOn_univ]; exact hφ) hψ]
  refine cupPairing_eq_zero_of_mem_coboundariesOn hO hU hk
    (mem_coboundariesOn_succ.2 ?_) hψ
  obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hx)
  refine ⟨extendByZero U c, (isVanishingOn_iff_restriction_eq_zero (R := ℚ) _).2 ?_⟩
  rw [map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_subsetInclusion_extendByZero, sub_eq_zero]
  exact hc.symm

/-- A space of classes supported in `U` and zero on `U` has signature zero. -/
theorem signatureOn_eq_zero_of_map_eq_zero (hO : IsOrientation O) (hn : n ≠ 0)
    (hk : (i + 1) + (i + 1) = n) {U : Set M} (hU : IsOpen U)
    {A : Submodule ℚ (singularCohomologyB ℚ M ℚ (i + 1))} (hA : A ≤ classesIn U (i + 1))
    (h : ∀ x ∈ A, singularCohomologyB.map ℚ ℚ (i + 1) (subsetInclusion U) x = 0) :
    (selfPairing hO hk).signatureOn A = 0 := by
  have := finiteDimensional_middle hO hn hk
  refine LinearMap.BilinForm.signatureOn_eq_zero_of_antiIsometry _ LinearMap.id (Submodule.map_id A)
    fun x hx => ?_
  rw [LinearMap.id_apply, selfPairing_eq_zero_of_map_eq_zero hO hk hU (hA hx) (h x hx), neg_zero]

end AlgebraicTopology.Oriented
