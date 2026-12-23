import Canon.AlgebraicGeometry.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext

open MvPolynomial ComplexProjectiveSpace
open scoped LinearAlgebra.Projectivization

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

namespace AlgebraicGeometryHypersurfaceSanity

/-- A polynomial whose zero set is all of `Pᵏ(ℂ)` vanishes on every vector of `ℂᵏ⁺¹`,
hence is `0`. -/
theorem eq_zero_of_zeroLocus_eq_univ {k : ℕ} {f : MvPolynomial (Fin (k + 1)) ℂ}
    (h : zeroLocus f = Set.univ) : f = 0 := by
  have hne : (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℂ)) ≠ 0 := by simp
  apply MvPolynomial.funext
  intro r
  by_cases hr : r = 0
  · subst hr
    have hL : Projectivization.mk ℂ _ hne ∈ zeroLocus f := by rw [h]; trivial
    simpa using hL 0 (Submodule.zero_mem _)
  · have hr' : WithLp.toLp 2 r ≠ 0 := fun h0 => hr (by simpa using congrArg WithLp.ofLp h0)
    have hL : Projectivization.mk ℂ _ hr' ∈ zeroLocus f := by rw [h]; trivial
    have := hL (WithLp.toLp 2 r)
      (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _)
    simpa using this

/-- The algebraic hypersurfaces of degree `1` in `Pᵏ(ℂ)` are exactly the hyperplanes, the
sets of lines contained in the kernel of a nonzero linear form `φ : ℂᵏ⁺¹ → ℂ`.
Catalogue: ht-def-algebraic-hypersurface. -/
theorem isAlgebraicHypersurface_one_iff {k : ℕ} (X : Set (ComplexProjectiveSpace k)) :
    IsAlgebraicHypersurface 1 X ↔
      ∃ φ : ℂ^(k + 1) →ₗ[ℂ] ℂ, φ ≠ 0 ∧ X = {L | L.submodule ≤ LinearMap.ker φ} := by
  constructor
  · rintro ⟨f, hf0, hf, rfl⟩
    have hmem := (mem_homogeneousSubmodule 1 f).mpr hf
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, rfl⟩ := hmem
    let φ : ℂ^(k + 1) →ₗ[ℂ] ℂ := ∑ i, c i • EuclideanSpace.projₗ i
    have hφ : ∀ v : ℂ^(k + 1), φ v = eval (WithLp.ofLp v) (∑ i, c i • X i) := by
      intro v
      simp [φ, map_sum, smul_eval, LinearMap.coe_sum, Finset.sum_apply]
    refine ⟨φ, fun h0 => hf0 ?_, ?_⟩
    · apply MvPolynomial.funext
      intro r
      rw [map_zero, ← WithLp.ofLp_toLp 2 r, ← hφ, h0, LinearMap.zero_apply]
    · ext L
      simp only [mem_zeroLocus, Set.mem_ofPred_eq, SetLike.le_def, LinearMap.mem_ker, hφ]
  · rintro ⟨φ, hφ0, rfl⟩
    let f : MvPolynomial (Fin (k + 1)) ℂ := ∑ i, φ (EuclideanSpace.single i 1) • X i
    have hf : ∀ v : ℂ^(k + 1), eval (WithLp.ofLp v) f = φ v := by
      intro v
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin (k + 1)) ℂ).sum_repr v]
      simp [f, map_sum, smul_eval, EuclideanSpace.basisFun_apply, mul_comm]
    refine ⟨f, fun h0 => hφ0 (LinearMap.ext fun v => ?_), ?_, ?_⟩
    · rw [← hf, h0, map_zero, LinearMap.zero_apply]
    · refine (mem_homogeneousSubmodule 1 f).mp ?_
      rw [homogeneousSubmodule_one_eq_span_X]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · ext L
      simp only [mem_zeroLocus, Set.mem_ofPred_eq, SetLike.le_def, LinearMap.mem_ker, hf]

/-- Degenerate case: the only algebraic hypersurface of degree `0` in `Pᵏ(ℂ)` is `∅`, the zero set
of a nonzero constant.
Catalogue: ht-def-algebraic-hypersurface. -/
theorem isAlgebraicHypersurface_zero_iff {k : ℕ} (X : Set (ComplexProjectiveSpace k)) :
    IsAlgebraicHypersurface 0 X ↔ X = ∅ := by
  constructor
  · rintro ⟨f, hf0, hf, rfl⟩
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
    ext L
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hL
    have h0 := hL 0 (Submodule.zero_mem _)
    rw [hf] at h0 hf0
    simp only [eval_C] at h0
    exact hf0 (by rw [h0, map_zero])
  · rintro rfl
    refine ⟨1, one_ne_zero, by rw [← totalDegree_zero_iff_isHomogeneous]; simp, ?_⟩
    ext L
    simp only [Set.mem_empty_iff_false, false_iff]
    intro hL
    simpa using hL 0 (Submodule.zero_mem _)

/-- Non-instance: the whole space `Pᵏ(ℂ)` is not an algebraic hypersurface of any degree; only the
zero polynomial vanishes on every line.
Catalogue: ht-def-algebraic-hypersurface. -/
theorem not_isAlgebraicHypersurface_univ {k : ℕ} (d : ℕ) :
    ¬ IsAlgebraicHypersurface d (Set.univ : Set (ComplexProjectiveSpace k)) := by
  rintro ⟨f, hf0, -, h⟩
  exact hf0 (eq_zero_of_zeroLocus_eq_univ h.symm)

/-- Non-instance: `∅` is not an algebraic hypersurface of degree `1` in `Pᵏ⁺¹(ℂ)`; every linear
form on `ℂᵏ⁺²` has a nonzero kernel vector.
Catalogue: ht-def-algebraic-hypersurface. -/
theorem not_isAlgebraicHypersurface_one_empty (k : ℕ) :
    ¬ IsAlgebraicHypersurface 1 (∅ : Set (ComplexProjectiveSpace (k + 1))) := by
  intro h
  obtain ⟨φ, -, hX⟩ := (isAlgebraicHypersurface_one_iff _).mp h
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := Submodule.finrank_le (LinearMap.range φ)
    rw [hbot] at h1
    simp at h1 h2
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hmem : Projectivization.mk ℂ w hw0 ∈ (∅ : Set (ComplexProjectiveSpace (k + 1))) := by
    rw [hX]
    show (Projectivization.mk ℂ w hw0).submodule ≤ LinearMap.ker φ
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact hw
  exact hmem

end AlgebraicGeometryHypersurfaceSanity
