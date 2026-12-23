/-
Small Lipschitz displacements of a subset of Euclidean space extend to ambient isotopies.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small displacements are ambient isotopies

Points `f x` of a finite-dimensional space are moved to `f x + d x`.  If the displacement `d`
changes slowly along the points, compared with the distances between them, then an ambient isotopy
makes the move.  Nothing is asked of the set of these points.

## Main result

* `Checks.LinkHomotopyMoves.exists_isotopic_of_slow`
-/

open Set
open scoped NNReal unitInterval

namespace Checks.LinkHomotopyMoves

/-- The inverse of a homeomorphism isotopic to the identity is isotopic to the identity. -/
theorem isotopicB_symm {M : Type*} [TopologicalSpace M] {g : M ≃ₜ M}
    (hg : (Homeomorph.refl M).IsotopicB g) : (Homeomorph.refl M).IsotopicB g.symm := by
  have := (Homeomorph.IsotopicB.refl g.symm).trans_homeomorph hg
  rw [Homeomorph.symm_trans_self] at this
  exact this.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A displacement with Lipschitz constant below one is a homeomorphism of the space. -/
theorem isHomeomorph_add_of_lipschitz {D : E → E} {K : ℝ≥0} (hK : K < 1)
    (hD : LipschitzWith K D) : IsHomeomorph fun x => x + D x := by
  have happ : ApproximatesLinearOn (fun x => x + D x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ K := by
    intro x _ y _
    have h := hD.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h
    calc ‖x + D x - (y + D y) - (x - y)‖ = ‖D x - D y‖ := by congr 1; abel
      _ ≤ K * ‖x - y‖ := h
  have hc : Subsingleton E ∨ K < ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) :
      E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have : ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnnorm]
        exact ContinuousLinearMap.norm_id
      rwa [this, inv_one]
  exact (happ.toHomeomorph _ hc).isHomeomorph

/-- **Small displacements are ambient isotopies.**  If the displacement `g x - f x` has Lipschitz
constant `ε` with respect to the distance of the points `f x`, and `ε` is small, then a
homeomorphism isotopic to the identity carries every `f x` to `g x`. -/
theorem exists_isotopic_of_slow {X : Type*} {f g : X → E} {ε : ℝ≥0}
    (hε : lipschitzExtensionConstant E * ε < 1)
    (h : ∀ x y, ‖(g x - f x) - (g y - f y)‖ ≤ ε * ‖f x - f y‖) :
    ∃ k : E ≃ₜ E, (Homeomorph.refl E).IsotopicB k ∧ ∀ x, k (f x) = g x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Homeomorph.refl E, Homeomorph.IsotopicB.refl _, fun x => hX.elim x⟩
  have hwell : ∀ x y, f x = f y → g x - f x = g y - f y := fun x y hxy => by
    have := h x y
    rw [hxy, sub_self, norm_zero, mul_zero] at this
    have := norm_le_zero_iff.1 this
    rw [hxy] at *
    exact sub_eq_zero.1 this
  choose! r hr using fun (y : E) (hy : y ∈ range f) => hy
  have hlip : LipschitzOnWith ε (fun y => g (r y) - f (r y)) (range f) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have := h (r y) (r z)
    rwa [hr y hy, hr z hz] at this ⊢
  obtain ⟨D, hD, hDf⟩ := hlip.extend_finite_dimension
  have hDx : ∀ x, D (f x) = g x - f x := fun x => by
    rw [← hDf (mem_range_self x)]
    exact hwell _ _ (hr _ (mem_range_self x))
  have hstage : ∀ t : I, IsHomeomorph fun x => x + (t : ℝ) • D x := fun t => by
    refine isHomeomorph_add_of_lipschitz (K := lipschitzExtensionConstant E * ε) hε ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hD.dist_le_mul x y
    rw [dist_smul₀, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans h1
  have h1 := hstage 1
  refine ⟨h1.homeomorph, Homeomorph.isotopic_iff.2 ⟨⟨fun p => p.2 + (p.1 : ℝ) • D p.2, ?_⟩,
    fun x => ?_, fun x => ?_, hstage⟩, fun x => ?_⟩
  · have := hD.continuous
    fun_prop
  · show x + ((0 : I) : ℝ) • D x = x
    simp
  · rfl
  · show f x + ((1 : I) : ℝ) • D (f x) = g x
    rw [hDx]
    simp

end Checks.LinkHomotopyMoves
