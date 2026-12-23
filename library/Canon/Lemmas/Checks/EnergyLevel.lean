import Canon.Lemmas.LatticeDynamics.MinMax
import Canon.Quantum.EnergyLevel

/-!
# The min-max principle for energy levels

Bravyi and Hastings compare the `g`-th smallest eigenvalues, multiplicities counted, along a path
`H₀ + s V` of Hamiltonians, and use that they depend continuously on `s`.  The energy levels are
the values of the min-max principle, so a perturbation moves each of them by at most its norm.  The
list without multiplicities has neither property.

## Main results

* `Checks.EnergyLevel.energyLevel_le_iff`: the min-max principle.
* `Checks.EnergyLevel.abs_energyLevel_sub_le`: a perturbation moves no level by more than its norm.
* `Checks.EnergyLevel.continuous_energyLevel`: the levels of `H₀ + s V` are continuous in `s`.
-/

open Module Quantum
open scoped InnerProductSpace

namespace Checks.EnergyLevel

variable {ι : Type*} [Fintype ι] {H H' : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- **The min-max principle**: the level `i` is the least bound of the energy on a subspace of
dimension more than `i`. -/
theorem energyLevel_le_iff (hH : IsSelfAdjoint H) (i : Fin (Fintype.card ι)) (μ : ℝ) :
    energyLevel H i ≤ μ ↔ ∃ U : Submodule ℂ (EuclideanSpace ℂ ι), (i : ℕ) < finrank ℂ U ∧
      ∀ v ∈ U, RCLike.re ⟪H v, v⟫_ℂ ≤ μ * ‖v‖ ^ 2 := by
  set b := hH.isSymmetric.eigenvectorBasis finrank_euclideanSpace
  rw [energyLevel, dif_pos hH]
  constructor
  · intro h
    refine ⟨Submodule.span ℂ (b.toBasis '' Set.Ici i.rev), ?_, fun v hv => ?_⟩
    · rw [← Subtype.range_coe (s := Set.Ici i.rev), ← Set.range_comp, finrank_span_eq_card
        (b.toBasis.linearIndependent.comp _ Subtype.val_injective), ← Set.toFinset_card,
        Set.toFinset_Ici, Fin.card_Ici, Fin.val_rev]
      omega
    · rw [← ContinuousLinearMap.coe_coe,
        LatticeDynamics.re_inner_apply_eq_sum hH.isSymmetric finrank_euclideanSpace,
        ← b.repr.norm_map v, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : i.rev ≤ j
      · exact mul_le_mul_of_nonneg_right
          ((hH.isSymmetric.eigenvalues_antitone finrank_euclideanSpace hj).trans h) (sq_nonneg _)
      · have h0 : b.toBasis.repr v j = 0 :=
          Finsupp.notMem_support_iff.1 fun h => hj ((Basis.mem_span_image _).1 hv h)
        rw [OrthonormalBasis.coe_toBasis_repr_apply] at h0
        simp [b, h0]
  · rintro ⟨U, hU, h⟩
    exact LatticeDynamics.eigenvalues_le_of_subspace hH.isSymmetric finrank_euclideanSpace i.rev U
      (by rw [Fin.val_rev]; omega) h

/-- **Weyl's inequality**: a perturbation moves no level up by more than its norm. -/
theorem energyLevel_le_add (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H')
    (i : Fin (Fintype.card ι)) : energyLevel H' i ≤ energyLevel H i + ‖H' - H‖ := by
  obtain ⟨U, hU, h⟩ := (energyLevel_le_iff hH i _).1 le_rfl
  refine (energyLevel_le_iff hH' i _).2 ⟨U, hU, fun v hv => ?_⟩
  have h1 : RCLike.re ⟪(H' - H) v, v⟫_ℂ ≤ ‖H' - H‖ * ‖v‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((H' - H).le_opNorm v) (norm_nonneg _)
  have h2 : RCLike.re ⟪H' v, v⟫_ℂ = RCLike.re ⟪H v, v⟫_ℂ + RCLike.re ⟪(H' - H) v, v⟫_ℂ := by
    rw [← map_add, ← inner_add_left, sub_apply, add_sub_cancel]
  rw [h2, add_mul]
  exact add_le_add (h v hv) h1

/-- A perturbation moves no level by more than its norm. -/
theorem abs_energyLevel_sub_le (hH : IsSelfAdjoint H) (hH' : IsSelfAdjoint H')
    (i : Fin (Fintype.card ι)) : |energyLevel H' i - energyLevel H i| ≤ ‖H' - H‖ := by
  rw [abs_sub_le_iff]
  exact ⟨by linarith [energyLevel_le_add hH hH' i],
    by linarith [energyLevel_le_add hH' hH i, norm_sub_rev H H']⟩

/-- The levels of the Hamiltonians `H₀ + s V` are continuous in `s`. -/
theorem continuous_energyLevel {H₀ V : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (i : Fin (Fintype.card ι)) :
    Continuous fun s : ℝ => energyLevel (H₀ + (s : ℂ) • V) i := by
  have hs : ∀ s : ℝ, IsSelfAdjoint (H₀ + (s : ℂ) • V) := fun s =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
      (hH.isSymmetric.add (hV.isSymmetric.smul (Complex.conj_ofReal s)))
  refine (LipschitzWith.of_dist_le_mul (K := ‖V‖₊) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, coe_nnnorm]
  refine (abs_energyLevel_sub_le (hs t) (hs s) i).trans_eq ?_
  have h : H₀ + (s : ℂ) • V - (H₀ + (t : ℂ) • V) = ((s - t : ℝ) : ℂ) • V := by
    ext1 v
    simp [sub_smul]
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]

end Checks.EnergyLevel
