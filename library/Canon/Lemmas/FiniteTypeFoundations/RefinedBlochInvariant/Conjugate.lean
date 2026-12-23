/-
The volume of conjugate structures.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Conjugate
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry

/-!
# Conjugate groups

An isometry preserves volume, so a structure conjugate to one of finite volume has finite volume.

## Main results

* `Hyperbolic.CompleteStructure.volume_lt_top_of_isConjugate`
-/

noncomputable section

namespace Hyperbolic

/-- **A conjugate structure has finite volume too.** -/
theorem CompleteStructure.volume_lt_top_of_isConjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : CompleteStructure X} {T : CompleteStructure Y}
    (h : S.IsConjugate T) (hvol : S.volume < ⊤) : T.volume < ⊤ := by
  obtain ⟨A, hA⟩ := h
  refine lt_of_le_of_lt (iSup₂_le fun B hB => ?_) hvol
  rw [← UpperHalfSpace.volume_image_isometryEquiv (moebius A).symm B]
  refine le_iSup₂_of_le ((moebius A).symm '' B)
    ⟨UpperHalfSpace.measurableSet_image_isometryEquiv _ hB.1, fun γ hγ hne => ?_⟩ le_rfl
  have hmem : moebius A * γ * (moebius A)⁻¹ ∈ T.Γ := hA ▸ ⟨γ, hγ, rfl⟩
  have hd := hB.2 _ hmem fun e => hne (by rwa [mul_inv_eq_one, mul_eq_left] at e)
  rw [Set.disjoint_left] at hd ⊢
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, e⟩
  refine hd ⟨x, hx, ?_⟩ hy
  show moebius A (γ ((moebius A).symm x)) = y
  rw [← e]
  exact (moebius A).apply_symm_apply y

end Hyperbolic

end
