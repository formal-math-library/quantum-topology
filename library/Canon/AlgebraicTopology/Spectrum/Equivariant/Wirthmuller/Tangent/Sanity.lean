import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller.Tangent
import Canon.Lemmas.ComplementaryLemmas.Slice.CircleFlip

/-!
# Tests for tangent representations
-/

namespace ComplementaryLemmas.TangentSanity

open SliceExample Gauge.HalfTwistTorus
open scoped Manifold ContDiff

/-- The tangent representation is unique: two of them are isomorphic as representations, by an
isomorphism under the projections from `T_1 G`. -/
theorem exists_linearEquiv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type}
    [TopologicalSpace M] {I : ModelWithCorners ℝ E M} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace M G] [LieGroup I ∞ G] {H : Subgroup G} {L L' : Type} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [NormedAddCommGroup L'] [InnerProductSpace ℝ L']
    {ρL : H →* (L ≃ₗᵢ[ℝ] L)} {ρL' : H →* (L' ≃ₗᵢ[ℝ] L')} (T : TangentRepresentation I ρL)
    (T' : TangentRepresentation I ρL'), ∃ e : L ≃ₗ[ℝ] L', (∀ X, e (T.proj X) = T'.proj X) ∧
      ∀ h l, e (ρL h l) = ρL' h (e l) := by
  intro E _ _ M _ I G _ _ _ _ H L L' _ _ _ _ ρL ρL' T T'
  let f : GroupLieAlgebra I G →ₗ[ℝ] L := T.proj
  let f' : GroupLieAlgebra I G →ₗ[ℝ] L' := T'.proj
  have hk : f.ker = f'.ker := Submodule.ext fun X =>
    (T.proj_eq_zero_iff X).trans (T'.proj_eq_zero_iff X).symm
  let e := (f.quotKerEquivOfSurjective T.surjective_proj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (f'.quotKerEquivOfSurjective T'.surjective_proj))
  have he : ∀ X, e (T.proj X) = T'.proj X := fun X => by
    have h : (f.quotKerEquivOfSurjective T.surjective_proj).symm (T.proj X) =
        Submodule.Quotient.mk X := (LinearEquiv.symm_apply_eq _).2 rfl
    change f'.quotKerEquivOfSurjective T'.surjective_proj (Submodule.quotEquivOfEq _ _ hk
      ((f.quotKerEquivOfSurjective T.surjective_proj).symm (T.proj X))) = T'.proj X
    rw [h]
    rfl
  refine ⟨e, he, fun h l => ?_⟩
  obtain ⟨X, rfl⟩ := T.surjective_proj l
  rw [← T.proj_adjoint, he, he, T'.proj_adjoint]

/-- For the trivial subgroup of the circle the tangent representation is a line, not zero. -/
theorem isEmpty_zero : IsEmpty (TangentRepresentation (𝓡 1)
    (1 : (⊥ : Subgroup Circle) →* (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0)))) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨e, -⟩ := exists_linearEquiv circleTangent T
  exact one_ne_zero (e.injective (Subsingleton.elim (e 1) (e 0)))

end ComplementaryLemmas.TangentSanity
