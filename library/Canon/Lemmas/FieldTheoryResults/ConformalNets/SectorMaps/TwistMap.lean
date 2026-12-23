/-
Maps of twisted standard spaces.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary

/-!
# Maps of twisted standard spaces

A space identified with a standard space has for each isomorphism of the algebras one map to
another such space, the canonical unitary read through the identifications. These maps compose.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsTwistMap`: the map of two twisted standard spaces of an isomorphism.

## Main results

* `FieldTheoryResults.ConformalNets.IsTwistMap.unique`: the map is unique.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {N N' N'' : VonNeumannAlgCat.{0}} {L L' L'' : Type} [NormedAddCommGroup L]
  [InnerProductSpace ℂ L] [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
  [NormedAddCommGroup L''] [InnerProductSpace ℂ L''] {S : StandardForm N.alg}
  {S' : StandardForm N'.alg} {S'' : StandardForm N''.alg} {σ : NormalStarAlgHom N.alg N'.alg}
  {u : S.space ≃ₗᵢ[ℂ] L} {u' : S'.space ≃ₗᵢ[ℂ] L'} {u'' : S''.space ≃ₗᵢ[ℂ] L''}
  {T T' : L →L[ℂ] L'}

/-- `T` is, in the coordinates `u` and `u'` of two spaces, the canonical unitary of `σ`. -/
def IsTwistMap (σ : NormalStarAlgHom N.alg N'.alg) (u : S.space ≃ₗᵢ[ℂ] L)
    (u' : S'.space ≃ₗᵢ[ℂ] L') (T : L →L[ℂ] L') : Prop :=
  ∀ {W : S.space ≃ₗᵢ[ℂ] S'.space}, IsCanonicalUnitary S S' σ W → ∀ v, T (u v) = u' (W v)

/-- The map of an isomorphism between twisted standard spaces is unique. -/
theorem IsTwistMap.unique (hσ : Function.Bijective σ.toStarAlgHom) (h : IsTwistMap σ u u' T)
    (h' : IsTwistMap σ u u' T') : T = T' := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary S S' σ hσ
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := u.surjective v
  rw [h hW, h' hW]

/-- Maps of twisted standard spaces compose. -/
theorem IsTwistMap.comp {σ' : NormalStarAlgHom N'.alg N''.alg} {T'' : L' →L[ℂ] L''}
    (hσ : Function.Bijective σ.toStarAlgHom) (hσ' : Function.Bijective σ'.toStarAlgHom)
    (h : IsTwistMap σ u u' T) (h' : IsTwistMap σ' u' u'' T'') :
    IsTwistMap (σ'.comp σ) u u'' (T'' ∘L T) := fun {W} hW v => by
  obtain ⟨W₁, hW₁⟩ := exists_isCanonicalUnitary S S' σ hσ
  obtain ⟨W₂, hW₂⟩ := exists_isCanonicalUnitary S' S'' σ' hσ'
  have hb : Function.Bijective ((σ'.comp σ).toStarAlgHom) := (hσ'.comp hσ :)
  obtain rfl := (hW₁.trans hW₂).unique hb hW
  exact (congrArg T'' (h hW₁ v)).trans (h' hW₂ _)

/-- The identity is the map of the identity. -/
theorem isTwistMap_id (u : S.space ≃ₗᵢ[ℂ] L) :
    IsTwistMap (NormalStarAlgHom.id N.alg) u u (ContinuousLinearMap.id ℂ L) := fun {W} hW v => by
  obtain rfl := (isCanonicalUnitary_id S).unique Function.bijective_id hW
  rfl

end FieldTheoryResults.ConformalNets

end
