/-
Positive vectors over isomorphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Presentation

/-!
# Positive vectors over isomorphisms

Canonical unitaries carry completely positive maps of cones to such maps, so positive vectors go
to positive vectors.

## Main results

* `FieldTheoryResults.ConformalNets.isConeMap_congr`: cone maps over isomorphisms.
* `FieldTheoryResults.ConformalNets.IsPositiveVector.map`: positive vectors over isomorphisms.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {M M' N N' : VonNeumannAlgCat.{0}}

/-- **Canonical unitaries carry cone maps to cone maps.** -/
theorem isConeMap_congr {S : StandardForm M.alg} {T : StandardForm N.alg}
    {S' : StandardForm M'.alg} {T' : StandardForm N'.alg} {σ : NormalStarAlgHom M.alg M'.alg}
    {τ : NormalStarAlgHom N.alg N'.alg} (hσ : Function.Bijective σ.toStarAlgHom)
    (hτ : Function.Bijective τ.toStarAlgHom) {W₁ : S.space ≃ₗᵢ[ℂ] S'.space}
    {W₂ : T.space ≃ₗᵢ[ℂ] T'.space} (h₁ : IsCanonicalUnitary S S' σ W₁)
    (h₂ : IsCanonicalUnitary T T' τ W₂) {f : S.space →L[ℂ] T.space}
    {f' : S'.space →L[ℂ] T'.space} (he : ∀ v, f' (W₁ v) = W₂ (f v)) :
    IsConeMap S' T' f' ↔ IsConeMap S T f := by
  have key : ∀ {P : Type} [Fintype P] (y : P → M.Elements) (z : P → N.Elements) v w,
      ∑ p, ∑ q, ⟪T'.rep (τ (z p)) (T'.J (T'.rep (τ (z q)) (W₂ w))),
          f' (S'.rep (σ (y p)) (S'.J (S'.rep (σ (y q)) (W₁ v))))⟫_ℂ =
        ∑ p, ∑ q, ⟪T.rep (z p) (T.J (T.rep (z q) w)),
          f (S.rep (y p) (S.J (S.rep (y q) v)))⟫_ℂ := fun y z v w =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← h₁.1, ← h₁.map_J, ← h₁.1, ← h₂.1, ← h₂.map_J, ← h₂.1, he, W₂.inner_map_map]
  refine ⟨fun h P _ y z v hv w hw => ?_, fun h P _ y z v hv w hw => ?_⟩
  · exact (h (fun p => σ (y p)) (fun p => τ (z p)) _ ((h₁.2 v).1 hv) _ ((h₂.2 w).1 hw)).trans_eq
      (key y z v w)
  · choose y' hy' using fun q => hσ.2 (y q)
    choose z' hz' using fun q => hτ.2 (z q)
    obtain rfl : (fun p => σ (y' p)) = y := funext hy'
    obtain rfl : (fun p => τ (z' p)) = z := funext hz'
    obtain ⟨v, rfl⟩ := W₁.surjective v
    obtain ⟨w, rfl⟩ := W₂.surjective w
    exact (h y' z' v ((h₁.2 v).2 hv) w ((h₂.2 w).2 hw)).trans_eq (key y' z' v w).symm

variable {A B A' B' : Net} {D : BicolouredNet A B} {D' : BicolouredNet A' B'}
  {S : StandardForm (B.alg gluingInterval).alg} {S' : StandardForm (B'.alg gluingInterval).alg}
  {S₀ : StandardForm ((BicolouredNet.identity B).alg BiInterval.standard).alg}
  {S₀' : StandardForm ((BicolouredNet.identity B').alg BiInterval.standard).alg}
  {H : Sector D D} {H' : Sector D' D'} {SD : StandardForm (D.alg BiInterval.standard).alg}
  {SD' : StandardForm (D'.alg BiInterval.standard).alg}

/-- **Positive vectors go to positive vectors.** -/
theorem IsPositiveVector.map {U : S.space ≃ₗᵢ[ℂ] S₀.space} {U' : S'.space ≃ₗᵢ[ℂ] S₀'.space}
    {uH : SD.space ≃ₗᵢ[ℂ] H.space} {uH' : SD'.space ≃ₗᵢ[ℂ] H'.space}
    {σ : NormalStarAlgHom ((BicolouredNet.identity B).alg BiInterval.standard).alg
      ((BicolouredNet.identity B').alg BiInterval.standard).alg}
    {τ : NormalStarAlgHom (D.alg BiInterval.standard).alg (D'.alg BiInterval.standard).alg}
    (hσ : Function.Bijective σ.toStarAlgHom) (hτ : Function.Bijective τ.toStarAlgHom)
    {W₀ : S.space ≃ₗᵢ[ℂ] S'.space} {W₁ : S₀.space ≃ₗᵢ[ℂ] S₀'.space}
    {W₂ : SD.space ≃ₗᵢ[ℂ] SD'.space} (h₁ : IsCanonicalUnitary S₀ S₀' σ W₁)
    (h₂ : IsCanonicalUnitary SD SD' τ W₂) (hU : ∀ w, U' (W₀ w) = W₁ (U w))
    {f : H.space →L[ℂ] H'.space} (hf : ∀ v, f (uH v) = uH' (W₂ v))
    {ξ : S.boundedVectors H.firstBimodule} (hξ : IsPositiveVector U uH ξ)
    {ξ' : S'.boundedVectors H'.firstBimodule} (he : ∀ v, ξ'.1 (W₀ v) = f (ξ.1 v)) :
    IsPositiveVector U' uH' ξ' := by
  refine (isConeMap_congr hσ hτ h₁ h₂ fun v => ?_).2 hξ
  show uH'.symm (ξ'.1 (U'.symm (W₁ v))) = W₂ (uH.symm (ξ.1 (U.symm v)))
  have e : U'.symm (W₁ v) = W₀ (U.symm v) :=
    U'.injective (by rw [U'.apply_symm_apply, hU, U.apply_symm_apply])
  refine (congrArg uH'.symm ((congrArg ξ'.1 e).trans (he _))).trans ?_
  refine (congrArg uH'.symm ((congrArg f (uH.apply_symm_apply _).symm).trans (hf _))).trans ?_
  exact uH'.symm_apply_apply _

end FieldTheoryResults.ConformalNets
