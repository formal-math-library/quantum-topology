/-
The action by mapping cylinders, read on the space of a Heegaard splitting.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.Transport
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkConjugation
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SplittingRepresentation

/-!
# The action by mapping cylinders on the space of a Heegaard splitting

Let the surface `S` split the 3-sphere into two handlebodies.  The action of the mapping class group
of `S` on `V_p(S)` by mapping cylinders, read on the skein space of the first handlebody, is the
quantum representation characterised by the operators of framed links.

## Main results

* `ComparisonTheorems.QuantumRepresentation.isQuantumRepresentation_of_isBordismOperator`
-/

open scoped Manifold ContDiff
open BordismB Set Skein WRT FurtherNotions FurtherNotions.QuantumAction

noncomputable section

namespace ComparisonTheorems.QuantumRepresentation

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {g : ℕ}
  {s : HeegaardSplitting S.surface.orientation g}

/-- **The action by mapping cylinders is the quantum representation.**  Let `Θ` identify the space
of the splitting with `V_p(S)`, framed links of the first handlebody `H` going to the vectors of `H`
with these links, and let `ρ` send every diffeomorphism to the class of the operator of its mapping
cylinder.  Read on the space of the splitting, `ρ` is the quantum representation. -/
theorem isQuantumRepresentation_of_isBordismOperator (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p))
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H.toBordismB j)
    {Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) →
        Θ (BHMVSpace.ofLink s ℂ A L) = StateSpace.mk p A H K)
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
        Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)}
    (hρ : ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
      (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
        ∃ T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S, ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
          IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
            T.toLinearMap)
    {ρ' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
        Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}
    (hρ' : ∀ φ T, ρ' φ = QuotientGroup.mk T ↔
      ρ φ = QuotientGroup.mk (Θ.symm.trans (T.trans Θ))) :
    IsQuantumRepresentation s p A ρ' := by
  refine (isQuantumRepresentation_iff s).2 ⟨hp, hA, fun f T hT L L' hL => ?_⟩
  obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq hH.1 f
  obtain ⟨U, hU, hop⟩ := hρ f f' hf' hff'
  have hΘU : Θ.symm.trans ((Θ.trans (U.trans Θ.symm)).trans Θ) = U :=
    LinearEquiv.ext fun x => by simp
  have hc := congrArg (LinearEquiv.quotientCenterEquivAlgAut ℂ _)
    (hT.trans ((hρ' _ (Θ.trans (U.trans Θ.symm))).2 (hΘU.symm ▸ hU)))
  rw [LinearEquiv.quotientCenterEquivAlgAut_mk, LinearEquiv.quotientCenterEquivAlgAut_mk] at hc
  rw [comp_eq_comp_iff, hc, ← comp_eq_comp_iff]
  refine comp_skeinOperator_of_isBordismOperator (hf' := hf') hH hΘ hff' ?_ hL
  rw [show Θ.conj (Θ.trans (U.trans Θ.symm)).toLinearMap = U.toLinearMap from
    congrArg LinearEquiv.toLinearMap hΘU]
  exact hop

end ComparisonTheorems.QuantumRepresentation
