/-
The quantum representation on the space of a Heegaard splitting is the representation by mapping
cylinders: proof.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.Action
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.CurveOperator
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.Proofs.SkeinModel
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.Proofs.SplittingAction
import Canon.Lemmas.Checks.WRT.Proofs.StateSpace
import Canon.FurtherNotions.QuantumRepresentation.Statements

/-!
# The two descriptions of the quantum representation: proof

The action of the mapping class group on `V_p(S)` by mapping cylinders, read on the skein space of a
Heegaard splitting, carries the operator of every framed link to that of its image.  These operators
span all endomorphisms, so there is only one such action.

## Main result

* `ComparisonTheorems.QuantumRepresentation.isQuantumRepresentation_iff_eq_theoryRepresentation_proved`
-/

open scoped Manifold ContDiff
open BordismB Skein WRT Published3.QuantumRep FurtherNotions.QuantumAction

noncomputable section

namespace ComparisonTheorems.QuantumRepresentation

/-- **The quantum representation is the representation by mapping cylinders.**

Route: the source defines the representation and gives no proof of this comparison; the steps are
those of the theory of Blanchet, Habegger, Masbaum and Vogel. Every closed 3-manifold with a framed
link has one value (`WRT.hasUniqueValues`), so the mapping cylinders of isotopic diffeomorphisms
have one operator and the operators of two cylinders compose to that of the composite up to a power
of `κ` (`WRT.HasUniqueValues.exists_isQuantumRepresentation`, `quantumRepresentation_apply_eq_smul`,
`WRT.kappa_ne_zero`): this is the projective representation (`exists_monoidHom_isBordismOperator`),
and as the vectors of 3-manifolds with links span `V_p(S)` there is one only
(`monoidHom_eq_of_isBordismOperator`). A connected surface splits the 3-sphere by the classification
of surfaces (`WRT.HeegaardSplitting.exists_genus_nonempty`). The links in the first handlebody span
`V_p(S)` and their relations are the kernel of the Hopf pairing; a link of the collar acts by gluing
the cylinder with this link (`exists_linearEquiv_handlebodyVector`). The intertwining law of
Freedman, Walker and Wang is `FurtherNotions.QuantumAction.comp_skeinOperator_of_isBordismOperator`, and
that the operators of links span the endomorphisms is
`FurtherNotions.QuantumAction.span_range_skeinOperator_eq_top`; together they determine the homomorphism
(`isQuantumRepresentation_of_isBordismOperator`,
`FurtherNotions.QuantumAction.isQuantumRepresentation_iff`). -/
theorem isQuantumRepresentation_iff_eq_theoryRepresentation_proved {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * p)) (S : ExtendedSurface) :
    ∃ ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
          Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S),
      (∀ ρ', IsTheoryRepresentation p A S ρ' ↔ ρ' = ρ) ∧
      (ConnectedSpace S.surface.carrier →
        ∃ g, Nonempty (HeegaardSplitting S.surface.orientation g)) ∧
      ∀ (g : ℕ) (s : HeegaardSplitting S.surface.orientation g),
        ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S,
          (∀ L x, IsHandlebodyVector p A s L x ↔ x = Θ (BHMVSpace.ofLink s ℂ A L)) ∧
          (∀ f U, IsCurveOperator p A S f U ↔ U = Θ.conj (skeinOperator s ℂ A f)) ∧
          Submodule.span ℂ (Set.range fun L => skeinOperator s ℂ A
            (SkeinModule.mk (thickenedOrientation S.surface.orientation) ℂ A L)) = ⊤ ∧
          ∃ ρV : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
              (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
                Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
            (∀ φ T, ρV φ = QuotientGroup.mk T ↔
              ρ φ = QuotientGroup.mk (Θ.symm.trans (T.trans Θ))) ∧
            (∀ ρ' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
                (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
                  Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
              (∀ f T, ρ' (QuotientGroup.mk f) = QuotientGroup.mk T → Implements s A f T) ↔
                ρ' = ρV) ∧
            ∀ ρ', IsQuantumRepresentation s p A ρ' ↔ ρ' = ρV := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 hA
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_isBordismOperator (hasUniqueValues hp hA')
    (Checks.WRT.kappa_ne_zero hp hA') S
  refine ⟨ρ, fun ρ' => ⟨fun h => monoidHom_eq_of_isBordismOperator h.2.2 hρ,
    fun h => h ▸ ⟨hp, hA, hρ⟩⟩, fun _ => HeegaardSplitting.exists_genus_nonempty _, fun g s => ?_⟩
  · obtain ⟨Θ, hvec, hop⟩ := exists_linearEquiv_handlebodyVector s hp hA.eq_orderOf.symm
    obtain ⟨ρV, hV⟩ := exists_monoidHom_conj Θ ρ
    have hQ : IsQuantumRepresentation s p A ρV := by
      obtain ⟨H, j, K, hH, -⟩ := (hvec ∅ _).2 rfl
      exact isQuantumRepresentation_of_isBordismOperator hp hA (H := ⟨H, 0⟩) hH
        (fun L K hK => ((hvec L _).1 ⟨H, j, K, hH, hK, rfl⟩).symm) hρ hV
    obtain ⟨R, hR⟩ := s.exists_algHom_skeinOperator ℂ A
    have hR' : ∀ f, ((Θ.conjAlgEquiv ℂ).toAlgHom.comp R) f = Θ.conj (skeinOperator s ℂ A f) :=
      fun f => congrArg Θ.conj (hR f)
    refine ⟨Θ, hvec, fun f U => hR' f ▸ isCurveOperator_iff hp hA fun L => hR' _ ▸ hop L,
      span_range_skeinOperator_eq_top s hp hA.eq_orderOf.symm, ρV, hV, fun ρ' => ?_, fun ρ' => ?_⟩
    · rw [← hQ.2.2 ρ']
      exact forall₂_congr fun f T => imp_congr eq_comm
        (forall₃_congr fun L L' _ => (comp_eq_comp_iff (T := T)).symm)
    · exact ⟨fun h => (hQ.2.2 ρ').1 ((h.2.2 ρ').2 rfl), fun h => h ▸ hQ⟩

end ComparisonTheorems.QuantumRepresentation
