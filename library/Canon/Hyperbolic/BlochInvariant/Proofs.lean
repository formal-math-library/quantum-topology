/-
Proof that the Bloch invariant of a hyperbolic 3-manifold is well defined.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Conjugate
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Hyperbolic.BlochInvariant.Proofs.Orientation
import Canon.Hyperbolic.BlochInvariant.Proofs.Rigidity
import Canon.Hyperbolic.BlochInvariant.Statements

/-!
# The Bloch invariant is well defined: proof

The class of admissible data is the value of one linear map on the relative fundamental class of
the manifold modulo its cusp ends, so it lies in the Bloch group and does not depend on the data.
By rigidity an orientation-preserving homeomorphism conjugates the groups by a Möbius
transformation, which carries data to data of the same class.
-/

noncomputable section

namespace Hyperbolic

universe u v

/-- The Bloch invariant is well defined.

Route: the existence of data is `Hyperbolic.CompleteStructure.exists_admissibleData`, from a
triangulation of the compactification by cusp horoballs
(`Hyperbolic.CompleteStructure.exists_isCuspCoordinates`), in place of the quoted ideal
triangulations of Thurston and of Epstein and Penner. Departures: in place of the isomorphism of
Dupont and Sah with relative group homology, the lifted tetrahedra give a cycle modulo the ends and
the pre-Bloch sum is a linear map of its class, by equivariant vectors at the cusps and the
five-term relation (`CuspChains.BallSystem.exists_bloch_value`), which also puts the sum in the
Bloch group (`Hyperbolic.CompleteStructure.IsCuspCoordinates.blochClass_mem_blochGroup`) in place
of the homology of the Borel subgroup. The class at one point is the local orientation and
determines the value
(`Hyperbolic.CompleteStructure.IsCuspCoordinates.value_eq_of_relativeClass_eq`), in place of the
homology of the group relative to its cusps (Dicks and Dunwoody, Shapiro's lemma) and of the
comparison of volumes; so the sum does not depend on the data
(`Hyperbolic.CompleteStructure.IsCuspCoordinates.blochClass_eq`). For homeomorphisms,
Mostow–Prasad rigidity gives an isometry
(`Hyperbolic.CompleteStructure.exists_isometry_of_preservesOrientation`), which preserves the
orientation (`Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_moebius_eq`). -/
theorem blochInvariant_wellDefined_proved {M : Type u} [TopologicalSpace M]
    (S : CompleteStructure M) (hS : S.IsOriented) (hvol : S.volume < ⊤) :
    Nonempty (AdmissibleData S.Γ) ∧
    (∀ D : AdmissibleData S.Γ, D.idealization.blochClass ∈ PreBloch.blochGroup) ∧
    (∀ D D' : AdmissibleData S.Γ, D.idealization.blochClass = D'.idealization.blochClass) ∧
    (∀ S' : CompleteStructure M, S.IsConjugate S' →
      ∀ (D : AdmissibleData S.Γ) (D' : AdmissibleData S'.Γ),
        D'.idealization.blochClass = D.idealization.blochClass) ∧
    ∀ (M' : Type v) [TopologicalSpace M'] (S' : CompleteStructure M'),
      S'.IsOriented → S'.volume < ⊤ →
      ∀ h : M ≃ₜ M', S.PreservesOrientation S' h →
        ∀ (D : AdmissibleData S.Γ) (D' : AdmissibleData S'.Γ),
          D'.idealization.blochClass = D.idealization.blochClass := by
  obtain ⟨k, m, l, g, a, b, hc⟩ := CompleteStructure.exists_isCuspCoordinates hS hvol
  refine ⟨CompleteStructure.exists_admissibleData hS hc, hc.blochClass_mem_blochGroup hS,
    hc.blochClass_eq hS, fun S' h D D' =>
      CompleteStructure.blochClass_eq_of_isConjugate (hc.blochClass_eq hS) h D D', ?_⟩
  intro M' _ S' hS' hvol' h hp D D'
  obtain ⟨F, φ, hmap, hF, hpres⟩ :=
    CompleteStructure.exists_isometry_of_preservesOrientation hS hS' hvol hvol' h hp
  obtain ⟨A, rfl⟩ := hc.exists_moebius_eq hS D F φ hF hpres
  exact CompleteStructure.blochClass_eq_of_isConjugate (hc.blochClass_eq hS) ⟨A, hmap⟩ D D'

end Hyperbolic
