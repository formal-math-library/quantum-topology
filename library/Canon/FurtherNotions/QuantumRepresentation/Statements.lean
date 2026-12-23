/-
The quantum representation on the space of a Heegaard splitting is the representation by mapping
cylinders.
-/
import Canon.Published3.QuantumRep.Implementer
import Canon.WRT.QuantumRepresentation
import Canon.WRT.QuantumRepresentation.TheoryAction

/-!
# The two descriptions of the quantum representation

The projective representation of the theory of Blanchet, Habegger, Masbaum and Vogel on the space
`V_p(S)` of a surface, where a mapping class acts by its mapping cylinder, is compared with the
homomorphism `WRT.IsQuantumRepresentation` on the skein space of a Heegaard splitting, which is
characterised by the operators of framed links.
-/

open scoped Manifold ContDiff
open BordismB Skein WRT Published3.QuantumRep

noncomputable section

namespace ComparisonTheorems.QuantumRepresentation

/-- **The quantum representation is the representation by mapping cylinders.**  Let `p ≥ 3`, that
is `p = 2k` with `k ≥ 2` for the theory of `SU(2)` or `p` odd for that of `SO(3)`, let `A` be a
primitive `2p`-th root of unity, and let `S` be a closed oriented surface.

There is exactly one projective representation `ρ` of the theory on `V_p(S)`, the one by mapping
cylinders.  If `S` is connected, it is the surface of a Heegaard splitting of the 3-sphere.  For
every such splitting `s` the skein space `V` of the first handlebody is identified with `V_p(S)`: a
framed link in this handlebody goes to the vector of the handlebody with this link.  Then the curve
operator of a framed link of `S × ℝ`, and of every skein, acts on `V` by pushing the link into the
handlebody from the collar of its boundary, and the operators of framed links span the endomorphisms
of `V`.  A homomorphism from the mapping class group to the projective automorphisms of `V` is
intertwining, that is, all its lifts carry the operator of every link to that of its image, if and
only if it is `ρ`, read on `V`; and it is the quantum representation in the sense of
`WRT.IsQuantumRepresentation` if and only if it is `ρ`, read on `V`.

Catalogue: qt-thm-w-std-bridge-2-29-is-quantum-representation
First proved or stated (we believe): Roberts (1994), Skeins and mapping class groups; Blanchet, Habegger, Masbaum and Vogel (1995), Topological quantum field theories derived from the Kauffman bracket. -/
theorem isQuantumRepresentation_iff_eq_theoryRepresentation {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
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
            ∀ ρ', IsQuantumRepresentation s p A ρ' ↔ ρ' = ρV :=
  sorry

end ComparisonTheorems.QuantumRepresentation
