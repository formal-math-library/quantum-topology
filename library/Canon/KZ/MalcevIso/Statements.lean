import Canon.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.FurtherTheory.FilteredLieIso
import Canon.FurtherTheory.GroupLikeElement
import Canon.GroupTheory.GroupAlgebraCompletion
import Canon.KZ.Holonomy
import Canon.StatementNotions.CompleteHopfAlgebra
import Canon.StatementNotions.FlatOneForm
import Canon.Topology.ConfigurationSpace.Maps
import Canon.Topology.Knot.Kontsevich.KZOneForm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Kohno's theorem on the Malcev completion of the pure braid group

The holonomy of the Knizhnik–Zamolodchikov form identifies the completed group algebra of the
pure braid group with the degree completion of the enveloping algebra of the Drinfeld–Kohno Lie
algebra, and its Malcev Lie algebra with the completed Drinfeld–Kohno Lie algebra.
-/

noncomputable section

namespace KZ

open ChordDiagram DrinfeldKohnoLieAlgebra Group

/-- **Kohno's theorem.** Let `n ≥ 2`, let `p` be a configuration of `n` distinct points of the
plane and `P` the fundamental group of the configuration space at `p`, the first loop written on
the left.  The parts of `t_n` are finite-dimensional, and the form
`ω = (2πi)⁻¹ ∑_{i<j} t_ij d log (z_i - z_j)` is flat: `ω ∧ ω = 0` and each `d log (z_i - z_j)` is
locally exact.  The completed group algebra of `P` and the completed `U(t_n)` are complete Hopf
algebras.  There is exactly one homomorphism `ρ` from `P` to the units of the completed `U(t_n)`
whose value on the class of a piecewise smooth loop is the holonomy series along it, and its values
are group-like.  It extends to exactly one continuous algebra homomorphism `ρ̂` of the completed
group algebra, which is an isomorphism of complete Hopf algebras and carries the filtration onto the
degree filtration.  Finally `ρ̂` restricts to an isomorphism `e` of filtered Lie algebras from the
Malcev Lie algebra onto the completed `t_n`.

Catalogue: qt-thm-w-kohno-s-theorem-kz-monodromy-identifies-the-malc
First proved or stated (we believe): Kohno (1983), On the holonomy Lie algebra and the nilpotent completion of the fundamental group of the complement of hypersurfaces [general isomorphism, covering P_n].
See more: lima-filho-schenck-holonomy-lie-algebras p.1 -/
theorem exists_holonomyHom_completion_iso (n : ℕ) (hn : 2 ≤ n)
    (p : TopCat.configurationSpace (Fin n) ℂ) :
    (∀ m, FiniteDimensional ℂ (gradedPart ℂ n m)) ∧
    (∃ ω : {q : Fin n → ℂ // ∀ i j, i ≠ j → q i ≠ q j} → (Fin n → ℂ) →
        DrinfeldKohnoLieAlgebra ℂ n,
      (∀ z u, ω z u = ∑ a : {a : Fin n × Fin n // a.1 < a.2},
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z u) • gen ℂ a.1.1 a.1.2 a.2.ne) ∧
      StatementNotions.IsFlatOneForm ℂ ω ∧
      ∀ z, (∀ u v, ⁅ω z u, ω z v⁆ = 0) ∧
        ∀ (i j : Fin n) (h : i < j), ∃ F : (Fin n → ℂ) → ℂ,
          ∀ᶠ w : {q : Fin n → ℂ // ∀ i j, i ≠ j → q i ≠ q j} in nhds z,
            HasFDerivAt F (KnizhnikZamolodchikov.oneForm i j h.ne w) w.1) ∧
    ∃ (H : StatementNotions.CompleteHopfAlgebra
          (GroupAlgebraCompletion.filtration ℂ
            (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ)
          (GroupAlgebraCompletion.filtration ℂ _) (GroupAlgebraCompletion.includeLeft ℂ _)
          (GroupAlgebraCompletion.includeRight ℂ _) (GroupAlgebraCompletion.comul ℂ _))
        (H' : StatementNotions.CompleteHopfAlgebra (GradedCompletion.degreeGE (envelopingPart ℂ n))
          (GradedCompletion.degreeGE (squarePart ℂ n)) (completedIncludeLeft ℂ n)
          (completedIncludeRight ℂ n) (completedComul ℂ n))
        (ρ : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →*
          (GradedCompletion (envelopingPart ℂ n))ˣ),
      (∀ γ : Path p p, IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1 →
        (ρ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
          GradedCompletion (envelopingPart ℂ n)) = holonomySeries n fun t => (γ.extend t).1) ∧
      (∀ ρ' : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →*
          (GradedCompletion (envelopingPart ℂ n))ˣ,
        (∀ γ : Path p p, IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1 →
          (ρ' (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
            GradedCompletion (envelopingPart ℂ n)) = holonomySeries n fun t => (γ.extend t).1) →
        ρ' = ρ) ∧
      (∀ g, FurtherTheory.IsGroupLike H' (ρ g : GradedCompletion (envelopingPart ℂ n))) ∧
      ∃ ρhat : GroupAlgebraCompletion ℂ
            (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
          GradedCompletion (envelopingPart ℂ n),
        (∀ m, ∃ l, ∀ x ∈ GroupAlgebraCompletion.filtration ℂ _ l,
          ρhat x ∈ GradedCompletion.degreeGE (envelopingPart ℂ n) m) ∧
        (∀ g, ρhat (GroupAlgebraCompletion.of ℂ _ (MonoidAlgebra.of ℂ _ g)) = ρ g) ∧
        (∀ φ : GroupAlgebraCompletion ℂ
              (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
            GradedCompletion (envelopingPart ℂ n),
          (∀ m, ∃ l, ∀ x ∈ GroupAlgebraCompletion.filtration ℂ _ l,
            φ x ∈ GradedCompletion.degreeGE (envelopingPart ℂ n) m) →
          (∀ g, φ (GroupAlgebraCompletion.of ℂ _ (MonoidAlgebra.of ℂ _ g)) = ρ g) → φ = ρhat) ∧
        H.IsIso H' ρhat ∧
        (∀ m, (GroupAlgebraCompletion.filtration ℂ _ m).map ρhat.toLinearMap =
          GradedCompletion.degreeGE (envelopingPart ℂ n) m) ∧
        ∃ e : GroupAlgebraCompletion.malcevLie ℂ
              (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ ≃ₗ[ℂ]
            GradedCompletion.space (gradedPart ℂ n),
          FurtherTheory.IsFilteredLieIso (fun m => (GroupAlgebraCompletion.filtration ℂ _ m).comap
            (SMulMemClass.subtype (GroupAlgebraCompletion.malcevLie ℂ _))) (gradedPart ℂ n) e ∧
          ∀ x d, GradedCompletion.component (envelopingPart ℂ n) d (ρhat x.1) =
            UniversalEnvelopingAlgebra.ι ℂ ((e x).1 d) :=
  sorry

end KZ
