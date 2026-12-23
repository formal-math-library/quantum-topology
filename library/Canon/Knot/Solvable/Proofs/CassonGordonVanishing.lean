/-
Casson–Gordon invariants of knots in the (1.5)-solvable stratum vanish: the proof.
-/
import Canon.Knot.Solvable.Proofs.CassonGordon.Core
import Canon.Knot.Solvable.Proofs.CassonGordon.Reduction

/-!
# Casson–Gordon invariants of (1.5)-solvable knots vanish: proof

Theorem 9.11 of Cochran, Orr and Teichner, from a metaboliser made of the classes which die in
the branched cover of a slice filling.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology

noncomputable section

namespace Knot

/-- **Casson–Gordon invariants of `(1.5)`-solvable knots vanish** (Cochran, Orr and Teichner).

Route: after Theorem 9.11 of Cochran, Orr and Teichner.  The solution of a concordant knot gives a
filling of the sphere with a slice disc (`FarTopology.CG.exists_sliceFilling`) and branched covers
over it (`FarTopology.CG.exists_sliceBranched`); lifts of its Lagrangians make the kernel on the
torsion a metaboliser, as in the lemma of Casson and Gordon on linking forms
(`FarTopology.CG.isMetabolizer_ker_branchedFilling`); characters killing it extend over the piece,
where the paper follows Gilmer (`FarTopology.CG.exists_characterCocycle_completion`); the rank lemma
for covers of prime power order, for which the paper cites Letsche, is
`FarTopology.CG.exists_span_of_cyclic_tower`, and the lifted Lagrangian then makes the twisted form
of the piece silent (`FarTopology.CG.exists_isSilentPiece`).  Departures: the Witt class over `ℂ(t)`
is read on signatures at roots of unity (`FarTopology.CG.hasZeroCassonGordonTau_of_signature_eq`),
these are compared through finite cyclic covers glued to a cap of the zero surgery
(`FarTopology.CG.exists_signature_eq_of_fillings`), and the bounding pair is arbitrary. -/
theorem exists_isMetabolizer_hasZeroCassonGordonTau_proved
    (L : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : IsTameLink L) :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      OrientedLinkAmbientIsotopic K.toFun L) ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      OrientedLinkAmbientIsotopic K.toFun L →
      (∃ (J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (j k : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ i t, j (i, Circle.exp t) = J i t) ∧ (∀ i t, k (i, Circle.exp t) = K i t) ∧
          TopologicallyConcordant j k ∧ IsSolvable 3 J) →
      ∀ q : ℕ, IsPrimePow q →
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p →
        Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ∧
        ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
          Manifold3.IsLinkingPairing o l ∧ Function.Bijective l ∧
          ∃ P, AddMonoidHom.IsMetabolizer l P ∧
            ∀ s : ℕ, IsPrimePow s → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod s,
              (∀ x ∈ P, χ x.1 = 0) → HasZeroCassonGordonTau K o p χ :=
  FarTopology.CG.exists_isMetabolizer_hasZeroCassonGordonTau_of_signature_eq
    FarTopology.CG.exists_metabolizer_signature_eq L hL

end Knot
