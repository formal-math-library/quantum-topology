/-
The members of the list of subfactor standard invariants of index between four and five: proof.
-/
import Canon.FurtherTheorems.IndexFourFive.Statements
import Canon.Subfactor.SmallIndex.Proofs.GHJ3311NotSelfDual
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Ten

/-!
# The standard invariants of index strictly between four and five, by name

The list of ten standard invariants from the classification of the index range `(4, 5)`, with its
members named and the fact that the 3311 invariant is not self-dual.

* `FurtherTheorems.IndexFourFive.exists_ten_standardInvariants_proved`
-/

open scoped ENNReal
open Subfactor

namespace FurtherTheorems.IndexFourFive

universe u

/-- **The ten standard invariants of index strictly between four and five.** They are those of the
3311 subfactor of Goodman, de la Harpe and Jones and its dual, which differ although both graphs
are 3311, of Izumi's self-dual 2221 subfactor and its complex conjugate, and of the Haagerup, the
extended Haagerup and the Asaeda–Haagerup subfactor with their duals.

Route: the classification with its models, that is the completeness of the list and the
constructions and uniqueness results that the source collects, is
`Subfactor.ten_standardInvariants_index_between_four_five_proved`, whose ten subfactors are taken
in another order; that the 3311 invariant is not self-dual, which the source quotes from
Kawahigashi, is `SmallIndexSubfactors.not_haveDual_of_isPrincipalGraph_ghj3311`. No departure. -/
theorem exists_ten_standardInvariants_proved :
    ∃ (H : Fin 10 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, IsExtremal (N k) (M k) ∧ 4 < VonNeumannAlgebra.jonesIndex (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) < 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), IsExtremal P Q → 4 < VonNeumannAlgebra.jonesIndex P Q →
        VonNeumannAlgebra.jonesIndex P Q < 5 →
        (IsTemperleyLiebJones P Q ∧
            VonNeumannAlgebra.IsPrincipalGraph P Q PointedGraph.dynkinAInfty) ∨
          ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      (VonNeumannAlgebra.jonesIndex (N 0) (M 0) = ENNReal.ofReal (3 + √3) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 0) (M 0) PointedGraph.ghj3311 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 0) (M 0) PointedGraph.ghj3311 ∧
        ¬ HaveDualStandardInvariants (N 0) (M 0) (N 0) (M 0) ∧
        HaveDualStandardInvariants (N 0) (M 0) (N 1) (M 1)) ∧
      (VonNeumannAlgebra.jonesIndex (N 2) (M 2) = ENNReal.ofReal ((5 + √21) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 2) (M 2) PointedGraph.izumi2221 ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 2) (M 2) PointedGraph.izumi2221 ∧
        HaveDualStandardInvariants (N 2) (M 2) (N 2) (M 2) ∧
        ∃ θ : (M 2).toStarSubalgebra ≃+* (M 3).toStarSubalgebra,
          IsComplexConjugateVia (N 2) (M 2) (N 3) (M 3) θ) ∧
      (VonNeumannAlgebra.jonesIndex (N 4) (M 4) = ENNReal.ofReal ((5 + √13) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 4) (M 4) PointedGraph.haagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 4) (M 4) PointedGraph.haagerupDual ∧
        HaveDualStandardInvariants (N 4) (M 4) (N 5) (M 5)) ∧
      (VonNeumannAlgebra.jonesIndex (N 6) (M 6) = ENNReal.ofReal (8 / 3 + 2 / 3 *
          (((13 / 2 : ℂ) * (-5 - 3 * Complex.I * (√3 : ℝ))) ^ (1 / 3 : ℂ)).re) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 6) (M 6) PointedGraph.extendedHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 6) (M 6) PointedGraph.extendedHaagerupDual ∧
        HaveDualStandardInvariants (N 6) (M 6) (N 7) (M 7)) ∧
      VonNeumannAlgebra.jonesIndex (N 8) (M 8) = ENNReal.ofReal ((5 + √17) / 2) ∧
        VonNeumannAlgebra.IsPrincipalGraph (N 8) (M 8) PointedGraph.asaedaHaagerup ∧
        VonNeumannAlgebra.IsDualPrincipalGraph (N 8) (M 8) PointedGraph.asaedaHaagerupDual ∧
        HaveDualStandardInvariants (N 8) (M 8) (N 9) (M 9) := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hT, hne, hall, hH, hE, hA, hG, hI⟩ :=
    ten_standardInvariants_index_between_four_five_proved.{u}
  exact ⟨fun k => H (k + 6), fun k => i₁ (k + 6), fun k => i₂ (k + 6), fun k => i₃ (k + 6),
    fun k => N (k + 6), fun k => M (k + 6), fun k => hT (k + 6),
    fun k l h => add_right_cancel (hne _ _ h),
    fun K _ _ _ P Q hP h4 h5 => (hall K P Q hP h4 h5).imp_right fun ⟨k, hk⟩ => by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 6 := ⟨k - 6, (sub_add_cancel k 6).symm⟩
      exact ⟨l, hk⟩,
    ⟨hG.1, hG.2.1, hG.2.2.1,
      SmallIndexSubfactors.not_haveDual_of_isPrincipalGraph_ghj3311 (hT 6).1 hG.1 hG.2.1, hG.2.2.2⟩,
    hI, hH, hE, hA⟩

end FurtherTheorems.IndexFourFive
