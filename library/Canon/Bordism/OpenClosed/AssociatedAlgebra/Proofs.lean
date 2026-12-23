/-
Proofs of the Cardy condition and of reconstruction.
-/
import Canon.Bordism.OpenClosed.AssociatedAlgebra.Statements
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.Reconstruction
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# The Cardy condition and reconstruction

The generators of `2Cob^ext` form a knowledgeable Frobenius object on which it is free.  Hence
their images satisfy the Cardy condition, and every knowledgeable Frobenius algebra comes from a
theory which it determines.

## Main results

* `OpenClosedTQFT.cardy_condition_proved`, `OpenClosedTQFT.reconstruction_proved`.
-/

open CategoryTheory Module

universe u

noncomputable section

namespace OpenClosedTQFT

open OpenClosedWord

/-- The generators of `2Cob^ext` generate the two letters. -/
theorem isGeneratedBy_planarGenerators : IsGeneratedBy planarGenerators.knowledgeable rfl rfl :=
  planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl

/-- The open-to-closed map of the generating object is the zipper read backwards. -/
theorem ιStar_planarGenerators :
    eqToHom (rfl : planarGenerators.knowledgeable.A = interval).symm ≫
        planarGenerators.knowledgeable.ιStar ≫
          eqToHom (rfl : planarGenerators.knowledgeable.C = circle) = cozipperHom := by
  simp
  rfl

/-- The Cardy condition holds in every theory.

Route: the equality of the two cobordisms of Moore–Segal's Figure 12, Lauda–Pfeiffer's Cardy
relation in Proposition 3.10, is a field of `OpenClosedWord.PlanarGenerators.knowledgeable`;
`OpenClosedTQFT.IsGeneratedBy.cardy` reads it in dual bases. The dual pairings of Figure 5 are
`OpenClosedTQFT.IsDataIso.closed_nondegenerate` and
`OpenClosedTQFT.IsDataIso.open_nondegenerate`, and the adjoint map is
`OpenClosedTQFT.IsDataIso.eq_adjoint`. Departure: the cobordisms are compared by their data
(`OpenClosedWord.eq_of_hasData`) instead of by pictures. -/
theorem cardy_condition_proved (k : Type u) [Field k] (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    (FiniteDimensional k (Z.obj circle) ∧ FiniteDimensional k (Z.obj interval) ∧
      (∀ c c', Z.closedMul c c' = Z.closedMul c' c) ∧
      (∀ c, (∀ c', Z.closedCounit (Z.closedMul c c') = 0) → c = 0) ∧
      (∀ a, (∀ a', Z.openCounit (Z.openMul a a') = 0) → a = 0) ∧
      ∀ a a', Z.openCounit (Z.openMul a a') = Z.openCounit (Z.openMul a' a)) ∧
    (∃! g : Z.obj interval →ₗ[k] Z.obj circle,
      ∀ a c, Z.closedCounit (Z.closedMul (g a) c) =
        Z.openCounit (Z.openMul a (Z.closedToOpen c))) ∧
    ∀ g : Z.obj interval →ₗ[k] Z.obj circle,
      (∀ a c, Z.closedCounit (Z.closedMul (g a) c) =
        Z.openCounit (Z.openMul a (Z.closedToOpen c))) →
      ∀ (n : ℕ) (e : Basis (Fin n) k (Z.obj interval)),
        ∃ e' : Basis (Fin n) k (Z.obj interval),
          (∀ i j, Z.openCounit (Z.openMul (e' i) (e j)) = if i = j then 1 else 0) ∧
            ∀ a, Z.closedToOpen (g a) = ∑ j, Z.openMul (Z.openMul (e j) a) (e' j) :=
  isGeneratedBy_planarGenerators.cardy Z

/-- A theory is determined by, and exists for, every knowledgeable Frobenius algebra.

Route: Moore–Segal's sewing theorem (Theorem 1), proved in their Appendix A by Morse functions, is
here deduced from `OpenClosedWord.PlanarGenerators.isFree`, Lauda–Pfeiffer's Theorem 4.2, by
`OpenClosedTQFT.exists_hasAssociatedAlgebra_of_isFree` and
`OpenClosedTQFT.nonempty_iso_of_hasAssociatedAlgebra`; that is the departure. -/
theorem reconstruction_proved (k : Type u) [Field k] :
    (∀ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
        ∃ K : OpenClosed.KnowledgeableAlgebra.{u, u} k,
          HasAssociatedAlgebra Z K) ∧
      ∀ K : OpenClosed.KnowledgeableAlgebra.{u, u} k,
        (∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
          HasAssociatedAlgebra Z K) ∧
          ∀ Z Z' : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k),
            HasAssociatedAlgebra Z K →
              HasAssociatedAlgebra Z' K → Nonempty (Z ≅ Z') :=
  ⟨exists_hasAssociatedAlgebra isGeneratedBy_planarGenerators ιStar_planarGenerators, fun K =>
    ⟨exists_hasAssociatedAlgebra_of_isFree isGeneratedBy_planarGenerators
        ιStar_planarGenerators planarGenerators.isFree K,
      fun _ _ => nonempty_iso_of_hasAssociatedAlgebra isGeneratedBy_planarGenerators
        planarGenerators.isFree⟩⟩

end OpenClosedTQFT
