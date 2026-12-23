/-
The representations of connected reductive groups in characteristic zero: proof.
-/
import Canon.ClassicalLanglands.Representation.HighestWeight.Statements
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.Representation.Classification

/-!
# Representations of reductive groups: proof

The maximal torus of the Borel pair is its own centraliser on the Lie algebra, so it has a root
decomposition, and a root decomposition gives the classification by highest weights.
-/

universe u

open CategoryTheory HopfAlgebra

/-- Complete reducibility, the classification by highest weights and the decomposition of the
functions for a connected reductive group in characteristic zero.

Route: the classical theorem (Jantzen II.2, the structure of `(G, T)` as in Springer, Weyl's
theorem), proved through the Lie algebra. Complete reducibility:
`HopfAlgebra.IsReductive.isActSemisimple` (Weyl's theorem for the derived algebra, semisimple action
of the centre). Structure of `(G, T)`:
`HopfAlgebra.IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero` (`Lie T` is its centraliser),
`HopfAlgebra.IsReductive.exists_rootDecomposition` (root datum),
`HopfAlgebra.RootDecomposition.exists_triangularFrame_borelLie` (`Lie B` from `T` and the raising
vectors). Stable lines are the singular lines (`HopfAlgebra.TriangularFrame.isStableLine_iff`),
unique in an irreducible representation (`RootPairing.Base.WeightRep.IsSimple.exists_smul_eq`) and
of dominant weight (`RootPairing.Base.WeightRep.IsSingular.coroot'_nonneg`); the weight determines
the representation (`HopfAlgebra.TriangularFrame.nonempty_iso_of_isSingular`). Decomposition of the
functions: `HopfAlgebra.IsReductive.bijective_coeffTensor_directSum` (Peter–Weyl for comodules,
every function being a matrix coefficient). Departures: Jantzen argues with the group, by the dense
big cell and the representations induced from `B`; here the raising and lowering vectors of the Lie
algebra take their place, which characteristic zero allows. Existence
(`HopfAlgebra.TriangularFrame.exists_simple_of_dominant`) uses neither `G/B` with its line bundles
nor an integration of highest weight modules of the Lie algebra; instead the weights of singular
vectors in all representations are closed under addition, their differences are all characters since
every function is a matrix coefficient, and a dominant `t - s` is the weight of a singular vector
among the linear maps between representations of weights `s` and `t`, found by means of the
finite-dimensional highest weight module of the Lie algebra
(`RootPairing.Base.WeightRep.exists_shiftHom`). -/
theorem representationsOfReductiveGroups_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H X : Type u) [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : BorelTorus k H X) :
    TensorCat.IsSemisimple (FDComod k H) ∧
    (∀ V : FDComod k H, Simple V →
      (∃! L : Submodule k V, FDComod.IsStableLine P.borel L) ∧
      (∃! μ : X, P.IsHighestWeight V μ) ∧
      ∀ μ : X, P.IsHighestWeight V μ → P.IsDominantWeight μ) ∧
    (∀ V W : FDComod k H, Simple V → Simple W → ∀ μ ν : X,
      P.IsHighestWeight V μ → P.IsHighestWeight W ν → (Nonempty (V ≅ W) ↔ μ = ν)) ∧
    (∀ μ : X, P.IsDominantWeight μ → ∃ V : FDComod k H, Simple V ∧ P.IsHighestWeight V μ) ∧
    (∀ V : {μ : X // P.IsDominantWeight μ} → FDComod k H,
      (∀ μ, Simple (V μ) ∧ P.IsHighestWeight (V μ) μ.1) →
        IsIso (FDComod.matrixCoefficientSum V)) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  exact BorelTorus.representations_of_rootDecomposition F hH
