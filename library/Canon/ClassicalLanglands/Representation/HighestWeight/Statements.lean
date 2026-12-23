/-
Representations of connected reductive groups in characteristic zero.
-/
import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.ClassicalLanglands.Representation.Regular
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.TensorCat.Basic

/-!
# Representations of reductive groups

Semisimplicity, the classification of the irreducible representations by their highest weights and
the decomposition of the regular representation of `G × G`.
-/

universe u

open CategoryTheory HopfAlgebra

/-- Let `G = Spec H` be a connected reductive group over an algebraically closed field of
characteristic zero, in any universe, and `P` a Borel subgroup `B` with a maximal torus `T` and its
unipotent radical. Every representation is a finite direct sum of irreducible ones. An irreducible
one has exactly one `B`-stable line, `T` acts on it by one character, which is dominant, and this
character gives a bijection from isomorphism classes of irreducible representations to dominant
characters. If `V μ` is irreducible of highest weight `μ` for every dominant `μ`, the matrix
coefficients are an isomorphism from the sum of the `(V μ)^∨ ⊗ V μ` to the functions on `G`, as
representations of `G × G`.

Catalogue: qt-thm-w-gl-representations-of-reductive-groups
First proved or stated (we believe): Cartan (1913), Les groupes projectifs qui ne laissent invariante aucune multiplicité plane; Weyl (1925–26), Theorie der Darstellung kontinuierlicher halb-einfacher Gruppen. -/
theorem representationsOfReductiveGroups (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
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
        IsIso (FDComod.matrixCoefficientSum V)) := sorry
