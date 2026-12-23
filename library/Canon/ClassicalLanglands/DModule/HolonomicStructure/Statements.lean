import Canon.ClassicalLanglands.DModule.ExceptionalDirectImage
import Canon.ClassicalLanglands.DModule.ExtensionMap
import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.ClassicalLanglands.DModule.IntegrableConnection
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.KrullDimension

/-!
# The structure of holonomic D-modules

Bernstein's inequality, the Serre subcategory of holonomic modules, their finite length, and the
classification of the simple ones as images of `j_! L → j_* L`.
-/

universe w u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory

/-- Let `Y` be a smooth separated scheme of finite type and of pure dimension `n` over an
algebraically closed field `k` of characteristic zero.

* Every irreducible component of the characteristic variety of a nonzero coherent `D_Y`-module
  has dimension at least `n`.
* Zero modules are holonomic, and in a short exact sequence of coherent modules the middle term
  is holonomic if and only if the outer ones are.
* Every holonomic module has finite length.
* For an affine immersion `j : Z ⟶ Y` of a smooth connected scheme and a simple integrable
  connection `L` on `Z`, both `j_! L` and `j_* L` are concentrated in degree zero, a map between
  them extending an isomorphism on `Z` exists and is unique up to an automorphism of `j_* L`, and
  its image is simple.
* Every simple holonomic module is isomorphic to such an image.

Catalogue: qt-thm-w-gl-holonomic-d-modules
First proved or stated (we believe): Bernstein (1972), The analytic continuation of generalized functions with respect to a parameter; Bernstein (c. 1983), Algebraic theory of D-modules (lecture notes).
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities (lecture notes, Math 732, Winter 2023), Theorem 3.38;
Propositions 6.33, 6.37, 6.72; Theorems 6.79, 6.83; Schnell, Algebraic D-modules
Convention: the natural map `j_! L → j_* L` is given as the map, unique up to automorphism, that is an isomorphism off the boundary of `Z`; `j_! L` and `j_* L` as modules are the zeroth cohomology. -/
theorem holonomic_structure {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (n : ℕ) (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]
    [SmoothOfRelativeDimension n Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] :
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsCoherentDModule M → ¬ IsZero M →
      ∀ C ∈ irreducibleComponents (characteristicVariety M),
        (n : WithBot ℕ∞) ≤ topologicalKrullDim C) ∧
    ((∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsZero M → IsHolonomicDModule M) ∧
      ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)), S.ShortExact →
        IsCoherentDModule S.X₁ → IsCoherentDModule S.X₂ → IsCoherentDModule S.X₃ →
          (IsHolonomicDModule S.X₂ ↔ IsHolonomicDModule S.X₁ ∧ IsHolonomicDModule S.X₃)) ∧
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsHolonomicDModule M →
      HasFiniteLengthDModule M) ∧
    (∀ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ Y) [Smooth Z.hom] [ConnectedSpace Z.left]
      [IsImmersion j.left] [IsAffineHom j.left]
      (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
      IsIntegrableConnection L → IsSimpleDModule L →
        let P := (exceptionalDirectImage j).obj ((singleFunctor _ 0).obj L)
        let Q := (directImage j).obj ((singleFunctor _ 0).obj L)
        (∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj P) ∧
          IsZero ((homologyFunctor _ i).obj Q)) ∧
        ∃ φ : (homologyFunctor _ 0).obj P ⟶ (homologyFunctor _ 0).obj Q,
          IsExtensionMap j φ ∧ IsSimpleDModule (Limits.image φ) ∧
          ∀ ψ : (homologyFunctor _ 0).obj P ⟶ (homologyFunctor _ 0).obj Q,
            IsExtensionMap j ψ →
              ∃ e : (homologyFunctor _ 0).obj Q ≅ (homologyFunctor _ 0).obj Q, φ ≫ e.hom = ψ) ∧
    ∀ S : SheafOfModules.{u} (differentialOperatorSheaf Y),
      IsHolonomicDModule S → IsSimpleDModule S →
        ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : Smooth Z.hom) (j : Z ⟶ Y)
          (L : SheafOfModules.{u} (differentialOperatorSheaf Z))
          (φ : (homologyFunctor _ 0).obj
              ((exceptionalDirectImage j).obj ((singleFunctor _ 0).obj L)) ⟶
            (homologyFunctor _ 0).obj ((directImage j).obj ((singleFunctor _ 0).obj L))),
          ConnectedSpace Z.left ∧ IsImmersion j.left ∧ IsAffineHom j.left ∧
          IsIntegrableConnection L ∧ IsSimpleDModule L ∧ IsExtensionMap j φ ∧
          Nonempty (S ≅ Limits.image φ) := sorry

end ClassicalLanglands
