import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.LanglandsStatement.Satake.AdjointRepresentation
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Cohomology is a symmetric monoidal fibre functor

Cohomology on the Satake category with convolution is an exact faithful monoidal functor to vector
spaces, there is exactly one commutativity constraint that makes it symmetric monoidal for the
plain symmetry of vector spaces, and with it the category is neutral Tannakian.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace LanglandsStatement

/-- **Cohomology is a symmetric monoidal fibre functor.** Let `G = Spec H` be a connected
reductive group over an algebraically closed field `k` of characteristic zero with a Borel
subgroup and maximal torus `P`. The affine Grassmannian can be realised in lattice ambient
varieties by a family `ρ` that has the adjoint representation in some place `j`; for any such,
the direct images along the inclusions of the levels are exact and have fundamental classes, and
for every family `γ` of fundamental classes, with `H` the cohomology functor on the Satake
category and `c` the action of the Chern class of the `j`-th determinant line:

* the Satake category is abelian and every object is a finite sum of the objects `IC_l`, `l`
  dominant, each of which exists;
* `H` is exact and faithful, and its part of weight `l` is `F_l` in degree `⟨2ρ, l⟩`;
* there are a monoidal structure on the category given by convolution and a monoidal structure
  on `H` which adds degrees and weights and for which `c` is a derivation;
* with these, exactly one symmetry of the category makes `H` a symmetric monoidal functor to
  vector spaces with their plain symmetry, and it makes the category neutral Tannakian.

First proved or stated (we believe): Ginzburg (1995), Perverse sheaves on a loop group and Langlands' duality; Mirković, Vilonen (2007), Geometric Langlands duality and representations of algebraic groups over commutative rings.
See more: zhu-intro-affine-grassmannians p.63
Convention: Gr is a lattice model by any family with the adjoint representation, H and c go by any fundamental classes, both shown to exist; the convolution is a monoidal structure fixed by linearity and its values on the IC modules.
Catalogue: qt-thm-w-gl-satake-fibre-functor -/
theorem satake_fibre_functor {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) :
    (∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j) ∧
    ∀ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j →
    letI := fun n =>
      SheafOfModules.hasExt.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))
    ∃ (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))),
    (∀ n, ∃ (e : ℕ) (γ : Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) e),
      IsFundamentalClass γ) ∧
    ∀ (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
    ∃ (_ : HasFiniteProducts (ρ.SatakeCategory P)) (_ : HasKernels (ρ.SatakeCategory P))
      (_ : HasCokernels (ρ.SatakeCategory P)) (_ : IsNormalMonoCategory (ρ.SatakeCategory P))
      (_ : IsNormalEpiCategory (ρ.SatakeCategory P)),
    letI : Abelian (ρ.SatakeCategory P) := {}
    (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
    (∀ A, ρ.IsSumOfIntersectionCohomology P A) ∧
    (∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      ρ.IsSatakeModule P n A → ∀ l : X →+ ℤ,
        Function.Bijective ((ρ.weightFunctorToClosure P n l).app A).hom ∧
          Set.BijOn ((deRhamRestriction (ρ.latticeAmbient n k)
            (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom
            (ρ.weightSubspace P n l A) Set.univ) ∧
    (ρ.cohomology P γ).Faithful ∧ PreservesFiniteLimits (ρ.cohomology P γ) ∧
    PreservesFiniteColimits (ρ.cohomology P γ) ∧
    ∃ (M : MonoidalCategory (ρ.SatakeCategory P))
      (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (wt : (ρ.cohomology P γ).Grading (X →+ ℤ)),
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart P γ A l) ∧
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P), MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ∃ μ : (ρ.cohomology P γ).Monoidal,
        (ρ.cohomologyGrading P γ).IsMonoidal ∧ wt.IsMonoidal ∧
        (ρ.cohomology P γ).IsMonoidalDerivation (ρ.cohomologyCupMap P hc) ∧
        ∃ (S : SymmetricCategory (ρ.SatakeCategory P))
          (hS : ∀ A B : ρ.SatakeCategory P,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A),
          (∀ S' : SymmetricCategory (ρ.SatakeCategory P),
            (letI := S'; ∀ A B : ρ.SatakeCategory P,
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
                (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                  Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) → S' = S) ∧
          letI : (ρ.cohomology P γ).Braided := { μ with braided := hS }
          Functor.IsNeutralTannakian k (ρ.cohomology P γ) :=
  sorry

end LanglandsStatement

end
