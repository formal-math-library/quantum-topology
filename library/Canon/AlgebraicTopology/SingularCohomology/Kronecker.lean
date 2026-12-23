/-
The Kronecker pairing between singular cohomology and singular homology.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularHomology.ChainModule

/-!
# The Kronecker pairing

A singular cochain with coefficients in an `R`-module `A` is evaluated on singular chains with
coefficients in `R`.  A cocycle vanishes on boundaries and a coboundary vanishes on cycles, so
the evaluation descends to a pairing between cohomology and homology.

## Main definitions

* `AlgebraicTopology.singularChainEval R n`: the evaluation of `n`-cochains on `n`-chains, an
  `R`-bilinear map.
* `AlgebraicTopology.singularCohomologyB.kronecker R X A n`: the Kronecker pairing
  `H^n(X; A) → Hom_R (H_n(X; R), A)`.

Homology is Mathlib's `AlgebraicTopology.singularHomologyFunctor`, with the coefficient module
`R` placed in the universe of `X`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] (n : ℕ)

/-- The evaluation of singular cochains of `X` with coefficients in an `R`-module `A` on
singular chains of `X` with coefficients in `R`, as an `R`-bilinear map: the cochain `φ` gives
the `R`-linear map on chains which sends the chain `1 · σ` of a singular simplex `σ` to
`φ σ`. -/
noncomputable def singularChainEval :
    singularCochain X A n →ₗ[R]
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n) →ₗ[R] A) :=
  (LinearMap.lcomp R A (singularChainLinearEquivFinsupp R X n).toLinearMap).comp
    (Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)).toLinearMap

variable {n}

/-- Evaluating a cochain on the boundary of a chain is evaluating its coboundary on the
chain. -/
theorem singularChainEval_d (φ : singularCochain X A n)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)) :
    singularChainEval R n φ
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c) =
      singularChainEval R (n + 1) (singularCoboundary R X A n φ) c := by
  have h : Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) φ
        (singularChainLinearEquivFinsupp R X n
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c)) =
      Finsupp.llift A R R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
        (singularCoboundary R X A n φ) (singularChainLinearEquivFinsupp R X (n + 1) c) :=
    llift_singularChainLinearEquivFinsupp_d R φ c
  simp [singularChainEval, h]

/-- A cocycle vanishes on every cycle whose homology class is zero. -/
theorem singularChainEval_iCycles_eq_zero (φ : singularCocyclesB R X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z = 0) :
    singularChainEval R n (φ : singularCochain X A n)
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) = 0 := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero _ (n + 1) n
    (by simp) z hz
  have hb : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).toCycles (n + 1) n).hom b) =
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom b := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
  rw [hb, singularChainEval_d]
  have hφ : singularCoboundary R X A n (φ : singularCochain X A n) = 0 := φ.2
  rw [hφ, map_zero, LinearMap.zero_apply]

/-- A coboundary vanishes on every cycle. -/
theorem singularChainEval_singularCoboundary_iCycles (ψ : singularCochain X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles (n + 1)) :
    singularChainEval R (n + 1) (singularCoboundary R X A n ψ)
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles (n + 1)).hom z) = 0 := by
  have h : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles (n + 1)).hom z) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl
  rw [← singularChainEval_d, h, map_zero]

variable (n)

/-- The evaluation of a singular cocycle on homology classes: the `R`-linear map on
`H_n(X; R)` which sends the class of a cycle `z` to the value of the cocycle on `z`. -/
noncomputable def singularCocycleEval (φ : singularCocyclesB R X A n) :
    (((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) →ₗ[R] A :=
  ((LinearMap.ker ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom).liftQ
    ((singularChainEval R n (φ : singularCochain X A n)).comp
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom)
    (fun z hz => singularChainEval_iCycles_eq_zero R φ z hz)).comp
    (LinearMap.quotKerEquivOfSurjective _
      (HomologicalComplex.homologyπ_surjective_of_moduleCat
        (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) n)).symm.toLinearMap

variable {n}

/-- The evaluation of a cocycle on the homology class of a cycle is its value on the cycle. -/
theorem singularCocycleEval_homologyπ (φ : singularCocyclesB R X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    singularCocycleEval R n φ
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      singularChainEval R n (φ : singularCochain X A n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) := by
  exact LinearMap.liftQ_comp_quotKerEquivOfSurjective_symm_apply _ _ _ _ z

variable (n)

/-- The evaluation of singular cocycles on homology classes, as an `R`-linear map in the
cocycle. -/
noncomputable def singularCocycleKronecker :
    singularCocyclesB R X A n →ₗ[R]
      ((((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) →ₗ[R] A) where
  toFun := singularCocycleEval R n
  map_add' φ ψ := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) n h
    rw [LinearMap.add_apply, ← hz, singularCocycleEval_homologyπ, singularCocycleEval_homologyπ,
      singularCocycleEval_homologyπ, Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' r φ := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) n h
    rw [LinearMap.smul_apply, RingHom.id_apply, ← hz, singularCocycleEval_homologyπ,
      singularCocycleEval_homologyπ, Submodule.coe_smul, map_smul, LinearMap.smul_apply]

/-- Coboundaries evaluate to zero on all homology classes. -/
theorem singularCoboundaries_le_ker_singularCocycleKronecker :
    (singularCoboundariesB R X A n).submoduleOf (singularCocyclesB R X A n) ≤
      LinearMap.ker (singularCocycleKronecker (X := X) (A := A) R n) := by
  rintro ⟨φ, hφ⟩ hb
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) n h
  rw [← hz]
  change singularCocycleEval R n ⟨φ, hφ⟩ _ = 0
  rw [singularCocycleEval_homologyπ]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hb
  cases n with
  | zero =>
    simp only [singularCoboundariesB, Submodule.mem_bot] at hb
    subst hb
    rw [map_zero, LinearMap.zero_apply]
  | succ m =>
    simp only [singularCoboundariesB, LinearMap.mem_range] at hb
    obtain ⟨ψ, rfl⟩ := hb
    exact singularChainEval_singularCoboundary_iCycles R ψ z

/-- The adjoint `H^n(X; A) → Hom_R (H_n(X; R), A)` of the **Kronecker pairing** of singular
cohomology with coefficients in an `R`-module `A` against singular homology of `X` over `R`:
the class of a cocycle `φ` goes to the `R`-linear map which sends the class of a cycle `α` to
`φ(α)`, the value of `φ` on the chain `α`, where a cochain is evaluated on a chain `∑ rᵢ σᵢ` as
`∑ rᵢ • φ(σᵢ)`.  It is the comparison map of the universal coefficient theorem.  Homology is
Mathlib's singular homology, with the coefficient module `R` placed in the universe of `X`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.56.
See more: Miller, Lectures on Algebraic Topology, Lecture 27, before Theorem 27.1
Convention: the chain complex of the passage is the singular complex of X over R, whose homology is Mathlib's singularHomologyFunctor at the coefficient module R, lifted to the universe of X. -/
noncomputable def singularCohomologyB.kronecker (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) :
    singularCohomologyB R X A n →ₗ[R]
      ((((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) →ₗ[R] A) :=
  Submodule.liftQ _ (singularCocycleKronecker R n)
    (singularCoboundaries_le_ker_singularCocycleKronecker R n)

end AlgebraicTopology
