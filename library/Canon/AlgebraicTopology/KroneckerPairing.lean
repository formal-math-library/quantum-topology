/-
The Kronecker pairing of singular cohomology and homology with coefficients in two modules.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularHomology.CoefficientChain
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Kronecker pairing `H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ`

A singular cochain with values in a module `π` is evaluated on a singular chain with
coefficients in a module `ρ`, with value in `π ⊗ ρ`.  A cocycle vanishes on boundaries and a
coboundary vanishes on cycles, so the evaluation descends to cohomology and homology.

## Main definitions

* `AlgebraicTopology.singularChainPairing k X π ρ p`: the evaluation of `p`-cochains on
  `p`-chains, bilinear over the commutative ring `k`.
* `AlgebraicTopology.singularCohomologyB.kroneckerPairing k X π ρ p`: the Kronecker pairing
  `H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ`.

Cohomology is `AlgebraicTopology.singularCohomologyB`, homology is Mathlib's
`AlgebraicTopology.singularHomologyFunctor` at the coefficient module `ρ`, placed in the universe
of `X`.
-/

universe u v w t

open CategoryTheory Simplicial Opposite TensorProduct

namespace AlgebraicTopology

variable (k : Type w) [CommRing k] (X : Type u) [TopologicalSpace X]
  (π : Type v) [AddCommGroup π] [Module k π]
  (ρ : Type t) [AddCommGroup ρ] [Module k ρ] (p : ℕ)

/-- The evaluation of singular `p`-cochains of `X` with values in a `k`-module `π` on singular
`p`-chains of `X` with coefficients in a `k`-module `ρ`, as a `k`-bilinear map with values in
`π ⊗ ρ`: the cochain `f` and the chain `∑ rᵢ σᵢ`, a finitely supported function on the singular
simplices with values in `ρ` (lifted to the universe of `X`), go to `∑ f(σᵢ) ⊗ rᵢ`. -/
noncomputable def singularChainPairing :
    singularCochain X π p →ₗ[k]
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X p →ₗ[k] π ⊗[k] ρ) :=
  (LinearMap.lcomp k (π ⊗[k] ρ)
    (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p).toLinearMap).comp
    ((Finsupp.lsum k).toLinearMap.comp
      (((TensorProduct.mk k π ρ).compl₂ ULift.moduleEquiv.toLinearMap).compLeft _))

variable {X π p}

/-- The evaluation of a cochain `f` on the chain `r σ` is `f(σ) ⊗ r`. -/
theorem singularChainPairing_singularCoeffChain (f : singularCochain X π p)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ULift.{u} ρ) :
    singularChainPairing k X π ρ p f (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ r) =
      f σ ⊗ₜ[k] r.down := by
  change Finsupp.lsum k
      (fun σ => (TensorProduct.mk k π ρ).compl₂ ULift.moduleEquiv.toLinearMap (f σ))
    (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p
      (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ r)) = _
  rw [singularCoeffChainEquivFinsupp_singularCoeffChain]
  simp

/-- Evaluating a cochain on the boundary of a chain is evaluating its coboundary on the
chain. -/
theorem singularChainPairing_d (f : singularCochain X π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X (p + 1)) :
    singularChainPairing k X π ρ p f
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d (p + 1) p).hom c) =
      singularChainPairing k X π ρ (p + 1) (singularCoboundary k X π p f) c := by
  have key : (singularChainPairing k X π ρ p f).comp
        ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d (p + 1) p).hom =
      singularChainPairing k X π ρ (p + 1) (singularCoboundary k X π p f) := by
    refine singularCoeffChain_linearMap_ext.{u, w, t} k (ULift.{u} ρ) fun σ r => ?_
    rw [LinearMap.comp_apply, d_singularCoeffChain, map_sum,
      singularChainPairing_singularCoeffChain]
    simp only [map_zsmul, singularChainPairing_singularCoeffChain, singularCoboundary,
      LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul' _ _ _).symm
  exact congrArg (fun l => l c) key

/-- A cocycle vanishes on every cycle whose homology class is zero. -/
theorem singularChainPairing_iCycles_eq_zero (φ : singularCocyclesB k X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z = 0) :
    singularChainPairing k X π ρ p (φ : singularCochain X π p)
      (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z) = 0 := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero _ (p + 1) p
    (by simp) z hz
  have hb : ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
    (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).toCycles (p + 1) p).hom b) =
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d (p + 1) p).hom b := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
  rw [hb, singularChainPairing_d]
  have hφ : singularCoboundary k X π p (φ : singularCochain X π p) = 0 := φ.2
  rw [hφ, map_zero, LinearMap.zero_apply]

/-- A coboundary vanishes on every cycle. -/
theorem singularChainPairing_singularCoboundary_iCycles (ψ : singularCochain X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles (p + 1)) :
    singularChainPairing k X π ρ (p + 1) (singularCoboundary k X π p ψ)
      (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles (p + 1)).hom z) = 0 := by
  have h : ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
    (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d (p + 1) p).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles (p + 1)).hom z) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl
  rw [← singularChainPairing_d, h, map_zero]

variable (p)

/-- The evaluation of a singular cocycle with values in `π` on homology classes with
coefficients in `ρ`: the `k`-linear map on `H_p(X; ρ)` which sends the class of a cycle `z` to
the value of the cocycle on `z`. -/
noncomputable def singularCocycleClassPairing (φ : singularCocyclesB k X π p) :
    (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)) →ₗ[k] π ⊗[k] ρ :=
  ((LinearMap.ker ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom).liftQ
    ((singularChainPairing k X π ρ p (φ : singularCochain X π p)).comp
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom)
    (fun z hz => singularChainPairing_iCycles_eq_zero k ρ φ z hz)).comp
    (LinearMap.quotKerEquivOfSurjective _
      (HomologicalComplex.homologyπ_surjective_of_moduleCat
        (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) p)).symm.toLinearMap

variable {p}

/-- The evaluation of a cocycle on the homology class of a cycle is its value on the cycle. -/
theorem singularCocycleClassPairing_homologyπ (φ : singularCocyclesB k X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p) :
    singularCocycleClassPairing k ρ p φ
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
      singularChainPairing k X π ρ p (φ : singularCochain X π p)
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z) :=
  LinearMap.liftQ_comp_quotKerEquivOfSurjective_symm_apply _ _ _ _ z

variable (p)

/-- The evaluation of singular cocycles on homology classes, as a `k`-linear map in the
cocycle. -/
noncomputable def singularCocyclePairing :
    singularCocyclesB k X π p →ₗ[k]
      ((((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj (ModuleCat.of k (ULift.{u} ρ))).obj
        (TopCat.of X)) →ₗ[k] π ⊗[k] ρ) where
  toFun := singularCocycleClassPairing k ρ p
  map_add' φ ψ := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) p h
    rw [LinearMap.add_apply, ← hz, singularCocycleClassPairing_homologyπ,
      singularCocycleClassPairing_homologyπ, singularCocycleClassPairing_homologyπ,
      Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' a φ := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
      (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) p h
    rw [LinearMap.smul_apply, RingHom.id_apply, ← hz, singularCocycleClassPairing_homologyπ,
      singularCocycleClassPairing_homologyπ, Submodule.coe_smul, map_smul, LinearMap.smul_apply]

/-- Coboundaries evaluate to zero on all homology classes. -/
theorem singularCoboundaries_le_ker_singularCocyclePairing :
    (singularCoboundariesB k X π p).submoduleOf (singularCocyclesB k X π p) ≤
      LinearMap.ker (singularCocyclePairing (X := X) (π := π) k ρ p) := by
  rintro ⟨φ, hφ⟩ hb
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, hz⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)) p h
  rw [← hz]
  change singularCocycleClassPairing k ρ p ⟨φ, hφ⟩ _ = 0
  rw [singularCocycleClassPairing_homologyπ]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] at hb
  cases p with
  | zero =>
    simp only [singularCoboundariesB, Submodule.mem_bot] at hb
    subst hb
    rw [map_zero, LinearMap.zero_apply]
  | succ m =>
    simp only [singularCoboundariesB, LinearMap.mem_range] at hb
    obtain ⟨ψ, rfl⟩ := hb
    exact singularChainPairing_singularCoboundary_iCycles k ρ ψ z

/-- The **Kronecker pairing** `H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ`, `[f] ⊗ [c] ↦ f(c)`: evaluation of
singular cohomology classes with coefficients in `π` on singular homology classes with
coefficients in `ρ`.  For a cocycle `f` and a cycle `c = ∑ rᵢ σᵢ` it takes the value
`∑ f(σᵢ) ⊗ rᵢ`.  Here `π`, `ρ` are modules over a commutative ring `k` and the tensor products are
over `k`; `k = ℤ` is the case of abelian groups.  For `k = π = ρ = R` its composite with the
multiplication `LinearMap.mul' R R` is the pairing `⟨α, x⟩` with values in `R`, whose adjoint is
`singularCohomologyB.kronecker R X R p`.

See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 74.6 (1); May, A Concise Course in
Algebraic Topology
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.27.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Lemma 74.6 (1); May, A Concise Course in
Algebraic Topology
Convention: modules over a commutative ring k with tensor products over k (k = ℤ: abelian groups); homology is Mathlib's singularHomologyFunctor at ρ placed in the universe of X, that is at ULift ρ. -/
noncomputable def singularCohomologyB.kroneckerPairing (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) :
    singularCohomologyB k X π p ⊗[k]
        (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) →ₗ[k] π ⊗[k] ρ :=
  TensorProduct.lift
    (Submodule.liftQ _ (singularCocyclePairing k ρ p)
      (singularCoboundaries_le_ker_singularCocyclePairing k ρ p))

end AlgebraicTopology
