import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.KroneckerPairing
import Canon.Lemmas.SingularCohomology.Torsion
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Tests for the Kronecker pairing

The evaluation of cochains on chains (its value on the chain of a simplex, a cocycle vanishes on
boundaries, a coboundary vanishes on cycles), the formula `⟨[φ], [z]⟩ = φ(z)` for the pairing,
written out in every degree as the sum `∑ r_σ • φ(σ)` over the simplices of the cycle `z`,
its values on the class of a point and on the class of a loop, the circle (pairing with the
class of the loop once around is an isomorphism `H^1(S¹; A) ≃ A`), degree `0` (the Kronecker map
is an isomorphism for every space), loops (the pairing is additive on concatenations and
vanishes on loops homotopic to a constant loop), the pairing for two coefficient modules
`H^n(X; A) ⊗ H_n(X; ρ) → A ⊗ ρ` giving this one back at `ρ = R` and being, for every `ρ`, this one
over an algebra that contains `ρ`, the naturality
`⟨f^* a, h⟩ = ⟨a, f_* h⟩`, coefficients in a field, where the pairing identifies cohomology
with the dual of homology, and integral coefficients, where it does not: torsion classes pair to
zero with everything, and the Kronecker map of the real projective plane is not injective in
degree `2`.
-/

namespace AlgebraicTopology

universe u v w t

open CategoryTheory Simplicial Opposite TensorProduct

section Evaluation

/-- Value: the evaluation of a cochain `φ` on the chain `1 · σ` of a singular simplex `σ` is the
value of `φ` at `σ`. -/
theorem singularChainEval_singularSimplexChain_eq (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (φ : singularCochain X A n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    singularChainEval R n φ (singularSimplexChain R σ) = φ σ :=
  singularChainEval_singularSimplexChain R φ σ

/-- Property: evaluating a cochain on the boundary of a chain is evaluating its coboundary on
the chain, so that the coboundary of cochains is dual to the boundary of chains. -/
theorem singularChainEval_boundary_eq (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (φ : singularCochain X A n)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)) :
    singularChainEval R n φ
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c) =
      singularChainEval R (n + 1) (singularCoboundary R X A n φ) c :=
  singularChainEval_d R φ c

/-- Property: a cocycle applied to a boundary is zero. -/
theorem singularChainEval_cocycle_boundary_eq_zero (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (φ : singularCocyclesB R X A n)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)) :
    singularChainEval R n (φ : singularCochain X A n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom c) = 0 :=
  singularChainEval_d_eq_zero R φ c

/-- Property: a coboundary applied to a cycle is zero. -/
theorem singularChainEval_coboundary_cycle_eq_zero (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (ψ : singularCochain X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles (n + 1)) :
    singularChainEval R (n + 1) (singularCoboundary R X A n ψ)
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles (n + 1)).hom z) = 0 :=
  singularChainEval_singularCoboundary_iCycles R ψ z

end Evaluation

section Pairing

/-- Value: the Kronecker pairing of the class of a cocycle `φ` with the homology class of a
cycle `z` is the value `φ(z)` of the cocycle on the cycle. -/
theorem singularCohomologyB.kronecker_mk_homologyπ_eq (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (φ : singularCocyclesB R X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    singularCohomologyB.kronecker R X A n (Submodule.Quotient.mk φ)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      singularChainEval R n (φ : singularCochain X A n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) :=
  singularCohomologyB.kronecker_mk_homologyπ R φ z

/-- Value: in every degree the Kronecker pairing of the class of a cocycle `φ` with the homology
class of a cycle `z = ∑ r_σ σ` is `∑ r_σ • φ(σ)`: the sum, over the singular simplices `σ`, of the
coefficient of `σ` in the cycle times the value of the cocycle on `σ`. -/
theorem singularCohomologyB.kronecker_mk_homologyπ_eq_sum (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (φ : singularCocyclesB R X A n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    singularCohomologyB.kronecker R X A n (Submodule.Quotient.mk φ)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      (singularChainLinearEquivFinsupp R X n
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z)).sum
        fun σ r => r • (φ : singularCochain X A n) σ := by
  rw [singularCohomologyB.kronecker_mk_homologyπ]
  rfl

/-- Example: the Kronecker pairing of the class of a `0`-cocycle `φ` with the class of a point
`x`, the homology class of the `0`-chain `1 · x`, is the value of `φ` at `x`. -/
theorem singularCohomologyB.kronecker_mk_point (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A]
    (φ : singularCocyclesB R X A 0) (x : X) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 0,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 0).hom z =
          singularSimplexChain R (SingularSimplex.vertexAt x) ∧
      singularCohomologyB.kronecker R X A 0 (Submodule.Quotient.mk φ)
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 0).hom z) =
        (φ : singularCochain X A 0) (SingularSimplex.vertexAt x) :=
  singularCohomologyB.kronecker_mk_vertexAt R φ x

/-- Example: the Kronecker pairing of the class of a `1`-cocycle `φ` with the class of a loop
`γ`, the homology class of the `1`-chain `1 · γ`, is the value of `φ` on the singular simplex of
`γ`. -/
theorem singularCohomologyB.kronecker_mk_loop (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A]
    (φ : singularCocyclesB R X A 1) (x : X) (γ : Path x x) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 1).hom z =
          singularSimplexChain R (SingularSimplex.ofPath γ) ∧
      singularCohomologyB.kronecker R X A 1 (Submodule.Quotient.mk φ)
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 1).hom z) =
        (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  singularCohomologyB.kronecker_mk_ofPath R φ γ

/-- Example: on the circle, the Kronecker pairing with the homology class of the loop that runs
once counterclockwise around the circle, the class of the `1`-chain of this loop, is a bijection
from `H^1(S¹; A)` onto `A`. -/
theorem singularCohomologyB.kronecker_circle_loop_bijective (R : Type w) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj
        (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
        (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).iCycles 1).hom z =
          singularSimplexChain R (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
      Function.Bijective fun a : singularCohomologyB R Circle A 1 =>
        singularCohomologyB.kronecker R Circle A 1 a
          (((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
            (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).homologyπ 1).hom z) := by
  obtain ⟨z, hz, h⟩ := singularCohomologyB.exists_kronecker_circle_loop R A
  exact ⟨z, hz, by
    rw [funext h]
    exact (singularCohomologyOneCircle R A).bijective⟩

/-- Link: the pairing `H^n(X; A) ⊗ H_n(X; ρ) → A ⊗ ρ` for two coefficient modules, at `ρ = R` and
followed by the scalar multiplication `A ⊗ R ≅ A`, is the Kronecker pairing
`H^n(X; A) → Hom_R(H_n(X; R), A)` in adjoint form. -/
theorem singularCohomologyB.kronecker_eq_rid_kroneckerPairing (R : Type w) [CommRing R]
    (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (a : singularCohomologyB R X A n)
    (h : ((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :
    TensorProduct.rid R A (singularCohomologyB.kroneckerPairing R X A R n (a ⊗ₜ[R] h)) =
      singularCohomologyB.kronecker R X A n a h := by
  rw [singularCohomologyB.kroneckerPairing_tmul_eq, TensorProduct.rid_tmul, one_smul]

/-- Property: the Kronecker pairing is natural, `⟨f^* a, h⟩ = ⟨a, f_* h⟩` for a continuous map
`f`, where `f^*` is the pull-back on cohomology and `f_*` the map induced on homology. -/
theorem singularCohomologyB.kronecker_map_eq (R : Type w) [CommRing R] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)
    (f : C(X, Y)) (a : singularCohomologyB R Y A n)
    (h : ((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :
    singularCohomologyB.kronecker R X A n (singularCohomologyB.map R A n f a) h =
      singularCohomologyB.kronecker R Y A n a
        ((((singularHomologyFunctor (ModuleCat.{max u w} R) n).obj
          (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)).hom h) :=
  singularCohomologyB.kronecker_map R f a h

/-- Property: with coefficients in a field `k` the Kronecker pairing is nondegenerate: it
identifies `H^n(X; A)` with the space of all linear maps `H_n(X; k) → A`. -/
theorem singularCohomologyB.kronecker_bijective_field (k : Type w) [Field k] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module k A] (n : ℕ) :
    Function.Bijective (singularCohomologyB.kronecker k X A n) :=
  singularCohomologyB.kronecker_bijective_of_field k X A n

/-- Value: in degree `0` the Kronecker map is an isomorphism for every space, every ring and
every module of coefficients: `H^0(X; A)` is the module of all `R`-linear maps
`H_0(X; R) → A`. -/
theorem singularCohomologyB.kronecker_zero_bijective (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] :
    Function.Bijective (singularCohomologyB.kronecker R X A 0) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hφ : (φ : singularCochain X A 0) = 0 := by
      funext v
      obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
      obtain ⟨z, -, h⟩ := singularCohomologyB.kronecker_mk_vertexAt R φ x
      rw [← h, ha]
      rfl
    have : φ = 0 := Subtype.ext hφ
    rw [this]
    rfl
  · intro f
    let K := ((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)
    have hinj : Function.Injective (K.iCycles 0).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have hsurj : Function.Surjective (K.iCycles 0).hom := fun c => exists_iCycles_zero_eq R c
    let e : K.cycles 0 ≃ₗ[R] K.X 0 := LinearEquiv.ofBijective (K.iCycles 0).hom ⟨hinj, hsurj⟩
    let L : K.X 0 →ₗ[R] A := f ∘ₗ (K.homologyπ 0).hom ∘ₗ e.symm.toLinearMap
    let φ : singularCochain X A 0 := (singularChainEvalEquiv R 0).symm L
    have hφL : singularChainEval R 0 φ = L := (singularChainEvalEquiv R 0).apply_symm_apply L
    have hcoc : singularCoboundary R X A 0 φ = 0 := by
      apply (singularChainEval_bijective R 1).1
      rw [map_zero]
      refine LinearMap.ext fun c => ?_
      rw [← singularChainEval_d, hφL, LinearMap.zero_apply]
      have h1 : e.symm ((K.d 1 0).hom c) = (K.toCycles 1 0).hom c := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        change _ = (K.iCycles 0).hom ((K.toCycles 1 0).hom c)
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
      change f ((K.homologyπ 0).hom (e.symm ((K.d 1 0).hom c))) = 0
      rw [h1, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.toCycles_comp_homologyπ]
      exact map_zero f
    refine ⟨Submodule.Quotient.mk ⟨φ, hcoc⟩, LinearMap.ext fun h => ?_⟩
    obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat K 0 h
    rw [singularCohomologyB.kronecker_mk_homologyπ]
    change singularChainEval R 0 φ ((K.iCycles 0).hom z) = _
    rw [hφL]
    change f ((K.homologyπ 0).hom (e.symm (e z))) = _
    rw [LinearEquiv.symm_apply_apply]

/-- Value: the Kronecker pairing of the class of a `1`-cocycle `φ` with the class of the
concatenation of two loops `γ₁`, `γ₂` is `φ(γ₁) + φ(γ₂)`, the sum of its pairings with the
classes of the two loops: a class of degree `1` is additive along loops, like the integral of a
closed `1`-form. -/
theorem singularCohomologyB.kronecker_mk_loop_trans (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (x : X)
    (γ₁ γ₂ : Path x x) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 1).hom z =
          singularSimplexChain R (SingularSimplex.ofPath (γ₁.trans γ₂)) ∧
      ∀ φ : singularCocyclesB R X A 1,
        singularCohomologyB.kronecker R X A 1 (Submodule.Quotient.mk φ)
            (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
              (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 1).hom z) =
          (φ : singularCochain X A 1) (SingularSimplex.ofPath γ₁) +
            (φ : singularCochain X A 1) (SingularSimplex.ofPath γ₂) := by
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R
    (singularSimplexChain R (SingularSimplex.ofPath (γ₁.trans γ₂)))
    (d_singularSimplexChain_ofPath R (γ₁.trans γ₂))
  refine ⟨z, hz, fun φ => ?_⟩
  have hφ : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A := by
    have h : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocyclesSubmodule R X A :=
      singularCocycles_one_eq R X A ▸ φ.2
    exact h
  rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain,
    SingularCochain.map_ofPath_trans hφ]

/-- Value: the Kronecker pairing of every class of degree `1` with the class of a loop that is
homotopic to a constant loop is zero. -/
theorem singularCohomologyB.kronecker_loop_eq_zero_of_homotopic_refl (R : Type w) [CommRing R]
    (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (x : X)
    (γ : Path x x) (hγ : γ.Homotopic (Path.refl x)) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles 1).hom z =
          singularSimplexChain R (SingularSimplex.ofPath γ) ∧
      ∀ a : singularCohomologyB R X A 1,
        singularCohomologyB.kronecker R X A 1 a
          (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ 1).hom z) = 0 := by
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero R
    (singularSimplexChain R (SingularSimplex.ofPath γ)) (d_singularSimplexChain_ofPath R γ)
  refine ⟨z, hz, fun a => ?_⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hφ : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocycles X A := by
    have h : (φ : singularCochain X A 1) ∈ SingularCochain.oneCocyclesSubmodule R X A :=
      singularCocycles_one_eq R X A ▸ φ.2
    exact h
  rw [singularCohomologyB.kronecker_mk_homologyπ, hz, singularChainEval_singularSimplexChain,
    SingularCochain.map_ofPath_eq_of_homotopic hφ hγ, SingularCochain.map_ofPath_refl hφ]

end Pairing

section TwoCoefficients

variable {k : Type w} [CommRing k] {X : Type u} [TopologicalSpace X] {π : Type v}
  [AddCommGroup π] [Module k π] {ρ : Type t} [AddCommGroup ρ] [Module k ρ] {p : ℕ}
  {S : Type (max w t)} [CommRing S] [Algebra k S] (j : ρ →ₗ[k] S)

/-- The chains with coefficients in `ρ` read as chains over a `k`-algebra `S`, along a linear map
`j` from `ρ` to `S`: the chain `∑ r_σ σ` goes to `∑ j(r_σ) σ`. -/
noncomputable def chainsAlong :
    (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X p →+
    (((singularChainComplexFunctor (ModuleCat.{max u w t} S)).obj
      (ModuleCat.of S (ULift.{u} S))).obj (TopCat.of X)).X p :=
  (singularChainLinearEquivFinsupp S X p).symm.toAddEquiv.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom (j.toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)).comp
      (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p).toAddEquiv.toAddMonoidHom)

/-- The chain `r σ` goes to `j(r) σ`. -/
theorem chainsAlong_singularCoeffChain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌)
    (r : ULift.{u} ρ) :
    chainsAlong j (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ r) =
      j r.down • singularSimplexChain S σ := by
  apply (singularChainLinearEquivFinsupp S X p).injective
  rw [map_smul, singularChainLinearEquivFinsupp_singularSimplexChain]
  change singularChainLinearEquivFinsupp S X p ((singularChainLinearEquivFinsupp S X p).symm
    (Finsupp.mapRange _ (map_zero _) (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p
    (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ r)))) = _
  rw [LinearEquiv.apply_symm_apply, singularCoeffChainEquivFinsupp_singularCoeffChain,
    Finsupp.mapRange_single, Finsupp.smul_single_one]
  rfl

/-- Chains read along `j` have the boundary of the chain, read along `j`. -/
theorem d_chainsAlong (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X (p + 1)) :
    ((((singularChainComplexFunctor (ModuleCat.{max u w t} S)).obj
      (ModuleCat.of S (ULift.{u} S))).obj (TopCat.of X)).d (p + 1) p).hom (chainsAlong j c) =
    chainsAlong j (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).d (p + 1) p).hom c) := by
  rw [eq_sum_singularCoeffChain.{u, w, t} k (ULift.{u} ρ) c]
  simp only [map_sum, chainsAlong_singularCoeffChain, map_smul, d_singularSimplexChain,
    d_singularCoeffChain, map_zsmul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The value of the cochain `1 ⊗ φ` on a chain `c` read along `j` is that of `φ` on `c`, an element
of `π ⊗ ρ`, taken to `S ⊗ π`. -/
theorem singularChainEval_chainsAlong (φ : singularCochain X π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).X p) :
    singularChainEval S p (fun σ => (1 : S) ⊗ₜ[k] φ σ) (chainsAlong j c) =
      j.rTensor π (TensorProduct.comm k π ρ (singularChainPairing k X π ρ p φ c)) := by
  rw [eq_sum_singularCoeffChain.{u, w, t} k (ULift.{u} ρ) c]
  simp only [map_sum, chainsAlong_singularCoeffChain, map_smul,
    singularChainEval_singularSimplexChain, singularChainPairing_singularCoeffChain,
    TensorProduct.comm_tmul, LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **Two coefficient modules.**  The pairing `H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ` for two modules `π` and
`ρ`, such as two abelian groups, is a case of the Kronecker pairing.  There are a commutative
algebra `S` and a linear map `j` from `ρ` to `S` for which `π ⊗ ρ` lies in `S ⊗ π`, and there the
pairing of a cocycle `φ` with a cycle `∑ r_σ σ` is that of the cocycle `1 ⊗ φ` with the cycle
`∑ j(r_σ) σ` over `S`. -/
theorem singularCohomologyB.kroneckerPairing_eq_kronecker_algebra (k : Type w) [CommRing k]
    (X : Type u) [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) :
    ∃ (S : Type (max w t)) (_ : CommRing S) (_ : Algebra k S) (j : ρ →ₗ[k] S),
      Function.Injective (j.rTensor π) ∧
      ∀ (φ : singularCocyclesB k X π p)
        (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p),
        ∃ (φ' : singularCocyclesB S X (S ⊗[k] π) p)
          (z' : (((singularChainComplexFunctor (ModuleCat.{max u w t} S)).obj
            (ModuleCat.of S (ULift.{u} S))).obj (TopCat.of X)).cycles p),
          (∀ σ, (φ' : singularCochain X (S ⊗[k] π) p) σ =
            1 ⊗ₜ[k] (φ : singularCochain X π p) σ) ∧
          (∀ σ, singularChainLinearEquivFinsupp S X p
              (((((singularChainComplexFunctor (ModuleCat.{max u w t} S)).obj
                (ModuleCat.of S (ULift.{u} S))).obj (TopCat.of X)).iCycles p).hom z') σ =
            j (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p
              (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
                (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z) σ).down) ∧
          singularCohomologyB.kronecker S X (S ⊗[k] π) p (Submodule.Quotient.mk φ')
              (((((singularChainComplexFunctor (ModuleCat.{max u w t} S)).obj
                (ModuleCat.of S (ULift.{u} S))).obj (TopCat.of X)).homologyπ p).hom z') =
            j.rTensor π (TensorProduct.comm k π ρ (singularCohomologyB.kroneckerPairing k X π ρ p
              ((Submodule.Quotient.mk φ : singularCohomologyB k X π p) ⊗ₜ[k]
                ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
                  (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z))) := by
  let : Module kᵐᵒᵖ ρ := Module.compHom _ ((RingHom.id k).fromOpposite mul_comm)
  have : IsCentralScalar k ρ := ⟨fun _ _ => rfl⟩
  refine ⟨TrivSqZeroExt k ρ, inferInstance, inferInstance, TrivSqZeroExt.inrHom k ρ, ?_,
    fun φ z => ?_⟩
  · refine Function.LeftInverse.injective (g := (TrivSqZeroExt.sndHom k ρ).rTensor π) fun x => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    convert LinearMap.id_apply x
    exact LinearMap.rTensor_id _ _
  · have hφ : (fun σ => (1 : TrivSqZeroExt k ρ) ⊗ₜ[k] (φ : singularCochain X π p) σ) ∈
        singularCocyclesB (TrivSqZeroExt k ρ) X (TrivSqZeroExt k ρ ⊗[k] π) p := by
      refine LinearMap.mem_ker.2 (funext fun σ => ?_)
      have h : ∑ i : Fin (p + 2), ((-1) ^ (i : ℕ) : ℤ) •
          (φ : singularCochain X π p) ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 :=
        congrFun (LinearMap.mem_ker.1 φ.2) σ
      have h' := congrArg (TensorProduct.mk k (TrivSqZeroExt k ρ) π 1) h
      simp only [map_sum, map_zsmul, map_zero] at h'
      exact h'
    have hz : (((((singularChainComplexFunctor (ModuleCat.{max u w t} (TrivSqZeroExt k ρ))).obj
        (ModuleCat.of _ (ULift.{u} (TrivSqZeroExt k ρ)))).obj (TopCat.of X)).d p
          ((ComplexShape.down ℕ).next p)).hom (chainsAlong (TrivSqZeroExt.inrHom k ρ)
            (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
              (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z))) = 0 := by
      cases p with
      | zero =>
        rw [HomologicalComplex.shape _ _ _ (by simp)]
        rfl
      | succ m =>
        rw [ChainComplex.next_nat_succ, d_chainsAlong, ← LinearMap.comp_apply,
          ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
        exact map_zero _
    obtain ⟨z', hz'⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero _ p _ hz
    refine ⟨⟨_, hφ⟩, z', fun σ => rfl, fun σ => ?_, ?_⟩
    · rw [hz']
      exact DFunLike.congr_fun (LinearEquiv.apply_symm_apply _ _) σ
    · rw [singularCohomologyB.kronecker_mk_homologyπ,
        singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ, hz']
      exact singularChainEval_chainsAlong _ _ _

end TwoCoefficients

section Integral

/-- Regime: for the coefficients `A = R` the pairing is the `R`-valued pairing
`H^n(X; R) × H_n(X; R) → R`, `⟨[φ], [z]⟩ = φ(z)`, in its adjoint form
`H^n(X; R) → Hom_R(H_n(X; R), R)`. -/
theorem singularCohomologyB.kronecker_self_mk_homologyπ_eq (R : Type w) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n : ℕ) (φ : singularCocyclesB R X R n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    singularCohomologyB.kronecker R X R n (Submodule.Quotient.mk φ)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      singularChainEval R n (φ : singularCochain X R n)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z) :=
  singularCohomologyB.kronecker_mk_homologyπ R φ z

/-- Property: the Kronecker pairing of a torsion class of integral cohomology with every
integral homology class vanishes, so that the Kronecker map `H^n(X; ℤ) → Hom(H_n(X; ℤ), ℤ)` is
not injective as soon as `H^n(X; ℤ)` has torsion. -/
theorem singularCohomologyB.kronecker_torsion_eq_zero (X : Type u) [TopologicalSpace X] (n : ℕ)
    (k : ℤ) (hk : k ≠ 0) (c : singularCohomologyB ℤ X ℤ n) (hc : k • c = 0) :
    singularCohomologyB.kronecker ℤ X ℤ n c = 0 :=
  singularCohomologyB.kronecker_int_eq_zero_of_zsmul_eq_zero hk hc

/-- Counterexample (cohomology is not the dual of homology): for every path-connected space
whose fundamental group has two elements, such as a real projective space of dimension at least
two, `H^2(X; ℤ)` has a non-zero class `c` with `2 c = 0`, which pairs to zero with every class of
`H_2(X; ℤ)`; the Kronecker map `H^2(X; ℤ) → Hom(H_2(X; ℤ), ℤ)` is not injective. -/
theorem singularCohomologyB.kronecker_two_not_injective_of_card_fundamentalGroup_eq_two
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (hX : Nat.card (FundamentalGroup X x) = 2) :
    (∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ (2 : ℤ) • c = 0 ∧
        singularCohomologyB.kronecker ℤ X ℤ 2 c = 0) ∧
      ¬ Function.Injective (singularCohomologyB.kronecker ℤ X ℤ 2) := by
  obtain ⟨c, hc, h2⟩ := exists_singularCohomology_two_ne_zero_of_card_eq_two x hX
  exact ⟨⟨c, hc, h2,
      singularCohomologyB.kronecker_int_eq_zero_of_zsmul_eq_zero two_ne_zero h2⟩,
    singularCohomologyB.not_injective_kronecker_two_of_card_eq_two x hX⟩

/-- Counterexample (the real projective plane; cohomology is not the dual of homology): a real
projective plane is the image `P` of the unit sphere of `ℝ³` under a quotient map whose fibres
are the pairs of antipodal points.  There is one, and for each of them `H^2(P; ℤ)` has a non-zero
class `c` with `2 c = 0`, which pairs to zero with every class of `H_2(P; ℤ)`: the Kronecker map
`H^2(P; ℤ) → Hom(H_2(P; ℤ), ℤ)` is not injective. -/
theorem singularCohomologyB.kronecker_two_not_injective_projectivePlane :
    (∃ (P : Type) (_ : TopologicalSpace P)
        (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P),
        Topology.IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w) ∧
      ∀ (P : Type) [TopologicalSpace P]
        (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → P),
        Topology.IsQuotientMap q → (∀ v w, q v = q w ↔ v = w ∨ v = -w) →
          (∃ c : singularCohomologyB ℤ P ℤ 2, c ≠ 0 ∧ (2 : ℤ) • c = 0 ∧
            singularCohomologyB.kronecker ℤ P ℤ 2 c = 0) ∧
          ¬ Function.Injective (singularCohomologyB.kronecker ℤ P ℤ 2) := by
  refine ⟨exists_antipodal_quotient (EuclideanSpace ℝ (Fin 3)), fun P _ q hq hfib => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := pathConnectedSpace_of_antipodal hq
  obtain ⟨x⟩ : Nonempty P := inferInstance
  exact singularCohomologyB.kronecker_two_not_injective_of_card_fundamentalGroup_eq_two P x
    (card_fundamentalGroup_of_antipodal hq hfib x)

end Integral

end AlgebraicTopology
