import Canon.AlgebraicTopology.KroneckerPairing
import Canon.Lemmas.SingularCohomology.KroneckerPairing
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for the Kronecker pairing with coefficients in two modules

The evaluation of cochains on chains: its value `f(σ) ⊗ r` on a chain `r σ`, its value on every
chain as a sum over simplices, the only bilinear map with these values, the coboundary dual to
the boundary, cocycles vanish on boundaries and coboundaries on cycles, while the coordinate
function of the unit interval, not a cocycle, does not vanish on the boundary of the path from
`0` to `1`.  The pairing `H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ`: the formula `[f] ⊗ [c] ↦ ∑ f(σ) ⊗ r_σ`
for abelian groups, and after the multiplication of a ring `∑ f(σ) r_σ`; the only linear map
with these values, naturality `⟨f^* a, h⟩ = ⟨a, f_* h⟩`, the class of a point and the class of a
loop with a coefficient, the circle (the pairing is onto `π ⊗ ρ`; with integers, pairing with the
class of the loop once around is a bijection `H^1(S¹; ℤ) → ℤ`, so exactly one class pairs to `1`;
with `ℤ` and `ℤ/2` the pairing is not zero), and the link with the pairing with values in the
coefficients of cohomology.
-/

namespace AlgebraicTopology

universe u v w t

open CategoryTheory Simplicial Opposite TensorProduct

section Evaluation

/-- Value: the evaluation of a cochain `f` on the chain `r σ`, a singular simplex `σ` with the
coefficient `r`, is `f(σ) ⊗ r`. -/
theorem singularChainPairing_singularCoeffChain_eq (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) (f : singularCochain X π p)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ρ) :
    singularChainPairing k X π ρ p f
        (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ (ULift.up r)) = f σ ⊗ₜ[k] r :=
  singularChainPairing_singularCoeffChain k ρ f σ (ULift.up r)

/-- Value: the evaluation of a cochain `f` on any chain `c = ∑ r_σ σ` is `∑ f(σ) ⊗ r_σ`, the
sum over the singular simplices `σ` of the chain, `r_σ` being the coefficient of `σ`. -/
theorem singularChainPairing_eq_finsupp_sum (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) (f : singularCochain X π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)).X p) :
    singularChainPairing k X π ρ p f c =
      (singularCoeffChainEquivFinsupp.{u, w, t} k X (ULift.{u} ρ) p c).sum
        fun σ r => f σ ⊗ₜ[k] r.down :=
  singularChainPairing_eq_sum k ρ f c

/-- Value: the evaluation on a finite sum `∑ rᵢ σᵢ` of chains of simplices is `∑ f(σᵢ) ⊗ rᵢ`. -/
theorem singularChainPairing_sum_singularCoeffChain_eq (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) (f : singularCochain X π p) {ι : Type} (s : Finset ι)
    (σ : ι → (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ι → ρ) :
    singularChainPairing k X π ρ p f
        (∑ i ∈ s, singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (σ i) (ULift.up (r i))) =
      ∑ i ∈ s, f (σ i) ⊗ₜ[k] r i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => singularChainPairing_singularCoeffChain k ρ f (σ i)
    (ULift.up (r i))

/-- Property: the evaluation is the only `k`-bilinear map on cochains and chains with the values
`f(σ) ⊗ r` on the chains `r σ`. -/
theorem eq_singularChainPairing_of_forall (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ)
    (B : singularCochain X π p →ₗ[k]
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj
        (TopCat.of X)).X p →ₗ[k] π ⊗[k] ρ))
    (hB : ∀ (f : singularCochain X π p) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) (r : ρ),
      B f (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) σ (ULift.up r)) = f σ ⊗ₜ[k] r) :
    B = singularChainPairing k X π ρ p :=
  eq_singularChainPairing k ρ B fun f σ r => hB f σ r.down

/-- Property: evaluating a cochain on the boundary of a chain is evaluating its coboundary on
the chain, so that the coboundary of cochains is dual to the boundary of chains. -/
theorem singularChainPairing_boundary_eq (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) (f : singularCochain X π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)).X (p + 1)) :
    singularChainPairing k X π ρ p f
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj
          (TopCat.of X)).d (p + 1) p).hom c) =
      singularChainPairing k X π ρ (p + 1) (singularCoboundary k X π p f) c :=
  singularChainPairing_d k ρ f c

/-- Property: a cocycle applied to a boundary is zero. -/
theorem singularChainPairing_cocycle_boundary_eq_zero (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) (φ : singularCocyclesB k X π p)
    (c : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)).X (p + 1)) :
    singularChainPairing k X π ρ p (φ : singularCochain X π p)
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj
          (TopCat.of X)).d (p + 1) p).hom c) = 0 := by
  rw [singularChainPairing_d, mem_singularCocycles_iff.1 φ.2, map_zero, LinearMap.zero_apply]

/-- Property: a coboundary applied to a cycle is zero. -/
theorem singularChainPairing_coboundary_cycle_eq_zero (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (p : ℕ) (ψ : singularCochain X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj
      (TopCat.of X)).cycles (p + 1)) :
    singularChainPairing k X π ρ (p + 1) (singularCoboundary k X π p ψ)
      (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj
        (TopCat.of X)).iCycles (p + 1)).hom z) = 0 :=
  singularChainPairing_singularCoboundary_iCycles k ρ ψ z

/-- Value: on the boundary of the chain `r γ` of a path `γ` from `a` to `b`, a `0`-cochain `f`
has the value `(f(b) - f(a)) ⊗ r`. -/
theorem singularChainPairing_boundary_path_eq (k : Type w) [CommRing k] (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t)
    [AddCommGroup ρ] [Module k ρ] (f : singularCochain X π 0) (a b : X) (γ : Path a b) (r : ρ) :
    singularChainPairing k X π ρ 0 f
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj
          (TopCat.of X)).d 1 0).hom
            (singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.ofPath γ)
              (ULift.up r))) =
      (f (SingularSimplex.vertexAt b) - f (SingularSimplex.vertexAt a)) ⊗ₜ[k] r :=
  singularChainPairing_d_ofPath k ρ f γ (ULift.up r)

/-- Non-example: the coordinate function of the unit interval is a `0`-cochain with real values
which is not a cocycle, and its evaluation does not vanish on boundaries: on the boundary of the
integral chain of the path from `0` to `1` it is `1 ⊗ 1 ≠ 0`.  So the evaluation of arbitrary
cochains does not pass to homology classes. -/
theorem singularChainPairing_coordinate_boundary_ne_zero :
    singularChainPairing ℤ unitInterval ℝ ℤ 0
        (fun v => ((SingularSimplex.toMap v default : unitInterval) : ℝ))
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of unitInterval)).d 1 0).hom
          (singularCoeffChain ℤ (ULift.{0} ℤ)
            (SingularSimplex.ofPath (⟨ContinuousMap.id unitInterval, rfl, rfl⟩ :
              Path (0 : unitInterval) 1)) (ULift.up 1))) ≠ 0 := by
  rw [singularChainPairing_d_ofPath]
  intro h
  have h2 := congrArg (TensorProduct.rid ℤ ℝ) h
  simp [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h2

end Evaluation

section Pairing

/-- Value: the Kronecker pairing sends `[φ] ⊗ [z]`, the class of a cocycle `φ` and the homology
class of a cycle `z`, to the value `φ(z)` of the cocycle on the cycle. -/
theorem singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ_eq (k : Type w) [CommRing k]
    (X : Type u) [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π]
    (ρ : Type t) [AddCommGroup ρ] [Module k ρ] (p : ℕ) (φ : singularCocyclesB k X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p) :
    singularCohomologyB.kroneckerPairing k X π ρ p
        ((Submodule.Quotient.mk φ : singularCohomologyB k X π p) ⊗ₜ[k]
          ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
            (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
      singularChainPairing k X π ρ p (φ : singularCochain X π p)
        (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z) :=
  singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ k φ z

/-- Regime, abelian groups: for abelian groups `π`, `ρ` (modules over `ℤ`) the Kronecker pairing
`H^p(X; π) ⊗ H_p(X; ρ) → π ⊗ ρ` sends the class of a cocycle `φ` tensor the class of a cycle
`z = ∑ r_σ σ` to `∑ φ(σ) ⊗ r_σ`: the sum, over the singular simplices `σ` of the cycle, of the
value of the cocycle on `σ` tensor the coefficient of `σ`. -/
theorem singularCohomologyB.kroneckerPairing_int_mk_tmul_homologyπ_eq_sum (X : Type u)
    [TopologicalSpace X] (π : Type v) [AddCommGroup π] (ρ : Type t) [AddCommGroup ρ] (p : ℕ)
    (φ : singularCocyclesB ℤ X π p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u t} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ρ))).obj (TopCat.of X)).cycles p) :
    singularCohomologyB.kroneckerPairing ℤ X π ρ p
        ((Submodule.Quotient.mk φ : singularCohomologyB ℤ X π p) ⊗ₜ[ℤ]
          ((((singularChainComplexFunctor (ModuleCat.{max u t} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
      (singularCoeffChainEquivFinsupp.{u, 0, t} ℤ X (ULift.{u} ρ) p
        (((((singularChainComplexFunctor (ModuleCat.{max u t} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z)).sum
        fun σ r => (φ : singularCochain X π p) σ ⊗ₜ[ℤ] r.down := by
  rw [singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ ℤ φ z]
  exact singularChainPairing_eq_sum ℤ ρ _ _

/-- Value, the pairing `⟨α, x⟩` with values in a ring: for a commutative ring `R`, `π = ρ = R`,
the multiplication `R ⊗ R → R` after the Kronecker pairing sends the class of a cocycle `φ` and
the class of a cycle `z = ∑ r_σ σ` to `∑ φ(σ) r_σ` in `R`. -/
theorem singularCohomologyB.mul'_kroneckerPairing_mk_tmul_homologyπ_eq_sum (X : Type u)
    [TopologicalSpace X] (R : Type w) [CommRing R] (p : ℕ) (φ : singularCocyclesB R X R p)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles p) :
    LinearMap.mul' R R (singularCohomologyB.kroneckerPairing R X R R p
        ((Submodule.Quotient.mk φ : singularCohomologyB R X R p) ⊗ₜ[R]
          ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
            (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ p).hom z)) =
      (singularCoeffChainEquivFinsupp.{u, w, w} R X (ULift.{u} R) p
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles p).hom z)).sum
        fun σ r => (φ : singularCochain X R p) σ * r.down := by
  rw [singularCohomologyB.kroneckerPairing_mk_tmul_homologyπ R φ z,
    singularChainPairing_eq_sum R R, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ => LinearMap.mul'_apply

/-- Property: the Kronecker pairing is the only `k`-linear map on `H^p(X; π) ⊗ H_p(X; ρ)` which
sends `[φ] ⊗ [z]` to `φ(z)` for every cocycle `φ` and every cycle `z`. -/
theorem singularCohomologyB.eq_kroneckerPairing_of_forall (k : Type w) [CommRing k]
    (X : Type u) [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π]
    (ρ : Type t) [AddCommGroup ρ] [Module k ρ] (p : ℕ)
    (L : singularCohomologyB k X π p ⊗[k]
        (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
          (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) →ₗ[k] π ⊗[k] ρ)
    (hL : ∀ (φ : singularCocyclesB k X π p)
      (z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles p),
      L ((Submodule.Quotient.mk φ : singularCohomologyB k X π p) ⊗ₜ[k]
          ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
            (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ p).hom z) =
        singularChainPairing k X π ρ p (φ : singularCochain X π p)
          (((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
            (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles p).hom z)) :
    L = singularCohomologyB.kroneckerPairing k X π ρ p :=
  singularCohomologyB.eq_kroneckerPairing k L hL

/-- Property: the Kronecker pairing is natural, `⟨f^* a, h⟩ = ⟨a, f_* h⟩` for a continuous map
`f`, where `f^*` is the pull-back on cohomology and `f_*` the map induced on homology. -/
theorem singularCohomologyB.kroneckerPairing_map_eq (k : Type w) [CommRing k] (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] (π : Type v) [AddCommGroup π] [Module k π]
    (ρ : Type t) [AddCommGroup ρ] [Module k ρ] (p : ℕ) (f : C(X, Y))
    (a : singularCohomologyB k Y π p)
    (h : ((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
      (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)) :
    singularCohomologyB.kroneckerPairing k X π ρ p
        (singularCohomologyB.map k π p f a ⊗ₜ[k] h) =
      singularCohomologyB.kroneckerPairing k Y π ρ p
        (a ⊗ₜ[k] (((singularHomologyFunctor (ModuleCat.{max u t} k) p).obj
          (ModuleCat.of k (ULift.{u} ρ))).map (TopCat.ofHom f)).hom h) :=
  singularCohomologyB.kroneckerPairing_map k f a h

/-- Example: the Kronecker pairing of the class of a `0`-cocycle `φ` with the class of a point
`x` with a coefficient `r`, the homology class of the `0`-chain `r x`, is `φ(x) ⊗ r`. -/
theorem singularCohomologyB.kroneckerPairing_mk_tmul_point (k : Type w) [CommRing k]
    (X : Type u) [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π]
    (ρ : Type t) [AddCommGroup ρ] [Module k ρ] (φ : singularCocyclesB k X π 0) (x : X) (r : ρ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles 0,
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles 0).hom z =
          singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.vertexAt x)
            (ULift.up r) ∧
      singularCohomologyB.kroneckerPairing k X π ρ 0
          ((Submodule.Quotient.mk φ : singularCohomologyB k X π 0) ⊗ₜ[k]
            ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
              (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ 0).hom z) =
        (φ : singularCochain X π 0) (SingularSimplex.vertexAt x) ⊗ₜ[k] r :=
  singularCohomologyB.kroneckerPairing_mk_tmul_vertexAt k φ x (ULift.up r)

/-- Example: the Kronecker pairing of the class of a `1`-cocycle `φ` with the class of a loop
`γ` with a coefficient `r`, the homology class of the `1`-chain `r γ`, is `φ(γ) ⊗ r`. -/
theorem singularCohomologyB.kroneckerPairing_mk_tmul_loop (k : Type w) [CommRing k]
    (X : Type u) [TopologicalSpace X] (π : Type v) [AddCommGroup π] [Module k π]
    (ρ : Type t) [AddCommGroup ρ] [Module k ρ] (φ : singularCocyclesB k X π 1) (x : X)
    (γ : Path x x) (r : ρ) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
        (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).iCycles 1).hom z =
          singularCoeffChain.{u, w, t} k (ULift.{u} ρ) (SingularSimplex.ofPath γ) (ULift.up r) ∧
      singularCohomologyB.kroneckerPairing k X π ρ 1
          ((Submodule.Quotient.mk φ : singularCohomologyB k X π 1) ⊗ₜ[k]
            ((((singularChainComplexFunctor (ModuleCat.{max u t} k)).obj
              (ModuleCat.of k (ULift.{u} ρ))).obj (TopCat.of X)).homologyπ 1).hom z) =
        (φ : singularCochain X π 1) (SingularSimplex.ofPath γ) ⊗ₜ[k] r :=
  singularCohomologyB.kroneckerPairing_mk_tmul_ofPath k φ γ (ULift.up r)

/-- Example: on the circle the Kronecker pairing `H^1(S¹; π) ⊗ H_1(S¹; ρ) → π ⊗ ρ` is onto. -/
theorem singularCohomologyB.kroneckerPairing_circle_surjective_eq (k : Type w) [CommRing k]
    (π : Type v) [AddCommGroup π] [Module k π] (ρ : Type t) [AddCommGroup ρ] [Module k ρ] :
    Function.Surjective (singularCohomologyB.kroneckerPairing k Circle π ρ 1) :=
  singularCohomologyB.kroneckerPairing_circle_surjective k

/-- Example: the dual generator and the fundamental class of the circle, with integers.  The
pairing `⟨a, x⟩`, the multiplication `ℤ ⊗ ℤ → ℤ` after the Kronecker pairing, with the class `x`
of the loop that runs once counterclockwise around the circle is a bijection from `H^1(S¹; ℤ)`
onto `ℤ`: exactly one class pairs to `1` with this class. -/
theorem singularCohomologyB.kroneckerPairing_circle_int_bijective :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).iCycles 1).hom z =
          singularCoeffChain ℤ (ULift.{0} ℤ) (SingularSimplex.ofPath (Circle.loop 0 1))
            (ULift.up 1) ∧
      Function.Bijective fun a : singularCohomologyB ℤ Circle ℤ 1 =>
        LinearMap.mul' ℤ ℤ (singularCohomologyB.kroneckerPairing ℤ Circle ℤ ℤ 1
          (a ⊗ₜ[ℤ] ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).homologyπ 1).hom z)) := by
  obtain ⟨z, hz, h⟩ := singularCohomologyB.exists_kroneckerPairing_circle_loop ℤ (π := ℤ) (1 : ℤ)
  refine ⟨z, hz, ?_⟩
  convert (singularCohomologyOneCircle ℤ ℤ).bijective using 1
  funext a
  rw [h a, LinearMap.mul'_apply, mul_one]

/-- Non-example: the Kronecker pairing is not the zero map: on the circle, with coefficients
`ℤ` in cohomology and `ℤ/2` in homology, it is not zero, as `ℤ ⊗ ℤ/2 ≅ ℤ/2` is not. -/
theorem singularCohomologyB.kroneckerPairing_circle_int_zmod_two_ne_zero :
    singularCohomologyB.kroneckerPairing ℤ Circle ℤ (ZMod 2) 1 ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := singularCohomologyB.kroneckerPairing_circle_surjective ℤ (π := ℤ) (ρ := ZMod 2)
    ((TensorProduct.lid ℤ (ZMod 2)).symm 1)
  rw [h0, LinearMap.zero_apply] at ht
  exact zero_ne_one (α := ZMod 2) (by simpa using congrArg (TensorProduct.lid ℤ (ZMod 2)) ht)

/-- Link: for a commutative ring `R`, an `R`-module `A` and the coefficients `R` in homology, the
Kronecker pairing is `a ⊗ h ↦ ⟨a, h⟩ ⊗ 1`, where `⟨a, h⟩` in `A` is the pairing
`singularCohomologyB.kronecker`. -/
theorem singularCohomologyB.kroneckerPairing_tmul_eq_kronecker_tmul_one (R : Type w)
    [CommRing R] (X : Type u) [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A]
    (p : ℕ) (a : singularCohomologyB R X A p)
    (h : ((singularHomologyFunctor (ModuleCat.{max u w} R) p).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :
    singularCohomologyB.kroneckerPairing R X A R p (a ⊗ₜ[R] h) =
      singularCohomologyB.kronecker R X A p a h ⊗ₜ[R] (1 : R) :=
  singularCohomologyB.kroneckerPairing_tmul_eq R a h

/-- Link, values in the ring: the multiplication of `R` after the Kronecker pairing for
`π = ρ = R` is the pairing `singularCohomologyB.kronecker` for `A = R`. -/
theorem singularCohomologyB.mul'_kroneckerPairing_tmul_eq_kronecker (R : Type w) [CommRing R]
    (X : Type u) [TopologicalSpace X] (p : ℕ) (a : singularCohomologyB R X R p)
    (h : ((singularHomologyFunctor (ModuleCat.{max u w} R) p).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)) :
    LinearMap.mul' R R (singularCohomologyB.kroneckerPairing R X R R p (a ⊗ₜ[R] h)) =
      singularCohomologyB.kronecker R X R p a h := by
  rw [singularCohomologyB.kroneckerPairing_tmul_eq, LinearMap.mul'_apply, mul_one]

end Pairing

end AlgebraicTopology
