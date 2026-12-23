/-
Statements on the classical quotients of the FRT bialgebras and their duality with Uq.
-/
import Canon.Hopf.FRT.Classical.Quotient
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Hopf.MatrixCoefficient
import Canon.QuantumGroup.Hopf
import Canon.RingTheory.HopfAlgebra.DualityPairing
import Canon.RingTheory.HopfAlgebra.Quantized.CoordinateRing
import Canon.YangBaxter.QuantumEquation
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The classical FRT quotients and their duality with quantised enveloping algebras: statements

For each classical series the quotient of the FRT bialgebra is a Hopf algebra; at a parameter
that is no root of unity it embeds into the finite dual of the quantised enveloping algebra with
the span of the coefficients of the tensor powers of the vector representation as image, and over
`ℂ(q)` it is in a separating Hopf pairing with it.
-/

open scoped TensorProduct

open QuantumGroup Coalgebra

namespace ClassicalSeries

/-- Let `q = t ^ scale` be no root of unity in `ℂ`. Outside type `C` there is exactly one quantum
determinant. The quotient `CoordinateAlgebra` is a Hopf algebra for the comultiplication and
counit of the generators. For the vector representation `π` of the quantised enveloping algebra,
which intertwines `R`, the map that sends a generator to the matrix coefficient of `π` is an
injective Hopf algebra map to the finite dual, with image the span of the matrix coefficients of
the subrepresentations of the tensor powers of `π`.

First proved or stated (we believe): Faddeev–Reshetikhin–Takhtajan (1989), Quantization of Lie groups and Lie algebras; Hayashi (1992), Quantum deformation of classical groups.
See more: douglas-quantum-traces-sl p.48
Catalogue: qt-thm-w-frt-quotients-for-the-standard-r-matrices-of-typ
Convention: O_q(G) is read as this span of matrix coefficients; the normalisation of π is read as the explicit generators of IsVectorRepresentation with R Δ = Δᵒᵖ R for the explicit R. -/
theorem coordinateAlgebra_embeds_restrictedDual (S : ClassicalSeries) (n : ℕ)
    (hn : S.minParam ≤ n) (t : ℂˣ) (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1) :
    (S ≠ C → ∃! D, S.IsQuantumDeterminant n t D) ∧
    ∃ (O : HopfAlgCat.{0} ℂ) (e : S.CoordinateAlgebra n t ≃ₐ[ℂ] O),
      (∀ i j, comul (R := ℂ) (e (CoordinateAlgebra.gen S n t i j)) =
          ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[ℂ] e (CoordinateAlgebra.gen S n t l j) ∧
        counit (R := ℂ) (e (CoordinateAlgebra.gen S n t i j)) = if i = j then 1 else 0) ∧
      ∃ (π : Uq ℂ t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[ℂ]
          Matrix (Fin (S.dim n)) (Fin (S.dim n)) ℂ)
        (P : Uq ℂ t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[ℂ] O →ₗ[ℂ] ℂ),
        S.IsVectorRepresentation n t π ∧
        (let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
            LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
              (Matrix.entryLinearMap ℂ ℂ a.1 b.1 ∘ₗ π.toLinearMap)
              (Matrix.entryLinearMap ℂ ℂ a.2 b.2 ∘ₗ π.toLinearMap)
         ∀ x, S.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
           Matrix.of (fun a b => pair a b (TensorProduct.comm ℂ _ _ (comul x))) *
             S.rMatrix n t) ∧
        HopfAlgebra.IsHopfPairing P ∧
        (∀ x i j, P x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) ∧
        Function.Injective P.flip ∧
        (∀ a, P.flip a ∈ Algebra.restrictedDual ℂ
          (Uq ℂ t (RootDatum.rootLattice (S.cartanDatum n)))) ∧
        LinearMap.range P.flip = Bialgebra.tensorPowerCoefficientSpan π := by
  sorry

/-- Over `K = ℂ(t)` the standard `R` of a classical series solves the quantum Yang–Baxter
equation and intertwines the two coproducts in the vector representation `π`, and outside type `C` there is
exactly one quantum determinant. The quotient of `A(R)` is a Hopf algebra, and exactly one Hopf pairing of it with the quantised enveloping
algebra has the coefficients of `π` as values on the generators; this pairing separates the
points of the quotient, which so embeds into the finite dual.

First proved or stated (we believe): Faddeev–Reshetikhin–Takhtajan (1989), Quantization of Lie groups and Lie algebras; Hayashi (1992), Quantum deformation of classical groups.
Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Etingof and Semenyakin, A brief introduction to quantum groups, arXiv:2106.05252,
5.7; Maes and Van Daele, Notes on Compact Quantum Groups, arXiv:math/9803122 (after Faddeev,
Reshetikhin and Takhtajan, 1990))
Catalogue: qt-thm-w-hopf-duality-between-the-frt-coordinate-algebra
Convention: R is the explicit standard matrix rMatrix, read as the scaled image of the universal R-matrix, by the scalar t^(1/n) in type A and 1 otherwise; the indeterminate t is the q of integral weights on V, its short roots of square length at least 2, so long roots get t ^ 2 in type B. -/
theorem existsUnique_hopfPairing (S : ClassicalSeries) (n : ℕ) (hn : S.minParam ≤ n) :
    let t : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ π : Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[RatFunc ℂ]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) (RatFunc ℂ),
      S.IsVectorRepresentation n t π ∧
      (let b := (Pi.basisFun (RatFunc ℂ) (Fin (S.dim n))).tensorProduct
          (Pi.basisFun (RatFunc ℂ) (Fin (S.dim n)))
       IsQuantumYangBaxter (Matrix.toLin b b (S.rMatrix n t))) ∧
      (let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
          LinearMap.mul' (RatFunc ℂ) (RatFunc ℂ) ∘ₗ TensorProduct.map
            (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.1 b.1 ∘ₗ π.toLinearMap)
            (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.2 b.2 ∘ₗ π.toLinearMap)
       ∀ x, S.rMatrix n t * Matrix.of (fun a b => pair a b (comul x)) =
         Matrix.of (fun a b => pair a b (TensorProduct.comm (RatFunc ℂ) _ _ (comul x))) *
           S.rMatrix n t) ∧
      (S ≠ C → ∃! D, S.IsQuantumDeterminant n t D) ∧
      ∃ (O : HopfAlgCat.{0} (RatFunc ℂ)) (e : S.CoordinateAlgebra n t ≃ₐ[RatFunc ℂ] O),
        (∀ i j, comul (R := RatFunc ℂ) (e (CoordinateAlgebra.gen S n t i j)) =
            ∑ l, e (CoordinateAlgebra.gen S n t i l) ⊗ₜ[RatFunc ℂ]
              e (CoordinateAlgebra.gen S n t l j) ∧
          counit (R := RatFunc ℂ) (e (CoordinateAlgebra.gen S n t i j)) =
            if i = j then 1 else 0) ∧
        ∃ P : Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[RatFunc ℂ]
            O →ₗ[RatFunc ℂ] RatFunc ℂ,
          HopfAlgebra.IsHopfPairing P ∧
          (∀ x i j, P x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) ∧
          (∀ P' : Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[RatFunc ℂ]
              O →ₗ[RatFunc ℂ] RatFunc ℂ,
            HopfAlgebra.IsHopfPairing P' →
              (∀ x i j, P' x (e (CoordinateAlgebra.gen S n t i j)) = π x i j) → P' = P) ∧
          (∀ a, (∀ x, P x a = 0) → a = 0) ∧
          ∀ a, P.flip a ∈ Algebra.restrictedDual (RatFunc ℂ)
            (Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n))) := by
  sorry

end ClassicalSeries
