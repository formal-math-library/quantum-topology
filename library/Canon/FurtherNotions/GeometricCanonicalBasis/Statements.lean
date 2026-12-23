import Canon.Crystal.GlobalBasis
import Canon.FurtherNotions.GeometricCanonicalBasis.GraphCartanDatum
import Canon.FurtherNotions.GeometricCanonicalBasis.GrothendieckGroup
import Canon.FurtherNotions.GeometricCanonicalBasis.Induction
import Canon.QuantumGroup.LusztigIntegralForm
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The two definitions of Lusztig's canonical basis: statement
-/

universe u v

open QuantumGroup LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

open Classical in
/-- Lusztig's theorem on the canonical basis of the algebra `f` of a symmetric Cartan datum. Let the
datum be that of a finite graph without loops with the set `I` of vertices and an orientation, given
by the set `Ω` of arrows with their sources `out h` and targets `inn h`. Let `k` be an algebraically
closed field and `ℓ` a prime number that is invertible in `k`.

* Lusztig's induction makes the Grothendieck group an algebra `K` over `ℤ[v, v⁻¹]`: for all objects
  `A` and `B` of the categories `Q_T` and `Q_W` there are complexes `C` induced from `A` and `B`,
  each of them lies in `Q_V`, and its class is the product of the classes of `A` and `B`. This
  determines the product, because these classes generate `K`.
* There is exactly one isomorphism of rings from Lusztig's integral form `A_f` to `K`, where `q`
  acts on `A_f` as `v⁻¹` does on `K`, that sends each divided power `θ_i^(n)` to the class of the
  constant sheaf on the space `E_V` with `dim V = n i`, which is a point.
* The canonical basis `B` that this isomorphism defines, the preimage of the set of the classes of
  the simple perverse sheaves in the sets `P_V`, is the canonical basis that is defined by the bar
  involution and Lusztig's form.
* For each dominant weight `lam` the two forms of the canonical basis of `f` have the same nonzero
  images `b η` in the integrable module `V(lam)` with highest weight vector `η`.

Catalogue: qt-thm-w-std-bridge-1-42-canonical-basis-eq-global-basis
First proved or stated (we believe): Grojnowski, Lusztig (1993), A comparison of bases of quantized enveloping algebras (coincidence of the two bases); Lusztig (1993), Introduction to Quantum Groups (algebraic characterisation). -/
theorem geometricBasis_eq_canonicalBasis {I Ω : Type u} [Finite I] [Finite Ω] (out inn : Ω → I)
    (hloop : ∀ h, out h ≠ inn h) (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) :
    ∃ (K : AlgCat.{u + 2} ℤ[T;T⁻¹]) (e : LusztigModule out inn k ℓ ≃ₗ[ℤ[T;T⁻¹]] K),
      (∀ (t w : I → ℕ) (A : AdicComplex ℓ (repSpace out inn k t))
        (B : AdicComplex ℓ (repSpace out inn k w)) (hA : lusztigCategory out inn k ℓ t A)
        (hB : lusztigCategory out inn k ℓ w B),
        (∃ C, A.IsInduced B C) ∧ ∀ C, A.IsInduced B C →
          ∃ hC : lusztigCategory out inn k ℓ (t + w) C,
            e (LusztigModule.of A hA) * e (LusztigModule.of B hB) = e (LusztigModule.of C hC)) ∧
      let C := graphCartanDatum out inn hloop
      let IsLusztigIso (Φ : LusztigAlgebraB.integralForm C ≃+* K) : Prop :=
        (∀ x y : LusztigAlgebraB.integralForm C, x.1 = (RatFunc.X : RatFunc ℚ) • y.1 →
          (T 1 : ℤ[T;T⁻¹]) • Φ x = Φ y) ∧
        ∀ (i : I) (n : ℕ) (x : LusztigAlgebraB.integralForm C),
          x.1 = dividedPowerB (.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (LusztigAlgebraB.theta C i) n →
              ∃ h, Φ x = e (LusztigModule.of (d := Pi.single i n) (AdicComplex.constant ℓ _) h)
      (∃! Φ, IsLusztigIso Φ) ∧ ∀ Φ, IsLusztigIso Φ →
        let B : Set (LusztigAlgebraB C) := (↑) '' (Φ ⁻¹' {x | ∃ (d : I → ℕ)
          (P : AdicComplex ℓ (repSpace out inn k d)) (hP : lusztigCategory out inn k ℓ d P),
            lusztigSheaves out inn k ℓ d P ∧ x = e (LusztigModule.of P hP)})
        B = LusztigAlgebraB.canonicalBasis C ∧
        ∀ (P : Type v) [AddCommGroup P] (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam),
          {x | x ≠ 0 ∧ ∃ b ∈ B, x = b • IntegrableModule.vector W lam hlam} =
            IntegrableModule.canonicalBasis W lam hlam :=
  sorry

end ComparisonTheorems.GeometricCanonicalBasis
