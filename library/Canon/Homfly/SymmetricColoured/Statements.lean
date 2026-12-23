/-
The symmetrically coloured HOMFLY-PT invariants of a knot are q-holonomic: statement.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.QHolonomic.RecursionPolynomial
import Canon.QuantumInvariant.LinkValue
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.Polynomial.Content

/-!
# Recursions of symmetrically coloured HOMFLY-PT invariants

* `Homfly.exists_recursion_symmetricColouredHomfly`: the sequence of the reduced invariants of a
  knot satisfies a recursion, with a normalised one of least order.
-/

noncomputable section

namespace Homfly

open Polynomial QuantumGroup
open scoped Manifold

/-- **Symmetrically coloured HOMFLY-PT invariants are q-holonomic.** A knot `K` has exactly one
sequence `P` of reduced invariants coloured by `S^r` in `F = ℚ(a, q)`. It is the only sequence
whose specialisation at `a = q ^ N`, for every `N ≥ 2`, is the invariant of `U_q(sl_N)` of the
knot with framing zero coloured by `S^r`, divided by that of the unknot; `P 0 = 1`, and `P = 1`
for the unknot. Its annihilator in `W = F[M]⟨L⟩`, `L M = q M L`, is not zero: some nonzero
`∑ c_i(M) L^i` kills it. Two of least degree in `L` differ by a nonzero factor from `F(M)` on the
left; one has its coefficients in `ℚ[a, q, M]` with no common factor, it is unique up to a nonzero
rational constant, and at `q = 1` it is not zero.

Catalogue: qt-thm-w-symmetric-coloured-homfly-pt-polynomials-are-q-h
Convention: `q = t ^ N` for the parameter `t` of the quantum group; the knot of `ℝ³` enters it as its image in the sphere; coefficients stand on the left of the powers of `L`; `q`-holonomic is the non-vanishing of the annihilator.
First proved or stated (we believe): Garoufalidis, Lauda, Lê (2018), The colored HOMFLYPT function is q-holonomic. -/
theorem exists_recursion_symmetricColouredHomfly
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃! P, IsReducedSymmetricColouredHomfly K P) ∧
      ∀ P, IsReducedSymmetricColouredHomfly K P →
      let t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      let Specializes : (ℕ → AQField) → Prop := fun P' =>
        ∀ N : ℕ, 2 ≤ N → ∀ C : CartanDatum (Fin (N - 1)),
          C.cartan = CartanMatrix.A (N - 1) → (∀ i, C.d i = 1) →
        ∀ (r : ℕ) (y y₀ : RatFunc ℚ),
          QuantumInvariant.IsLinkValue C t ⟨K.toSphere, fun _ => 0⟩
            (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) y →
          QuantumInvariant.IsLinkValue C t ⟨Knot.unknot.toSphere, fun _ => 0⟩
            (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) y₀ →
          let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFunc ℚ :=
            MvPolynomial.aeval ![((t ^ (N * N) : (RatFunc ℚ)ˣ) : RatFunc ℚ), ↑(t ^ N)]
          ∃ p d : MvPolynomial (Fin 2) ℚ, φ d ≠ 0 ∧
            P' r * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d =
              algebraMap (MvPolynomial (Fin 2) ℚ) AQField p ∧
            φ p / φ d * y₀ = y
      Specializes P ∧ (∀ P', Specializes P' → P' = P) ∧ P 0 = 1 ∧
      (K.IsotopicB Knot.unknot → ∀ r, P r = 1) ∧
      let Least : AQField[X][X] → Prop := fun α =>
        α ≠ 0 ∧ QHolonomic.IsRecursion (AQField.q : AQField) P α ∧
          ∀ β, β ≠ 0 → QHolonomic.IsRecursion (AQField.q : AQField) P β →
            α.natDegree ≤ β.natDegree
      let inF : (MvPolynomial (Fin 2) ℚ)[X][X] → AQField[X][X] := fun γ =>
        γ.map (mapRingHom (algebraMap (MvPolynomial (Fin 2) ℚ) AQField))
      QHolonomic.recursionIdeal (AQField.q : AQField) (fun n : Unit → ℕ => P (n ())) ≠ ⊥ ∧
      (∃ α, α ≠ 0 ∧ QHolonomic.IsRecursion (AQField.q : AQField) P α) ∧
      (∀ α β, Least α → Least β → ∃ u v : AQField[X], u ≠ 0 ∧ v ≠ 0 ∧ C u * α = C v * β) ∧
      (∃ γ : (MvPolynomial (Fin 2) ℚ)[X][X], γ.IsPrimitive ∧ Least (inF γ) ∧
        γ.map (mapRingHom (MvPolynomial.aeval (R := ℚ)
          ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), 1]).toRingHom) ≠ 0) ∧
      ∀ γ γ' : (MvPolynomial (Fin 2) ℚ)[X][X], γ.IsPrimitive → γ'.IsPrimitive →
        Least (inF γ) → Least (inF γ') → ∃ c : ℚ, c ≠ 0 ∧ γ' = c • γ := sorry

end Homfly
