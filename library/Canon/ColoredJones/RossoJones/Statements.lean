/-
The formula of Rosso and Jones for the coloured quantum invariants of torus knots.
-/
import Canon.Braid.Torus
import Canon.ColoredJones.RossoJones
import Canon.Knot.TorusFraming
import Canon.QuantumInvariant.Knot
import Canon.RootSystem.AdamsOperation
import Canon.RootSystem.QuantumDimension

/-!
# The Rosso–Jones formula: statements

The invariant of Reshetikhin and Turaev of a torus knot coloured by a simple module of the
quantum group of a simple Lie algebra is a combination of twists and quantum dimensions of the
simple summands of an Adams operation.

The field is `ℚ(X)`.  The quantum group has the parameter `v = s ^ D` with `s = X ^ m`, `D` the
determinant of the Cartan matrix, and the form has short roots of square length `2`; the variable
`q` of the sources, whose form has long roots of square length `2`, is `v ^ (2 r)`, `r` the ratio
of the square lengths of the roots, so `X` is `q ^ (1 / N)` with `N = 2 r D m`, and all the powers
of `q` that occur are powers of `X`.

* `QuantumInvariant.isLinkValue_torusKnot`: the formula at the torus framing `m n`.
* `QuantumInvariant.isLinkValue_torusKnot_framing`: every framing, and the invariant of the knot
  without framing.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- **Rosso–Jones formula.**  Let `C` be the Cartan datum of a simple Lie algebra `g`, `wt` a
dominant integral weight, `m ≥ 1` and `n` coprime integers, and `c` the family of integers with
`ψ_m V_wt = ∑ μ, c μ V_μ`.  Then the invariant of Reshetikhin and Turaev, coloured by `V_wt`, of
the torus knot `T(m, n)`, the closure of the braid `(σ_1 ⋯ σ_(m-1)) ^ n`, with its torus framing
`m n`, has exactly one value, `∑ μ, c μ θ_μ ^ (n / m) dim_q V_μ`.  For `m = 1` it is the value
`θ_wt ^ n dim_q V_wt` of the unknot with framing `n`.  The framing number is that of the torus:
`m n` is the linking number of the knot on the standard torus with its parallel on that torus,
`Knot.IsTorusParallelPair`.

Catalogue: qt-thm-w-rossojones-formula-for-coloured-quantum-invarian
Convention: X = q ^ (1/(2 r D m)), so s = X ^ m, v = s ^ D, θ_μ ^ (n/m) is the twist scalar of X to the power n, and dim_q is read at v; the torus framing enters as the integer framing number m n of a knot in S³.
First proved or stated (we believe): Rosso, Jones (1993), On the invariants of torus knots derived from quantum groups. -/
theorem isLinkValue_torusKnot {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsSimple) (wt : I → ℤ) (hwt : C.IsDominant wt) (m : ℕ) (n : ℤ) (hm : 0 < m)
    (hmn : Int.gcd m n = 1) :
    ∃ c : (I → ℤ) →₀ ℤ, C.IsAdamsExpansion m wt c ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        Braid.IsClosure (Braid.torusBraid m n) L₀ →
      (∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, Knot.IsTorusParallelPair m n P ∧
        (P.component 0).IsotopicB L₀ ∧ P.linkingNumber 0 1 = m * n) ∧
      ∀ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        L.toLink.IsotopicB L₀.toSphere → L.framing 0 = m * n →
      ∀ x : RatFunc ℚ,
        IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ m) L (fun _ => wt) x ↔
          x = c.sum fun μ a => (a : RatFunc ℚ) *
            ((C.twistScalar (Units.mk0 RatFunc.X RatFunc.X_ne_zero) μ ^ n : (RatFunc ℚ)ˣ) :
              RatFunc ℚ) *
            RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ ((m : ℤ) * C.index))
              (C.quantumDimension μ) := sorry

/-- **Framing correction in the Rosso–Jones formula.**  In the setting of
`QuantumInvariant.isLinkValue_torusKnot`, with `S = ∑ μ, c μ θ_μ ^ (n / m) dim_q V_μ`: for every
integer `f` the invariant of `T(m, n)` with the framing `f` has exactly one value,
`θ_wt ^ (f - m n) S`, and the invariant of the knot without framing, the framed invariant times
`θ_wt ^ (-f)`, has exactly one value, `θ_wt ^ (-m n) S`.  Here `m n` is the framing number of the
torus, the linking number of the pair `Knot.IsTorusParallelPair`.

Catalogue: qt-thm-w-framing-correction-in-the-rossojones-formula-for
Convention: X = q ^ (1/(2 r D m)), s = X ^ m; θ_μ is the twist scalar of s, θ_μ ^ (n/m) that of X to the power n; the framed knot lies in S³, the knot without framing in ℝ³, seen in S³.
First proved or stated (we believe): Rosso, Jones (1993), On the invariants of torus knots derived from quantum groups. -/
theorem isLinkValue_torusKnot_framing {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (wt : I → ℤ) (hwt : C.IsDominant wt) (m : ℕ) (n : ℤ)
    (hm : 0 < m) (hmn : Int.gcd m n = 1) :
    ∃ c : (I → ℤ) →₀ ℤ, C.IsAdamsExpansion m wt c ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        Braid.IsClosure (Braid.torusBraid m n) L₀ →
      (∃ P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, Knot.IsTorusParallelPair m n P ∧
        (P.component 0).IsotopicB L₀ ∧ P.linkingNumber 0 1 = m * n) ∧
      let X : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      let S : RatFunc ℚ := c.sum fun μ a => (a : RatFunc ℚ) *
        ((C.twistScalar X μ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ ((m : ℤ) * C.index))
          (C.quantumDimension μ)
      (∀ (f : ℤ) (L : Knot.IntFramedLink (𝓡 3)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
          L.toLink.IsotopicB L₀.toSphere → L.framing 0 = f →
          ∀ x : RatFunc ℚ, IsLinkValue C (X ^ m) L (fun _ => wt) x ↔
            x = ((C.twistScalar (X ^ m) wt ^ (f - m * n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * S) ∧
        ∀ x : RatFunc ℚ, IsKnotValue C (X ^ m) wt L₀ x ↔
          x = ((C.twistScalar (X ^ m) wt ^ (-(m * n)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * S := sorry

end QuantumInvariant
