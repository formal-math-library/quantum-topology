import Canon.Hecke.Star
import Canon.Homfly.MarkovTrace.Statements.TangleAlgebra
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The positive definite Markov trace on the HOMFLY skein algebra

The statement of the theorem of Ocneanu and Wenzl: the HOMFLY skein algebras of oriented tangles
have dimension `k !`, so the generating function of their dimensions has radius of convergence
zero, and yet the inductive limit of their tower carries positive definite Markov traces.
-/

open MixedLemmas.Homfly

namespace Homfly

/-- Let `t ≠ 0` be complex, `x ≠ 0` real and `q > 0` the real number with `√q - 1 / √q = x`.  Let
`P k` be the HOMFLY skein algebra of oriented tangles on `k` strands that all run the same way, with
the relation `t L₊ - t⁻¹ L₋ = x L₀`; kinks have the value `1`, so that tangles count as unframed
(`MixedLemmas.Homfly.exists_unframedDiagramClass`), and trivial loops the value `(t - t⁻¹) / x`.  The
maps between these algebras that add straight strands are injective.  The algebra `P k` has
dimension `k !` for every `k`, and the power series with these dimensions as coefficients has radius
of convergence zero.  Moreover there are isomorphisms `φ k` from the algebras `P k` onto the Hecke
algebras with parameter `q`, standard for the positive square root of `q`, an isomorphism `Φ` of the
inductive limits of the two towers that restricts to them, and a map `star` on the limit of the
skein algebras that on `P k` corresponds under `φ k` to a star structure of the Hecke algebra, for
every `k`, such that for every real `η` between `1 / (1 + q)` and `q / (1 + q)`, ends included, some
linear functional `Tr` on the limit of the skein algebras corresponds under `Φ` to a Markov trace
with parameter `η`, the value on the first idempotent generator and so the factor in its Markov
property, and has `Tr (star a * a)` real and positive for every `a ≠ 0`.

Convention: unframed tangles are taken as framed ones in which a kink has the value `1`, so that the framing has no influence; the factor `η` of a Markov trace is its value on `e_1` (case `a = 1`).

Catalogue: qt-thm-positive-definite-markov-trace-on-the-homfly-skein-algebra
First proved or stated (we believe): Ocneanu (1985), in A new polynomial invariant of knots and links [Markov trace and classification of positive]; Wenzl (1988), Hecke algebras of type A_n and subfactors [positive definite trace]; Morton, Traczyk (1990), Knots and algebras [skein algebras as Hecke algebras]. -/
theorem exists_positive_markovTrace_skeinLimit (t : ℂˣ) (x : ℝ) (hx : x ≠ 0)
    (q : ℝ) (hq : 0 < q) (hqx : Real.sqrt q - (Real.sqrt q)⁻¹ = x) :
    (∀ (m n : ℕ) (h : m ≤ n), Function.Injective (TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h)) ∧
    ((∀ k : ℕ, Module.finrank ℂ (TangleAlgebra ℂ t⁻¹ t⁻¹ x k) = k.factorial) ∧
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k : ℕ => (Module.finrank ℂ (TangleAlgebra ℂ t⁻¹ t⁻¹ x k) : ℂ))).radius = 0) ∧
    ∃ φ : ∀ k : ℕ, TangleAlgebra ℂ t⁻¹ t⁻¹ x k ≃ₐ[ℂ] HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k,
      (∀ k : ℕ, MixedLemmas.Homfly.IsStandardIso ((Real.sqrt q : ℝ) : ℂ) (φ k)) ∧
      ∃ Φ : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
            (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) ≃ₐ[ℂ]
          DirectLimit (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
            (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h),
        (∀ (k : ℕ) (a : TangleAlgebra ℂ t⁻¹ t⁻¹ x k),
          Φ (DirectLimit.Algebra.of (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
              (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k a) =
            DirectLimit.Algebra.of (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
              (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) k (φ k a)) ∧
        ∃ star : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
              (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) →
            DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
              (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h),
          (∀ k : ℕ, ∃ s : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k →
              HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) k,
            HeckeAlgebraB.IsStarStructure (q : ℂ) s ∧ ∀ a : TangleAlgebra ℂ t⁻¹ t⁻¹ x k,
              star (DirectLimit.Algebra.of (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                  (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k a) =
                DirectLimit.Algebra.of (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                  (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) k
                  ((φ k).symm (s (φ k a)))) ∧
          ∀ η : ℝ, η ∈ Set.uIcc (1 / (1 + q)) (q / (1 + q)) →
            ∃ Tr : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h) →ₗ[ℂ] ℂ,
              (HeckeAlgebraB.IsMarkovTrace (q : ℂ)
                  (Tr ∘ₗ Φ.symm.toLinearMap : DirectLimit (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
                    (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) →ₗ[ℂ] ℂ) ∧
                Tr (Φ.symm (DirectLimit.Algebra.of (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ))
                  (fun _ _ h => HeckeAlgebraB.incl ((q : ℂ) - 1) (q : ℂ) h) 2
                  (HeckeAlgebraB.idem (q : ℂ) 0))) = η) ∧
              ∀ a : DirectLimit (TangleAlgebra ℂ t⁻¹ t⁻¹ x)
                  (fun _ _ h => TangleAlgebra.incl t⁻¹ t⁻¹ (x : ℂ) h), a ≠ 0 →
                0 < (Tr (star a * a)).re ∧ (Tr (star a * a)).im = 0 :=
  sorry

end Homfly
