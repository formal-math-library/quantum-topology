import Canon.Algebra.ConjLinearAntiAutomorphism
import Canon.Algebra.MultiMatrix
import Canon.Algebra.RestrictsToSum
import Canon.Algebra.Star.TracialState
import Canon.Hecke.MarkovParameter
import Canon.Hecke.MarkovTrace
import Canon.Hecke.Star
import Canon.Hecke.TraceRadical
import Canon.Hecke.Wenzl.Diagram
import Canon.Subfactor.Index
import Canon.Subfactor.TowerGNS
import Canon.VonNeumann.Hyperfinite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Wenzl's theorems on the Hecke algebras at roots of unity

For `q = exp (2πi / ℓ)` and `2 ≤ k < ℓ`, the Markov trace on the tower of Hecke algebras with
the `sl_k` parameter is positive, its radicals cut out a tower of finite-dimensional C*-algebras
with simple modules labelled by `(k, ℓ)`-diagrams, and its GNS construction gives the type A
subfactors of the hyperfinite factor of type II₁.
-/

open scoped Real

namespace HeckeAlgebraB

/-- **Positivity of the Markov trace at `q = exp (2πi / ℓ)`.**  For `2 ≤ k < ℓ` the parameters are
well defined, there is exactly one conjugate-linear anti-automorphism `s` of the limit of the
Hecke tower that inverts every generator, it is involutive and fixes the idempotents `e_i`, the
weight `η = (q - q^k) / ((1 + q) (1 - q^k))` is a positive real number, there is exactly one
Markov trace `tr` with weight `η`, and `tr (s x * x)` is real and nonnegative for every `x`.

Catalogue: qt-thm-w-positivity-of-the-ocneanumarkov-trace-on-type-a
First proved or stated (we believe): Freyd, Yetter, Hoste, Lickorish, Millett, Ocneanu (1985), A new polynomial invariant of knots and links [Ocneanu's contribution]; Wenzl (1988), Hecke algebras of type A_n and subfactors. -/
theorem markovTrace_positive_of_root (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    1 + q ≠ 0 ∧ q ^ k ≠ 1 ∧
    (q - q ^ k) / ((1 + q) * (1 - q ^ k)) =
      ((Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ)) : ℝ) : ℂ) ∧
    0 < Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ)) ∧
    ∃ (s : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →
        DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h))
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ s' : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →
          DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h),
        (Algebra.IsConjLinearAntiAutomorphism (R := ℂ) s' ∧
          ∀ (n : ℕ) (i : Fin (n - 1)),
            s' (ι n (g _ i)) * ι n (g _ i) = 1 ∧
              ι n (g _ i) * s' (ι n (g _ i)) = 1)
          ↔ s' = s) ∧
      Function.Involutive s ∧
      (∀ (n : ℕ) (i : Fin (n - 1)),
        ι n (idem q i) * ι n (idem q i) =
            ι n (idem q i) ∧
          s (ι n (idem q i)) = ι n (idem q i)) ∧
      (∀ tr' : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
        (IsMarkovTrace q tr' ∧ tr' (ι 2 (idem q 0)) =
          (q - q ^ k) / ((1 + q) * (1 - q ^ k))) ↔ tr' = tr) ∧
      ∀ x, 0 ≤ (tr (s x * x)).re ∧ (tr (s x * x)).im = 0 := sorry

/-- **The reduced tower is a tower of finite-dimensional C*-algebras.**  For `2 ≤ k < ℓ` and
`q = exp (2πi / ℓ)` each stage has exactly one star structure, with `g_i* = g_i⁻¹`, compatible
along the tower, and there is exactly one Markov trace `tr` with weight
`η = (q - q^k) / ((1 + q) (1 - q^k)) = [k - 1] / ([2] [k])`, where `[m] = sin (mπ/ℓ) / sin (π/ℓ)`.
The radicals `N_n` of `tr`, that is `traceRadical q k n`, are two-sided ideals closed under the
star, equal to `{x | tr (x* x) = 0}` and satisfy `N_n = N_{n+1} ∩ H_n`; the quotient by `N_n` is
`*`-isomorphic to a finite product of full matrix algebras (`φ n` is the quotient map), the
inclusions induce injective unital `*`-homomorphisms between the quotients and `tr` induces faithful
positive tracial states on them.

Catalogue: qt-thm-w-quotient-of-the-hecke-tower-by-the-radical-of-th
First proved or stated (we believe): Wenzl (1988), Hecke algebras of type A_n and subfactors. -/
theorem radical_quotient_tower_of_root (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    let η : ℂ := (q - q ^ k) / ((1 + q) * (1 - q ^ k))
    let qInt : ℕ → ℝ := fun m => Real.sin (m * π / ℓ) / Real.sin (π / ℓ)
    η = ((qInt (k - 1) / (qInt 2 * qInt k) : ℝ) : ℂ) ∧
    (∀ n, ∃! s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      IsStarStructure q s) ∧
    (∃! tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTrace q tr ∧ tr (ι 2 (idem q 0)) = η) ∧
    ∀ (s : ∀ n, HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n)
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ n, IsStarStructure q (s n)) → IsMarkovTrace q tr →
      tr (ι 2 (idem q 0)) = η →
      (∀ (n : ℕ) (i : Fin (n - 1)),
        s n (g _ i) * g _ i = 1 ∧ g _ i * s n (g _ i) = 1 ∧
          idem q i * idem q i = idem q i) ∧
      (∀ n x, s (n + 1) (incl (q - 1) q n.le_succ x) = incl (q - 1) q n.le_succ (s n x)) ∧
      (∀ n,
        (∃ I : TwoSidedIdeal (HeckeAlgebraB ℂ (q - 1) q n),
          (I : Set (HeckeAlgebraB ℂ (q - 1) q n)) = traceRadical q k n ∧
            ∀ x ∈ I, s n x ∈ I) ∧
        (∀ x, x ∈ traceRadical q k n ↔ tr (ι n (s n x * x)) = 0) ∧
        (∀ x, x ∈ traceRadical q k n ↔
          incl (q - 1) q n.le_succ x ∈ traceRadical q k (n + 1))) ∧
      ∃ (m : ℕ → ℕ) (d : ∀ n, Fin (m n) → ℕ)
        (φ : ∀ n, HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] MultiMatrixAlgebra (d n)),
        (∀ n, Function.Surjective (φ n) ∧
          (∀ x, φ n x = 0 ↔ x ∈ traceRadical q k n) ∧
          ∀ x, φ n (s n x) = star (φ n x)) ∧
        (∀ n, ∃ ψ : MultiMatrixAlgebra (d n) →ₐ[ℂ] MultiMatrixAlgebra (d (n + 1)),
          Function.Injective ψ ∧ (∀ a, ψ (star a) = star (ψ a)) ∧
            ∀ x, ψ (φ n x) = φ (n + 1) (incl (q - 1) q n.le_succ x)) ∧
        ∀ n, ∃ τ : MultiMatrixAlgebra (d n) →ₗ[ℂ] ℂ,
          (∀ x, τ (φ n x) = tr (ι n x)) ∧ τ.IsFaithfulTracialState := sorry

/-- **Wenzl's labelling of the simple modules.**  For `2 ≤ k < ℓ`, `q = exp (2πi / ℓ)` and the
Markov trace with `tr (x g_n) = z tr x`, `z = q^k (1 - q) / (1 - q^k)`, the quotient of the
Hecke algebra on `n` strands by the radical is semisimple and is the product of the matrix
algebras of representations `ρ n μ` indexed by the `(k, ℓ)`-diagrams `μ` with `n` boxes, every
simple module of the quotient being isomorphic to exactly one of them.  For `n ≤ ℓ - k` the
generators act on the one-row diagram by `q`, and the inclusion of `n` strands into `n + 1`
restricts the module of `μ` to the sum of those of the diagrams obtained by deleting one box,
each once.

Catalogue: qt-thm-w-wenzl-s-k-l-diagram-labelling-of-the-simple-modu
First proved or stated (we believe): Wenzl (1988), Hecke algebras of type A_n and subfactors. -/
theorem simple_modules_labelled_by_wenzlDiagrams (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    let z : ℂ := q ^ k * (1 - q) / (1 - q ^ k)
    let D : ℕ → Type := fun n => {μ : YoungDiagram // μ.IsWenzlDiagram k ℓ ∧ μ.card = n}
    q ^ k ≠ 1 ∧
    (∃! tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTraceWithParameter q z tr) ∧
    ∀ tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTraceWithParameter q z tr →
      (∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n), x ∈ traceRadical q k n ↔
        ∀ y, tr (DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
          (fun _ _ h => incl (q - 1) q h) n (x * y)) = 0) ∧
      (∀ n, ∃ I : TwoSidedIdeal (HeckeAlgebraB ℂ (q - 1) q n),
        (I : Set (HeckeAlgebraB ℂ (q - 1) q n)) = traceRadical q k n ∧
          IsSemisimpleRing I.ringCon.Quotient) ∧
      (∀ (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n), x ∈ traceRadical q k n →
        incl (q - 1) q n.le_succ x ∈ traceRadical q k (n + 1)) ∧
      ∃ (d : ∀ n, D n → ℕ)
        (ρ : ∀ (n : ℕ) (μ : D n), HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ]
          Matrix (Fin (d n μ)) (Fin (d n μ)) ℂ),
        (∀ n, Finite (D n) ∧ (∀ μ, 0 < d n μ) ∧
          Function.Surjective (fun x μ => ρ n μ x) ∧
          ∀ x, (∀ μ, ρ n μ x = 0) ↔ x ∈ traceRadical q k n) ∧
        (∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
          [Module (HeckeAlgebraB ℂ (q - 1) q n) V]
          [IsScalarTower ℂ (HeckeAlgebraB ℂ (q - 1) q n) V],
          IsSimpleModule (HeckeAlgebraB ℂ (q - 1) q n) V →
          (∀ x ∈ traceRadical q k n, ∀ v : V, x • v = 0) →
          ∃! μ : D n, ∃ e : (Fin (d n μ) → ℂ) ≃ₗ[ℂ] V,
            ∀ x v, e ((ρ n μ x).mulVec v) = x • e v) ∧
        (∀ n, 1 ≤ n → n ≤ ℓ - k → ∃ μ : D n, μ.1.rowLen 0 = n ∧
          ∀ i : Fin (n - 1), ρ n μ (g _ i) = q • 1) ∧
        ∀ (n : ℕ) (μ : D (n + 1)),
          (incl (q - 1) q n.le_succ).RestrictsToSum (ρ (n + 1) μ)
            (fun ν : {ν : D n // ν.1 ≤ μ.1} => ρ n ν.1) := sorry

/-- **Wenzl's type A subfactors.**  For `2 ≤ k ≤ ℓ - 2` and `q = exp (2πi / ℓ)` the Markov trace
with weight `η = sin ((k-1)π/ℓ) / (2 cos (π/ℓ) sin (kπ/ℓ))` is positive, it has a GNS
representation `π`, and for every such representation the von Neumann algebra `M` generated by
the image of the tower is a hyperfinite factor of type II₁ with a trace extending `tr`, the one
`N` generated by the images of `g_2, g_3, …` is a hyperfinite subfactor of type II₁, and
`[M : N] = sin² (kπ/ℓ) / sin² (π/ℓ)`.

Catalogue: qt-thm-w-wenzl-s-type-a-subfactors-from-hecke-algebras-at
First proved or stated (we believe): Wenzl (1988), Hecke algebras of type A_n and subfactors. -/
theorem wenzl_subfactor_of_root (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k + 2 ≤ ℓ) (q : ℂ)
    (hq : q = Complex.exp (2 * π * Complex.I / ℓ)) :
    let ι := fun n => DirectLimit.Algebra.of (HeckeAlgebraB ℂ (q - 1) q)
      (fun _ _ h => incl (q - 1) q h) n
    let g : ∀ n, Fin (n - 1) → HeckeAlgebraB ℂ (q - 1) q n :=
      fun n i => q • 1 - (1 + q) • idem q i
    let η : ℝ := Real.sin ((k - 1) * π / ℓ) / (2 * Real.cos (π / ℓ) * Real.sin (k * π / ℓ))
    (∀ n, ∃! s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      IsStarStructure q s) ∧
    (∃! tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ,
      IsMarkovTrace q tr ∧ tr (ι 2 (idem q 0)) = (η : ℂ)) ∧
    ∀ (s : ∀ n, HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n)
      (tr : DirectLimit (HeckeAlgebraB ℂ (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[ℂ] ℂ),
      (∀ n, IsStarStructure q (s n)) → IsMarkovTrace q tr →
      tr (ι 2 (idem q 0)) = (η : ℂ) →
      let j := fun n : ℕ => incl (q - 1) q n.le_succ
      let f := fun n : ℕ => tr.comp (ι n).toLinearMap
      (∀ (n : ℕ) (i : Fin (n - 1)),
        s n (g _ i) * g _ i = 1 ∧ g _ i * s n (g _ i) = 1 ∧
          idem q i * idem q i = idem q i) ∧
      (∀ n x, 0 ≤ (f n (s n x * x)).re ∧ (f n (s n x * x)).im = 0) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π' : ∀ n, HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        Subfactor.IsTowerGNS j s f π' Ω) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π' : ∀ n, HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        Subfactor.IsTowerGNS j s f π' Ω →
        let S : Set (H →L[ℂ] H) :=
          {A | ∃ (n : ℕ) (i : Fin (n - 1)), 1 ≤ i.val ∧ A = π' n (g _ i)}
        ∃ M N : VonNeumannAlgebra H,
          (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (⋃ n, Set.range (π' n))) ∧
          (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (S ∪ star '' S)) ∧
          M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
          (∃ τ, M.IsTrace τ ∧ ∀ n x, τ (π' n x) = f n x) ∧
          N ≤ M ∧ N.IsIIOneFactor ∧ N.IsHyperfiniteB ∧
          VonNeumannAlgebra.jonesIndex N M =
            ENNReal.ofReal (Real.sin (k * π / ℓ) ^ 2 / Real.sin (π / ℓ) ^ 2) := sorry

end HeckeAlgebraB
