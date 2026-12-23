/-
The Casson–Gordon signature invariants of a knot.
-/
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Knot.TwistedIntersectionMatrix
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Manifold.Signature
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Casson–Gordon signature invariants

Let `M` be the `n`-fold cyclic cover of the 3-sphere branched along a knot `K` and let `N` be its
0-surgery along the lift of `K`.  Together with the degree on the meridian, a character `χ` of
`H₁(M; ℤ)` with values in `ℤ/m` gives a character of `H₁(N; ℤ)` with values in `ℤ/m × ℤ`.  Some
multiple `r N` bounds a compact oriented 4-manifold `W` over which the character extends; the
signature invariant `σ_ζ₀(K, χ)` compares the twisted intersection form of `W`, evaluated near
`t = ζ₀`, with the ordinary one.

## Main definitions

* `Knot.IsCassonGordonBoundingPair K o p χ oW r z a`: `(W, a)` bounds `r` copies of the surgery
  with the character of `χ`.
* `Knot.IsCassonGordonSignature K o p χ ζ₀ σ`: the rational number `σ` is `σ_ζ₀(K, χ)`.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set

noncomputable section

namespace Knot

open IsZeroSurgeryOfLift (chainImage chainClass)

/-- On the cycles of a space `S`, the cocycle `a` of `W` read along `g ∘ f` is the pair formed by
the character `χ` of `X` read along `i` and the degree `d` of `N` read along `f`. -/
def IsCassonGordonBoundingPair.IsRestriction {S X N W : Type} [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace W] {m : ℕ}
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) →+ ZMod m)
    (d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of N) →+ ℤ)
    (i : C(S, X)) (f : C(S, N)) (g : C(N, W)) (a : singularCochain W (ZMod m × ℤ) 1) : Prop :=
  ∀ c : singularChain S 1, singularChainBoundary S 1 c = 0 →
    Finsupp.linearCombination ℤ a (chainImage (g.comp f) c) =
      (χ (chainClass (chainImage i c)), d (chainClass (chainImage f c)))

/-- The oriented 4-manifold `(W, oW)` with the `1`-cocycle `a` is a **bounding pair** for `r > 0`
copies of the 0-surgery `N` of `M` along the lift of `K` with the character of `χ`: `W` is compact,
its boundary is `r` copies of `N`, embedded smoothly with injective differentials, with the
fundamental chain `z` of `W` inducing their orientations, and on each copy `a` restricts to the character which is `χ` in the first factor
and, in the second, a degree that is `1` on the meridian.

See more: livingston-survey-knot-concordance p.9
Convention: characters are singular cocycles, read on cycles of the complement of the lift, whose classes fill `H₁(N)`; any positive order `m` is allowed, the source taking a prime power. -/
def IsCassonGordonBoundingPair {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {m : ℕ}
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ) (z : singularChain W 4)
    (a : singularCochain W (ZMod m × ℤ) 1) : Prop :=
  0 < m ∧ 0 < r ∧ T2Space W ∧ CompactSpace W ∧ a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1 ∧
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (f : C(↥((p ⁻¹' K.carrier)ᶜ), N))
      (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of N))
      (d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of N) →+ ℤ)
      (g : Fin r → C(N, W)) (zN : singularChain N 3) (b : singularChain W 4),
      IsLiftMeridian K o p oN f μ ∧ d μ = 1 ∧
      Function.Injective (fun x : Fin r × N => g x.1 x.2) ∧
      range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
        ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x)) ∧
      Manifold.IsFundamentalCycle oW z ∧ Manifold.IsFundamentalCycle oN zN ∧
      b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4 ∧
      singularChainBoundary W 4 z = (∑ j, chainImage (g j) zN) + singularChainBoundary W 4 b ∧
      ∀ j : Fin r, IsCassonGordonBoundingPair.IsRestriction χ d
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)) f (g j) a

namespace IsCassonGordonSignature

/-- The signature of a hermitian complex matrix: the number of its positive eigenvalues minus
that of its negative ones, with multiplicity, read off the roots of the characteristic
polynomial by their real parts. -/
def hermitianSignature {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : ℤ :=
  ((A.charpoly.roots.filter fun x => 0 < x.re).card : ℤ) -
    (A.charpoly.roots.filter fun x => x.re < 0).card

/-- The number `s` is the average of the two one-sided limits at `ζ₀`, along the unit circle, of
the signature of `A(ζ)`. -/
def IsAveragedSignature {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (ζ₀ : Circle) (s : ℚ) :
    Prop :=
  ∃ (θ : ℝ) (s₁ s₂ : ℤ), Circle.exp θ = ζ₀ ∧
    (∀ᶠ x in 𝓝[>] θ, hermitianSignature
      (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))) = s₁) ∧
    (∀ᶠ x in 𝓝[<] θ, hermitianSignature
      (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))) = s₂) ∧
    s = ((s₁ : ℚ) + s₂) / 2

/-- The number `σ` is the signature defect per copy: `(s - sW) / r` for the averaged signature
`s` of `A` at `ζ₀`, the ordinary signature `sW` and the number `r` of boundary copies. -/
def IsDefect {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (ζ₀ : Circle) (r : ℕ) (sW : ℤ)
    (σ : ℚ) : Prop :=
  ∃ s : ℚ, IsAveragedSignature A ζ₀ s ∧ σ = (s - sW) / r

end IsCassonGordonSignature

open IsCassonGordonSignature

/-- The rational number `σ` is the **Casson–Gordon signature invariant** `σ_ζ₀(K, χ)` of the knot
`K`, of the character `χ : H₁(M; ℤ) → ℤ/m` of its cyclic branched cover `p : M → S³` with the
orientation `o`, and of the unit complex number `ζ₀`: some bounding pair `(W, a)` of `r` copies
of the surgery has a twisted intersection matrix `A(t)` with `σ = (sign_ζ₀ A - sign W) / r`,
where `sign_ζ₀ A` is the average of the two one-sided limits at `ζ₀` of the signature of `A(ζ)`.

See more: livingston-survey-knot-concordance p.10
See more: livingston-survey-knot-concordance p.9
Convention: a relation, so no choice of `(r, W, a)` is made, and it is the obstruction theorem that says exactly one `σ` qualifies for prime power orders; the sign is twisted minus ordinary signature; `t` acts as the meridian degree and `1 ∈ ℤ/m` as `exp (2πi/m)`. -/
def IsCassonGordonSignature {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {m : ℕ}
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m)
    (ζ₀ : Circle) (σ : ℚ) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
    (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
    (z : singularChain W 4) (a : singularCochain W (ZMod m × ℤ) 1) (k : ℕ)
    (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (sW : ℤ),
    IsCassonGordonBoundingPair K o p χ oW r z a ∧
      IsTwistedIntersectionMatrix oW a z A ∧
      Manifold.IsSignature 1 oW sW ∧ IsDefect A ζ₀ r sW σ

end Knot
