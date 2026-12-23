/-
Existence of irreducible representations of the Kauffman bracket skein algebra of a punctured
surface with a prescribed classical shadow that realizes an ideal triangulation.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Hyperbolic.PleatedSurface
import Canon.Skein.ClassicalShadow
import Canon.Surface.Punctured
import Mathlib.RepresentationTheory.Irreducible

/-!
# Representations of the skein algebra with a classical shadow realizing an ideal triangulation

The existence theorem of Bonahon and Wong for punctured surfaces: at a root of unity `A` with
`A ^ N = -1`, `N` odd, every `SL₂(ℂ)`-character of the fundamental group that realizes an ideal
triangulation of the surface is the classical shadow of an irreducible finite-dimensional
representation of the Kauffman bracket skein algebra, with any compatible choice of puncture
invariants.

As in `Canon.Skein.ClassicalShadow.Statements`, `S` is a punctured surface in the sense of
`Surface.IsPuncturedSurface`: it is given inside a closed surface `Sbar` by a map `ι`, and the
punctures are the points of `Sbar` outside the image of `ι`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Existence of representations of the skein algebra with a given classical shadow and given
puncture invariants.  Let `S` be an oriented surface of finite type, the complement of `s`
punctures, at least one, in a closed surface of genus `g`, of negative Euler characteristic; let
`N` be odd and `A` a complex number with `A ^ N = -1` and `A ^ n ≠ -1` for `0 < n < N`.  For every
`SL₂(ℂ)`-character `r` of the fundamental group of `S` that realizes an ideal triangulation `T`
of `S`, and all complex numbers `p k`, one for each puncture `k`, such that `T_N (p k)` is minus
the trace of `r` on a small loop around `k`, there is an irreducible representation of the
Kauffman bracket skein algebra of `S` on a finite-dimensional complex vector space whose
classical shadow is `r` and whose puncture invariant at each `k` is `p k`.

Catalogue: qt-thm-existence-of-an-irreducible-representation-of-the-skein-alge
First proved or stated (we believe): Bonahon, Wong (2017), Representations of the Kauffman bracket skein algebra II: Punctured surfaces. -/
theorem exists_irreducible_isClassicalShadow_of_realizesIdealTriangulation [T2Space S]
    (o : Manifold.Orientation I S) {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ}
    (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s) (hs : 0 < s)
    (hχ : AlgebraicTopology.eulerCharacteristic S < 0)
    (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N) (hAN : (A : ℂ) ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → (A : ℂ) ^ n ≠ -1)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    {F₁ E₁ : Type*} (T : Surface.IdealTriangulation S F₁ E₁)
    (hr : Hyperbolic.RealizesIdealTriangulation T (r : FundamentalGroup S x₀ → ℂ))
    (p : ↥(Set.range ι)ᶜ → ℂ)
    (hp : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) ∧
      ∃ h : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop h γ ∧
        (Polynomial.Chebyshev.C ℂ N).eval (p k) = -(r.1 h)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V),
      Representation.IsIrreducible
          (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V) ∧
        IsClassicalShadow o A ρ r ∧
        ∀ k : ↥(Set.range ι)ᶜ, IsPunctureInvariant o A ρ ι (k : Sbar) (p k) :=
  sorry

end Skein
