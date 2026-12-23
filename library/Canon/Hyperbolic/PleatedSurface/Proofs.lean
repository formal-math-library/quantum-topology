/-
Existence of irreducible representations of the Kauffman bracket skein algebra of a punctured
surface with a prescribed classical shadow that realizes an ideal triangulation: proof.
-/
import Canon.Hyperbolic.PleatedSurface.Statements
import Canon.Skein.ClassicalShadow.Proofs.Realization

/-!
# Representations with a classical shadow realizing an ideal triangulation: proof

The existence theorem of Bonahon and Wong for punctured surfaces asks that the character realize
an ideal triangulation.  The realisation theorem
`Skein.exists_irreducible_isClassicalShadow_and_isPunctureInvariant_proved` holds for every
character, so the existence theorem is its special case for a surface with at least one puncture.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- Existence of representations of the skein algebra with a given classical shadow and given
puncture invariants; proved.  Let `S` be an oriented surface of finite type, the complement of `s`
punctures, at least one, in a closed surface of genus `g`, of negative Euler characteristic; let
`N` be odd and `A` a complex number with `A ^ N = -1` and `A ^ n ≠ -1` for `0 < n < N`.  For every
`SL₂(ℂ)`-character `r` of the fundamental group of `S` that realizes an ideal triangulation `T`
of `S`, and all complex numbers `p k`, one for each puncture `k`, such that `T_N (p k)` is minus
the trace of `r` on a small loop around `k`, there is an irreducible representation of the
Kauffman bracket skein algebra of `S` on a finite-dimensional complex vector space whose
classical shadow is `r` and whose puncture invariant at each `k` is `p k`.

Route: the source proves the theorem from its Proposition 16 (a character realizing an ideal
triangulation gives a twisted homomorphism and a character of the balanced Chekhov-Fock algebra at
`-1` which the quantum trace carries to minus the trace of the character), its Lemma 18 (the
quantum trace of a small loop around a puncture), its Lemma 17 (a root `h` with `p = h + h⁻¹`), its
Proposition 15 (an irreducible representation of the balanced Chekhov-Fock algebra with prescribed
central values), its Theorem 7 (the miraculous cancellations) and the passage to an irreducible
component of the composition with the quantum trace. Departures: none of these results is used
and the pleated surfaces of the source do not enter. The statement is the case of a surface with
at least one puncture of the realisation theorem
`Skein.exists_irreducible_isClassicalShadow_and_isPunctureInvariant_proved`, which holds for every
character, whether or not it realizes an ideal triangulation, and is proved through the centre of
the skein algebra (finiteness of the skein algebra over the image of the Chebyshev-Frobenius
homomorphism, `Skein.KCF.finite_range_chebyshevFrobenius`, and independence of the classes of the
small loops over it, `Skein.KCF.injective_sum_mul_peripheral`); the hypotheses that there is a
puncture and that the character realizes the ideal triangulation `T` are not used. -/
theorem exists_irreducible_isClassicalShadow_of_realizesIdealTriangulation_proved
    (o : Manifold.Orientation I S) {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ}
    (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s) (_hs : 0 < s)
    (hχ : AlgebraicTopology.eulerCharacteristic S < 0)
    (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N) (hAN : (A : ℂ) ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → (A : ℂ) ^ n ≠ -1)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    {F₁ E₁ : Type*} (T : Surface.IdealTriangulation S F₁ E₁)
    (_hr : Hyperbolic.RealizesIdealTriangulation T (r : FundamentalGroup S x₀ → ℂ))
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
  exists_irreducible_isClassicalShadow_and_isPunctureInvariant_proved o ι hS (fun _ => hχ) x₀ A
    hN hAN hmin r p hp

end Skein
