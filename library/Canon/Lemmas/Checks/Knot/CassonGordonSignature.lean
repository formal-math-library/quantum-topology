/-
The Casson–Gordon signature as a function of the Witt class.
-/
import Canon.Lemmas.Checks.Knot.CassonGordonWitt

/-!
# The Casson–Gordon signature is read off the Witt class `τ`

The source takes the invariant `τ = (Hᵗ₂(W) - H₂(W)) ⊗ 1/r` in the rational Witt group of `ℂ(t)`,
writes it as `B ⊗ 1/(N r)` with any hermitian matrix `B(t)`, and evaluates there: the signature
invariant is `1/(N r)` times the signature of `B(ξ)`, or times the mean of its two one-sided
limits where `B(ξ)` is singular.  The library evaluates the twisted intersection matrix itself.
Both agree, for every matrix `B` of the class.

## Main results

* `Checks.CassonGordonSignature.iff_isAveragedSignature`: the value from any matrix of the class.
* `Checks.CassonGordonSignature.iff_eq_hermitianSignature`: the value at a regular point.
-/

open scoped Manifold ContDiff LaurentPolynomial Topology
open Filter Metric CategoryTheory AlgebraicTopology
open Knot (Link IsSmoothCyclicBranchedCover IsCassonGordonBoundingPair
  IsTwistedIntersectionMatrix IsCassonGordonSignature)
open Knot.HasZeroCassonGordonTau (IsMetabolicForm differenceMatrix)
open Knot.IsCassonGordonSignature (hermitianSignature IsAveragedSignature)
open Knot.IsTwistedIntersectionMatrix (conjugate isHermitian_map_eval)
open Checks.CassonGordonTau Checks.HermitianSignature

noncomputable section

namespace Checks.CassonGordonSignature

variable {l : ℕ} {B : Matrix (Fin l) (Fin l) ℂ[T;T⁻¹]}

/-- The two-sided mean is the signature itself where the matrix is regular. -/
theorem isAveragedSignature_iff_of_det_ne_zero (hB : ∀ i j, conjugate (B j i) = B i j)
    {ζ₀ : Circle}
    (hdet : (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ₀))).det ≠ 0)
    {s : ℚ} : IsAveragedSignature B ζ₀ s ↔ s = hermitianSignature
      (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ₀))) := by
  have key : ∀ θ, Circle.exp θ = ζ₀ → ∀ᶠ x in 𝓝 θ, hermitianSignature
      (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))) =
      hermitianSignature (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ₀))) := by
    rintro θ rfl
    exact Knot.IsCassonGordonSignature.eventually_hermitianSignature_eq
      (fun y => isHermitian_map_eval hB (Circle.exp y)) (continuous_matrix fun i j =>
        Knot.IsCassonGordonSignature.continuous_eval_exp (B i j)).continuousAt hdet
  constructor
  · rintro ⟨θ, s₁, s₂, hθ, h₁, h₂, rfl⟩
    obtain ⟨x, hx, hx'⟩ := (h₁.and ((key θ hθ).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨y, hy, hy'⟩ := (h₂.and ((key θ hθ).filter_mono nhdsWithin_le_nhds)).exists
    rw [← hx, ← hy, hx', hy']
    ring
  · rintro rfl
    exact ⟨_, _, _, Circle.exp_arg ζ₀, (key _ (Circle.exp_arg ζ₀)).filter_mono nhdsWithin_le_nhds,
      (key _ (Circle.exp_arg ζ₀)).filter_mono nhdsWithin_le_nhds, by ring⟩

variable {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}

/-- **The signature depends on the Witt class alone**: if the form of `B` has the class of `N` times
the difference of the form of `A` and of `s` times the unit form, its signature is `N` times the
difference, at all unit complex numbers near a given one, itself apart. -/
theorem eventually_mul_sub_eq (hA : ∀ i j, conjugate (A j i) = A i j)
    (hB : ∀ i j, conjugate (B j i) = B i j) {s : ℤ} {N : ℕ}
    (hmet : IsMetabolicForm (Matrix.fromBlocks (differenceMatrix A s N) 0 0 (-B))) (θ : ℝ) :
    ∀ᶠ x in 𝓝[≠] θ, (N : ℤ) * (hermitianSignature
        (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))) - s) =
      hermitianSignature
        (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))) := by
  have hD := conjugate_differenceMatrix hA s N
  filter_upwards [Knot.HasZeroCassonGordonTau.eventually_roots_balanced
    (conjugate_fromBlocks_neg hD hB) hmet θ] with x hx
  have h := hermitianSignature_fromBlocks_neg (isHermitian_map_ev hD x) (isHermitian_map_ev hB x)
  rw [← map_fromBlocks_neg, hermitianSignature_differenceMatrix] at h
  exact sub_eq_zero.1 (h.symm.trans (sub_eq_zero.2 (congrArg Nat.cast hx)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {n m : ℕ}
  {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of M) →+ ZMod m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
  {a : singularCochain W (ZMod m × ℤ) 1} {s : ℤ} {N : ℕ} {ζ₀ : Circle} {σ : ℚ}

/-- **The invariant is the signature of `τ`**: if `r` copies of the surgery bound `W` and `τ` is the
class of `B ⊗ 1/(N r)`, that is if `N` copies of the twisted form less `N` copies of the ordinary
one have the class of the hermitian matrix `B`, then the Casson–Gordon signature at `ζ₀` is
`1/(N r)` times the mean of the one-sided limits of the signature of `B`. -/
theorem iff_isAveragedSignature (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s) (hN : 0 < N)
    (hB : ∀ i j, conjugate (B j i) = B i j)
    (hmet : IsMetabolicForm (Matrix.fromBlocks (differenceMatrix A s N) 0 0 (-B))) :
    IsCassonGordonSignature K o p χ ζ₀ σ ↔
      ∃ t, IsAveragedSignature B ζ₀ t ∧ σ = 1 / (N * r) * t := by
  have hAh := IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.2.1.ne'
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  constructor
  · intro hσ
    obtain ⟨t, θ, s₁, s₂, hθ, h₁, h₂, rfl⟩ :=
      Knot.IsCassonGordonSignature.exists_isAveragedSignature hAh
        (h.det_ne_zero_and_isHermitian hn hm hc hA).1 ζ₀
    have hev := eventually_mul_sub_eq hAh hB hmet θ
    refine ⟨_, ⟨θ, N * (s₁ - s), N * (s₂ - s), hθ, ?_, ?_, rfl⟩, ?_⟩
    · filter_upwards [h₁, hev.filter_mono (nhdsWithin_mono _ fun x (hx : θ < x) => hx.ne')]
        with x hx hx'
      rw [← hx', hx]
    · filter_upwards [h₂, hev.filter_mono (nhdsWithin_mono _ fun x (hx : x < θ) => hx.ne)]
        with x hx hx'
      rw [← hx', hx]
    · have hσ' : IsCassonGordonSignature K o p χ ζ₀ ((((s₁ : ℚ) + s₂) / 2 - s) / r) :=
        ⟨W, _, _, ‹_›, oW, r, z, a, k, A, s, h, hA, hs, _, ⟨θ, s₁, s₂, hθ, h₁, h₂, rfl⟩, rfl⟩
      rw [hσ.unique hn hc hσ']
      push_cast
      field_simp
      ring
  · rintro ⟨_, ⟨θ, s₁, s₂, hθ, h₁, h₂, rfl⟩, rfl⟩
    have hev := eventually_mul_sub_eq hAh hB hmet θ
    have h₁' := h₁.and (hev.filter_mono (nhdsWithin_mono _ fun x (hx : θ < x) => hx.ne'))
    have h₂' := h₂.and (hev.filter_mono (nhdsWithin_mono _ fun x (hx : x < θ) => hx.ne))
    obtain ⟨x₁, e₁, e₁'⟩ := h₁'.exists
    obtain ⟨x₂, e₂, e₂'⟩ := h₂'.exists
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    refine ⟨W, _, _, ‹_›, oW, r, z, a, k, A, s, h, hA, hs, _, ⟨θ, _, _, hθ,
      h₁'.mono fun x hx => sub_left_injective
        (mul_left_cancel₀ hN0 (hx.2.trans (hx.1.trans (e₁'.trans e₁).symm))),
      h₂'.mono fun x hx => sub_left_injective
        (mul_left_cancel₀ hN0 (hx.2.trans (hx.1.trans (e₂'.trans e₂).symm))), rfl⟩, ?_⟩
    · rw [← e₁, ← e₂, ← e₁', ← e₂']
      push_cast
      field_simp
      ring

/-- Where the matrix is regular its signature counts. -/
theorem iff_eq_hermitianSignature (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p) (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    (hA : IsTwistedIntersectionMatrix oW a z A) (hs : Manifold.IsSignature 1 oW s) (hN : 0 < N)
    (hB : ∀ i j, conjugate (B j i) = B i j)
    (hmet : IsMetabolicForm (Matrix.fromBlocks (differenceMatrix A s N) 0 0 (-B)))
    (hdet : (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ₀))).det ≠ 0) :
    IsCassonGordonSignature K o p χ ζ₀ σ ↔ σ = 1 / (N * r) * hermitianSignature
      (B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ₀))) := by
  rw [iff_isAveragedSignature hn hm hc h hA hs hN hB hmet]
  simp only [isAveragedSignature_iff_of_det_ne_zero hB hdet, exists_eq_left]

end Checks.CassonGordonSignature
