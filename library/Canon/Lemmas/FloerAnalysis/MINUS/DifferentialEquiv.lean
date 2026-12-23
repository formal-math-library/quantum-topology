/-
Minus differentials whose coefficients agree along a bijection of the generators are conjugate.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Differential

/-!
# Minus differentials along a bijection of the generators

When a bijection of the intersection points of two pairs of tori matches the numbers of discs of
index one of every exponent, it conjugates the minus differentials.

## Main results

* `FloerAnalysis.MinusDifferential.domLCongr_of_natCard`: the conjugacy.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace FloerAnalysis.MinusDifferential

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d d' : ℕ} {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X']
  {q : (Fin d → S) → X} {q' : (Fin d' → S') → X'} {a b : Fin d → Set S} {a' b' : Fin d' → Set S'}
  {l : ℕ} {w : Fin l → S} {w' : Fin l → S'}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, Fin d' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) x}

/-- **Conjugate differentials**, when along a bijection of the generators the discs of index one
of every exponent are equally many. -/
theorem domLCongr_of_natCard [Finite ↥(torus.model q a ∩ torus.model q b)]
    [Finite ↥(torus.model q' a' ∩ torus.model q' b')]
    (e : ↥(torus.model q a ∩ torus.model q b) ≃ ↥(torus.model q' a' ∩ torus.model q' b'))
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      Finite (IndexOneDiscs q a b J (x : X) (y : X)))
    (hfin' : ∀ x y : ↥(torus.model q' a' ∩ torus.model q' b'),
      Finite (IndexOneDiscs q' a' b' J' (x : X') (y : X')))
    (hcard : ∀ (x y : ↥(torus.model q a ∩ torus.model q b)) (k : Fin l →₀ ℕ),
      Nat.card (Discs q' a' b' w' J' k (e x : X') (e y : X')) =
        Nat.card (Discs q a b w J k (x : X) (y : X)))
    (v : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential.model q' a' b' w' J'
        (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) e v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) e
        (minusDifferential.model q a b w J v) := by
  have key : ∀ x y, minusDifferential.model q' a' b' w' J' (Finsupp.single (e x) 1) (e y) =
      minusDifferential.model q a b w J (Finsupp.single x 1) y := fun x y => by
    refine MvPolynomial.ext _ _ fun k => ?_
    rw [coeff_single_apply (hfin' (e x) (e y)) k, coeff_single_apply (hfin x y) k, hcard x y k]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x a =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
      Finsupp.domLCongr_single]
    refine congrArg (a • ·) (Finsupp.ext fun y => ?_)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [key x y]
    simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

end FloerAnalysis.MinusDifferential

end
