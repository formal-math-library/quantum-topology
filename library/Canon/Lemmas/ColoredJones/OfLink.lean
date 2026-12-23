/-
The coloured Jones polynomial of a link is the polynomial of every braid word that presents it.
-/
import Canon.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The coloured Jones polynomial of a link from a braid word

Every link in `ℝ³` is a closure of the braid of a word, and two braid words with equivalent
closures have the same normalised coloured Jones polynomial
(`Canon.Lemmas.ColoredJones.BraidPresentation`); two links of `ℝ³` whose images in the 3-sphere
are isotopic are isotopic.  Hence the coloured Jones polynomial `ColoredJones.ofLink` of a link
of the 3-sphere with at least one component is the polynomial of every braid word that presents
the link, with `T⁻¹` in place of `T`.

## Main results

* `ColoredJones.ofLink_eq_invert_normalized`: the coloured Jones polynomial of a link is the
  polynomial of every braid word that presents the link, with `T⁻¹` in place of `T`.
* `ColoredJones.eval₂_ofLink`: the value at a unit `ζ` is the value at `ζ⁻¹` of the polynomial
  of the word.
* `ColoredJones.eval₂_exp_ofLink`: the value at `T = exp (2πi/(4M))` is the complex conjugate of
  the value of the polynomial of the word.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

variable {k : ℕ}

/-- The coloured Jones polynomial of a link of the 3-sphere with at least one component is the
normalised polynomial of every braid word that presents the link, with `T⁻¹` in place of `T`:
the word's braid has a closure in `ℝ³` whose image in the 3-sphere is isotopic to the link. -/
theorem ofLink_eq_invert_normalized
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) :
    ofLink L N = invert (normalized N m w) := by
  have hex : ∃! P : ℤ[T;T⁻¹], ∀ (m' : ℕ) (w' : List (Fin (m' - 1) × Bool))
      (L₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L₀' →
        L₀'.toSphere.IsotopicB L → invert (normalized N m' w') = P :=
    ⟨invert (normalized N m w), fun m' w' L₀' h' hL' => by
      have hiso : L₀'.IsotopicB L₀ :=
        Knot.Link.isotopic_of_isotopic_toSphere (hL'.trans hL.symm)
      rw [normalized_eq_normalized_of_isClosure h' h hiso.equivalent N],
      fun P hP => (hP m w L₀ h hL).symm⟩
  rw [ofLink, dif_pos hex]
  exact (hex.choose_spec.1 m w L₀ h hL).symm

/-- The value at a unit `ζ` of `ℂ` of the coloured Jones polynomial of a link of the 3-sphere
with at least one component is the value at `ζ⁻¹` of the normalised polynomial of every braid
word that presents the link. -/
theorem eval₂_ofLink
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) (ζ : ℂˣ) :
    eval₂ (Int.castRingHom ℂ) ζ (ofLink L N) =
      eval₂ (Int.castRingHom ℂ) ζ⁻¹ (normalized N m w) := by
  rw [ofLink_eq_invert_normalized h hL, eval₂_invert]

/-- The value at `T = exp (2πi/(4M))` of the coloured Jones polynomial of a link of the 3-sphere
with at least one component is the complex conjugate of the value there of the normalised
polynomial of every braid word that presents the link. -/
theorem eval₂_exp_ofLink
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N M : ℕ) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / M / 4)) (Complex.exp_ne_zero _))
        (ofLink L N) =
      starRingEnd ℂ (eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / M / 4)) (Complex.exp_ne_zero _))
        (normalized N m w)) := by
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I / M / 4)‖ = 1 := by
    have e : 2 * (Real.pi : ℂ) * Complex.I / M / 4 =
        ((2 * Real.pi / M / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hinv : (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / M / 4))
      (Complex.exp_ne_zero _))⁻¹ = Units.map (starRingEnd ℂ : ℂ →* ℂ)
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / M / 4)) (Complex.exp_ne_zero _)) := by
    ext
    rw [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
    exact Complex.inv_eq_conj hnorm
  rw [eval₂_ofLink h hL, hinv, eval₂_conj]

end ColoredJones
