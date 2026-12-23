/-
Symmetries of the colours of threaded framed links of space.
-/
import Canon.Bridge.Proofs.Export.Skein.SpaceThreading
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourReflection
import Canon.Other.Proofs.Lemmas.Skein.Threading.SignTransparency

/-!
# Symmetries of colours at roots of unity

At suitable roots of unity the skein threaded along bands of space depends on the colours only
modulo a Chebyshev polynomial, and a colour may be reflected.

## Main results

* `Export.threadFamily_eq_of_dvd_sub`
* `Export.threadFamily_update_reflect`
-/

open Polynomial
open scoped Manifold

noncomputable section

namespace Export

open Skein

variable {A : ℂˣ} {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- When `A ^ (4 r) = 1` and `A² ≠ A⁻²`, threading sees colours only modulo `S_(r-1)`. -/
theorem threadFamily_eq_of_dvd_sub {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1)
    (hA2 : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) ≠ ((A ^ (-2 : ℤ) : ℂˣ) : ℂ))
    (hb : IsBandFamily (𝓡 3) b) {P P' : Fin n → ℂ[X]}
    (h : ∀ c, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c - P' c) :
    threadFamily (Manifold.Orientation.euclidean 3) A P b =
      threadFamily (Manifold.Orientation.euclidean 3) A P' b := by
  have h1 := Canon.Skein.SpaceBracket.threadValue_eq_of_dvd_sub (A := A) hr hA hA2
    (Canon.bandCoreLink hb) (P := P) (P' := P') h
  exact threadFamily_eq_of_threadValue_eq A hb (P := P) (Q := P') h1

/-- At a primitive root of unity of order `2 (2 M + 1)` the colour `2 M - 1 - j` of a component
threads as the colour `j`. -/
theorem threadFamily_update_reflect {M : ℕ} (hM : 1 ≤ M)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
    (hb : IsBandFamily (𝓡 3) b) (i : Fin n) (P : Fin n → ℂ[X]) (j : ℤ) :
    threadFamily (Manifold.Orientation.euclidean 3) A
        (Function.update P i (Chebyshev.S ℂ (2 * (M : ℤ) - 1 - j))) b =
      threadFamily (Manifold.Orientation.euclidean 3) A
        (Function.update P i (Chebyshev.S ℂ j)) b := by
  have h1 := Canon.Skein.SpaceBracket.threadValue_colour_reflect (A := A) hM hA
    (Canon.bandCoreLink hb) i P j
  exact threadFamily_eq_of_threadValue_eq A hb h1

end Export
