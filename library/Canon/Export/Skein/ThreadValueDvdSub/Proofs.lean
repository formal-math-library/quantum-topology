/-
Proof of the dependence of coloured brackets on the colours modulo a Chebyshev polynomial.
-/
import Canon.Bridge.Proofs.Export.Skein.ThreadSymmetry
import Canon.Export.Skein.ThreadValueDvdSub.Statements
import Canon.Lemmas.Export.Skein.ColouredLink

/-!
# Colours modulo the Chebyshev polynomial of degree `r - 1`

The proof of `Export.threadValue_eq_of_dvd_sub`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

attribute [local instance 10000] chartedSpaceSelf
attribute [local instance 0] ContMDiffAdd.toIsManifold

/-- Coloured framed links of space at a `4 r`-th root of unity with `A² ≠ A⁻²` see colours only
modulo `S_(r-1)`.

Route: `Canon.Skein.SpaceBracket.threadValue_eq_of_dvd_sub` for the link of the cores, carried
over by `Export.bracketEquiv_threadFamily` (cables are parallel copies, and the bracket identifies
the skein module of space with the scalars). -/
theorem threadValue_eq_of_dvd_sub_proved {r : ℕ} (hr : 1 ≤ r) {A : ℂˣ} (hA : A ^ (4 * r) = 1)
    (hA2 : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) ≠ ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) {n : ℕ}
    {L : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandParametrisation L b) {P P' : Fin n → ℂ[X]}
    (h : ∀ c, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c - P' c) :
    colouredLink (Manifold.Orientation.euclidean 3) A P b =
      colouredLink (Manifold.Orientation.euclidean 3) A P' b := by
  rw [colouredLink_eq_threadFamily _ A P hb.1, colouredLink_eq_threadFamily _ A P' hb.1]
  exact threadFamily_eq_of_dvd_sub hr hA hA2 hb.1 h

end Export
