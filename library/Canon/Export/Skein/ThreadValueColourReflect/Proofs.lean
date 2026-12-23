/-
Proof of the reflection symmetry of colours at a root of unity.
-/
import Canon.Bridge.Proofs.Export.Skein.ThreadSymmetry
import Canon.Export.Skein.ThreadValueColourReflect.Statements
import Canon.Lemmas.Export.Skein.ColouredLink

/-!
# Reflection of colours

The proof of `Export.threadValue_colour_reflect`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

attribute [local instance 10000] chartedSpaceSelf
attribute [local instance 0] ContMDiffAdd.toIsManifold

/-- Coloured framed links of space at a primitive root of unity of order `2 (2 M + 1)` take the
colour `2 M - 1 - j` as the colour `j`.

Route: `Canon.Skein.SpaceBracket.threadValue_colour_reflect` for the link of the cores, carried
over by `Export.bracketEquiv_threadFamily` (cables are parallel copies, and the bracket identifies
the skein module of space with the scalars). -/
theorem threadValue_colour_reflect_proved {M : ℕ} (hM : 1 ≤ M) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) {n : ℕ}
    {L : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandParametrisation L b)
    (P : Fin n → ℂ[X]) (i : Fin n) (j : ℤ) :
    colouredLink (Manifold.Orientation.euclidean 3) A
        (Function.update P i (Chebyshev.S ℂ (2 * (M : ℤ) - 1 - j))) b =
      colouredLink (Manifold.Orientation.euclidean 3) A
        (Function.update P i (Chebyshev.S ℂ j)) b := by
  rw [colouredLink_eq_threadFamily _ A _ hb.1, colouredLink_eq_threadFamily _ A _ hb.1]
  exact threadFamily_update_reflect hM hA hb.1 i P j

end Export
