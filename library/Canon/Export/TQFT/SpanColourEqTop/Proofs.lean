/-
The colours below r - 1 span the space of the torus: proof.
-/
import Canon.Export.TQFT.SpanColourEqTop.Statements
import Canon.Lemmas.Export.TQFT.CliffordTorusCore

/-!
# The colours span the space of the torus: proof
-/

noncomputable section

namespace Export

open WRT

-- Keep the instance path of the statement.
attribute [local instance 0] Module.Finite.prod
attribute [local instance 10000] IsSimpleModule.instIsNoetherian instIsSimpleModule

/-- **The colours `0` to `r - 2` span the space of the torus.**

Route: the coloured cores are the Chebyshev polynomials of the longitude at the vacuum
(`Export.CliffordTorus.colouredCoreVector_eq_colour`); the vacuum is cyclic for the meridian and
the longitude (`Export.CliffordTorus.eq_top_of_invariant`); the colours are eigenvectors of the
meridian (`Skein.MeridianRecursion.apply_aeval_S_of_unit`), the longitude moves a colour to its two
neighbours, and the colour `r - 1` is zero, as the pairing with the empty link of the second solid
torus vanishes on all its images (`Export.CliffordTorus.colour_eq_zero`). -/
theorem span_colour_eq_top_of_four_mul_proved {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r) (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) (4 * r))
    (s : HeegaardSplitting Surface.torusOrientation 1) (hs : IsCliffordSplitting s) :
    Submodule.span K (Set.range fun i : Fin (r - 1) => colouredCoreVector hs K A i) = ⊤ := by
  obtain ⟨hl, hb⟩ := CliffordTorus.eq_of_isCliffordSplitting hs
  simp only [CliffordTorus.colouredCoreVector_eq_colour]
  exact CliffordTorus.span_colour_eq_top s hl hb hr hA

end Export

end
