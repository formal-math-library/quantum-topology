/-
Isotopy windows are spliced next to their last slices.
-/
import Canon.FoamCategories.Ball.Proofs.HeldIsotopy
import Canon.FoamCategories.Ball.Proofs.Spliced.Columns
import Canon.FoamCategories.Ball.Proofs.Spliced.Drawing
import Canon.FoamCategories.Ball.Proofs.Spliced.Motion

/-!
# Spliced windows

## Main results

* `FloerLinks.LocalMaps.hasSplicedWindows`: over an isotopy window a diagram with the first
  inside and the last outside draws the first slice of a column that ends at the last slice.
-/

noncomputable section

open FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Isotopy windows are spliced next to their last slices.** -/
theorem hasSplicedWindows : HasSplicedWindows := by
  intro L₀ L₁ G c r a b _ hga hgb hwin U V hU hV A₀ A E o ρ m₀ m hρ hdisc₀ hdisc hfollow hfit
    hplain _ hrimE hrim hag hin
  obtain ⟨S⟩ := hwin.toIsWindow.nonempty_splice hwin.regular hU hV (hU.isGeneric hga)
      (hV.isGeneric hgb)
  obtain ⟨B, rfl, hBdisc, heq⟩ := exists_drawn_splice hwin.toIsWindow hU hV S hρ hdisc₀ hdisc
    hfollow hfit hplain hag hin
  obtain ⟨C, _, P, hP⟩ := S.isGeneric_link.exists_finite_crossingList
  obtain ⟨D, hD⟩ := Canon.LinkDiagram.exists_isProjectionOf S.isGeneric_link hP
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨T, K, hfine, hreg, hcol, hK⟩ := exists_spliceColumn hwin.toIsWindow hgb hV S W
  exact ⟨⟨S.link, D, W⟩, T, B, K, hfine, hreg, hcol, rfl,
    hK hρ hag hrimE hrim hBdisc hdisc heq⟩

end FloerLinks.LocalMaps

end
