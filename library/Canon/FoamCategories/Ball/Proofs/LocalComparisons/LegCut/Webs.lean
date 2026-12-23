/-
Webs moved straight by a homeomorphism of the plane.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Basic
import Canon.Lemmas.FloerLinks.SmallMove.Carried

/-!
# Images of webs

A homeomorphism of the plane that takes every segment of a web to a segment takes the web to a
web.

## Main definitions

* `FloerLinks.InnerMoves.imageWeb`: the image.
* `FloerLinks.InnerMoves.legWeight`: how far a point of a ladder moves when a leg is cut.

## Main results

* `FloerLinks.InnerMoves.isRenaming_imageWeb`: the renaming.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.InnerMoves

/-- The image of a web under a homeomorphism that takes its segments to segments. -/
def imageWeb (Γ : PlaneWeb) (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hφ : ∀ e, φ '' segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ (φ (Γ.tail e)) (φ (Γ.head e))) :
    PlaneWeb where
  numEdges := Γ.numEdges
  tail e := φ (Γ.tail e)
  head e := φ (Γ.head e)
  thickness := Γ.thickness
  thickness_pos := Γ.thickness_pos
  tail_ne_head e h := Γ.tail_ne_head e (φ.injective h)
  meet e e' hne := by
    rw [← hφ, ← hφ, ← image_inter φ.injective, ← image_pair, ← image_pair,
      ← image_inter φ.injective]
    exact image_mono (Γ.meet e e' hne)
  degree p hp := by
    obtain ⟨q, rfl⟩ := φ.surjective p
    have := Γ.degree q (hp.imp (fun ⟨e, he⟩ => ⟨e, φ.injective he⟩)
      fun ⟨e, he⟩ => ⟨e, φ.injective he⟩)
    simpa only [φ.injective.eq_iff] using this
  flow p := by
    obtain ⟨q, rfl⟩ := φ.surjective p
    simpa only [φ.injective.eq_iff] using Γ.flow q

/-- A web is renamed into its image if three segments at a point keep their cyclic order. -/
theorem isRenaming_imageWeb (Γ : PlaneWeb) (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hφ : ∀ e, φ '' segment ℝ (Γ.tail e) (Γ.head e) = segment ℝ (φ (Γ.tail e)) (φ (Γ.head e)))
    (hmid : ∀ e, φ (Γ.segmentMiddle e) = (1 / 2 : ℝ) • (φ (Γ.tail e) + φ (Γ.head e)))
    (horder : ∀ (p : ℝ × ℝ) (a b c : Γ.SegmentsAt p), a ≠ b → b ≠ c → c ≠ a →
      (TurnsLeft (Γ.farEnd a - p) (Γ.farEnd b - p) (Γ.farEnd c - p) ↔
        TurnsLeft (φ (Γ.farEnd a) - φ p) (φ (Γ.farEnd b) - φ p) (φ (Γ.farEnd c) - φ p))) :
    PlaneWeb.IsRenaming φ.toEquiv Γ (imageWeb Γ φ hφ) :=
  ⟨fun e => ⟨e, rfl, rfl, rfl⟩, fun e => ⟨e, rfl, rfl, rfl⟩, hmid, horder⟩

/-- The share of the shift of the corner `k` by which the point `j` of its ladder moves: all of it
at the corner, five eighths next to it, an eighth at the other inner points. -/
def legWeight (k j : Fin 8) : ℝ :=
  if j = k then 1 else if j = k + 4 then 5 / 8 else if 4 ≤ j then 1 / 8 else 0

end FloerLinks.InnerMoves

end
