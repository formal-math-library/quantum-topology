/-
The link at rest of a closed braid.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Arc
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Levels
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.RoundedClosure
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.PlaneChange

/-!
# A link at rest for every closed braid

The drawn closure of a braid word is rounded and bent, with small parameters.  Then the strand of
the outermost slot holds a turned arc over the rest, and for a steep slope the link is at rest:
the levels of the rest turn simply, rise at the crossings and tell them apart.

## Main results

* `FloerLinks.Sweep.exists_sweepRest`: **the link at rest**, drawn as the closure.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- **The link at rest of a closed braid**, with its drawing and a point at the top node of the
strand of the outermost slot. -/
theorem exists_sweepRest {n r : ℕ} {w : List (Fin (r - 1) × Bool)} {f : Fin n → Fin r}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hB : Braid.IsClosedBraidFrom w f B) {c : Fin n}
    (hc : (f c : ℕ) = 0) :
    ∃ (L M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (a b : ℝ) (ρ : ℝ → ℝ)
      (c₀ θ₁ θ₂ : ℝ) (hh : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      IsSweepRest L M i a b ρ c₀ θ₁ θ₂ ∧ Draws (diagram w) M hh ∧
      ∃ θ, planeProj (M i θ) = hh (node w 0 (f c)) := by
  obtain ⟨K, h, turnOf, T, hK, hd, θ₀, hθ₀⟩ := exists_roundedClosure hB hc
  obtain ⟨δ₀, hδ₀, hbend⟩ := exists_planeChange_bend
  have hA := hK.halfLength_pos
  have hr := hK.one_le_r
  -- the parameters
  set s : ℝ := 1 / (64 * r * halfLength w + 64) with hs_def
  have hden : 64 < 64 * (r : ℝ) * halfLength w + 64 := by
    have : 0 < 64 * (r : ℝ) * halfLength w := by positivity
    linarith
  have hs : 0 < s := one_div_pos.2 (by linarith)
  have hs₁ : s < 1 := by rw [hs_def, div_lt_one (by linarith)]; linarith
  have hsA : 64 * (r : ℝ) * halfLength w * s < 1 := by
    rw [hs_def, ← mul_div_assoc, mul_one, div_lt_one (by linarith)]
    linarith
  set δ : ℝ := min (δ₀ / 2) (s / 16) with hδ_def
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨g, hg, hgv⟩ := hbend w.length (halfLength w) (gapMiddle r) s δ hA hs hs₁ hδ
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨M, hM, hdM⟩ := hg.exists_changed hd hs
  have hgv' : ∀ p, g p = closureBend w s δ p := hgv
  have hb : IsBentClosure w K M s δ :=
    { scale_pos := hs
      scale_small := hsA
      band_pos := hδ
      band_small := by linarith [min_le_right (δ₀ / 2) (s / 16)]
      bend_injective := fun p q e => g.injective (by rw [hgv', hgv', e])
      value := fun j θ => by rw [hM, hgv'] }
  -- the ends of the arc
  obtain ⟨h01, -, -, -, h45, -⟩ := hK.ordered
  have hx : Continuous fun t => K c t 0 := (contDiff_coord K c 0).continuous
  have hgap : 1 / 4 < gapMiddle r ∧ gapMiddle r < 2 * (r : ℝ) - 1 / 8 := by
    rw [gapMiddle]; constructor <;> linarith
  obtain ⟨a, haI, ha'⟩ := intermediate_value_Icc h01.le hx.continuousOn
    (show gapMiddle r ∈ Icc (K c (T 0) 0) (K c (T 1) 0) from
      ⟨by linarith [hK.right_ends.1], by linarith [hK.right_ends.2]⟩)
  obtain ⟨b, hbI, hb'⟩ := intermediate_value_Icc' h45.le hx.continuousOn
    (show gapMiddle r ∈ Icc (K c (T 5) 0) (K c (T 4) 0) from
      ⟨by linarith [hK.left_ends.2], by linarith [hK.left_ends.1]⟩)
  have ha : a ∈ Ioo (T 0) (T 1) :=
    ⟨lt_of_le_of_ne haI.1 fun e => by rw [← e] at ha'; linarith [hK.right_ends.1],
      lt_of_le_of_ne haI.2 fun e => by rw [e] at ha'; linarith [hK.right_ends.2]⟩
  have hb₁ : b ∈ Ioo (T 4) (T 5) :=
    ⟨lt_of_le_of_ne hbI.1 fun e => by rw [← e] at hb'; linarith [hK.left_ends.1],
      lt_of_le_of_ne hbI.2 fun e => by rw [e] at hb'; linarith [hK.left_ends.2]⟩
  obtain ⟨L, ρ, θ₁, θ₂, hL, hρ, hcyc, hMa, hMb, hcrest, hle, hmem, hfar, honly, hnd⟩ :=
    hb.exists_turnedArc hK ha ha' hb₁ hb'
  obtain ⟨c₁, hc₁, hsteep⟩ := hb.exists_steep hK ha ha' hb₁ hb'
  obtain ⟨hmorse, hfwd, hapart⟩ :=
    hsteep (min c₁ (1 / 2)) (lt_min hc₁ one_half_pos) (min_le_left _ _)
  refine ⟨L, M, c, a, b, ρ, min c₁ (1 / 2), θ₁, θ₂, h.trans g, ⟨hL, hρ, hcyc, hdM.2.1,
    lt_min hc₁ one_half_pos, min_le_right _ _, hMa, hMb, hcrest, hle, hmem, hfar, honly, hnd,
    hmorse, hfwd, hapart⟩, hdM, θ₀, ?_⟩
  show planeProj (M c θ₀) = g (h (node w 0 (f c)))
  rw [hM, ← hθ₀]
  simp [planeProj]

end FloerLinks.Sweep
