/-
The open ball of a straightened handlebody preserves orientation.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.SignatureEmbedding
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Opening
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# The orientation of the ball of a straightened handlebody

The ball less finitely many flat discs is connected, and a homeomorphism of space that fixes a
point outside the ball preserves orientation in the sense of local degree.  So if a map of the
dotted ball agrees with such a homeomorphism on one open set, its composite with a smooth positive
map of the hollow ball preserves orientation in that sense at every point.

## Main results

* `Kirby.isPreconnected_ball_diff_flatDiscs`
* `Kirby.IsStraightened.isTopologicallyOrientationPreservingAt`
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The open ball less finitely many flat discs is connected. -/
theorem isPreconnected_ball_diff_flatDiscs {S : Set ℂ} (hS : S.Finite) :
    IsPreconnected (ball (0 : E4) 1 \ {p | ∃ b ∈ S, secondCoord p = b}) := by
  let e : ℂ ≃ₜ ↥(ball (0 : ℂ) 1) := Homeomorph.unitBall
  have hdisc : IsPreconnected (ball (0 : ℂ) 1 \ S) := by
    have hc := ((hS.preimage (Subtype.val_injective.comp e.injective).injOn).countable
      |>.isPathConnected_compl_of_one_lt_rank (E := ℂ)
        (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
    convert hc.image (fun z => (e z : ℂ)) (continuous_subtype_val.comp e.continuous).continuousOn
    ext w
    refine ⟨fun hw => ⟨e.symm ⟨w, hw.1⟩, by simp [hw.2], by simp⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨(e z).2, hz⟩
  convert ((convex_ball (0 : ℂ) 1).isPreconnected.prod hdisc).image overDisc
    continuous_overDisc.continuousOn
  ext p
  constructor
  · rintro ⟨hp, hS'⟩
    have h1 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p, mem_ball_zero_iff.1 hp]
    rw [DottedCircle.norm_sq_eq] at h1
    have h2 : 0 < 1 - ‖secondCoord p‖ ^ 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    refine ⟨(⟨p 0 / √(1 - ‖secondCoord p‖ ^ 2), p 1 / √(1 - ‖secondCoord p‖ ^ 2)⟩,
      secondCoord p), ⟨?_, mem_ball_zero_iff.2 ((norm_secondCoord_le p).trans_lt
        (mem_ball_zero_iff.1 hp)), fun h => hS' ⟨_, h, rfl⟩⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      have h5 : ‖(⟨p 0 / √(1 - ‖secondCoord p‖ ^ 2),
          p 1 / √(1 - ‖secondCoord p‖ ^ 2)⟩ : ℂ)‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq, div_pow, div_pow, Real.sq_sqrt h2.le,
          ← add_div, div_lt_one h2]
        linarith
      exact (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h5)).2
    · ext i
      fin_cases i
      · exact mul_div_cancel₀ _ (Real.sqrt_pos.2 h2).ne'
      · exact mul_div_cancel₀ _ (Real.sqrt_pos.2 h2).ne'
      · rfl
      · rfl
  · rintro ⟨⟨ζ, w⟩, ⟨hζ, hw, hwS⟩, rfl⟩
    have hsc : secondCoord (overDisc (ζ, w)) = w := rfl
    refine ⟨?_, fun ⟨b, hb, hwb⟩ => hwS (hsc ▸ hwb ▸ hb)⟩
    have h1 := mem_ball_zero_iff.1 hw
    have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h4 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.1 hζ]
    rw [Complex.sq_norm, Complex.normSq_apply] at h4
    rw [mem_ball_zero_iff]
    have h5 : ‖overDisc (ζ, w)‖ ^ 2 < 1 := by
      rw [DottedCircle.norm_sq_eq, hsc]
      change (√(1 - ‖w‖ ^ 2) * ζ.re) ^ 2 + (√(1 - ‖w‖ ^ 2) * ζ.im) ^ 2 + ‖w‖ ^ 2 < 1
      rw [mul_pow, mul_pow, Real.sq_sqrt h2.le]
      nlinarith
    exact (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h5)).2

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {S : Set ℂ} {ε : ℝ}
  {F : Canon.SpatialFramedLink} {SF : Finset (Fin F.numComponents)}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {Δ : Fin F.numComponents → ℂ → E3}
  {k : {i // i ∉ SF} ≃ Fin m} {z₀ : ℂ} {hz : ‖z₀‖ ≤ 1 / 2} {H : E4 → E4}
  {φ : Trace.hollow t S ε → W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W}

/-- The ball of a straightened handlebody preserves orientation in the sense of local degree if
the hollow ball goes smoothly and positively into the manifold and the straightening agrees on one
open set with a homeomorphism of space that is the identity outside the ball. -/
theorem IsStraightened.isTopologicallyOrientationPreservingAt
    (hF : IsStraightened t S ε F SF τ Δ k hz H) (hc : IsHollowCopy t S ε φ g η)
    (o : Manifold.Orientation (𝓡 4) W) (hgs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g
      (interior (hollowBall S ε)))
    (hgpos : ∀ p ∈ interior (hollowBall S ε),
      (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (hball : IsPreconnected (F.toLink.dottedBall SF Δ)) (G : E4 ≃ₜ E4)
    (hG : ∀ p, 1 ≤ ‖p‖ → G p = p) {U : Set E4} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUsub : U ⊆ F.toLink.dottedBall SF Δ) (hU : ∀ p ∈ U, H p = G p) :
    ∀ x ∈ F.toLink.dottedBall SF Δ, Canon.IsTopologicallyOrientationPreservingAt
      (Canon.standardOrientation 4) o.toOther (g ∘ H) x := by
  set o₀ : Canon.ManifoldOrientation (𝓡 4) E4 := Canon.standardOrientation 4
  obtain ⟨u, hu⟩ := hUne
  have hint : G u ∈ interior (hollowBall S ε) := hU u hu ▸ hF.bijOn.mapsTo (hUsub hu)
  -- the homeomorphism
  have hG' : Canon.IsTopologicallyOrientationPreservingAt o₀ o₀ G u := by
    set x₀ : E4 := EuclideanSpace.single 0 2
    have hx₀ : (1 : ℝ) < ‖x₀‖ := by simp [x₀]
    have hid : Canon.IsTopologicallyOrientationPreservingAt o₀ o₀ id x₀ :=
      Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
        (mem_univ _) continuousOn_id (injOn_id _) mdifferentiableAt_id (by
          rw [Canon.differential, mfderiv_id]
          exact Canon.preservesOrientation_id _)
    have hx : Canon.IsTopologicallyOrientationPreservingAt o₀ o₀ G x₀ :=
      hid.congr (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hx₀)
          fun p hp => (hG p (le_of_lt hp)).symm)
    exact (hx.isTopologicallyOrientationPreserving G.continuous G.injective).at u
  have hg : Canon.IsTopologicallyOrientationPreservingAt o₀ o.toOther g (G u) :=
    Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_interior hint
      (hc.continuousOn_ball.mono interior_subset) (hc.injOn_ball.mono interior_subset)
      ((hgs.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_interior.mem_nhds hint)) (by
        have := (Manifold.Orientation.preservesAt_iff_other _ o g (G u)).1 (hgpos _ hint)
        rw [← Manifold.Orientation.toOther_orient (Manifold.Orientation.euclidean 4) (G u),
          Manifold.Orientation.toOther_euclidean] at this
        exact this)
  have hψu : Canon.IsTopologicallyOrientationPreservingAt o₀ o.toOther (g ∘ H) u :=
    ((Canon.isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ u)
      G.continuous.continuousOn G.injective.injOn isOpen_interior hint
      (hc.continuousOn_ball.mono interior_subset) (hc.injOn_ball.mono interior_subset) hG').2
        hg).congr (Filter.eventuallyEq_of_mem (hUo.mem_nhds hu) fun p hp => by
          show g (G p) = g (H p)
          rw [hU p hp])
  intro x hx
  refine (hball.induction₂ (fun y z => Canon.IsTopologicallyOrientationPreservingAt o₀ o.toOther
      (g ∘ H) y ↔ Canon.IsTopologicallyOrientationPreservingAt o₀ o.toOther (g ∘ H) z)
    (fun y hy => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm)
    (hUsub hu) hx).1 hψu
  exact nhdsWithin_le_nhds ((Canon.IsTopologicallyOrientationPreservingAt.eventually_iff
    (Canon.Link.isOpen_dottedBall hF.discs)
    ((hF.continuousOn_comp hc).mono subset_union_left) (hF.injOn_comp hc) hy).mono
      fun z hz => hz.symm)

end Kirby

end
