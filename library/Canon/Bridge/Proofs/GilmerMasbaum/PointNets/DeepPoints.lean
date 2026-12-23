/-
Points of the middle plane off the collars of the boundary circles lie in the core.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Sectors

/-!
# Deep points of the middle plane

The profile of the standard handlebody falls only near the boundary circles, and equally near all
of them.  So when a depth meets the middle plane only within a window of the outer circle, it meets
it only within the same windows of all circles: the points of the plane beyond these are in the
open core at that depth.

## Main results

* `GilmerMasbaum.mem_openCore_of_le_factor`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval)
open Canon.HandlebodyProfile
open Canon.StandardPair (height)
open Canon.BHMVPlanar (crossWindow crossWindow_mem)

variable {g : ℕ}

/-- Unsqueezing a point of the middle plane gives it the level of its profile. -/
theorem rounded_unsqueeze_of_middle {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 1 / 2) :
    rounded g (unsqueeze g v) = profile g v := by
  rw [rounded, profile_unsqueeze]
  simp [unsqueeze, hv]

/-- A point beyond the windows of all circles has at least the level at their inner edge. -/
theorem edge_sub_bump_le_profile {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ k, crossWindow g ≤ factor g k v) :
    edge - bump (1 - 2 * crossWindow g) ≤ profile g v := by
  rw [profile, sub_le_sub_iff_left]
  by_cases hall : ∀ k, 1 / 2 ≤ factor g k v
  · rw [Finset.sum_eq_zero fun k _ => bump_of_nonpos (by linarith [hall k])]
    exact bump_nonneg _
  · obtain ⟨k, hk⟩ := not_forall.1 hall
    rw [not_le] at hk
    rw [Finset.sum_eq_single k (fun l _ hl => bump_of_nonpos
      (by linarith [one_le_factor (q := v) (show factor g k v < 1 by linarith) (Ne.symm hl)]))
      fun h => absurd (Finset.mem_univ k) h]
    exact strictMonoOn_bump.monotoneOn (mem_Ici.2 (by linarith [h k]))
      (mem_Ici.2 (by linarith [(crossWindow_mem g).2])) (by linarith [h k])

variable {S : BordismB.ClosedOrientedManifold 2}
  (e : S.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)

/-- **Deep points of the plane**: beyond the windows of all circles they are in the open core at
every depth which meets the plane only in the window of the outer circle. -/
theorem mem_openCore_of_le_factor
    (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) {w : ℝ}
    (hw : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 1 / 2) (h : ∀ k, crossWindow g ≤ factor g k v) :
    v ∈ openCore (rimCollar e) w := by
  have hc := isBoundaryCollar_rimCollar e he
  obtain ⟨hw0, -, hw2, hwl⟩ := rimRadius_spec g w
  have hlt : rayLevel g (rimRadius g w) < profile g v := by
    refine lt_of_lt_of_le ?_ (edge_sub_bump_le_profile h)
    rw [rayLevel]
    refine sub_lt_sub_left (strictMonoOn_bump (mem_Ici.2 ?_) (mem_Ici.2 ?_) (by linarith)) _
    · linarith [(crossWindow_mem g).2]
    · linarith
  have hpos : 0 < rayLevel g (rimRadius g w) := hwl ▸
    mul_pos (Canon.StandardCollar.level_spec g).1 (sub_pos.2 (height w).2.2)
  have hmem : v ∈ standardHandlebodyUnion [g] :=
    mem_handlebody.2 ⟨hpos.trans hlt, by rw [hv]; norm_num, by rw [hv]; norm_num⟩
  have hcore : v ∈ collarCore (rimCollar e) w := by
    refine ⟨⟨v, hmem⟩, fun hz => ?_, rfl⟩
    rw [image_rimCollar, Canon.StandardCollar.mem_image_collar_upper,
      rounded_unsqueeze_of_middle hv, ← hwl] at hz
    exact lt_asymm hz hlt
  by_contra hn
  obtain ⟨⟨u, x⟩, hq⟩ := exists_lineCollar_eq hcore hn
  have hwu : w ≤ u := (lineCollar_mem_collarCore_iff hc).1 (hq ▸ hcore)
  rw [← hq, lineCollar_mem_openCore_iff hc, not_lt] at hn
  obtain rfl : u = w := le_antisymm hn hwu
  have hl := Canon.StandardCollar.rounded_unsqueeze_collar g (e x, height u)
  rw [show ((Canon.StandardCollar.collar g (e x, height u) : standardHandlebodyUnion [g]) :
    EuclideanSpace ℝ (Fin 3)) = v from hq, rounded_unsqueeze_of_middle hv, ← hwl] at hl
  exact hlt.ne' hl

end GilmerMasbaum

end
