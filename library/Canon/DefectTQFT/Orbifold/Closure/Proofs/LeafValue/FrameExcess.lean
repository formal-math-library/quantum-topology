/-
The excess of the profile at points of the band in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightLegs

/-!
# The excess at points of the band in the ray frame

The straight point of a point of the rounded handlebody lies in the quadrilateral of the
reference.  The profile of the outer circle there is at least that of the handlebody, and equal to
it away from the holes.  So along the band away from the holes the excess of that profile over
the square of the time is the level of the height.

## Main results

* `FurtherProofs.Orbifold.referenceChart_excess`: the two profiles at the straight point.
* `FurtherProofs.Orbifold.hasExcess_frameRead_of_far`: away from the holes it is the level.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (collapse collapse_of_far norm_collapse_sub_lt)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open Canon.HandlebodyProfile (edge bump)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ}

/-- A point near a slot stays near it under the folding. -/
theorem norm_referenceFold_sub_le {z : ℂ} (hz : ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖) {k : Fin g}
    (hk : ‖z - k.val‖ ≤ 207 / 500) : ‖referenceFold g z - k.val‖ ≤ 207 / 500 := by
  have h := (holeShrink_near_iff hz k).2 hk
  rw [referenceFold]
  rcases lt_or_ge ‖holeShrink g z - slots g k‖ (1 / 10) with h' | h'
  · have := norm_collapse_sub_lt (isCentres_slots g) h'
    simp only [slots] at this ⊢
    linarith
  · rw [collapse_of_far fun j => ?_]
    · exact h
    · rcases eq_or_ne j k with rfl | hj
      · exact h'
      · have := one_le_norm_sub_add (z := holeShrink g z) hj
        simp only [slots] at h' ⊢
        linarith

/-- **At the straight point of a point of the rounded handlebody**: it is inside the quadrilateral,
the profile of the outer circle is at least the profile there, and equal to it away from the
holes. -/
theorem referenceChart_excess {p : ℝ × ℝ × ℝ} (hp : p ∈ openRounded g) :
    |quadAcross g (referenceChart g N p - 1)| + |quadUp g (referenceChart g N p - 1)| < 1 ∧
      planeProfile g (p.1, p.2.1) ≤ rimProfile g N (referenceChart g N p - 1) ∧
      ((∀ k : Fin g, 3 / 2 ≤ ‖planePoint (p.1, p.2.1) - 3 * ((k.val : ℂ) + 1)‖ ^ 2) →
        rimProfile g N (referenceChart g N p - 1) = planeProfile g (p.1, p.2.1)) := by
  set u : ℝ × ℝ := (p.1, p.2.1) with hu
  obtain ⟨hR, ⟨hq, -⟩, hz⟩ :=
    discInverse_inside (N := N) (u := u) ((sq_nonneg _).trans_lt hp)
  have hW := (discInverse_spec (N := N) hR.le).2
  set z := discInverse g N (planePoint u)
  have hw : referenceChart g N p - 1 = referenceFold g z := add_sub_cancel_right _ _
  rw [hw]
  by_cases hn : ∃ k : Fin g, ‖z - k.val‖ ≤ 207 / 500
  · obtain ⟨k, hk⟩ := hn
    have hk' := norm_referenceFold_sub_le (fun j => (hz j).le) hk
    obtain ⟨hin, he⟩ := discMap_sub_slot (N := N) k hk'
    set w := referenceFold g z
    have hkg : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
    have hg : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
    have hflat : rimProfile g N w = edge := by
      have hd : ‖discMap g N w‖ ≤ 3 * (g : ℝ) + 621 / 500 := by
        rw [eq_add_of_sub_eq he]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat,
          show ((k.val : ℂ) + 1) = ((k.val + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
        push_cast
        linarith
      rw [rimProfile, Canon.HandlebodyProfile.bump_of_nonpos, sub_zero]
      have := pow_le_pow_left₀ (norm_nonneg _) hd 2
      simp only [discRadius]
      nlinarith
    refine ⟨hin, hflat ▸ planeProfile_le_edge u, fun hfar => ?_⟩
    have hd : ‖planePoint u‖ ≤ 3 * (g : ℝ) + 621 / 500 := by
      rw [← hW, eq_add_of_sub_eq (discMap_sub_slot (N := N) k hk).2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat,
        show ((k.val : ℂ) + 1) = ((k.val + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      push_cast
      linarith
    rw [hflat, planeProfile_eq_of_far hfar, Canon.HandlebodyProfile.bump_of_nonpos, sub_zero]
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    simp only [discRadius]
    nlinarith
  · push Not at hn
    have hfix : referenceFold g z = z := by
      rw [referenceFold, holeShrink_far fun k => (hn k).le]
      exact collapse_of_far fun k => by
        simp only [slots]
        linarith [hn k]
    rw [hfix]
    refine ⟨(norm_discMap hq).2.1 (hW ▸ hR), ?_, fun hfar => ?_⟩
    · rw [rimProfile, hW, planeProfile, Canon.HandlebodyProfile.profile, Fintype.sum_option]
      have hn' : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := fun v => by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have e : Canon.HandlebodyProfile.factor g none (Skein.ofCoords3 (u.1, u.2, 0)) =
          discRadius g ^ 2 - ‖planePoint u‖ ^ 2 := by
        simp [Canon.HandlebodyProfile.factor, Skein.ofCoords3_apply, discRadius, hn', planePoint]
      rw [e]
      linarith [Finset.sum_nonneg fun (k : Fin g) (_ : k ∈ Finset.univ) =>
        Canon.HandlebodyProfile.bump_nonneg
          (1 - 2 * Canon.HandlebodyProfile.factor g (some k) (Skein.ofCoords3 (u.1, u.2, 0)))]
    · rw [rimProfile, hW, planeProfile_eq_of_far hfar]

variable {μ : ℝ} {cl : ℝ → ℝ}

/-- The excess of the plane profile on the band is the level of the height. -/
theorem planeProfile_bandMap (hc : IsBandLevel g μ cl)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    planeProfile g ((bandMap hc z).1.1, (bandMap hc z).1.2.1) - (bandMap hc z).1.2.2 ^ 2 =
      cl (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 := by
  have e : planeProfile g ((bandMap hc z).1.1, (bandMap hc z).1.2.1) =
      Canon.HandlebodyProfile.profile g (Skein.ofCoords3 (bandMap hc z).1) :=
    Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])
  rw [← rounded_bandMap hc z, e, Canon.HandlebodyProfile.rounded]
  simp [Skein.ofCoords3]

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
  (hK : IsRegionChart (reference_le g) δ (referenceChart g N)) (R : ℝ × ℝ → ℝ × ℝ)
  (hc : IsBandLevel g μ cl) {z : (BordismB.cylinder (atomSurface g).surface).carrier}

include hK

/-- **Away from the holes it is the level of the height.** -/
theorem hasExcess_frameRead_of_far
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1)
    (hfar : ∀ k : Fin g, 3 / 2 ≤
      ‖planePoint ((bandMap hc z).1.1, (bandMap hc z).1.2.1) - 3 * ((k.val : ℂ) + 1)‖ ^ 2) :
    HasExcess R g N (frameRead N R hc z)
      (· = cl (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1) := by
  obtain ⟨hq, -, heq⟩ :=
    referenceChart_excess (N := N) (referenceChart_mem_openHexagon hK hc hz).1
  refine ⟨_, hq, by rw [sub_add_cancel]; rfl, ?_⟩
  rw [← planeProfile_bandMap hc z, heq hfar]
  simp only [frameRead, add_sub_cancel_left,
    mul_div_cancel₀ _ (show 2 * √edge ≠ 0 by positivity [Canon.HandlebodyProfile.edge_pos])]

end FurtherProofs.Orbifold

end
