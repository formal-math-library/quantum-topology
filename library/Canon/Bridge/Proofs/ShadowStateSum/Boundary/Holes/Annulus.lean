import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Holes.Twists
import Canon.BordismPresentation.GenusZero.Proofs.RigidIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.DiscMotion

/-!
# The annulus with free boundary circles

A homeomorphism of the plane that fixes the central hole and the outside is pushed, up to turns
about the centre, to the end of a motion of that one point in the disc; the path of the point is
contracted in the disc, and the turns die when the hole may rotate.

## Main results

* `Canon.isotopicThrough_keeping_annulus`: such a homeomorphism is isotopic to the identity
  keeping the discs.
-/

open Set Metric Function unitInterval
open BordismPresentation.GenusZero Surface
open scoped Real

noncomputable section

namespace Canon

/-- The centre of the one hole of the annulus. -/
def annulusCentre : Unit → ℂ := fun _ => 0

/-- The central hole in the disc of radius `7/4` forms a layout. -/
theorem holeLayout_annulus : HoleLayout annulusCentre (7 / 4) where
  sep i j h := absurd (Subsingleton.elim i j) h
  inside i := by norm_num [annulusCentre]
  real i := by simp [annulusCentre]
  pos := by norm_num

/-- Turns about the centre with inner radii from `δ` up to `1/2` are isotopic, fixing the small
disc, if they make whole turns. -/
theorem isotopicThrough_turn_radii {δ d : ℝ} (hδ : 0 < δ) (hδ4 : 4 * δ ≤ 1 / 2) (hd : d ≤ δ)
    (m : ℤ) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (heldSet annulusCentre (7 / 4) d))
      (Planar.turnHomeo 0 (2 * π * m) δ (2 * δ))
      (Planar.turnHomeo 0 (2 * π * m) (1 / 2) (3 / 5)) := by
  let a : I → ℝ := fun u => (1 - (u : ℝ)) * δ + u * (1 / 2)
  let b : I → ℝ := fun u => (1 - (u : ℝ)) * (2 * δ) + u * (3 / 5)
  have hab : ∀ u, a u < b u ∧ δ ≤ a u ∧ b u ≤ 3 / 5 := fun u => by
    obtain ⟨h0, h1⟩ := u.2
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a, b] <;> nlinarith
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => Planar.turn 0 (2 * π * m) (a q.1) (b q.1) q.2, ?_⟩, fun z => ?_, fun z => ?_,
      fun u => ⟨Planar.turnHomeo 0 (2 * π * m) (a u) (b u), fun z hz => ?_, fun z => rfl⟩⟩
  · have hp : Continuous fun q : I × ℂ => Planar.profile (a q.1) (b q.1) ‖q.2 - 0‖ := by
      unfold Planar.profile
      refine continuous_const.max (continuous_const.min (Continuous.div ?_ ?_ fun q =>
        (sub_pos.2 (hab q.1).1).ne')) <;> simp only [a, b] <;> fun_prop
    unfold Planar.turn
    fun_prop
  · simp [a, b, Planar.turnHomeo]
  · simp [a, b, Planar.turnHomeo]
  · rcases mem_heldSet.1 hz with h | ⟨i, h⟩
    · exact Planar.turn_of_ge (hab u).1 (by rw [sub_zero]; linarith [(hab u).2.2])
    · show Planar.turn 0 _ _ _ z = z
      rw [Planar.turn_of_le (hab u).1 (by
          simp only [annulusCentre, sub_zero] at h ⊢; linarith [(hab u).2.1]),
        show ((2 * π * m : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) by
          push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
      simp

/-- **The annulus.**  A homeomorphism fixing the outside and the hole is isotopic to the identity
through homeomorphisms that keep the discs. -/
theorem isotopicThrough_keeping_annulus {g : ℂ ≃ₜ ℂ}
    (hg : g ∈ Homeomorph.fixing (heldSet annulusCentre (7 / 4) (1 / 2))) :
    Homeomorph.IsotopicThrough (keepingGroup annulusCentre (7 / 4)) g 1 := by
  have hball : ∀ (i : Unit) (r : ℝ), r < 7 / 4 → closedBall (annulusCentre i) r ⊆ ball 0 (7 / 4) :=
    fun i r hr => closedBall_subset_ball hr
  obtain ⟨δ, F, m, T, hδ, hδ4, hFc, hF0, hFR, hFt, hT, hTo, hiso⟩ :=
    exists_translating_motion (p := annulusCentre) (R := 7 / 4) (r := 1 / 2) one_half_pos
      (fun i j h => absurd (Subsingleton.elim i j) h) (fun i => hball i _ (by norm_num))
      (o := Complex.I) (by norm_num [mem_ball_zero_iff])
      (fun i => by norm_num [annulusCentre]) hg
  have hTe : T = Planar.turnHomeo 0 (2 * π * m ()) δ (2 * δ) := Homeomorph.ext fun z => by
    by_cases hz : z ∈ closedBall (annulusCentre ()) (1 / 2 / 2)
    · exact hT () z hz
    · rw [hTo z fun _ => hz]
      rw [mem_closedBall_iff_norm, not_le] at hz
      exact (Planar.turn_of_ge (a := (0 : ℂ)) (by linarith)
        (by simp only [annulusCentre] at hz; linarith)).symm
  have hout : ∀ t z, 7 / 4 ≤ ‖z‖ → F t z = z := fun t z hz =>
    hFR t z (by simpa [mem_ball_zero_iff] using hz)
  have hlt : ∀ t, ‖F t 0‖ < 7 / 4 := fun t => by
    by_contra hc
    have hz := (F t).injective (hout t _ (not_lt.1 hc))
    rw [hz, norm_zero] at hc
    norm_num at hc
  have hone : F 1 0 = 0 := by
    have h1 := hiso.mem_right 0 (mem_heldSet.2 (Or.inr ⟨(), by simpa [annulusCentre] using hδ.le⟩))
    rwa [Homeomorph.mul_apply, hTe, show Planar.turnHomeo 0 (2 * π * m ()) δ (2 * δ) 0 = 0 by
      simp [Planar.turnHomeo, Planar.turn]] at h1
  have hc0 : Continuous fun t => F t 0 := hFc.comp (continuous_id.prodMk continuous_const)
  let C : I → I → Unit → ℂ := fun u t _ => ((1 - (u : ℝ) : ℝ) : ℂ) * F t 0
  obtain ⟨d, hd, hFiso⟩ :=
    IsDiscMotion.smallIsotopic_of_homotopy (p := annulusCentre) (R := 7 / 4) (d := δ) (d' := δ)
      (α := 1) (β := 1) (F := F) (F' := fun _ => 1) C
      (continuous_pi fun _ => by fun_prop)
      (fun u t i j _ => Subsingleton.elim i j)
      (fun u t _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 u.2.2)]
        nlinarith [hlt t, norm_nonneg (F t 0), u.2.1])
      (fun u _ => by simp [C, hF0, annulusCentre]) (fun u _ => by simp [C, hone, annulusCentre])
      ⟨hFc, hF0, hout, fun t i w hw => by
        have := hFt t i w (by simpa [annulusCentre] using hw)
        simpa [C, hF0, annulusCentre] using this⟩
      ⟨continuous_snd, rfl, fun _ _ _ => rfl, fun t i w _ => by simp [C]⟩ hδ hδ
  have h1 : Homeomorph.IsotopicThrough (Homeomorph.fixing (heldSet annulusCentre (7 / 4) (min d δ)))
      (F 1) 1 := isotopicThrough_fixing_of_translating (le_min hd.le hδ.le)
    (isotopicThrough_mono (translatingGroup_mono (min_le_left _ _)) hFiso)
  have h2 : Homeomorph.IsotopicThrough (Homeomorph.fixing (heldSet annulusCentre (7 / 4) (min d δ)))
      g (Planar.turnHomeo 0 (2 * π * m ()) (1 / 2) (3 / 5)) := by
    refine (isotopicThrough_heldSet_anti (min_le_right d δ) hiso).trans ?_
    rw [hTe]
    simpa using h1.mul (isotopicThrough_turn_radii hδ hδ4 (min_le_right d δ) (m ()))
  have hg' : Planar.turnHomeo 0 (2 * π * m ()) (1 / 2) (3 / 5) ∈
      Homeomorph.fixing (heldSet annulusCentre (7 / 4) (1 / 2)) := fun z hz => by
    rcases mem_heldSet.1 hz with h | ⟨i, h⟩
    · exact Planar.turn_of_ge (by norm_num) (by rw [sub_zero]; linarith)
    · show Planar.turn 0 _ _ _ z = z
      rw [Planar.turn_of_le (a := (0 : ℂ)) (by norm_num) h,
        show ((2 * π * m () : ℝ) : ℂ) * Complex.I = (m () : ℂ) * (2 * π * Complex.I) by
          push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
      simp
  refine (isotopicThrough_mono fixing_heldSet_le_keepingGroup
    (isotopicThrough_heldSet_of_le (lt_min hd hδ) (by linarith [min_le_right d δ])
      (show (1 : ℝ) / 2 < 3 / 5 by norm_num) (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i => hball i _ (by norm_num)) hg hg' h2)).trans ?_
  exact holeLayout_annulus.isotopicThrough_turn_one () _

end Canon

end
