/-
A neighbourhood of the link which the levels enter only across the middle tubes.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LevelPlace
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic

/-!
# A clear neighbourhood of the link

The clear set is made of the space well below the plane and, over each box, the points under the
plane away from both arcs. It is closed, misses the link, and contains every level of a white disc
except the points near the middle of an undercrossing arc, which are outside the round tube there.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.carrier_toSphere_subset_clearNhd`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.levelMap_mem_clearSet_or`
-/

open Real Set

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

open SkeinStructure.StateSurface

variable {h : ℝ → ℝ} {r c s p t : ℝ}

/-- The square of the distance that is clear of an arc. -/
def clearance : ℝ := (crossingWidth * outer / 16) ^ 2

/-- The levels at a crossing keep near the lower end of the band sideways, outside the tube, and
far from it where the tube is not round. -/
theorem levelPoint_near (hh : IsHeight bandProfile crossingWidth) (hr : r ∈ Ioo 0 outer)
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ∈ Icc (3 / 2) reach) :
    |(levelPoint bandProfile r crossingWidth s p t).2.1 + p| ≤ 5 / 16 ∧
      (r * halfLength (bandProfile p) p) ^ 2 ≤
        ((levelPoint bandProfile r crossingWidth s p t).2.1 + p) ^ 2 +
          ((levelPoint bandProfile r crossingWidth s p t).2.2 + bandProfile p) ^ 2 ∧
      (1 / 2 < |p| → (outer / 8) ^ 2 ≤
        ((levelPoint bandProfile r crossingWidth s p t).2.1 + p) ^ 2 +
          ((levelPoint bandProfile r crossingWidth s p t).2.2 + bandProfile p) ^ 2) := by
  have hL := hh.halfLength_le hp
  have hL0 := halfLength_pos (hh.ne_zero p)
  set L := halfLength (bandProfile p) p with hLdef
  have hpL : |p| ≤ L := by
    rw [hLdef, halfLength, ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg (bandProfile p)])
  have hrL : (r * L) ^ 2 ≤ (outer * L) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hr.1.le hL0.le) (mul_le_mul_of_nonneg_right hr.2.le hL0.le) 2
  have hfar : 1 / 2 < |p| → (outer / 8) ^ 2 ≤ (outer * L) ^ 2 := fun hp2 =>
    pow_le_pow_left₀ (by norm_num [outer]) (by simp only [outer]; linarith) 2
  -- below the knee
  have hlow : ∀ {w z : ℝ}, |w| ≤ 7 / 2 → z ≤ -bandProfile p - outer * (L * cos (tilt p w)) →
      |stripPos bandProfile p w + p| ≤ 5 / 16 ∧
        (outer * L) ^ 2 ≤ (stripPos bandProfile p w + p) ^ 2 + (z + bandProfile p) ^ 2 := by
    intro w z hw hz
    have e : stripPos bandProfile p w + p = outer * (L * sin (tilt p w)) := by
      simp only [stripPos, hLdef]; ring
    have hc : 0 < cos (tilt p w) :=
      cos_pos_of_mem_Ioo (tilt_mem_of_le ((abs_le.2 hp).trans (by norm_num)) hw)
    refine ⟨?_, ?_⟩
    · rw [e, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (by norm_num [outer] : (0 : ℝ) < outer)]
      calc outer * (L * |sin (tilt p w)|) ≤ outer * (5 / 4 * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hL (abs_sin_le_one _) (abs_nonneg _)
              (by norm_num)) (by norm_num [outer])
        _ = 5 / 16 := by norm_num [outer]
    · have h2 : (outer * (L * cos (tilt p w))) ^ 2 ≤ (z + bandProfile p) ^ 2 := by
        rw [← neg_sq (z + _)]
        exact pow_le_pow_left₀ (by simp only [outer]; positivity) (by linarith) 2
      rw [e]
      nlinarith [sin_sq_add_cos_sq (tilt p w)]
  rcases le_or_gt |t| 2 with h2 | h2
  · rw [levelPoint_of_le h2]
    have hl0 : 0 ≤ leafParam t := by rw [leafParam_of_le h2]; linarith [ht.1]
    have hw := leafOf_mem_width hs t
    set τ := innerParam crossingWidth p (leafOf s t) with hτ
    rcases le_or_gt (leafParam t) 1 with h1 | h1
    · set l := leafParam t with hl
      set ρ := (1 - l) * innerRadius r τ + l * outer with hρdef
      obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
      have hρ : innerRadius r τ ≤ ρ ∧ ρ ≤ outer := by
        constructor <;> simp only [hρdef] <;> nlinarith
      rw [point_of_le_one h1]
      have h4 : ((bend bandProfile r crossingWidth p (leafOf s t) l).2.1 + p) ^ 2 +
          ((bend bandProfile r crossingWidth p (leafOf s t) l).2.2 + bandProfile p) ^ 2 =
          (ρ * L) ^ 2 := sectionPoint_dist_sq _ _ _ _
      have hρ0 : 0 ≤ ρ := (hr.1.le.trans e1).trans hρ.1
      refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), ?_, fun hp2 => ?_⟩
      · have : (ρ * L) ^ 2 ≤ (5 / 16) ^ 2 := pow_le_pow_left₀ (mul_nonneg hρ0 hL0.le)
          ((mul_le_mul hρ.2 hL hL0.le (by norm_num [outer])).trans (by norm_num [outer])) 2
        nlinarith [sq_nonneg ((bend bandProfile r crossingWidth p (leafOf s t) l).2.2 +
          bandProfile p)]
      · rw [h4]
        exact pow_le_pow_left₀ (mul_nonneg hr.1.le hL0.le)
          (mul_le_mul_of_nonneg_right (e1.trans hρ.1) hL0.le) 2
      · rw [h4]
        have hc := hh.pos
        have hc4 : crossingWidth ≤ 1 / 4 := mul_le_of_le_one_right (by norm_num) (profile_le_one _)
        have hk : 16 * π ≤ 4 * π / crossingWidth := by
          rw [le_div_iff₀ hc]
          nlinarith [pi_pos]
        have hex : 1 ≤ excess τ := by
          obtain ⟨w1, w2⟩ := hw
          simp only [width] at w1 w2
          rcases lt_abs.1 hp2 with h' | h'
          · rw [excess_of_ge (by simp only [hτ, innerParam]; nlinarith [pi_gt_three])]
            simp only [hτ, innerParam]
            nlinarith [pi_gt_three]
          · rw [excess_of_nonpos (by simp only [hτ, innerParam]; nlinarith [pi_gt_three])]
            simp only [hτ, innerParam]
            nlinarith [pi_gt_three]
        have hq : 1 / 2 ≤ excess τ / (1 + excess τ) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        have hi : outer / 4 ≤ innerRadius r τ := by
          simp only [innerRadius]
          nlinarith [hr.1, hr.2]
        refine pow_le_pow_left₀ (by norm_num [outer]) ?_ 2
        calc outer / 8 = outer / 4 * (1 / 2) := by ring
          _ ≤ ρ * L := mul_le_mul (hi.trans hρ.1) (by linarith) (by norm_num) hρ0
    · have hk := knee_eq hh p (leafOf s t)
      rw [point_of_one_lt h1, hk]
      have hz := knee_height_mem hh hp hw
      rw [hk] at hz
      obtain ⟨a, b⟩ := hlow (w := leafOf s t) (z := (2 - leafParam t) *
          (-bandProfile p - outer * (L * cos (tilt p (leafOf s t)))) +
          (leafParam t - 1) * floor (leafOf s t)) ((abs_le.2 hw).trans (by norm_num [width])) (by
        have := hz.1
        have hl2 : leafParam t ≤ 2 := min_le_left _ _
        nlinarith)
      exact ⟨a, hrL.trans b, fun hp2 => (hfar hp2).trans b⟩
  · rw [levelPoint_of_lt h2]
    obtain ⟨h1, h3, h4⟩ := slide_mem hs ⟨h2, ht.2⟩
    have hu : |slide s t| ≤ 7 / 2 := by
      have hr' : reach ≤ 7 / 2 := by norm_num [reach]
      by_cases h0 : 0 ≤ t
      · rw [h1 h0, abs_of_pos (by linarith [h4.1, hs.1])]
        exact h4.2.trans hr'
      · rw [h3 h0, abs_neg, abs_of_pos (by linarith [h4.1, hs.1])]
        exact h4.2.trans hr'
    obtain ⟨a, b⟩ := hlow (w := slide s t) (z := floor (2 + s)) hu (by
      have h5 := mul_le_mul hL (cos_le_one (tilt p (slide s t)))
        (cos_pos_of_mem_Ioo (tilt_mem_of_le ((abs_le.2 hp).trans (by norm_num)) hu)).le
        (by norm_num)
      simp only [floor, speed, outer, abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
      linarith [hh.le_quarter p, hs.2])
    exact ⟨a, hrL.trans b, fun hp2 => (hfar hp2).trans b⟩

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf
open scoped Manifold

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The points over the coordinates of a box that are under the plane and away from both arcs. -/
def clearBox : Set (ℝ × ℝ × ℝ) :=
  {P | P ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 0 ∧
    clearance ≤ (P.2.1 + P.1) ^ 2 + (P.2.2 + bandProfile P.1) ^ 2 ∧
    clearance ≤ (P.2.1 - P.1) ^ 2 + (P.2.2 - bandProfile P.1) ^ 2}

/-- The clear set: well below the plane, and the clear parts over the boxes. -/
def clearSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {P | P 2 ≤ -(3 / 4)} ∪ ⋃ x, X.boxSpace x '' clearBox

/-- The neighbourhood of the link in the sphere left by the clear set. -/
def clearNhd : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Knot.stereoInv '' X.clearSetᶜ

/-- The clear set is closed. -/
theorem isClosed_clearSet : IsClosed X.clearSet := by
  have hb := isHeight_bandProfile.continuous
  have hc : IsCompact clearBox :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_const (g := fun P : ℝ × ℝ × ℝ =>
        (P.2.1 + P.1) ^ 2 + (P.2.2 + bandProfile P.1) ^ 2) (by fun_prop)).inter
      (isClosed_le continuous_const (g := fun P : ℝ × ℝ × ℝ =>
        (P.2.1 - P.1) ^ 2 + (P.2.2 - bandProfile P.1) ^ 2) (by fun_prop)))
  have hz : Continuous fun P : EuclideanSpace ℝ (Fin 3) => P 2 := by fun_prop
  refine (isClosed_le hz continuous_const).union (isCompact_iUnion fun x => hc.image ?_).isClosed
  unfold boxSpace boxPlane
  exact liftHomeo.continuous.comp (((X.continuous_box x).comp (by fun_prop)).prodMk (by fun_prop))

/-- The neighbourhood left by the clear set is open. -/
theorem isOpen_clearNhd : IsOpen X.clearNhd :=
  Knot.isOpenEmbedding_stereoInv.isOpenMap _ X.isClosed_clearSet.isOpen_compl

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The link of a drawing with bands of height `1 / 4` misses the clear set. -/
theorem carrier_toSphere_subset_clearNhd (hL : D.IsProjectionOf L)
    (hax : ∀ x : D.crossings, ∀ u : ℝ, |u| ≤ 2 →
      L (X.overComp x) (X.overParam x + X.unit * u) =
        lift (X.box x (u, 0)) (1 / 4 * profile u) ∧
      L (X.underComp x) (X.underParam x + X.sgn x * (X.unit * u)) =
        lift (X.box x (0, u)) (-(1 / 4 * profile u)))
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0) :
    L.toSphere.carrier ⊆ X.clearNhd := by
  rw [Knot.Link.carrier_toSphere]
  refine image_mono fun P hP => ?_
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hP
  have hplane : ∀ {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ}, L i r = lift q z → D i r = q :=
    fun {q z} e => by rw [hL.1 i r, e]; ext j; fin_cases j <;> simp [vertProj, lift]
  have hval : ∀ {x : D.crossings} {p : ℝ × ℝ}, p ∈ wide → D i r = X.box x p →
      (p.2 = 0 ∧ L i r = lift (X.box x (p.1, 0)) (1 / 4 * profile p.1)) ∨
        (p.1 = 0 ∧ L i r = lift (X.box x (0, p.2)) (-(1 / 4 * profile p.2))) := by
    intro x p hp e
    rcases X.axes_of_mem x hp e with ⟨h0, hi, k, hk⟩ | ⟨h0, hi, k, hk⟩
    · refine Or.inl ⟨h0, ?_⟩
      rw [hi, show r = X.overParam x + X.unit * p.1 + k * (2 * Real.pi) by linarith,
        (L.periodic _).int_mul k _]
      exact (hax x p.1 (abs_le.2 hp.1)).1
    · refine Or.inr ⟨h0, ?_⟩
      rw [hi, show r = X.underParam x + X.sgn x * (X.unit * p.2) + k * (2 * Real.pi) by linarith,
        (L.periodic _).int_mul k _]
      exact (hax x p.2 (abs_le.2 hp.2)).2
  have hz : ∀ {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ}, lift q z 2 = z := fun {q z} => by
    simp [lift]
  rintro (hlow | hbox)
  · by_cases hb : ∃ x : D.crossings, D i r ∈ X.box x '' square
    · obtain ⟨x, p, hp, e⟩ := hb
      have h1 := profile_nonneg p.1
      have h2 := profile_le_one p.2
      rcases hval (square_subset_wide hp) e.symm with ⟨-, eL⟩ | ⟨-, eL⟩ <;>
        rw [mem_ofPred, eL, hz] at hlow <;> linarith
    · push Not at hb
      rw [mem_ofPred, hflat i r hb, hz] at hlow
      linarith
  · obtain ⟨x, ⟨p, q, z⟩, ⟨⟨hp, hq, -⟩, h1, h2⟩, e⟩ := mem_iUnion.1 hbox
    simp only at hp hq h1 h2
    have hpos : 0 < clearance := pow_pos (by
      have := isHeight_bandProfile.pos
      simp only [outer]
      positivity) 2
    have hw : ((p + q) / 2, (q - p) / 2) ∈ wide :=
      ⟨⟨by linarith [hp.1, hq.1], by linarith [hp.2, hq.2]⟩, by linarith [hp.2, hq.1],
        by linarith [hp.1, hq.2]⟩
    rcases hval hw (hplane e.symm) with ⟨h0, eL⟩ | ⟨h0, eL⟩ <;>
      simp only at h0 eL <;> rw [← e] at eL <;> obtain ⟨-, ez⟩ := lift_inj.1 eL <;>
      simp only at ez
    · have hqp : q = p := by linarith
      rw [show (p + q) / 2 = p by linarith] at ez
      simp only [bandProfile, ez, hqp, sub_self] at h2
      linarith
    · have hqp : q = -p := by linarith
      rw [show (q - p) / 2 = -p by linarith, profile_neg] at ez
      simp only [bandProfile, ez, hqp] at h1
      nlinarith

/-- **The levels are clear of the link** except across the middle tubes, where they are outside. -/
theorem IsFace.levelMap_mem_clearSet_or {K : Set (EuclideanSpace ℝ (Fin 2))} {r s : ℝ}
    (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1) (q : EuclideanSpace ℝ (Fin 2)) :
    X.levelMap K r s q ∈ X.clearSet ∨ ∃ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 ∧
      ‖ζ + 1‖ ≤ 1 / 2 ∧ r ≤ ‖ζ + 1‖ ∧ X.levelMap K r s q = X.sectionPoint (1 / 4) x p ζ := by
  by_cases h : ∃ P, X.IsCollar K q P
  swap
  · push Not at h
    refine Or.inl (Or.inl ?_)
    rw [mem_ofPred, X.levelMap_of_forall_not h]
    simpa [lift] using (floor_lt hs).le
  obtain ⟨⟨x, p, t⟩, hP⟩ := h
  obtain ⟨-, hp, ht, -⟩ := id hP
  simp only at hp ht
  have hz0 : (levelPoint bandProfile r crossingWidth s p t).2.2 ≤ 0 := by
    rcases le_or_gt |t| 2 with h2 | h2
    · rw [levelPoint_of_le h2]
      exact point_height_nonpos isHeight_bandProfile hr hp (leafOf_mem_width hs t)
        ⟨by rw [leafParam_of_le h2]; linarith [ht.1], min_le_left _ _⟩
    · rw [levelPoint_of_lt h2]
      linarith [floor_lt hs]
  have hz := levelPoint_bounds (c := crossingWidth) isHeight_bandProfile hr hs hp ht
  have hq2 := abs_levelPoint_snd_le hr hs hp ht
  obtain ⟨hqp, hrad, hfar⟩ := levelPoint_near isHeight_bandProfile hr hs hp ht
  set P := levelPoint bandProfile r crossingWidth s p t with hPdef
  have hP1 : P.1 = p := levelPoint_fst r s p t
  rw [X.levelMap_of_isCollar hP, ← hPdef]
  have hc0 : 0 < crossingWidth := isHeight_bandProfile.pos
  have hc4 : crossingWidth ≤ 1 / 4 := mul_le_of_le_one_right (by norm_num) (profile_le_one _)
  have hsmall : clearance ≤ (outer / 8) ^ 2 ∧ clearance ≤ crossingWidth ^ 2 := by
    constructor <;> refine pow_le_pow_left₀ (by simp only [outer]; positivity) ?_ 2 <;>
      simp only [outer] <;> nlinarith
  have hwidth : |p| ≤ 1 / 2 → crossingWidth ≤ bandProfile p := fun hp2 =>
    mul_le_mul_of_nonneg_left (profile_le_of_abs_le
      (hp2.trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]))) (by norm_num)
  have hupper : clearance ≤ (P.2.1 - p) ^ 2 + (P.2.2 - bandProfile p) ^ 2 := by
    rcases le_or_gt |p| (1 / 2) with hp2 | hp2
    · refine hsmall.2.trans ((pow_le_pow_left₀ hc0.le (hwidth hp2) 2).trans ?_)
      nlinarith [sq_nonneg (P.2.1 - p), isHeight_bandProfile.nonneg p]
    · refine hsmall.1.trans (le_add_of_le_of_nonneg ?_ (sq_nonneg _))
      rw [← sq_abs (P.2.1 - p)]
      refine pow_le_pow_left₀ (by norm_num [outer]) ?_ 2
      have h1 := abs_sub_abs_le_abs_sub (2 * p) (P.2.1 + p)
      rw [abs_mul, show 2 * p - (P.2.1 + p) = -(P.2.1 - p) by ring, abs_neg, abs_two] at h1
      simp only [outer]
      linarith
  by_cases hfirst : clearance ≤ (P.2.1 + p) ^ 2 + (P.2.2 + bandProfile p) ^ 2
  · refine Or.inl (Or.inr (mem_iUnion.2 ⟨x, P, ⟨⟨?_, abs_le.1 hq2, ?_⟩, ?_, ?_⟩, rfl⟩))
    · rw [hP1]; exact hp
    · exact ⟨by linarith, hz0⟩
    · rw [hP1]; exact hfirst
    · rw [hP1]; exact hupper
  push Not at hfirst
  have hp2 : |p| ≤ 1 / 2 := not_lt.1 fun h2 => (hfirst.trans_le hsmall.1).not_ge (hfar h2)
  have hne : (⟨p, 1 / 4 * profile p⟩ : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp only [Complex.zero_im] at this
    have h4 := hwidth hp2
    simp only [bandProfile] at h4
    linarith
  set L := halfLength (bandProfile p) p with hLdef
  have hL : ‖(⟨p, 1 / 4 * profile p⟩ : ℂ)‖ = L := by
    rw [hLdef, halfLength, Complex.norm_def, Complex.normSq_mk, bandProfile]
    congr 1
    ring
  set w : ℂ := ⟨P.2.1, P.2.2⟩ with hw
  set ζ := w / ⟨p, 1 / 4 * profile p⟩ with hζ
  have hL0 : 0 < L := halfLength_pos (isHeight_bandProfile.ne_zero p)
  have hcL : crossingWidth ≤ L := (hwidth hp2).trans (by
    rw [hLdef, halfLength]
    exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg p]))
  have hdist : (‖ζ + 1‖ * L) ^ 2 = (P.2.1 + p) ^ 2 + (P.2.2 + bandProfile p) ^ 2 := by
    rw [← hL, ← norm_mul, add_mul, hζ, div_mul_cancel₀ _ hne, one_mul, Complex.sq_norm, hw,
      Complex.normSq_apply, bandProfile]
    simp only [Complex.add_re, Complex.add_im]
    ring
  refine Or.inr ⟨x, p, ζ, hp2, ?_, ?_, ?_⟩
  · have h1 : ‖ζ + 1‖ * L < crossingWidth * outer / 16 :=
      lt_of_pow_lt_pow_left₀ 2 (by simp only [outer]; positivity) (hdist.trans_lt hfirst)
    simp only [outer] at h1
    nlinarith [norm_nonneg (ζ + 1)]
  · exact le_of_mul_le_mul_right (le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (hrad.trans hdist.ge)) hL0
  · simp only [sectionPoint, hζ, div_mul_cancel₀ _ hne, hw, boxSpace, boxPlane, hP1]

end SkeinStructure.StateSurface.BoxSystem

end
