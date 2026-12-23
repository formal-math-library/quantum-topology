/-
The slab of a step that cuts a given hole.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LowestLevel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Margins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Meridians

/-!
# The slab that cuts a hole

For every hole and every step there is a tower in which this step cuts the upper bridge over the
hole.  With a small margin the height is regular in the band of the step off the open slab round
the centre of the hole, so minus the height has no critical point outside the slab between minus
the two levels: the reversed step is one of those whose value is a whiskered transformation of
the slab.  The slice of the standard surface at the left end of the slab above the axis is the
meridian of the hole over that abscissa, so a colour restricts to it as to the meridian.  In
every order all upper bridges are cut at the lowest level, which is therefore a sphere, and the
upper bridge of a hole is cut exactly at the levels up to the step of the hole.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_outerMargin`: regularity off the slab of a step.
* `FusionFieldTheory.Handles.Tower.exists_slabMargins`: the margins of all slabs.
* `FusionFieldTheory.Handles.Tower.exists_slabTower`: **a tower whose step cuts a given hole.**
* `FusionFieldTheory.Handles.Tower.reversedSlab_conditions`: the conditions on a reversed step.
* `FusionFieldTheory.Handles.range_meridian`: **the slice at a meridian.**
-/

open Set Surface.StandardModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ}

namespace Tower

/-- **Regularity off the slab of a step.** If the height is regular between two values outside
the open slab, it is so with a margin on the values and on the width. -/
theorem exists_outerMargin {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) (i : Fin g) {a b : ℝ}
    (h : ∀ q, height g lam q ∈ Icc a b → halfWidth g ≤ |q 0 - centre g i| →
      fderiv ℝ (height g lam) q ≠ 0) :
    ∃ η, 0 < η ∧ ∀ q, height g lam q ∈ Icc (a - η) (b + η) →
      halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0 := by
  have hT := (contDiff_height hlam).continuous
  have hd : Continuous (fderiv ℝ (height g lam)) :=
    (contDiff_height hlam).continuous_fderiv (by simp)
  have hK : IsCompact ({q | height g lam q ≤ b + 1} ∩ {q | fderiv ℝ (height g lam) q = 0}) :=
    (isCompact_height_le hlam (b + 1)).inter_right (isClosed_eq hd continuous_const)
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q =>
    max (halfWidth g - |q 0 - centre g i|) (max (a - height g lam q) (height g lam q - b))
  have hφ : Continuous φ :=
    (continuous_const.sub (((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs)).max
      ((continuous_const.sub hT).max (hT.sub continuous_const))
  obtain ⟨η, hη, hle⟩ := hK.exists_forall_le' hφ.continuousOn (a := 0) fun q hq => by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨h0, h12⟩ := max_le_iff.1 hle
    obtain ⟨h1, h2⟩ := max_le_iff.1 h12
    exact h q ⟨sub_nonpos.1 h1, sub_nonpos.1 h2⟩ (sub_nonpos.1 h0) hq.2
  have e1 : min (η / 2) 1 ≤ η / 2 := min_le_left _ _
  refine ⟨min (η / 2) 1, lt_min (half_pos hη) one_pos, fun q hq hx hd0 => ?_⟩
  have hmem : height g lam q ≤ b + 1 := hq.2.trans (by linarith [min_le_right (η / 2) (1 : ℝ)])
  refine (half_lt_self hη).not_ge ((hle q ⟨hmem, hd0⟩).trans (max_le ?_ (max_le ?_ ?_)))
  · linarith
  · linarith [hq.1]
  · linarith [hq.2]

/-- **The margins of all slabs.** In any order the margins of the tower hold and, with the same
margin, the height is regular in the band of each step off the slab round its hole; if there is a
hole, the lowest level is the oriented sphere.  The upper bridge of each hole is cut, with a half
disc on either side, up to its step and whole after it. -/
theorem exists_slabMargins (σ : Equiv.Perm (Fin g)) :
    ∃ (lam : Fin g → ℝ) (c : Fin (g + 1) → ℝ) (η : ℝ), (∀ j, 0 < lam j) ∧ StrictMono c ∧
      c (Fin.last g) = 0 ∧ 0 < η ∧
      (∀ l q, height g lam q ≤ η → |height g lam q - c l| ≤ η →
        fderiv ℝ (height g lam) q ≠ 0) ∧
      (∀ (j : Fin g) q, |(|q 0 - centre g j|) - halfWidth g| ≤ η →
        height g lam q ∈ Icc (c 0 - η) η →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      (∀ (j : Fin g) q, |q 0 - centre g j| ≤ halfWidth g + η → height g lam q ≤ η →
        halfWidth g < |q 1|) ∧
      (∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2) ∧
      (∀ (i : Fin g) q, height g lam q ∈ Icc (c (σ i).castSucc - η) (c (σ i).succ + η) →
        halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0) ∧
      (0 < g → ∀ {S : BordismB.ClosedOrientedManifold 2}
        {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}, Continuous Ψ → Function.Injective Ψ →
        range Ψ = {q | height g lam q = c 0} →
        ∃ γ : (BordismB.ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
          (BordismB.ClosedOrientedManifold.sphere 2).orientation.Preserves S.orientation γ) ∧
      (∀ (i : Fin g) (l : Fin (g + 1)) q, (l : ℕ) ≤ σ i → q 0 = centre g i →
        height g lam q ≤ c l → q 1 ≤ 0) ∧
      (∀ (i : Fin g) (l : Fin (g + 1)) x, (σ i : ℕ) < l → |x - centre g i| ≤ halfWidth g →
        height g lam !₂[x, 3 * halfWidth g, 0] < c l) ∧
      ∀ (i : Fin g) (l : Fin (g + 1)), (l : ℕ) ≤ σ i → ∀ e : ℝ, e = 1 ∨ e = -1 →
        ∃ x₀ y₀, IsHalfDisc g lam i (c l) e x₀ y₀ η := by
  obtain ⟨lam, c, hlam, hc, hlast, hreg, hoff, hslab, hslice, hcut, hbridge, hhalf⟩ :=
    exists_levels g σ
  obtain ⟨η₁, hη₁, hreg', hslice', hslab', hregion⟩ :=
    exists_margin (fun j => (hlam j).le) c hreg hslab hslice
  choose f hf hout using fun i => exists_outerMargin (fun j => (hlam j).le) i
    (a := c (σ i).castSucc) (b := c (σ i).succ) fun q hq hx => hoff i q hq (Or.inl hx)
  let η := (insert η₁ (Finset.univ.image f)).min' (Finset.insert_nonempty _ _)
  have h1 : η ≤ η₁ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h2 : ∀ i, η ≤ f i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i)))
  refine ⟨lam, c, η, hlam, hc, hlast, ?_, fun l q h h' => hreg' l q (h.trans h1) (h'.trans h1),
    fun j q h h' => hslice' j q (h.trans h1) ⟨by linarith [h'.1], h'.2.trans h1⟩,
    fun j q h h' => hslab' j q (by linarith) (h'.trans h1),
    fun q h => hregion q (h.trans h1),
    fun i q h h' => hout i q ⟨by linarith [h.1, h2 i], by linarith [h.2, h2 i]⟩
      (by linarith [h2 i]), fun hg S Ψ hΨ hΨi hΨr => ?_, hcut, hbridge,
    fun i l hl e he => ?_⟩
  · exact (Finset.lt_min'_iff _ _).2 fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hη₁
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hf i
  · refine exists_diffeomorph_sphere_lowestLevel (fun j => (hlam j).le) hg
      (hlast ▸ hc (show (0 : Fin (g + 1)) < Fin.last g from hg)) (hreg 0) (fun q hq hy => ?_)
      (fun i q => hcut i 0 q (Nat.zero_le _)) (fun i e he => ?_) hΨ hΨi hΨr
    · obtain ⟨j, hj⟩ : ∃ j : Fin g, height g lam q ∈ Icc (c j.castSucc) (c j.succ) := by
        by_contra hne
        simp only [not_exists, mem_Icc, not_and, not_le] at hne
        have hall : ∀ j : Fin (g + 1), c j ≤ height g lam q := fun j => by
          induction j using Fin.induction with
          | zero => exact hq.1
          | succ j ih => exact (hne j ih).le
        obtain ⟨j, hj⟩ : ∃ j : Fin g, j.succ = Fin.last g :=
          ⟨⟨g - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        linarith [hne j (hall _), hq.2, congrArg c hj, hlast]
      exact hoff (σ.symm j) q (by simpa using hj) (Or.inr hy)
    · obtain ⟨x₀, y₀, -, -, -, -, -, -, -, h⟩ := hhalf i 0 (Nat.zero_le _) e he
      exact ⟨x₀, y₀, h⟩
  · obtain ⟨x₀, y₀, hx, hy, hlev, hy', hz', hdesc, hconv, h⟩ := hhalf i l hl e he
    have htop : c l ≤ η₁ := (hlast ▸ hc.monotone (Fin.le_last l)).trans hη₁.le
    exact ⟨x₀, y₀, fun j => (hlam j).le, he, hx, hy, hlev, hy', hz', hdesc, hconv, h,
      fun q hq hql => hslice' i q (hq.trans h1)
        (hql ▸ ⟨by linarith [hc.monotone (Fin.zero_le l), hη₁], htop⟩),
      fun q hq hql => ⟨hslab' i q (by linarith) (hql.le.trans htop),
        (hregion q (hql.le.trans htop)).2⟩⟩

/-- **A tower whose step cuts a given hole.** In the order that exchanges the hole and the step,
the margins of the tower hold and the height is regular in the band of the step off the slab round
the hole. -/
theorem exists_slabTower (i k : Fin g) :
    ∃ (lam : Fin g → ℝ) (c : Fin (g + 1) → ℝ) (η : ℝ), (∀ j, 0 < lam j) ∧ StrictMono c ∧
      c (Fin.last g) = 0 ∧ 0 < η ∧
      (∀ l q, height g lam q ≤ η → |height g lam q - c l| ≤ η →
        fderiv ℝ (height g lam) q ≠ 0) ∧
      (∀ (j : Fin g) q, |(|q 0 - centre g j|) - halfWidth g| ≤ η →
        height g lam q ∈ Icc (c 0 - η) η →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      (∀ (j : Fin g) q, |q 0 - centre g j| ≤ halfWidth g + η → height g lam q ≤ η →
        halfWidth g < |q 1|) ∧
      (∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2) ∧
      ∀ q, height g lam q ∈ Icc (c k.castSucc - η) (c k.succ + η) →
        halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0 := by
  obtain ⟨lam, c, η, hlam, hc, hlast, hη, hreg, hslice, hslab, hregion, hout, -⟩ :=
    exists_slabMargins (Equiv.swap i k)
  exact ⟨lam, c, η, hlam, hc, hlast, hη, hreg, hslice, hslab, hregion,
    by simpa using hout i⟩

/-- **The conditions on a reversed step.** Between minus the levels of a step whose slab holds all
the critical points of its band, minus the height fulfils the conditions under which the value of
the step is a whiskered transformation of the slab. -/
theorem reversedSlab_conditions {lam : Fin g → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {c : Fin (g + 1) → ℝ} (hc : Monotone c) (hlast : c (Fin.last g) = 0) {η r : ℝ} (hrη : r ≤ η)
    (hslice : ∀ (j : Fin g) q, |(|q 0 - centre g j|) - halfWidth g| ≤ η →
      height g lam q ∈ Icc (c 0 - η) η →
      fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2) (i k : Fin g)
    (hout : ∀ q, height g lam q ∈ Icc (c k.castSucc - η) (c k.succ + η) →
      halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0) :
    IsCompact {q | -height g lam q ∈ Icc (-c k.succ - r) (-c k.castSucc + r)} ∧
      (∀ q, -height g lam q ∈ Icc (-c k.succ - r) (-c k.castSucc + r) →
        |q 0| < 2 ∧ |q 1| < 2) ∧
      (∀ q, -height g lam q ∈ Icc (-c k.succ - r) (-c k.castSucc + r) →
        |q 0 - (centre g i - halfWidth g)| ≤ r ∨ |q 0 - (centre g i + halfWidth g)| ≤ r →
        fderiv ℝ (fun x => -height g lam x) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (fun x => -height g lam x) q (EuclideanSpace.single 2 1) ≠ 0) ∧
      ∀ q, -height g lam q ∈ Icc (-c k.succ - r) (-c k.castSucc + r) →
        q 0 ≤ centre g i - halfWidth g + r ∨ centre g i + halfWidth g - r ≤ q 0 →
        fderiv ℝ (fun x => -height g lam x) q ≠ 0 := by
  have htop : c k.succ ≤ 0 := (hc (Fin.le_last _)).trans_eq hlast
  have hbot : c 0 ≤ c k.castSucc := hc (Fin.zero_le _)
  have hh : ∀ q, -height g lam q ∈ Icc (-c k.succ - r) (-c k.castSucc + r) →
      height g lam q ∈ Icc (c k.castSucc - r) (c k.succ + r) := fun q hq =>
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  refine ⟨(isCompact_height_le hlam (c k.succ + r)).of_isClosed_subset
      (isClosed_Icc.preimage (contDiff_height hlam).continuous.neg) fun q hq => (hh q hq).2,
    fun q hq => hregion q (by linarith [(hh q hq).2]), fun q hq hx => ?_, fun q hq hx => ?_⟩
  · have hw := halfWidth_pos i
    have habs : |(|q 0 - centre g i|) - halfWidth g| ≤ r := by
      rcases hx with hx | hx <;> refine le_trans ?_ hx
      · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (-halfWidth g)
        rw [abs_neg, abs_of_pos hw] at h
        exact h.trans_eq (congrArg abs (by ring))
      · have h := abs_abs_sub_abs_le_abs_sub (q 0 - centre g i) (halfWidth g)
        rw [abs_of_pos hw] at h
        exact h.trans_eq (congrArg abs (by ring))
    refine (hslice i q (habs.trans hrη) ⟨by linarith [(hh q hq).1], by linarith [(hh q hq).2]⟩).imp
      ?_ ?_ <;> exact fun h => by simpa using h
  · rw [fderiv_fun_neg, neg_ne_zero]
    refine hout q ⟨by linarith [(hh q hq).1], by linarith [(hh q hq).2]⟩ ?_
    rcases hx with hx | hx
    · linarith [neg_le_abs (q 0 - centre g i)]
    · linarith [le_abs_self (q 0 - centre g i)]

end Tower

open Surface in
/-- The segment under a meridian runs through the points of the planar domain over its abscissa on
and above the axis. -/
private theorem mem_range_topSegment (i : Fin g) {s : ℝ} (hs : |s| ≤ radius g)
    (w : planarDomain g) : w ∈ range (topSegment i hs) ↔
      (w : ℂ).re = centre g i + s ∧ 0 ≤ (w : ℂ).im := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨hre, him⟩ := segment_apply_re_im (outerTop i hs : ℂ) (holeTop i hs : ℂ) t
    refine ⟨hre.trans ?_, le_of_le_of_eq ?_ him.symm⟩
    · change (1 - (t : ℝ)) * (centre g i + s) + (t : ℝ) * (centre g i + s) = _
      ring
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2)
        (mul_nonneg zero_le_one (Real.sqrt_nonneg _)))
          (mul_nonneg t.2.1 (mul_nonneg zero_le_one (Real.sqrt_nonneg _)))
  · rintro ⟨hre, him⟩
    obtain ⟨-, hlo, hhi⟩ := (profile_nonneg_iff_between him).1 w.2
    have hnear : ((w : ℂ).re - centre g i) ^ 2 ≤ radius g ^ 2 := by
      rw [hre, add_sub_cancel_left, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg s) hs 2
    rw [innerArc_of_near i hnear] at hlo
    have hmem : (w : ℂ).im ∈
        segment ℝ (outerTop i hs : ℂ).im (holeTop i hs : ℂ).im := by
      rw [segment_symm, segment_eq_Icc (by
        have h := hlo.trans hhi
        simpa [outerTop, holeTop, arcPoint, arcHeight, outerArc, hre] using h)]
      constructor
      · simpa [holeTop, arcPoint, arcHeight, hre] using hlo
      · simpa [outerTop, arcPoint, arcHeight, outerArc, hre] using hhi
    rw [segment_eq_image] at hmem
    obtain ⟨t, ht, e⟩ := hmem
    refine ⟨⟨t, ht⟩, Subtype.ext (Complex.ext ?_ ?_)⟩
    · refine (segment_apply_re_im _ _ _).1.trans ?_
      change (1 - t) * (centre g i + s) + t * (centre g i + s) = _
      rw [hre]
      ring
    · exact (segment_apply_re_im _ _ _).2.trans e

open Surface in
/-- **The slice at a meridian.** A meridian runs through exactly the points of the standard surface
over its abscissa on and above the axis. -/
theorem range_meridian (i : Fin g) {s : ℝ} (hs : |s| ≤ radius g) :
    range (meridian i hs) =
      {q : carrier g | (q : EuclideanSpace ℝ (Fin 3)) 0 = centre g i + s ∧
        0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 1} := by
  have hseg := mem_range_topSegment i hs
  have hsheets : ∀ q : carrier g, q ∈ range (meridian i hs) ↔
      (∃ w ∈ range (topSegment i hs), carrierUp g w = q) ∨
        ∃ w ∈ range (topSegment i hs), carrierDown g w = q := by
    intro q
    rw [meridian, Path.trans_range, Path.cast_coe, Path.map_coe, Path.map_coe, range_comp,
      range_comp, Path.symm_range]
    rfl
  ext q
  rw [hsheets]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact (hseg w).1 hw
  · intro hq
    rcases carrierUp_or_carrierDown q with h | h
    · exact Or.inl ⟨carrierShadow g q, (hseg (carrierShadow g q)).2 hq, h⟩
    · exact Or.inr ⟨carrierShadow g q, (hseg (carrierShadow g q)).2 hq, h⟩

end FusionFieldTheory.Handles
