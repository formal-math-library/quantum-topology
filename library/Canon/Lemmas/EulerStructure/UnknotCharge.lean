/-
The Euler structures presented by the charges of the unknot with framing minus one.
-/
import Canon.Lemmas.EulerStructure.DistinguishedField
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold3.UnknotTwistSurgery

/-!
# Charges of the unknot with framing minus one

For a sign `σ` the field of the exterior of the great circle which is `σ (T₁ - T₂)` on the second
circle and is outward on the boundary torus has the Chern class of a meridian taken `-σ` times: it
represents `e_k` for `k = -σ`.  Its image under the twist, glued with the distinguished field of
the solid torus, is a field without zeros on the 3-sphere, the result of the surgery.

## Main results

* `Manifold3.UnknotCharge.isChargeField_exterior`: the fields of the exterior.
* `Manifold3.UnknotCharge.isChargeStructure_unknot`: the Euler structures presented by `1` and
  `-1` on the unknot with framing minus one.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.UnknotCharge

open Knot.SphereTube IsChargeStructure

/-- The second circle of the sphere with its tube of half the radius, the image under the
exchange of the coordinates of the tube of framing `-1` of the great circle. -/
def dualTube : Knot.Tube (greatCircle.mapDiffeo Kirby.swapDiffeomorph) :=
  ((tube (-1)).mapDiffeo Kirby.swapDiffeomorph).scale (1 / 2) (by norm_num)

/-- A point of `dualTube`. -/
theorem dualTube_apply (t : ℝ) (w : ℂ) :
    dualTube 0 (t, w) = Kirby.swapDiffeomorph (tube (-1) 0 (t, ((1 / 2 : ℝ) : ℂ) * w)) :=
  rfl

/-- The value of `Q` at a point of `dualTube` within the unit disc. -/
theorem sndSq_dualTube (t : ℝ) (w : ℂ) :
    sndSq (dualTube 0 (t, w)) = 1 - (‖w‖ / 2) ^ 2 / (1 + (‖w‖ / 2) ^ 2) := by
  rw [dualTube_apply, sndSq_swap, sndSq_tube]
  have hn : ‖((1 / 2 : ℝ) : ℂ) * w‖ = ‖w‖ / 2 := by
    rw [norm_mul, Complex.norm_real]
    norm_num
    ring
  rw [hn]

/-- On `dualTube` the field with profiles `-a`, `-b`, `a` is the image of `(a, b w)`. -/
theorem torusField_dualTube {A B C : ℝ → ℝ} (t : ℝ) (w : ℂ) {a b : ℝ}
    (hA : A (sndSq (dualTube 0 (t, w))) = -a) (hB : B (sndSq (dualTube 0 (t, w))) = -b)
    (hC : C (sndSq (dualTube 0 (t, w))) = a) :
    torusField A B C (dualTube 0 (t, w)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (dualTube 0) (t, w) (a, (b : ℂ) * w) := by
  rw [dualTube_apply, sndSq_swap, sndSq_tube] at hA hB hC
  set ζ : ℂ := ((1 / 2 : ℝ) : ℂ) * w with hζ
  have h1 := mfderiv_swap_torusField (fun q => C (1 - q)) (fun q => -B (1 - q))
    (fun q => A (1 - q)) (tube (-1) 0 (t, ζ))
  simp only [sub_sub_cancel, neg_neg] at h1
  refine Eq.trans h1.symm (Eq.trans ?_ (Knot.Tube.mfderiv_scale _ _ _ 0 _ _).symm)
  refine Eq.trans ?_ (mfderiv_comp_apply _ (Kirby.swapDiffeomorph.mdifferentiable (by simp) _)
    (((tube (-1)).contMDiff 0).mdifferentiableAt (by simp)) _).symm
  congr 1
  rw [torusField_tube]
  dsimp only
  rw [hA, hB, hC]
  congr 2
  rw [hζ]
  push_cast
  ring

/-- The solid torus of `dualTube` lies in the interior of the exterior of the great circle. -/
theorem closedTube_dualTube_subset : dualTube.closedTube ⊆ interior (tube (-1)).exterior := by
  refine Subset.trans (?_ : dualTube.closedTube ⊆
    {x | 1 / 2 < sndSq (x : EuclideanSpace ℝ (Fin 4))})
    (interior_maximal (fun x hx => (mem_exterior_tube_iff _ x).2 (le_of_lt hx))
      (isOpen_lt continuous_const (continuous_sndSq.comp continuous_subtype_val)))
  intro x hx
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  obtain rfl := Subsingleton.elim i 0
  rw [mem_closedBall_zero_iff] at hw
  change 1 / 2 < sndSq _
  rw [sndSq_dualTube, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

/-- A point with outer radius at most `1 / 2` lies in the solid torus of `dualTube`. -/
theorem mem_dualTube {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : outerRadius (sndSq x) ≤ 1 / 2) : x ∈ dualTube.closedTube := by
  have hs : innerRadius (sndSq (Kirby.swapDiffeomorph x : sphere _ 1)) ≤ 1 / 2 := by
    rw [sndSq_swap]
    exact h
  obtain ⟨⟨t, w⟩, hp, hn⟩ := exists_tube_eq_innerRadius (-1) (Kirby.swapDiffeomorph x)
    (by linarith)
  dsimp only at hn
  refine mem_iUnion.2 ⟨0, (t, 2 * w), ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two]
    linarith
  · rw [dualTube_apply, show ((1 / 2 : ℝ) : ℂ) * (2 * w) = w by push_cast; ring, hp]
    refine Subtype.ext ?_
    change Manifold.swapPairs (Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4))) = _
    simp only [Manifold.swapPairs_apply]
    ext i
    fin_cases i <;> simp

variable {σ : ℝ}

/-- The straightened field of the exterior on `dualTube`. -/
theorem straight_dualTube (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    torusField (fun _ => -σ) outerStraightRadial (fun _ => σ) (dualTube 0 (t, w)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (dualTube 0) (t, w) (σ, 0) := by
  rw [torusField_dualTube t w (a := σ) (b := 0) rfl ?_ rfl]
  · simp
  · rw [sndSq_dualTube, outerStraightRadial, neg_inj, max_eq_left]
    rw [← sub_add, add_comm, ← le_neg_iff_add_nonpos_right, neg_sub, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]

/-- The twisted field of the exterior on `dualTube`. -/
theorem twist_dualTube (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    torusField (outerTwistAxial σ) outerTwistRadial (fun q => -outerTwistAxial σ q)
        (dualTube 0 (t, w)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (dualTube 0) (t, w)
        (-(σ * Real.cos (Real.pi * ‖w‖)),
          ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := by
  have hr := outerRadius_one_sub_sq (r := ‖w‖ / 2) (by positivity) (by linarith)
  have hc : unitClamp (2 * (‖w‖ / 2)) = ‖w‖ := by
    rw [show 2 * (‖w‖ / 2) = ‖w‖ by ring, unitClamp_of_mem ⟨norm_nonneg w, hw⟩]
  have hs : outerStraightRadial (1 - (‖w‖ / 2) ^ 2 / (1 + (‖w‖ / 2) ^ 2)) = 0 := by
    rw [outerStraightRadial, neg_eq_zero, max_eq_left]
    rw [← sub_add, add_comm, ← le_neg_iff_add_nonpos_right, neg_sub, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  rw [torusField_dualTube t w (a := -(σ * Real.cos (Real.pi * ‖w‖)))
    (b := Real.pi * Real.sinc (Real.pi * ‖w‖))]
  · congr 2
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (norm_ne_zero_iff.2 hw0))]
      congr 2
      field_simp
  · rw [sndSq_dualTube, outerTwistAxial, hr, hc, neg_neg]
  · rw [sndSq_dualTube, outerTwistRadial, hr, hc, hs, zero_sub]
  · rw [sndSq_dualTube, outerTwistAxial, hr, hc]

/-- Off the solid torus of `dualTube` the straightened field and its twist agree. -/
theorem twist_eq_straight {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ dualTube.closedTube) :
    torusField (outerTwistAxial σ) outerTwistRadial (fun q => -outerTwistAxial σ q) x =
      torusField (fun _ => -σ) outerStraightRadial (fun _ => σ) x := by
  have hc : unitClamp (2 * outerRadius (sndSq x)) = 1 := by
    refine unitClamp_of_one_le ?_
    by_contra h
    exact hx (mem_dualTube (by linarith))
  refine torusField_congr ?_ ?_ ?_ <;>
    simp [outerTwistAxial, outerTwistRadial, hc, Real.sinc_of_ne_zero Real.pi_ne_zero]

/-- For the sign `-1` the twist runs along the second circle. -/
theorem isTwistOn_dualTube :
    IsTwistOn (tube (-1)).exterior dualTube
      (torusField (fun _ => -(-1 : ℝ)) outerStraightRadial fun _ => -1)
      (torusField (outerTwistAxial (-1)) outerTwistRadial fun q => -outerTwistAxial (-1) q) := by
  refine ⟨closedTube_dualTube_subset, fun t w hw => ⟨straight_dualTube t hw, ?_⟩,
    fun x _ hx => twist_eq_straight hx⟩
  rw [twist_dualTube t hw, neg_one_mul, neg_neg]

/-- For the sign `1` the twist runs along the second circle run backwards. -/
theorem isTwistOn_dualTube_rev :
    IsTwistOn (tube (-1)).exterior dualTube.rev
      (torusField (fun _ => -(1 : ℝ)) outerStraightRadial fun _ => 1)
      (torusField (outerTwistAxial 1) outerTwistRadial fun q => -outerTwistAxial 1 q) := by
  refine ⟨by rw [Knot.Tube.closedTube_rev]; exact closedTube_dualTube_subset,
    fun t w hw => ?_, fun x _ hx => twist_eq_straight (by rwa [Knot.Tube.closedTube_rev] at hx)⟩
  have hw' : ‖starRingEnd ℂ w‖ ≤ 1 := by rwa [Complex.norm_conj]
  refine ⟨Eq.trans ?_ (mfderiv_rev dualTube 0 (t, w) _).symm,
    Eq.trans ?_ (mfderiv_rev dualTube 0 (t, w) _).symm⟩
  · refine (straight_dualTube (-t) hw').trans ?_
    congr 1
    simp
    rfl
  · refine (twist_dualTube (-t) hw').trans ?_
    rw [one_mul, Complex.norm_conj, map_mul, Complex.conj_ofReal]

/-- The opposite of the field of the exterior in normal form on the collar. -/
theorem isOppositeOn_exterior :
    IsOppositeOn {collar (tube (-1)) 0 1} (tube (-1)).exterior
      (torusField (outerAxial σ) (outerRadial (1 / 2)) fun q => -outerAxial σ q)
      (torusField (outerOppositeAxial σ) outerOppositeRadial
        fun q => -outerOppositeAxial σ q) := by
  refine ⟨fun c hc p hp => ?_, fun x hx hnot => ?_⟩
  · rw [mem_singleton_iff] at hc
    subst hc
    have hr : innerRadius ((1 + 1 * p.2.2 / 2) ^ 2 / (1 + (1 + 1 * p.2.2 / 2) ^ 2)) =
        1 + p.2.2 / 2 := by
      rw [innerRadius_sq (by linarith [hp.1]) (by linarith [hp.2])]
      ring
    have hfar := farCut_of_le (hr.trans_le (by linarith [hp.2] : 1 + p.2.2 / 2 ≤ 3 / 2))
    have hs : unitClamp (2 * (1 + p.2.2 / 2) - 2) = p.2.2 := by
      rw [show 2 * (1 + p.2.2 / 2) - 2 = p.2.2 by ring, unitClamp_of_mem hp]
    refine torusField_collar (-1) one_ne_zero rfl ?_ ?_ ?_ ?_ (by simp) ?_
    · rw [outerAxial, hfar, mul_zero]
    · rw [outerAxial, hfar, mul_zero, neg_zero]
    · rw [outerRadial, hr, max_eq_left (by linarith [hp.1]),
        show 1 + 1 * p.2.2 / 2 = 1 + p.2.2 / 2 by ring,
        mul_div_cancel₀ _ (by linarith [hp.1])]
      norm_num
    · rw [outerOppositeAxial, outerCollar, hr, hs, hfar, mul_zero, sub_zero]
    · rw [outerOppositeRadial, outerCollar, hr, hs]
  · have hq := (mem_exterior_tube_iff (-1) x).1 hx
    have hge : 1 ≤ innerRadius (sndSq x) :=
      le_innerRadius zero_le_one one_le_two (by norm_num; linarith)
    have hgt : 3 / 2 < innerRadius (sndSq x) := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨⟨t, w⟩, hpx, hn⟩ := exists_tube_eq_innerRadius (-1) x (by linarith)
      dsimp only at hn
      refine hnot _ (mem_singleton _) (t, Complex.arg w, 2 * ‖w‖ - 2)
        ⟨by linarith, by linarith⟩ ?_
      rw [← hpx, collar_eq_polar]
      dsimp only [Knot.Tube.polarMap]
      rw [show 1 + 1 / 2 * (2 * ‖w‖ - 2) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hs : outerCollar (sndSq x) = 1 := unitClamp_of_one_le (by linarith)
    rw [← torusField_neg]
    refine torusField_congr ?_ ?_ ?_ <;>
      simp [outerOppositeAxial, outerOppositeRadial, outerAxial, hs]

/-- The inner radius at the boundary torus is `1`. -/
theorem innerRadius_half : innerRadius (1 / 2) = 1 := by
  rw [show (1 / 2 : ℝ) = (1 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2) by norm_num,
    innerRadius_sq zero_le_one one_le_two]

/-- A number whose clamping is `1 / 2` is `1 / 2`. -/
theorem eq_half_of_unitClamp {r : ℝ} (h : unitClamp r = 1 / 2) : r = 1 / 2 := by
  rcases le_or_gt r 0 with h0 | h0
  · rw [unitClamp_of_nonpos h0] at h
    norm_num at h
  rcases le_or_gt 1 r with h1 | h1
  · rw [unitClamp_of_one_le h1] at h
    norm_num at h
  · rwa [unitClamp_of_mem ⟨h0.le, h1.le⟩] at h

/-- The homotopies from the opposite to the straight field and from the twisted field back, for
the collar of any twisted tube of the great circle: all these exteriors are the same set. -/
theorem exterior_homologous (k : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    HomologousOn {collar (tube k) 0 1} (tube k).exterior
        (torusField (outerOppositeAxial σ) outerOppositeRadial fun q => -outerOppositeAxial σ q)
        (torusField (fun _ => -σ) outerStraightRadial fun _ => σ) ∧
      HomologousOn {collar (tube k) 0 1} (tube k).exterior
        (torusField (outerTwistAxial σ) outerTwistRadial fun q => -outerTwistAxial σ q)
        (torusField (outerAxial σ) (outerRadial 1) fun q => -outerAxial σ q) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ2
  have hneg : ∀ c : ℝ, 0 < c → ∀ q, outerRadial c q < 0 := fun c hc q =>
    div_neg_of_neg_of_pos (neg_lt_zero.2 hc) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hstr : ∀ q, outerStraightRadial q ≤ 0 := fun q => neg_nonpos.2 (le_max_left _ _)
  have hco : Continuous fun q => -outerAxial σ q := (continuous_outerAxial σ).neg
  have hneo : ∀ q ∈ Icc (1 / 2 : ℝ) 1,
      -outerOppositeAxial σ q ≠ 0 ∨ outerOppositeRadial q ≠ 0 := by
    intro q _
    by_cases h : Real.cos (Real.pi * outerCollar q) = 0
    · refine Or.inl ?_
      have e : outerCollar q = 1 / 2 := eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) h
      have e' := eq_half_of_unitClamp e
      rw [outerOppositeAxial, e, farCut_of_le (by linarith), mul_one_div,
        Real.sin_pi_div_two]
      norm_num
    · exact Or.inr (mul_ne_zero h (hneg _ one_half_pos q).ne)
  have hnet : ∀ q ∈ Icc (1 / 2 : ℝ) 1, -outerTwistAxial σ q ≠ 0 ∨ outerTwistRadial q ≠ 0 := by
    intro q _
    by_cases h : Real.cos (Real.pi * unitClamp (2 * outerRadius q)) = 0
    · refine Or.inr (ne_of_lt ?_)
      have h2 : 0 < Real.pi * Real.sinc (Real.pi * unitClamp (2 * outerRadius q)) := by
        refine mul_pos Real.pi_pos ?_
        rw [eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) h]
        exact sinc_pi_mul_pos (by norm_num) (by norm_num)
      rw [outerTwistRadial]
      linarith [hstr q]
    · exact Or.inl (neg_ne_zero.2 (mul_ne_zero hσ0 h))
  have ho1 : -outerAxial σ 1 = -σ := by rw [outerAxial, farCut_one, mul_one]
  have hop1 : -outerOppositeAxial σ 1 = σ := by
    have h2 := le_innerRadius (a := 2) (q := 1) (by norm_num) le_rfl (by norm_num)
    rw [outerOppositeAxial, outerCollar, unitClamp_of_one_le (by linarith), farCut_one, mul_one,
      Real.sin_pi]
    ring
  have ht1 : -outerTwistAxial σ 1 = -σ := by
    simp [outerTwistAxial, outerRadius, innerRadius_zero, unitClamp_of_nonpos]
  have hbo : outerOppositeRadial (1 / 2) < 0 := by
    rw [outerOppositeRadial, outerCollar, innerRadius_half, unitClamp_of_nonpos (by norm_num),
      mul_zero, Real.cos_zero, one_mul]
    exact hneg _ one_half_pos _
  have hbt : outerTwistRadial (1 / 2) < 0 := by
    rw [outerTwistRadial, outerRadius, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, innerRadius_half,
      unitClamp_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1), mul_one,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
    norm_num [outerStraightRadial]
  have hw := homologousOn_exterior k (-1) continuous_outerOppositeRadial
    (continuous_outerOppositeAxial σ).neg continuous_outerStraightRadial
    (continuous_const (y := σ)) hneo (fun q _ => Or.inl hσ0)
    (by simp only [Pi.neg_apply]; rw [hop1]; nlinarith) hbo (by norm_num [outerStraightRadial])
  have hv := homologousOn_exterior k (-1) continuous_outerTwistRadial
    (continuous_outerTwistAxial σ).neg (continuous_outerRadial 1) hco hnet
    (fun q _ => Or.inr (hneg 1 one_pos q).ne)
    (by simp only [Pi.neg_apply]; rw [ht1, ho1]; nlinarith) hbt (hneg 1 one_pos _)
  simp only [neg_one_mul, neg_neg, Pi.neg_apply] at hw hv
  exact ⟨hw, hv⟩

/-- The three homotopies behind the Chern class of the field of the exterior. -/
theorem exterior_homotopies (hσ : σ = 1 ∨ σ = -1) :
    IsOppositeClassOn {collar (tube (-1)) 0 1} (tube (-1)).exterior
        (torusField (outerAxial σ) (outerRadial 1) fun q => -outerAxial σ q)
        (torusField (outerOppositeAxial σ) outerOppositeRadial
          fun q => -outerOppositeAxial σ q) ∧
      HomologousOn {collar (tube (-1)) 0 1} (tube (-1)).exterior
        (torusField (outerOppositeAxial σ) outerOppositeRadial fun q => -outerOppositeAxial σ q)
        (torusField (fun _ => -σ) outerStraightRadial fun _ => σ) ∧
      HomologousOn {collar (tube (-1)) 0 1} (tube (-1)).exterior
        (torusField (outerTwistAxial σ) outerTwistRadial fun q => -outerTwistAxial σ q)
        (torusField (outerAxial σ) (outerRadial 1) fun q => -outerAxial σ q) := by
  have hneg : ∀ c : ℝ, 0 < c → ∀ q, outerRadial c q < 0 := fun c hc q =>
    div_neg_of_neg_of_pos (neg_lt_zero.2 hc) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hco : Continuous fun q => -outerAxial σ q := (continuous_outerAxial σ).neg
  have hu := homologousOn_exterior (-1) (-1) (continuous_outerRadial 1) hco
    (continuous_outerRadial (1 / 2)) hco (fun q _ => Or.inr (hneg 1 one_pos q).ne)
    (fun q _ => Or.inr (hneg _ one_half_pos q).ne)
    (by rcases hσ with rfl | rfl <;> norm_num [outerAxial, farCut_one]) (hneg 1 one_pos _)
    (hneg _ one_half_pos _)
  simp only [neg_one_mul, neg_neg] at hu
  exact ⟨⟨_, hu, isOppositeOn_exterior⟩, exterior_homologous (-1) hσ⟩

/-- For the sign `σ` the field of the exterior represents `e_k` with `k = -σ`. -/
theorem isChargeField_exterior (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsChargeField (tube (-1)) (fun _ => k)
      (torusField (outerAxial (-k)) (outerRadial 1) fun q => -outerAxial (-k) q) := by
  have h0 : ∀ t, Kirby.complexHopf 0 t = greatCircle 0 t := fun t => Subtype.ext <| by
    rw [Kirby.coe_complexHopf_zero, coe_greatCircle]
  have h1 : ∀ t, Kirby.complexHopf 1 t =
      greatCircle.mapDiffeo Kirby.swapDiffeomorph 0 t := fun t => Subtype.ext <| by
    rw [Kirby.coe_complexHopf_one]
    change _ = Manifold.swapPairs (greatCircle 0 t : EuclideanSpace ℝ (Fin 4))
    rw [coe_greatCircle, Manifold.swapPairs_apply]
    simp
  rcases hk with rfl | rfl
  · obtain ⟨ho, hw, hv⟩ := exterior_homotopies (σ := -((1 : ℤ) : ℝ)) (Or.inr (by simp))
    simp only [Int.cast_one] at ho hw hv ⊢
    refine ⟨_, dualTube, ?_, fun j => ?_⟩
    · rw [range_collar_tube]
      exact ⟨_, ho, ⟨_, _, hw, isTwistOn_dualTube, hv⟩⟩
    · obtain rfl := Subsingleton.elim j 0
      refine ⟨Kirby.complexHopf.reindex (Equiv.swap 0 1), h1, h0, ?_⟩
      rw [Knot.Link.sphereLinkingNumber_reindex, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Kirby.sphereLinkingNumber_complexHopf']
  · obtain ⟨ho, hw, hv⟩ := exterior_homotopies (σ := -((-1 : ℤ) : ℝ)) (Or.inl (by simp))
    simp only [Int.cast_neg, Int.cast_one, neg_neg] at ho hw hv ⊢
    refine ⟨_, dualTube.rev, ?_, fun j => ?_⟩
    · rw [range_collar_tube]
      exact ⟨_, ho, ⟨_, _, hw, isTwistOn_dualTube_rev, hv⟩⟩
    · obtain rfl := Subsingleton.elim j 0
      refine ⟨(Kirby.complexHopf.reindex (Equiv.swap 0 1)).reorient fun i => decide (i = 0),
        fun t => ?_, fun t => ?_, ?_⟩
      · exact h1 (-t)
      · exact h0 t
      · rw [Knot.Link.sphereLinkingNumber_reorient, Knot.Link.sphereLinkingNumber_reindex,
          Equiv.swap_apply_left, Equiv.swap_apply_right, Kirby.sphereLinkingNumber_complexHopf']
        simp

/-- The glued field has no zeros. -/
theorem gluedCoeff_ne_zero (hσ : σ ≠ 0) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    torusCoeff gluedAxial gluedRadial (gluedAngular σ) x ≠ 0 := by
  refine torusCoeff_ne_zero x ?_ (fun h => ?_) fun h => ?_
  · by_cases h : Real.cos (Real.pi * seamTime (sndSq x)) = 0
    · refine Or.inl ?_
      have e : seamTime (sndSq x) = 1 / 2 := eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) h
      have e' := eq_half_of_unitClamp e
      rw [gluedAxial, e, coreCut_of_ge (by linarith), mul_one_div, Real.sin_pi_div_two]
      norm_num
    · exact Or.inr (Or.inl (div_ne_zero (neg_ne_zero.2 h)
        (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'))
  · rw [h, gluedAxial, seamTime, innerRadius_zero, unitClamp_of_one_le (by norm_num), coreCut_zero,
      mul_one, Real.sin_pi]
    norm_num
  · rw [h, gluedAngular, farCut_one, mul_one]
    exact neg_ne_zero.2 hσ

/-- Across the seam of the standard tube the gluing of the two fields. -/
theorem isGluedField_unknot :
    IsGluedField (tube 0)
      (torusField (fun _ => 0) (outerRadial 1) fun q => -outerAxial σ q)
      (torusField solidAxial (solidRadial 1) fun _ => 0)
      (torusField gluedAxial gluedRadial (gluedAngular σ)) := by
  have hpol : ∀ (A B C : ℝ → ℝ) (p : ℝ × ℝ × ℝ) (a b c : ℝ),
      A ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = a →
      C ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = b →
      -(3 / 2 - p.2.2) * B ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = c →
      torusField A B C (seam (tube 0) 0 p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam (tube 0) 0) p (a, b, c) := by
    intro A B C p a b c ha hb hc
    rw [seam_eq_polar]
    refine (torusField_polar A B C 0 (by norm_num) p).trans ?_
    congr 1
    rw [show (3 / 2 : ℝ) + -1 * p.2.2 = 3 / 2 - p.2.2 by ring, ha, hb]
    refine Prod.ext rfl (Prod.ext (by simp) ?_)
    dsimp only
    rw [← hc]
    ring
  refine ⟨fun i p hp => ?_, fun i p hp => ?_, fun x hnot => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain rfl := Subsingleton.elim i 0
    have hr : innerRadius ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = 3 / 2 - p.2.2 :=
      innerRadius_sq (by linarith [hp.2]) (by linarith [hp.1])
    have hfar := farCut_of_le (hr.trans_le (by linarith [hp.1] : 3 / 2 - p.2.2 ≤ 3 / 2))
    have hcut := coreCut_of_ge ((by linarith [hp.2] : (1 : ℝ) / 2 ≤ 3 / 2 - p.2.2).trans hr.ge)
    have hs : seamTime ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = p.2.2 := by
      rw [seamTime, hr, sub_sub_cancel, unitClamp_of_mem ⟨hp.1, by linarith [hp.2]⟩]
    have hne : 3 / 2 - p.2.2 ≠ 0 := by linarith [hp.2]
    have hne' : 3 - 2 * p.2.2 ≠ 0 := by linarith [hp.2]
    have e := hpol (fun _ => 0) (outerRadial 1) (fun q => -outerAxial σ q) p 0 0 1 rfl
      (by simp [outerAxial, hfar]) (by
        rw [outerRadial, hr, max_eq_left (by linarith [hp.2])]
        field_simp)
    refine ⟨e, ?_⟩
    rw [e, hpol _ _ _ p (Real.sin (Real.pi * p.2.2)) 0 (Real.cos (Real.pi * p.2.2))
      (by rw [gluedAxial, hs, hcut, sub_zero]) (by simp [gluedAngular, hfar]) (by
        rw [gluedRadial, hs, hr, max_eq_left (by linarith [hp.2])]
        field_simp)]
    set d := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam (tube 0) 0) p
    refine Eq.trans ?_ ((d.map_add _ _).trans (congrArg₂ (· + ·) (d.map_smul _ _) (d.map_smul _ _)))
    congr 1
    change _ = Real.cos (Real.pi * p.2.2) • ((0, 0, 1) : ℝ × ℝ × ℝ) +
      Real.sin (Real.pi * p.2.2) • ((1, 0, 0) : ℝ × ℝ × ℝ)
    simp
  · obtain rfl := Subsingleton.elim i 0
    have hr : innerRadius ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = 3 / 2 - p.2.2 :=
      innerRadius_sq (by linarith [hp.2]) (by linarith [hp.1])
    have hfar := farCut_of_le (hr.trans_le (by linarith [hp.1] : 3 / 2 - p.2.2 ≤ 3 / 2))
    have hcut := coreCut_of_ge ((by linarith [hp.2] : (1 : ℝ) / 2 ≤ 3 / 2 - p.2.2).trans hr.ge)
    have hs : seamTime ((3 / 2 - p.2.2) ^ 2 / (1 + (3 / 2 - p.2.2) ^ 2)) = p.2.2 := by
      rw [seamTime, hr, sub_sub_cancel, unitClamp_of_mem ⟨by linarith [hp.1], hp.2⟩]
    have hne : 3 / 2 - p.2.2 ≠ 0 := by linarith [hp.2]
    have hne' : 3 - 2 * p.2.2 ≠ 0 := by linarith [hp.2]
    have e := hpol solidAxial (solidRadial 1) (fun _ => 0) p 0 0 (-1)
      (by simp [solidAxial, hcut]) rfl (by
        rw [solidRadial, hr, max_eq_left (by linarith [hp.2])]
        field_simp)
    refine ⟨e, ?_⟩
    rw [e, hpol _ _ _ p (Real.sin (Real.pi * p.2.2)) 0 (Real.cos (Real.pi * p.2.2))
      (by rw [gluedAxial, hs, hcut, sub_zero]) (by simp [gluedAngular, hfar]) (by
        rw [gluedRadial, hs, hr, max_eq_left (by linarith [hp.2])]
        field_simp)]
    set d := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam (tube 0) 0) p
    refine Eq.trans ?_ ((d.map_add _ _).trans (congrArg₂ (· + ·) (d.map_smul _ _) (d.map_smul _ _)))
    congr 1
    change _ = -Real.cos (Real.pi * p.2.2) • ((0, 0, -1) : ℝ × ℝ × ℝ) +
      Real.sin (Real.pi * p.2.2) • ((1, 0, 0) : ℝ × ℝ × ℝ)
    simp
  · have hge : 1 ≤ innerRadius (sndSq x) := le_innerRadius zero_le_one one_le_two
      (by norm_num; linarith [(mem_exterior_tube_iff 0 x).1 hx])
    have hgt : 3 / 2 < innerRadius (sndSq x) := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨⟨t, w⟩, hpx, hn⟩ := exists_tube_eq_innerRadius 0 x (by linarith)
      dsimp only at hn
      refine hnot 0 (t, Complex.arg w, 3 / 2 - ‖w‖) ⟨by linarith, by linarith⟩ ?_
      rw [← hpx, seam_eq_polar]
      dsimp only [Knot.Tube.polarMap]
      rw [show 3 / 2 + -1 * (3 / 2 - ‖w‖) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hs : seamTime (sndSq x) = 0 := unitClamp_of_nonpos (by linarith)
    refine torusField_congr ?_ ?_ rfl
    · simp [gluedAxial, hs, coreCut_of_ge (by linarith : 1 / 2 ≤ innerRadius (sndSq x))]
    · rw [gluedRadial, hs, outerRadial, max_eq_left hge,
        max_eq_left (by linarith : 1 / 2 ≤ innerRadius (sndSq x)), mul_zero, Real.cos_zero]
  · have hx' : x ∈ solidTorus (tube 0) 0 := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rwa [Subsingleton.elim i 0] at hi
    have hle : innerRadius (sndSq x) ≤ 1 :=
      innerRadius_le zero_le_one (by norm_num; linarith [(mem_solidTorus_tube_iff 0 x).1 hx'])
    have hlt : innerRadius (sndSq x) < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      obtain ⟨⟨t, w⟩, hpx, hn⟩ := exists_tube_eq_innerRadius 0 x (by linarith)
      dsimp only at hn
      refine hnot 0 (t, Complex.arg w, 3 / 2 - ‖w‖) ⟨by linarith, by linarith⟩ ?_
      rw [← hpx, seam_eq_polar]
      dsimp only [Knot.Tube.polarMap]
      rw [show 3 / 2 + -1 * (3 / 2 - ‖w‖) = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    have hs : seamTime (sndSq x) = 1 := unitClamp_of_one_le (by linarith)
    refine torusField_congr ?_ ?_ ?_
    · simp [gluedAxial, solidAxial, hs]
    · simp [gluedRadial, solidRadial, hs]
    · simp [gluedAngular, farCut_of_le (hle.trans (by norm_num))]

/-- **The Euler structure presented by a charge on the unknot.**  The integers `1` and `-1` are
charges on the unknot with framing `-1`; surgery along it gives the 3-sphere back, and each of
them presents the class of the field `x ↦ x i`. -/
theorem isChargeStructure_unknot (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsChargeStructure (Manifold.sphereOrientation 3) (tube (-1)) UnknotSurgery.unknotTwist
      (fun _ => k) (SmoothEulerStructure.mk _ isRelativeVectorField_quatFrame_single) := by
  have hσ : -(k : ℝ) ≠ 0 := by rcases hk with rfl | rfl <;> simp
  have hG : SmoothEulerStructure.IsRelativeVectorField (𝓡 3)
      (torusField gluedAxial gluedRadial (gluedAngular (-(k : ℝ)))) := by
    refine ⟨Manifold.continuous_quatFrame.comp (continuous_id.prodMk ((continuous_torusCoeff
      continuous_gluedAxial continuous_gluedRadial (continuous_gluedAngular _)).comp
      continuous_subtype_val)),
      fun x h => gluedCoeff_ne_zero hσ x ((Manifold.quatFrame x).map_eq_zero_iff.1 h),
      fun x hx => ?_⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  refine ⟨UnknotSurgery.isSurgeryMap_unknotTwist, fun j => ?_,
    torusField (outerAxial (-(k : ℝ))) (outerRadial 1) fun q => -outerAxial (-(k : ℝ)) q,
    greatCircle, tube 0,
    torusField (fun _ => 0) (outerRadial 1) fun q => -outerAxial (-(k : ℝ)) q,
    torusField solidAxial (solidRadial 1) fun _ => 0, _, hG, isChargeField_exterior k hk,
    ⟨fun _ => -1, fun j t a θ => ?_⟩, fun y hy => ?_, fun j => ?_, isGluedField_unknot, ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Knot.Link.sphereLinkingNumber_self, sub_zero]
    rcases hk with rfl | rfl <;> norm_num
  · obtain rfl := Subsingleton.elim j 0
    rw [← UnknotSurgery.unknotTwist_tube t a θ]
    congr 3
    push_cast
    ring
  · have hmem : y ∈ greatCircle.complement := by
      rw [UnknotSurgery.mem_complement_greatCircle]
      intro hw
      have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := congrArg Complex.re hw
      have h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.im hw
      have := (mem_exterior_tube_iff (-1) y).1 hy
      rw [sndSq, h2, h3] at this
      norm_num at this
    rw [UnknotSurgery.mfderiv_unknotTwist_torusField _ _ _ hmem]
    exact torusField_congr (by simp) rfl rfl
  · obtain rfl := Subsingleton.elim j 0
    exact isDistinguishedField_solid
  · refine Quotient.sound fun x => ?_
    have he : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := fun h => by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      simp at h2
    obtain ⟨F, hF, hne, h01⟩ := SmoothEulerStructure.exists_homotopy_quatFrame
      ((continuous_torusCoeff continuous_gluedAxial continuous_gluedRadial
        (continuous_gluedAngular (-(k : ℝ)))).comp continuous_subtype_val)
      (continuous_const (y := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (gluedCoeff_ne_zero hσ) (fun _ => he) x
    refine ⟨F, hF.mono (prod_mono (subset_univ _) fun y hy => hy.2),
      fun t _ y hy => ⟨hne t y hy.2, fun hb => ?_⟩, fun y hy => h01 y hy.2⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

end Manifold3.UnknotCharge
