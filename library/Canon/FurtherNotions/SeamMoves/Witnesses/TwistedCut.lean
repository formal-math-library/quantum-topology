/-
A marking of the sphere with four holes whose seams are twisted about the cut.
-/
import Canon.FurtherNotions.SeamMoves.Witnesses.CutCharts
import Canon.FurtherNotions.SeamMoves.Witnesses.FourHoles
import Canon.Surface.LegoGraph.Witnesses.FusionNot

/-!
# Seams twisted about a cut

The marking of the sphere with four holes with the cut `|z - 1| = 2` and the seams below the holes,
except that those outside the cut run once around it.  Together with the seams of the marking with
the cut `|z + 1| = 2` they lie in no disc: on their union `z - 2` has no continuous logarithm.

## Main results

* `FurtherNotions.SeamMoves.twistedCut`: the marking.
* `FurtherNotions.SeamMoves.false_of_log`: no continuous logarithm.
-/

open scoped Manifold
open Metric Set Surface Surface.Planar Surface.FusionWitness FurtherTheory BordismPresentation

noncomputable section

namespace FurtherNotions.SeamMoves

/-- A full turn of the disc of radius `2` about `1`, damped outside it. -/
def fullTurn : ℂ ≃ₜ ℂ :=
  turnHomeo 1 (2 * Real.pi) 2 (12 / 5)

/-- The angle of the turn. -/
def turnAngle (z : ℂ) : ℝ :=
  2 * Real.pi * profile 2 (12 / 5) ‖z - 1‖

/-- The turn in terms of its angle. -/
theorem fullTurn_apply (z : ℂ) :
    fullTurn z = 1 + (z - 1) * Complex.exp (turnAngle z * Complex.I) :=
  rfl

/-- The turn fixes everything outside the pair of pants around the cut. -/
theorem fullTurn_eq {z : ℂ} (hz : z ∉ mirror '' outerPiece) : fullTurn z = z := by
  have h : ‖z - 1‖ ≤ 2 ∨ 12 / 5 ≤ ‖z - 1‖ := by
    by_contra! h
    refine hz ⟨mirror z, ⟨?_, ?_, ?_⟩, mirror_mirror z⟩
    · have h0 := norm_mirror_sub z 0
      simp only [sub_zero, mirror, map_zero, neg_zero] at h0
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      rw [mirror, h0]
      linarith
    · have h1 := norm_mirror_sub z (-1)
      simp only [sub_neg_eq_add, mirror, map_neg, map_one, neg_neg] at h1
      rw [mirror, h1]
      exact h.1
    · have h2 := norm_mirror_sub z 2
      simp only [mirror, map_ofNat, sub_neg_eq_add] at h2
      have := norm_sub_le (z + 2) (z - 1)
      rw [show z + 2 - (z - 1) = (3 : ℂ) by ring, Complex.norm_ofNat] at this
      rw [mirror, h2]
      linarith
  rcases h with h | h
  · refine (turn_of_le (by norm_num) h).trans ?_
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    ring
  · exact turn_of_ge (by norm_num) h

/-- The turn may follow a chart of the outer pair of pants. -/
theorem isPiece_trans_fullTurn {ψ : ℂ ≃ₜ ℂ} {c : Set ℂ} {p : ℂ}
    (h : IsPiece ψ (mirror '' outerPiece) c p) :
    IsPiece (ψ.trans fullTurn) (mirror '' outerPiece) c p :=
  isPiece_of_eqOn h (fun z => (isOrientationPreservingAt_turn _ _ _ _ _).comp (h.1 z))
    fun z hz => fullTurn_eq ((h.2.1 z).not.2 hz)

/-- The pants decomposition with twisted seams. -/
def twistedMarking : Surface.Marking eSurface :=
  markingOf isCut_mirror (isPiece_mirror isPiece_inner)
    (isPiece_trans_fullTurn (isPiece_mirror isPiece_outer))
    (isPantsSeams_mirror isPantsSeams_standardSeams) (isPantsSeams_mirror isPantsSeams_outerSeams)

/-- The mirror image of a chart carries mirror images to mirror images. -/
theorem image_mirror (ψ : ℂ ≃ₜ ℂ) (s : Set ℂ) :
    ((mirrorHomeo.trans ψ).trans mirrorHomeo) '' (mirrorHomeo '' s) = mirror '' (ψ '' s) := by
  rw [image_image, image_image]
  exact image_congr fun z _ => congrArg (fun w => mirror (ψ w)) (mirror_mirror z)

/-- These seams are standard. -/
theorem isStandard_twistedMarking : twistedMarking.IsStandard := by
  obtain ⟨χ, hχ, hs⟩ := FusionEdge.exists_isPiece_outer
  refine NonAdjacent.isStandard_markingOf isCut_mirror _ _ (isPiece_mirror isPiece_inner)
    (isPiece_trans_fullTurn (isPiece_mirror hχ)) _ _ ?_ ?_
  · rw [coe_mirrorHomeo, GenusZero.image_mirror_standardSeams]
  · have key : ∀ (ψ : ℂ ≃ₜ ℂ) (T : Set (Set ℂ)),
        (fun s => (((mirrorHomeo.trans ψ).trans mirrorHomeo).trans fullTurn) '' s) ''
            ((fun s => mirrorHomeo '' s) '' T) =
          (fun s => fullTurn '' (mirror '' s)) '' ((fun s => ψ '' s) '' T) := fun ψ T => by
      rw [image_image, image_image]
      refine image_congr fun s _ => ?_
      rw [← image_mirror, ← image_comp fullTurn]
      rfl
    conv_lhs => rw [← GenusZero.image_mirror_standardSeams, ← coe_mirrorHomeo]
    rw [key, key, hs]

/-- The marking of the sphere with four holes with twisted seams. -/
def twistedCut : FurtherTheory.Marking eSurface IsStraightTriangle :=
  ofStandard twistedMarking isStandard_twistedMarking

/-- Logarithms of one function change by the same amount along a connected set. -/
theorem log_sub_log {R : Set Sphere4} {L : Sphere4 → ℂ} (hL : ContinuousOn L R)
    (he : ∀ q ∈ R, Complex.exp (L q) = q - 2) {A : Set ℂ} (hA : IsPreconnected A) {F B : ℂ → ℂ}
    (hF : ContinuousOn F A) (hFR : ∀ z ∈ A, F z ∈ sphere4.carrier ∧ lift (F z) ∈ R)
    (hB : ContinuousOn B A) (hBe : ∀ z ∈ A, Complex.exp (B z) = F z - 2) {a b : ℂ} (ha : a ∈ A)
    (hb : b ∈ A) : L (lift (F b)) - L (lift (F a)) = B b - B a := by
  have : PreconnectedSpace A := Subtype.preconnectedSpace hA
  have hl : Continuous fun z : A => lift (F z) :=
    continuousOn_lift.comp_continuous (hF.comp_continuous continuous_subtype_val fun z => z.2)
      fun z => (hFR z z.2).1
  refine FusionNotWitness.sub_eq_sub (A := A) (f := fun z => L (lift (F z))) (g := fun z => B z)
    (hL.comp_continuous hl fun z => (hFR z z.2).2)
    (hB.comp_continuous continuous_subtype_val fun z => z.2) (fun z => ?_) ⟨a, ha⟩ ⟨b, hb⟩
  rw [he _ (hFR z z.2).2, hBe z z.2, val_lift (hFR z z.2).1]

/-- The turn keeps the sphere with four holes. -/
theorem fullTurn_mem_carrier {z : ℂ} (hz : z ∈ sphere4.carrier) : fullTurn z ∈ sphere4.carrier := by
  by_cases h : fullTurn z ∈ mirror '' outerPiece
  · exact subset_carrier (isCut_symm isCut_mirror) h
  · rwa [fullTurn.injective (fullTurn_eq h)]

/-- On the seams of the marking with the cut `|z + 1| = 2` and the twisted ones together, `z - 2`
has no continuous logarithm. -/
theorem false_of_log {L : Sphere4 → ℂ} (hL : ContinuousOn L (⋃₀ (leftCut.edges ∪ twistedCut.edges)))
    (he : ∀ q ∈ ⋃₀ (leftCut.edges ∪ twistedCut.edges), Complex.exp (L q) = q - 2) : False := by
  set R := ⋃₀ (leftCut.edges ∪ twistedCut.edges)
  have hmem : ∀ {t : Set ℂ}, lift '' t ∈ leftCut.edges ∪ twistedCut.edges → ∀ z ∈ t, lift z ∈ R :=
    fun h z hz => mem_sUnion_of_mem (mem_image_of_mem _ hz) h
  -- two seams of the first marking, and their mirror images with the turn
  set A := segment ℝ (-Complex.I / 2) fusionPoint with hA
  set B := segment ℝ fusionPoint (-4 * Complex.I) with hB
  have hAs : A ∈ fusionSeams := by simp [fusionSeams, hA]
  have hBs : B ∈ fusionSeams := by simp [fusionSeams, hB]
  have hl : ∀ {s}, s ∈ fusionSeams → lift '' s ∈ leftCut.edges := fun hs =>
    fusionMarking_seams.superset (mem_image_of_mem _ hs)
  have hA' : lift '' (mirror '' A) ∈ twistedCut.edges := by
    have e : innerChart '' segment ℝ rightPoint outerPoint = A := by
      rw [show ⇑innerChart = fun z => -1 + z from funext fun z => add_comm z (-1),
        segment_translate_image, hA]
      congr 1 <;> simp only [rightPoint, outerPoint, fusionPoint] <;> ring
    rw [← e, ← image_mirror]
    exact mem_image_of_mem _ (.inl (mem_image_of_mem _ (mem_image_of_mem _ (by
      simp [standardSeams]))))
  have hB' : lift '' (fullTurn '' (mirror '' B)) ∈ twistedCut.edges := by
    have e : outerChart '' (outerChart.symm '' B) = B := by simp [image_image]
    rw [← e, ← image_mirror, ← image_comp fullTurn]
    exact mem_image_of_mem _ (.inr (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (by
      simp [hB])))))
  -- these seams lie below the holes
  have hcar : ∀ {s}, s ∈ fusionSeams → ∀ z ∈ s, z ∈ sphere4.carrier ∧ mirror z ∈ sphere4.carrier :=
    fun hs z hz => by
      have h := (Marking.fusionSeam_spec hs).1 hz
      exact ⟨carrier_eq ▸ h.1, carrier_eq ▸ (Marking.mirror_spec.1 z h).1⟩
  have him : ∀ z ∈ A, z.im < 0 := fun z hz =>
    (convex_halfSpace_im_lt 0).segment_subset (by norm_num) (by norm_num [fusionPoint]) hz
  have him' : ∀ z ∈ B, z.im ≤ -2 := fun z hz =>
    (convex_halfSpace_im_le (-2 : ℝ)).segment_subset (by simp [fusionPoint]) (by norm_num) hz
  have hmi : ∀ z, (mirror z).im = z.im := fun z => by simp [mirror]
  have hm : Continuous mirror := mirrorHomeo.continuous
  have hslit : ∀ {z : ℂ}, z.im < 0 → z - 2 ∈ Complex.slitPlane := fun hz => .inr (by
    simpa using hz.ne)
  have hlog : ∀ {z : ℂ}, z.im < 0 → Complex.exp (Complex.log (z - 2)) = z - 2 := fun hz =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hslit hz))
  have hneg : ∀ {x : ℝ}, x ≤ -2 → x < 0 := fun h => h.trans_lt (by norm_num)
  have e₁ := log_sub_log hL he (A := A) (convex_segment _ _).isPreconnected continuousOn_id
    (B := fun z => Complex.log (z - 2)) (fun z hz => ⟨(hcar hAs z hz).1, hmem (.inl (hl hAs)) z hz⟩)
    ((continuousOn_id.sub continuousOn_const).clog fun z hz => hslit (him z hz))
    (fun z hz => hlog (him z hz)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have e₂ := log_sub_log hL he (A := B) (convex_segment _ _).isPreconnected continuousOn_id
    (B := fun z => Complex.log (z - 2)) (fun z hz => ⟨(hcar hBs z hz).1, hmem (.inl (hl hBs)) z hz⟩)
    ((continuousOn_id.sub continuousOn_const).clog fun z hz => hslit (hneg (him' z hz)))
    (fun z hz => hlog (hneg (him' z hz))) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have e₃ := log_sub_log hL he (A := A) (convex_segment _ _).isPreconnected hm.continuousOn
    (B := fun z => Complex.log (mirror z - 2))
    (fun z hz => ⟨(hcar hAs z hz).2, hmem (.inr hA') _ (mem_image_of_mem _ hz)⟩)
    ((hm.continuousOn.sub continuousOn_const).clog fun z hz => hslit (hmi z ▸ him z hz))
    (fun z hz => hlog (hmi z ▸ him z hz)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  -- along the twisted seam the logarithm gains a full turn
  set θ : ℂ → ℂ := fun z => turnAngle (mirror z) * Complex.I with hθ
  have hθc : Continuous θ := by
    have := continuous_profile 2 (12 / 5)
    simp only [hθ, turnAngle]
    fun_prop
  have hu : ∀ z ∈ B, 2 ≤ ‖mirror z - 1‖ := fun z hz => by
    have := (neg_le_abs _).trans (Complex.abs_im_le_norm (mirror z - 1))
    rw [Complex.sub_im, Complex.one_im, sub_zero, hmi] at this
    linarith [him' z hz]
  have hu0 : ∀ z ∈ B, mirror z - 1 ≠ 0 := fun z hz h => by
    have := hu z hz
    norm_num [h] at this
  have hball : ∀ {ζ : ℂ}, ‖ζ‖ = 1 → ∀ z ∈ B, 1 - ζ / (mirror z - 1) ∈ Complex.slitPlane :=
    fun {ζ} hζ z hz => by
      rw [sub_eq_add_neg]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, norm_div, hζ, div_lt_one (by linarith [hu z hz])]
      linarith [hu z hz]
  have hζ : ∀ z, ‖Complex.exp (-θ z)‖ = 1 := fun z => by
    rw [hθ, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have e₄ := log_sub_log hL he (A := B) (convex_segment _ _).isPreconnected
    (F := fun z => fullTurn (mirror z)) (fullTurn.continuous.comp hm).continuousOn
    (B := fun z => Complex.log (mirror z - 2) + θ z +
      (Complex.log (1 - Complex.exp (-θ z) / (mirror z - 1)) -
        Complex.log (1 - 1 / (mirror z - 1))))
    (fun z hz => ⟨fullTurn_mem_carrier (hcar hBs z hz).2, hmem (.inr hB') _
      (mem_image_of_mem _ (mem_image_of_mem _ hz))⟩) ?_ ?_ (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  · have hP : mirror (-Complex.I / 2) = -Complex.I / 2 := by
      apply Complex.ext <;> simp [mirror, map_ofNat, neg_div]
    have hV : mirror (-4 * Complex.I) = -4 * Complex.I := by
      apply Complex.ext <;> simp [mirror, map_ofNat]
    have hQ : mirror fusionPoint = 1 - 2 * Complex.I := by
      apply Complex.ext <;> simp [mirror, fusionPoint]
    have hQn : ‖(1 - 2 * Complex.I : ℂ) - 1‖ ≤ 2 := by simp
    have hVn : 12 / 5 ≤ ‖(-4 * Complex.I : ℂ) - 1‖ := by
      have := (neg_le_abs _).trans (Complex.abs_im_le_norm (-4 * Complex.I - 1))
      norm_num at this
      rw [neg_mul]
      linarith
    have tQ : turnAngle (1 - 2 * Complex.I) = 2 * Real.pi := by
      rw [turnAngle, profile_eq_one (by norm_num) hQn, mul_one]
    have tV : turnAngle (-4 * Complex.I) = 0 := by
      rw [turnAngle, profile_eq_zero (by norm_num) hVn, mul_zero]
    have fQ : fullTurn (1 - 2 * Complex.I) = 1 - 2 * Complex.I := by
      rw [fullTurn_apply, tQ]
      push_cast
      rw [Complex.exp_two_pi_mul_I]
      ring
    have fV : fullTurn (-4 * Complex.I) = -4 * Complex.I := by
      rw [fullTurn_apply, tV]
      simp
    simp only [hθ, hP, hV, hQ, tQ, tV, fQ, fV, id] at e₁ e₂ e₃ e₄
    push_cast at e₄
    rw [Complex.exp_neg (2 * _ * _), Complex.exp_two_pi_mul_I] at e₄
    simp only [zero_mul, neg_zero, Complex.exp_zero, inv_one, sub_self, add_zero] at e₄
    exact Complex.two_pi_I_ne_zero (by linear_combination e₃ + e₄ - e₁ - e₂)
  · refine (((hm.continuousOn.sub continuousOn_const).clog fun z hz =>
      hslit (hmi z ▸ hneg (him' z hz))).add hθc.continuousOn).add (.sub (.clog ?_ fun z hz =>
        hball (hζ z) z hz) (.clog ?_ fun z hz => hball norm_one z hz))
    · exact continuousOn_const.sub ((hθc.neg.cexp.continuousOn).div
        (hm.continuousOn.sub continuousOn_const) hu0)
    · exact continuousOn_const.sub (continuousOn_const.div
        (hm.continuousOn.sub continuousOn_const) hu0)
  · intro z hz
    have h1 := Complex.slitPlane_ne_zero (hball norm_one z hz)
    have h2 := Complex.slitPlane_ne_zero (hball (hζ z) z hz)
    have h0 := hu0 z hz
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_sub, hlog (hmi z ▸ hneg (him' z hz)),
      Complex.exp_log h1, Complex.exp_log h2, fullTurn_apply, Complex.exp_neg]
    have h3 : mirror z - 2 ≠ 0 := Complex.slitPlane_ne_zero (hslit (hmi z ▸ hneg (him' z hz)))
    have h4 := Complex.exp_ne_zero (θ z)
    change _ = 1 + (mirror z - 1) * Complex.exp (θ z) - 2
    rw [show 1 - 1 / (mirror z - 1) = (mirror z - 2) / (mirror z - 1) by field_simp; ring]
    field_simp
    ring

end FurtherNotions.SeamMoves
