import Canon.Lemmas.Export.Skein.BracketWitness.HalfPlane
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.Fibred.TwistInvariance

/-!
# Bands over the open half-plane

Three bands of space over the half-plane: the flat annulus round the unit circle, the annulus
with one full left-handed twist round it, and the band parallel to the plane along a lifted
figure eight.  Their half-twist numbers are `0`, `-2` and `0`, and any smooth deformation keeping
the cores ends with the same number.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram Real

/-- The unit circle in the level `0`. -/
def circleCurve (θ : ℝ) : Space := !₂[cos θ, sin θ, 0]

/-- The outward normal of the circle in its level. -/
def radial (θ : ℝ) : Space := !₂[cos θ, sin θ, 0]

/-- The normal of the circle turning once, left-handedly, about it. -/
def turning (θ : ℝ) : Space := !₂[cos θ * cos θ, cos θ * sin θ, sin θ]

/-- The figure eight lifted to space, the branch through the origin with positive slope on top. -/
def eightCurve (θ : ℝ) : Space := !₂[sin θ, sin θ * cos θ, cos θ]

/-- The horizontal normal of the figure eight. -/
def eightNormal (θ : ℝ) : Space := !₂[-(cos θ * cos θ - sin θ * sin θ), cos θ, 0]

/-- The band of half-width `w` along the curve `c` in the direction `v`. -/
def bands (c v : ℝ → Space) (w : ℝ) : Fin 1 → ℝ × ℝ → Space :=
  curveBand (fun _ => c) (fun _ => v) w

/-- In the logarithmic chart the shadow is the vertical projection. -/
theorem logChart_proj_eq (q : Space) : logChart (proj q) = Reidemeister.shadowL q := by
  rw [logChart_proj]
  ext i
  fin_cases i <;> simp

/-- The projection of space to the plane is its first two coordinates. -/
theorem shadowL_vec (a b c : ℝ) :
    Reidemeister.shadowL (!₂[a, b, c] : Space) = (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp

/-- Curves given by their three coordinates are differentiated coordinatewise. -/
theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : Space)) !₂[f', g', h'] x := by
  have H : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] x := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> simpa
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt
    x H

section Curves

variable (θ : ℝ)

/-- The velocity of the circle. -/
theorem deriv_circleCurve : deriv circleCurve θ = !₂[-sin θ, cos θ, 0] :=
  (hasDerivAt_vec (hasDerivAt_cos θ) (hasDerivAt_sin θ) (hasDerivAt_const θ 0)).deriv

/-- The velocity of the figure eight. -/
theorem deriv_eightCurve :
    deriv eightCurve θ = !₂[cos θ, cos θ * cos θ - sin θ * sin θ, -sin θ] :=
  (hasDerivAt_vec (hasDerivAt_sin θ)
    (((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).congr_deriv (by ring)) (hasDerivAt_cos θ)).deriv

end Curves

/-- The three curves and the fields are smooth. -/
theorem contDiff_data : ContDiff ℝ ∞ circleCurve ∧ ContDiff ℝ ∞ radial ∧ ContDiff ℝ ∞ turning ∧
    ContDiff ℝ ∞ eightCurve ∧ ContDiff ℝ ∞ eightNormal := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [circleCurve, radial, turning, eightCurve, eightNormal] <;> fun_prop

/-- The three curves and the fields have period `2π`. -/
theorem periodic_data : Function.Periodic circleCurve (2 * π) ∧ Function.Periodic radial (2 * π) ∧
    Function.Periodic turning (2 * π) ∧ Function.Periodic eightCurve (2 * π) ∧
    Function.Periodic eightNormal (2 * π) := by
  refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩ <;>
    simp [circleCurve, radial, turning, eightCurve, eightNormal]

/-- Two angles with the same cosine and sine differ by a multiple of `2π`. -/
theorem exists_sub_eq {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by linarith⟩

/-- The circle is embedded. -/
theorem exists_sub_eq_of_circleCurve {s t : ℝ} (h : circleCurve s = circleCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) :=
  exists_sub_eq (by simpa [circleCurve] using congrArg (fun x : Space => x 0) h)
    (by simpa [circleCurve] using congrArg (fun x : Space => x 1) h)

/-- The lifted figure eight is embedded. -/
theorem exists_sub_eq_of_eightCurve {s t : ℝ} (h : eightCurve s = eightCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) :=
  exists_sub_eq (by simpa [eightCurve] using congrArg (fun x : Space => x 2) h)
    (by simpa [eightCurve] using congrArg (fun x : Space => x 0) h)

/-- A field whose vertical component or horizontal determinant with the velocity is nonzero is
transverse to a curve with horizontal velocity. -/
theorem linearIndependent_of_planeDet {a b : Space}
    (h : planeDet (Reidemeister.shadowL a) (Reidemeister.shadowL b) ≠ 0 ∨
      a 2 = 0 ∧ b 2 ≠ 0 ∧ Reidemeister.shadowL a ≠ 0) :
    LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg Reidemeister.shadowL hst
  rw [map_add, map_smul, map_smul, map_zero] at h0
  rcases h with h | ⟨ha, hb, hne⟩
  · have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
    simp only [planeDet] at h
    set u := Reidemeister.shadowL a
    set v := Reidemeister.shadowL b
    have hs : s * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination (v 1) * e0 - (v 0) * e1
    have ht : t * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination (u 0) * e1 - (u 1) * e0
    exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩
  · have h2 := congrArg (fun x : Space => x 2) hst
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, ha, mul_zero,
      zero_add] at h2
    have ht : t = 0 := (mul_eq_zero.1 h2).resolve_right hb
    rw [ht, zero_smul, add_zero] at h0
    exact ⟨(smul_eq_zero.1 h0).resolve_right hne, ht⟩

/-- The horizontal velocity of the circle does not vanish. -/
theorem shadowL_deriv_circleCurve_ne_zero (θ : ℝ) :
    Reidemeister.shadowL (deriv circleCurve θ) ≠ 0 := by
  rw [deriv_circleCurve, shadowL_vec]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp at h0 h1
  simpa [h0, h1] using sin_sq_add_cos_sq θ

/-- The horizontal determinant of the figure eight and its normal is positive. -/
theorem planeDet_eight_pos (θ : ℝ) :
    0 < planeDet (Reidemeister.shadowL (deriv eightCurve θ))
      (Reidemeister.shadowL (eightNormal θ)) := by
  rw [deriv_eightCurve, eightNormal, shadowL_vec, shadowL_vec]
  simp [planeDet]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ * cos θ - sin θ * sin θ), sq_nonneg (cos θ),
    sq_nonneg (cos θ * cos θ), sq_nonneg (sin θ * sin θ)]

/-- The horizontal velocity of the figure eight does not vanish. -/
theorem shadowL_deriv_eightCurve_ne_zero (θ : ℝ) :
    Reidemeister.shadowL (deriv eightCurve θ) ≠ 0 := fun h => by
  have := planeDet_eight_pos θ
  rw [h] at this
  simp [planeDet] at this

/-- Every thin band along a curve with a transverse field is a family of bands. -/
theorem exists_bands {c v : ℝ → Space} (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hcp : Function.Periodic c (2 * π)) (hvp : Function.Periodic v (2 * π))
    (hinj : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * π))
    (hind : ∀ t, LinearIndependent ℝ ![deriv c t, v t]) :
    ∃ w : ℝ, 0 < w ∧ IsBandFamily 𝓘(ℝ, Space) (bands c v w) ∧
      ∃ L : FramedLink 𝓘(ℝ, Space) Space, (L : Set Space) = bandSet (bands c v w) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_exists_framedLink_curveBand
    (c := fun _ : Fin 1 => c) (v := fun _ => v) (fun _ => hc) (fun _ => hv) (fun _ => hcp)
    (fun _ => hvp) (fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩) fun _ => hind
  obtain ⟨hb, -⟩ := h ε hε le_rfl
  exact ⟨ε, hε, hb, ⟨bandSet (bands c v ε), 1, _, hb, rfl⟩, rfl⟩

/-- The flat annulus round the circle. -/
theorem exists_flatBands : ∃ w : ℝ, 0 < w ∧ IsBandFamily 𝓘(ℝ, Space) (bands circleCurve radial w) ∧
    ∃ L : FramedLink 𝓘(ℝ, Space) Space, (L : Set Space) = bandSet (bands circleCurve radial w) :=
  exists_bands contDiff_data.1 contDiff_data.2.1 periodic_data.1 periodic_data.2.1
    (fun _ _ => exists_sub_eq_of_circleCurve) fun θ => linearIndependent_of_planeDet <| Or.inl <| by
      rw [deriv_circleCurve, radial, shadowL_vec, shadowL_vec]
      simp [planeDet]
      nlinarith [sin_sq_add_cos_sq θ]

/-- The twisted annulus round the circle. -/
theorem exists_twistedBands : ∃ w : ℝ, 0 < w ∧
    IsBandFamily 𝓘(ℝ, Space) (bands circleCurve turning w) ∧
    ∃ L : FramedLink 𝓘(ℝ, Space) Space, (L : Set Space) = bandSet (bands circleCurve turning w) :=
  exists_bands contDiff_data.1 contDiff_data.2.2.1 periodic_data.1 periodic_data.2.2.1
    (fun _ _ => exists_sub_eq_of_circleCurve) fun θ => linearIndependent_of_planeDet <| by
      by_cases h : cos θ = 0
      · refine Or.inr ⟨by simp [deriv_circleCurve], ?_, shadowL_deriv_circleCurve_ne_zero θ⟩
        have := sin_sq_add_cos_sq θ
        simp [turning]
        intro h'
        simp [h, h'] at this
      · left
        rw [deriv_circleCurve, turning, shadowL_vec, shadowL_vec]
        simp [planeDet]
        intro h'
        apply h
        linear_combination (-1 : ℝ) * h' - cos θ * sin_sq_add_cos_sq θ

/-- The band parallel to the plane along the figure eight. -/
theorem exists_eightBands : ∃ w : ℝ, 0 < w ∧
    IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w) ∧
    ∃ L : FramedLink 𝓘(ℝ, Space) Space, (L : Set Space) =
        bandSet (bands eightCurve eightNormal w) :=
  exists_bands contDiff_data.2.2.2.1 contDiff_data.2.2.2.2 periodic_data.2.2.2.1
    periodic_data.2.2.2.2 (fun _ _ => exists_sub_eq_of_eightCurve)
    fun θ => linearIndependent_of_planeDet (Or.inl (planeDet_eight_pos θ).ne')

/-- The cores of a band along a curve. -/
theorem bands_core (c v : ℝ → Space) (w : ℝ) (i : Fin 1) (s : ℝ) :
    bands c v w i (s, 0) = c (2 * π * s) :=
  curveBand_zero_right _ _ w i s

/-- The velocity of the shadow of a core in the logarithmic chart. -/
theorem deriv_shadow {c : ℝ → Space} (hc : ContDiff ℝ ∞ c) (v : ℝ → Space) (w : ℝ) (i : Fin 1) (s :
    ℝ) :
    deriv (fun s => logChart (proj (bands c v w i (s, 0)))) s =
      (2 * π) • Reidemeister.shadowL (deriv c (2 * π * s)) := by
  simp only [bands_core, logChart_proj_eq]
  have h1 : HasDerivAt (fun s => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h2 := ((hc.differentiable (by simp)) (2 * π * s)).hasDerivAt.scomp s h1
  have h3 := Reidemeister.shadowL.hasFDerivAt.comp_hasDerivAt s h2
  simpa [Function.comp_def] using h3.deriv

/-- The twist function of a band along a curve in the logarithmic chart. -/
theorem twistDet_bands {c : ℝ → Space} (hc : ContDiff ℝ ∞ c) (v : ℝ → Space) (w : ℝ) (i : Fin 1)
    (s : ℝ) : twistDet proj logChart (bands c v w) i s = 2 * π * w *
      planeDet (Reidemeister.shadowL (deriv c (2 * π * s)))
        (Reidemeister.shadowL (v (2 * π * s))) := by
  rw [twistDet, deriv_shadow hc v w i s]
  have h1 : HasDerivAt (fun t => logChart (proj (bands c v w i (s, t))))
      (w • Reidemeister.shadowL (v (2 * π * s))) 0 := by
    simp only [logChart_proj_eq, bands, curveBand, map_add, map_smul]
    have ht : HasDerivAt (fun t : ℝ => w * t) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul w
    exact (ht.smul_const _).const_add _
  rw [h1.deriv]
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A thin band along a curve is a band germ with regular shadow when the shadow of the curve
is regular. -/
theorem isRegularGerm_bands {c v : ℝ → Space} {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands c v w))
    (hreg : IsRegularOver (Manifold.Orientation.euclidean 3) proj
      (fun i s => bands c v w i (s, 0)) univ)
    (hsimple : ∀ i s, twistDet proj logChart (bands c v w) i s = 0 →
      deriv (twistDet proj logChart (bands c v w) i) s ≠ 0) :
    IsRegularGerm (Manifold.Orientation.euclidean 3) proj (bands c v w) := by
  refine ⟨hb.isBandGerm, hreg, fun e ψ h i s hs h0 => ?_⟩
  have hint : (𝓡 3).IsInteriorPoint (bands c v w i (s, 0)) := BoundarylessManifold.isInteriorPoint
  have hr := h.mem_range _ hint hs
  exact isFibreChart_id.deriv_twistDet_ne_zero_of_isFibreChart h hb.1 i ⟨_, rfl⟩ hr
    (hsimple i s) h0

/-- The shadows of a circle with any field are regular. -/
theorem isRegularOver_circle {v : ℝ → Space} {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve v w)) :
    IsRegularOver (Manifold.Orientation.euclidean 3) proj
      (fun i s => bands circleCurve v w i (s, 0)) univ := by
  have key : ∀ i j s s', proj (bands circleCurve v w i (s, 0)) =
      proj (bands circleCurve v w j (s', 0)) → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' h
    have h' := congrArg logChart h
    rw [logChart_proj_eq, logChart_proj_eq, bands_core, bands_core, circleCurve, circleCurve,
      shadowL_vec, shadowL_vec] at h'
    obtain ⟨k, hk⟩ := exists_sub_eq
      (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h')
      (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h')
    refine ⟨Subsingleton.elim i j, -k, ?_⟩
    have hpi : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    push_cast
    linarith
  refine isRegularOver_of_exists_isFibreChart (isCoreSystem_of_isBandFamily hb)
    (fun i s _ => ⟨logChart, id, isFibreChart_id, proj_mem_source _, ?_⟩)
    (fun i j s s' _ h hne => absurd (key i j s s' h) hne)
    fun i j k s s' s'' _ h _ => Or.inl (key i j s s' h)
  rw [deriv_shadow contDiff_data.1 v w i s]
  exact smul_ne_zero (by positivity) (shadowL_deriv_circleCurve_ne_zero _)

/-- **Deformations keeping the cores do not change the half-twist number**, for curves whose
shadows stay in a disc of the logarithmic chart. -/
theorem halfTwistNumber_eq_of_family [T2Space (EuclideanHalfSpace 2)] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → Space} {r : ℝ} (hG : IsGermFamily 𝓘(ℝ, Space) G)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, G u i (s, 0) = G 0 i (s, 0))
    (hr : ∀ i s, ‖Reidemeister.shadowL (G 0 i (s, 0))‖ ≤ r)
    (h0 : IsRegularGerm (Manifold.Orientation.euclidean 3) proj (G 0))
    (h1 : IsRegularGerm (Manifold.Orientation.euclidean 3) proj (G 1)) {a b : ℤ}
    (ha : IsHalfTwistNumber (Manifold.Orientation.euclidean 3) proj (G 0) a)
    (hb : IsHalfTwistNumber (Manifold.Orientation.euclidean 3) proj (G 1) b) : a = b := by
  refine ha.eq_of_immersed isSmoothlyFibred_proj isFibreChart_id hG (r := r) (fun i s => Or.inr
    fun u hu => ⟨Reidemeister.shadowL (G 0 i (s, 0)), ?_, ?_⟩) le_rfl zero_le_one le_rfl
    (fun u hu e' ψ' h' i s hs => ?_) h0 h1 hb
  · exact mem_closedBall_zero_iff.2 (hr i s)
  · rw [hfix u hu, ← logChart_proj_eq]
    exact logChart.left_inv (proj_mem_source _)
  · have heq : (fun s => e' (proj (G u i (s, 0)))) = fun s => e' (proj (G 0 i (s, 0))) :=
      funext fun s => by rw [hfix u hu]
    rw [heq]
    exact h0.2.1.1 e' ψ' h' i s (mem_univ _) (by rwa [hfix u hu] at hs)

end Export.BracketWitness
