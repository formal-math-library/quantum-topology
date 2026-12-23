/-
Half twists over the Möbius strip.
-/
import Canon.Lemmas.Export.Skein.FramingCount
import Canon.Lemmas.Manifold.HalfPlaneCharts
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Manifold.Models.MoebiusThickening

/-!
# Half twists over the Möbius strip

The zero section of the twisted thickening of the open Möbius strip `F` holds the core circle of
`F`, a one-sided curve.  A band about it which makes `k` half turns against the surface has `k`
half twists.  It is a Möbius band for even `k`, for instance the band in the zero section for
`k = 0`, and an annulus for odd `k`.

The strip has its charts in the half-plane here (`Manifold.halfPlaneCharts`).

## Main definitions

* `Manifold.MoebiusStrip.coreTube`: a tube about the core circle.

## Main results

* `Manifold.MoebiusStrip.tubeBand_coreTube_add_one`: the bands are annuli or Möbius bands.
* `Manifold.MoebiusStrip.isFramingHalfTwists_coreTube`: the number of half twists.
-/

open Set
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold.MoebiusStrip

/-- The denominator of the tube about the core circle. -/
private def tubeDen (q : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 + q 1 ^ 2 + q 2 ^ 2

/-- The denominator is positive. -/
private theorem tubeDen_pos (q : EuclideanSpace ℝ (Fin 3)) : 0 < tubeDen q := by
  unfold tubeDen
  positivity

/-- The denominator is smooth. -/
private theorem contDiff_tubeDen : ContDiff ℝ ∞ tubeDen := by
  unfold tubeDen
  fun_prop

/-- The levels of the tube about the core circle lie strictly inside the interval `[0, 1]`. -/
private theorem tubeLevel_mem (q : EuclideanSpace ℝ (Fin 3)) :
    1 / 2 + q 2 / tubeDen q ∈ Ioo (0 : ℝ) 1 := by
  have h : |q 2 / tubeDen q| < 1 / 2 := by
    rw [abs_div, abs_of_pos (tubeDen_pos q), div_lt_iff₀ (tubeDen_pos q), tubeDen]
    nlinarith [sq_nonneg (|q 2| - 1), sq_abs (q 2), sq_nonneg (q 1)]
  have h' := abs_lt.1 h
  constructor <;> linarith [h'.1, h'.2]

/-- The tube about the core circle, in the thickened plane. -/
private def tubeLift (q : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × unitInterval :=
  ((q 0, q 1 / tubeDen q),
    ⟨1 / 2 + q 2 / tubeDen q, (tubeLevel_mem q).1.le, (tubeLevel_mem q).2.le⟩)

/-- A tube about the core circle of the zero section, in the twisted thickening. -/
def coreTube (q : EuclideanSpace ℝ (Fin 3)) : Thickening := cover (tubeLift q)

/-- In the thickened plane the tube about the core circle is smooth. -/
private theorem contMDiff_tubeLift :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ tubeLift := by
  have h0 : ∀ q, tubeDen q ≠ 0 := fun q => (tubeDen_pos q).ne'
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (q 0, q 1 / tubeDen q) :=
    ContDiff.prodMk (by fun_prop) (ContDiff.div (by fun_prop) contDiff_tubeDen h0)
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => 1 / 2 + q 2 / tubeDen q :=
    contDiff_const.add (ContDiff.div (by fun_prop) contDiff_tubeDen h0)
  refine h1.contMDiff.prodMk ?_
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨h2.continuous.subtype_mk _, h2.contMDiff⟩

/-- The tube about the core circle is smooth. -/
theorem contMDiff_coreTube :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ coreTube :=
  isLocalDiffeomorph_cover.contMDiff.comp contMDiff_tubeLift

/-- Once round the core circle the tube comes back after half a turn. -/
theorem coreTube_add_one (s x y : ℝ) : coreTube !₂[s + 1, x, y] = coreTube !₂[s, -x, -y] := by
  have h : tubeLift !₂[s + 1, x, y] = deck 1 (tubeLift !₂[s, -x, -y]) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · simp [tubeLift, deck]
    · simp [tubeLift, deck, tubeDen, neg_div]
    · simp [tubeLift, deck, tubeDen, neg_div, flipPow_one, unitInterval.coe_symm_eq]
      ring
  rw [coreTube, h, cover_deck]
  rfl

/-- The derivative at `0` of the coordinates of the tube along a line through the axis. -/
private theorem hasDerivAt_quotient (c d : ℝ) :
    HasDerivAt (fun t : ℝ => t * c / (2 + t ^ 2 * d)) (c / 2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 + t ^ 2 * d) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const d).const_add 2
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const c).div h1 (by simp)
  refine h2.congr_deriv ?_
  simp
  ring

/-- In the thickened plane, the tube about the core circle is an immersion along its axis. -/
private theorem injective_mfderiv_tubeLift (s : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) tubeLift
      !₂[s, 0, 0]) := by
  refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 3)) hv => ?_
  have hline : HasDerivAt (fun t : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (!₂[s, 0, 0] : EuclideanSpace ℝ _)
  have key : ∀ g : (ℝ × ℝ) × unitInterval → ℝ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ g →
      HasDerivAt (fun t : ℝ => g (tubeLift (!₂[s, 0, 0] + t • v))) 0 0 := fun g hg => by
    have h1 := ((hg.mdifferentiable (by simp) (tubeLift !₂[s, 0, 0])).hasMFDerivAt).comp _
      (contMDiff_tubeLift.mdifferentiable (by simp) (!₂[s, 0, 0])).hasMFDerivAt
    refine (h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).congr_deriv ?_
    exact (congrArg (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ) g (tubeLift !₂[s, 0, 0])) hv).trans
      (ContinuousLinearMap.map_zero _)
  have hden (t : ℝ) : tubeDen (!₂[s, 0, 0] + t • v) = 2 + t ^ 2 * (v 1 ^ 2 + v 2 ^ 2) := by
    simp [tubeDen]
    ring
  have h0 : v 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s + t * v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add s
    exact h1.unique ((key (fun a => a.1.1)
      (contDiff_fst.contMDiff.comp contMDiff_fst)).congr_of_eventuallyEq
        (.of_forall fun t => by simp [tubeLift]))
  have h1 : v 1 / 2 = 0 := (hasDerivAt_quotient _ (v 1 ^ 2 + v 2 ^ 2)).unique ((key (fun a => a.1.2)
    (contDiff_snd.contMDiff.comp contMDiff_fst)).congr_of_eventuallyEq
      (.of_forall fun t => by simp [tubeLift, hden]))
  have h2 : v 2 / 2 = 0 := ((hasDerivAt_quotient _ (v 1 ^ 2 + v 2 ^ 2)).const_add (1 / 2)).unique
    ((key (fun a => (a.2 : ℝ)) (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).congr_of_eventuallyEq
      (.of_forall fun t => by simp [tubeLift, hden]))
  refine PiLp.ext fun j => ?_
  fin_cases j
  exacts [h0, (div_eq_zero_iff.1 h1).resolve_right two_ne_zero,
    (div_eq_zero_iff.1 h2).resolve_right two_ne_zero]

/-- The tube about the core circle is a local diffeomorphism along its axis. -/
theorem bijective_mfderiv_coreTube (s : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) coreTube
      !₂[s, 0, 0]) := by
  have h1 : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
      coreTube !₂[s, 0, 0]) := by
    have h2 := mfderiv_comp (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (isLocalDiffeomorph_cover.contMDiff.mdifferentiable (by simp) _)
      (contMDiff_tubeLift.mdifferentiable (by simp) _)
    have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) coreTube
      !₂[s, 0, 0] = _ := h2
    rw [h3]
    exact ((isLocalDiffeomorph_cover _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_mfderiv_tubeLift s)
  refine ⟨h1, ?_⟩
  have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) := by simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h4).1 h1

/-- The tube about the core circle preserves orientation along its axis, for one of the two
orientations of the twisted thickening. -/
theorem exists_isTube :
    ∃ o : Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
      Skein.Fibred.IsTube o fun _ : Fin 1 => coreTube := by
  obtain ⟨o, ho⟩ : ∃ o : Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening,
      (Orientation.euclidean 3).PreservesAt o coreTube !₂[0, 0, 0] := by
    obtain ⟨o⟩ := Thickening.isOrientable
    exact (Orientation.preservesAt_or_neg (Orientation.euclidean 3) o
      (bijective_mfderiv_coreTube 0)).elim (fun h => ⟨o, h⟩) fun h => ⟨-o, h⟩
  refine ⟨o, fun _ => contMDiff_coreTube, fun _ s => ?_, fun _ => .inr coreTube_add_one⟩
  have hU : IsPreconnected (range fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) :=
    isPreconnected_range (by fun_prop)
  refine ho.of_isPreconnected hU (fun x _ => (contMDiff_coreTube x).of_le (by simp)) ?_ ⟨0, rfl⟩
    ⟨s, rfl⟩
  rintro _ ⟨s, rfl⟩
  exact bijective_mfderiv_coreTube s

/-- The twisted thickening is a bundle of intervals with the zero section as its middle level. -/
theorem isIBundleWithZeroSection_thickening :
    IsIBundleWithZeroSection (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) thickeningCore.proj
      Thickening.zero := fun b =>
  ⟨thickeningCore.localTriv (thickeningCore.indexAt b), thickeningCore.mem_baseSet_at b,
    Thickening.contMDiffOn_localTriv _, Thickening.contMDiffOn_localTriv_symm _,
    fun y _ => ⟨rfl, Thickening.localTriv_zero _ y⟩⟩

/-- The axis of the tube is the core circle. -/
theorem coreTube_axis (s : ℝ) : coreTube !₂[s, 0, 0] = cover ((s, 0), ⟨1 / 2, by norm_num⟩) := by
  rw [coreTube]
  congr 1
  simp [tubeLift]

/-- The tube lies in the interior of the twisted thickening. -/
theorem isInteriorPoint_coreTube (q : EuclideanSpace ℝ (Fin 3)) :
    (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)).IsInteriorPoint (coreTube q) := by
  have h : tubeLift q ∈ (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)).interior ((ℝ × ℝ) × unitInterval) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior (tubeLevel_mem q)⟩
  exact ((isLocalDiffeomorph_cover (tubeLift q)).isInteriorPoint_iff (by simp)).1 h

/-- The core circle of the zero section is an embedded closed curve. -/
theorem isCoreSystem_coreTube : Skein.Fibred.IsCoreSystem (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
    fun (_ : Fin 1) s => coreTube !₂[s, 0, 0] := by
  have hline : ∀ s : ℝ, HasFDerivAt (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)) s := fun s => by
    have h1 : (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
        fun s => s • EuclideanSpace.single 0 (1 : ℝ) := by
      funext s
      ext j
      fin_cases j <;> simp
    rw [h1]
    exact (hasFDerivAt_id s).smul_const _
  have hsm : ContDiff ℝ ∞ fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_piLp' 2 fun j => by fin_cases j <;> simp <;> fun_prop
  refine ⟨fun _ => contMDiff_coreTube.comp hsm.contMDiff, fun _ s => ?_, fun _ s => ?_,
    fun i j s s' h => ⟨Subsingleton.elim _ _, ?_⟩, fun _ s => isInteriorPoint_coreTube _⟩
  · simpa using coreTube_add_one s 0 0
  · have h1 := ((contMDiff_coreTube.mdifferentiable (by simp) _).hasMFDerivAt.comp s
      (hline s).hasMFDerivAt).mfderiv
    have h2 : mfderiv 𝓘(ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (fun s => coreTube !₂[s, 0, 0]) s = _ := h1
    rw [h2]
    have h3 : Function.Injective ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := fun x y hxy => by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxy
    exact (bijective_mfderiv_coreTube s).1.comp h3
  · simp only [coreTube_axis] at h
    obtain ⟨m, hm⟩ := exists_deck_of_cover_eq h
    exact ⟨m, congrArg (fun a : (ℝ × ℝ) × unitInterval => a.1.1) hm⟩

/-- Over the axis the projection of the tube does not depend on the third coordinate. -/
theorem proj_coreTube (s y : ℝ) : thickeningCore.proj (coreTube !₂[s, 0, y]) = proj (s, 0) := by
  change proj (tubeLift !₂[s, 0, y]).1 = _
  simp [tubeLift]

/-- The axis of the tube is the core circle of the zero section. -/
theorem coreTube_axis_eq_zero (s : ℝ) :
    coreTube !₂[s, 0, 0] = Thickening.zero (coreLoop (2 * π * s)) := by
  rw [coreTube_axis, coreLoop, coreStrip, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', zero_div]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_))
  simp only [cover, flipPow, Thickening.zero]
  split_ifs
  · rfl
  · norm_num [unitInterval.coe_symm_eq]

/-- Once round the core circle the band with `k` half turns comes back as an annulus if `k` is odd
and as a Möbius band if `k` is even. -/
theorem tubeBand_coreTube_add_one (k : ℤ) (s t : ℝ) :
    Skein.Fibred.tubeBand (fun _ : Fin 1 => coreTube) (fun _ s => k * π * s) 0 (s + 1, t) =
      Skein.Fibred.tubeBand (fun _ : Fin 1 => coreTube) (fun _ s => k * π * s) 0
        (s, if Even k then -t else t) := by
  have h : k * π * (s + 1) = k * π * s + k * π := by ring
  rcases Int.even_or_odd k with hk | hk
  · simp [Skein.Fibred.tubeBand, coreTube_add_one, h, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, hk, hk.neg_one_zpow]
  · simp [Skein.Fibred.tubeBand, coreTube_add_one, h, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, Int.not_even_iff_odd.2 hk, hk.neg_one_zpow]

/-- **Half twists of bands about the core circle of the Möbius strip.**  Turned by `k` half turns
against the surface once round the core circle, the band has `k` half twists. -/
theorem isFramingHalfTwists_coreTube :
    letI := halfPlaneCharts MoebiusStrip
    ∃ o : Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening, ∀ k : ℤ,
      Export.IsFramingHalfTwists o thickeningCore.proj
        (Skein.Fibred.tubeBand (fun _ : Fin 1 => coreTube) fun _ s => k * π * s) k := by
  let _ := halfPlaneCharts MoebiusStrip
  have := isManifold_halfPlaneCharts MoebiusStrip
  obtain ⟨o, ho⟩ := exists_isTube
  refine ⟨o, fun k => ?_⟩
  have hv : ∀ (_ : Fin 1) (s y : ℝ), thickeningCore.proj (coreTube !₂[s, 0, y]) =
      thickeningCore.proj (coreTube !₂[s, 0, 0]) := fun _ s y => by simp only [proj_coreTube]
  have h := Export.isFramingHalfTwists_tubeBand (k := fun _ => k) (θ := fun _ s => k * π * s)
    (Skein.Fibred.isSmoothlyFibred_of_isIBundleWithZeroSection (by simp)
      isIBundleWithZeroSection_thickening.halfPlaneCharts o).isVerticallyFibred ho
    isCoreSystem_coreTube (Export.hasRegularShadows_of_vertical ho
      (fun _ _ => isInteriorPoint_coreTube _) hv fun i j s s' h => ⟨Subsingleton.elim _ _, ?_⟩) hv
    (fun _ => by fun_prop) fun _ s => by ring
  · simpa using h
  · simp only [proj_coreTube] at h
    obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 h
    exact ⟨m, congrArg Prod.fst hm⟩

end Manifold.MoebiusStrip
