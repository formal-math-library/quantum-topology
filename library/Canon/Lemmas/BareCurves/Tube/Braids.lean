/-
Lemmas only: the boundaries of the curves in the standard tube are closed braids.
-/
import Canon.Lemmas.BareCurves.BraidBoundary
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.SkeinProduct
import Canon.Lemmas.BareCurves.Tube.Rings
import Canon.Lemmas.BareCurves.Tube.Turn
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.StatementNotions.Manifold.OpensOneForm

/-!
# The boundaries of the curves in the standard tube are closed braids

The boundary of a curve between the two solid tori runs round them without turning back, so it
consists of a closed braid in each of them; the area of the curve gives the number of strands.

## Main results

* `BareCurves.exists_closedBraid`: the part of a link over a ring is a closed braid if it runs round
  the ring without turning back.
* `BareCurves.exists_isBoundaryLink_vertical`: the boundary link for the vertical field.
* `BareCurves.exists_hasBraids`: the boundaries are closed braids.
-/

open Complex Manifold Set SkeinCount TopologicalSpace
open Braid (BraidGroup)
open Homfly hiding thickening
open FurtherProofs.OoguriVafa (partialDeriv)
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ComplexConjugate ContDiff Topology Real

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The part of a link over a ring is a closed braid if it runs round the ring without turning
back. -/
theorem exists_closedBraid {r : ℝ} (hr : 0 < r) {H : Set ℂ} {L : ClosedLink H}
    {c : Fin L.1.2.1 → ℝ → R3} (hc : ∀ j t, (L.1.2.2.2 j).1 t = c j t)
    (hv : ∀ j t, (L.1.2.2.2 j).2 t = vertical) {J : Finset (Fin L.1.2.1)}
    (hJ : ∀ j t, shadow (c j t) ∈ openRing r ↔ j ∈ J)
    (hpos : ∀ j ∈ J, ∀ t, 0 < (deriv (fun s => shadow (c j s)) t / shadow (c j t)).im) {k : ℕ}
    (hk : ∑ j ∈ J, ∫ t in (0 : ℝ)..1, (deriv (fun s => shadow (c j s)) t / shadow (c j t)).im =
      2 * π * k) :
    ∃ (D : ClosedLink Annulus.region) (β : BraidGroup k), Quot.mk _ D = Annulus.closureClass β ∧
      pushPoints (scale r) '' D.1.points = L.1.points ∩ {q | shadow q.1 ∈ openRing r} := by
  obtain rfl : (fun j => (L.1.2.2.2 j).1) = c := funext fun j => funext (hc j)
  have hE := isEmbeddingFamily_scale_inv hr
  let T : ClosedLink (openRing r) := ⟨select L.1 J,
    isSurfaceTangle_select (isOpen_openRing r) L.2 fun j hj t => (hJ j t).2 hj⟩
  let D := hE.push fun _ => T
  -- the winding
  have hw (j : Fin L.1.2.1) : (fun t => deriv (fun s => shadow (scale r⁻¹ ((L.1.2.2.2 j).1 s))) t /
      shadow (scale r⁻¹ ((L.1.2.2.2 j).1 t))) = fun t =>
        deriv (fun s => shadow ((L.1.2.2.2 j).1 s)) t / shadow ((L.1.2.2.2 j).1 t) := by
    funext t
    simp only [shadow_scale]
    rw [deriv_const_mul_field, mul_div_mul_left _ _ (by simp [hr.ne'])]
  have hD (f : (ℝ → ℂ) → ℂ) : ∑ j, f (fun t => deriv (fun s => shadow ((D.1.2.2.2 j).1 s)) t /
      shadow ((D.1.2.2.2 j).1 t)) = ∑ j ∈ J, f fun t =>
        deriv (fun s => shadow ((L.1.2.2.2 j).1 s)) t / shadow ((L.1.2.2.2 j).1 t) := by
    refine (Fintype.sum_equiv finSigmaFinEquiv.symm _ (fun q : Σ _ : Fin 1, Fin J.card => f fun t =>
      deriv (fun s => shadow (scale r⁻¹ ((L.1.2.2.2 (J.orderEmbOfFin rfl q.2)).1 s))) t /
        shadow (scale r⁻¹ ((L.1.2.2.2 (J.orderEmbOfFin rfl q.2)).1 t))) fun j => rfl).trans ?_
    rw [Fintype.sum_sigma, Fin.sum_univ_one]
    simp only [hw]
    conv_rhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    rfl
  have hpos' (j t) : 0 < (deriv (fun s => shadow ((D.1.2.2.2 j).1 s)) t /
      shadow ((D.1.2.2.2 j).1 t)).im := by
    have h1 := congrFun (hw (J.orderEmbOfFin rfl (finSigmaFinEquiv.symm j).2)) t
    refine lt_of_lt_of_eq (hpos _ (J.orderEmbOfFin_mem rfl (finSigmaFinEquiv.symm j).2) t)
      (congrArg im h1.symm)
  have h0 (j) (hj : j ∈ J) (t) : shadow ((L.1.2.2.2 j).1 t) ≠ 0 := fun h => by
    have h1 := ((hJ j t).2 hj).1
    rw [h, norm_zero] at h1
    exact h1.not_gt hr
  have hi (j) (hj : j ∈ J) : (∫ t in (0 : ℝ)..1, deriv (fun s => shadow ((L.1.2.2.2 j).1 s)) t /
      shadow ((L.1.2.2.2 j).1 t)).im = ∫ t in (0 : ℝ)..1,
        (deriv (fun s => shadow ((L.1.2.2.2 j).1 s)) t / shadow ((L.1.2.2.2 j).1 t)).im := by
    have h1 : ContDiff ℝ ∞ fun s => shadow ((L.1.2.2.2 j).1 s) :=
      contDiff_shadow.comp (L.2.2.1 j).1
    exact (imCLM.intervalIntegral_comp_comm (((h1.continuous_deriv (by simp)).div h1.continuous
      (h0 j hj)).intervalIntegrable 0 1)).symm
  obtain ⟨m, hm⟩ := exists_hasWinding D
  obtain rfl : m = k := by
    have h1 := congrArg im ((hD fun g => ∫ t in (0 : ℝ)..1, g t).symm.trans hm)
    rw [im_sum, Finset.sum_congr rfl hi, hk] at h1
    have h2 : (m : ℝ) = k := by simpa [Real.pi_ne_zero, eq_comm] using h1
    exact_mod_cast h2
  obtain ⟨β, hβ⟩ := exists_closureClass_eq (D := D) (fun j t => by
    have h1 := hv (J.orderEmbOfFin rfl (finSigmaFinEquiv.symm j).2) t
    refine (congrArg (fderiv ℝ (scale r⁻¹) _) h1).trans ?_
    rw [ContinuousLinearMap.fderiv]
    ext i
    fin_cases i <;> simp [scale_apply, vertical]) hpos' hm
  refine ⟨D, β, hβ.symm, ?_⟩
  rw [show D.1.points = _ from (hE.points_pushUnion fun _ => T.2).trans (iUnion_const _),
    image_pushPoints_scale (mul_inv_cancel₀ hr.ne')]
  exact points_select (isOpen_openRing r) L.2 hJ

/-- The first coordinate does not change in the direction of the vertical field. -/
theorem mfderiv_tubeBrane_vertical (m : thickening tubeRegion) :
    (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m vertical) 0 = 0 := by
  have hv (t : ℝ) : shadow (m.1 + t • vertical) = shadow m.1 := by
    apply Complex.ext <;> simp [shadow, vertical]
  let κ (t : ℝ) : thickening tubeRegion := ⟨m.1 + t • vertical, by
    change shadow _ ∈ interior tubeRegion
    rw [hv]
    exact m.2⟩
  have hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ κ := contMDiff_opens_iff.2 fun t =>
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => m.1 + t • vertical).contMDiff t
  have h0 : κ 0 = m := Subtype.ext (by simp [κ])
  have h1 : HasDerivAt (fun t : ℝ => m.1 + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add m.1
  have h2 := (hasMFDerivAt_comp_val (A := fun z : Fin 3 → ℂ => z 0) (differentiableAt_apply _ _)
    ((contMDiff_tubeBrane.comp hκ).mdifferentiableAt (by simp) (x := 0))).mfderiv
  have h3 : (fun t => ((tubeBrane ∘ κ) t).1 0) = fun _ => (tubeBrane m).1 0 := by
    funext t
    simp only [Function.comp, tubeBrane, κ, hv]
    split_ifs <;> rfl
  rw [(hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv, mfderiv_comp 0
    (contMDiff_tubeBrane.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp)),
    StatementNotions.mfderiv_eq_of_val (hκ.mdifferentiableAt (by simp)) h1.hasFDerivAt.hasMFDerivAt,
    h3, mfderiv_const, h0] at h2
  exact (congrArg (fun v : R3 => (show Fin 3 → ℂ from
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m v) 0) (one_smul ℝ vertical).symm).trans
      (congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) h2).symm

/-- A product with a real function turns as the other factor. -/
theorem im_deriv_mul_div {ρ : ℝ → ℝ} {g : ℝ → ℂ} {t : ℝ} (hρ : DifferentiableAt ℝ ρ t)
    (hg : DifferentiableAt ℝ g t) (h0 : ρ t ≠ 0) (h1 : g t ≠ 0) :
    (deriv (fun t => ρ t * g t) t / (ρ t * g t)).im = (deriv g t / g t).im := by
  have h2 : deriv (fun t => ρ t * g t) t = deriv ρ t * g t + ρ t * deriv g t :=
    (hρ.hasDerivAt.ofReal_comp.mul hg.hasDerivAt).deriv
  have h3 : (ρ t : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
  rw [h2, show (deriv ρ t * g t + ρ t * deriv g t) / (ρ t * g t) =
    ((deriv ρ t / ρ t : ℝ) : ℂ) + deriv g t / g t by push_cast; field_simp, add_im, ofReal_im,
    zero_add]

/-- Curves whose boundary runs round the solid tori without turning back have a boundary link for
the vertical field. -/
theorem exists_isBoundaryLink_vertical {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) {u : BareMap (range tubeBrane)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) (hinj : Function.Injective u.toFun)
    (h : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, partialDeriv (fun q => (u.toFun q).1 0) 1 p ≠ 0) :
    ∃ L : ClosedLink tubeRegion, IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun L := by
  have hi := (isLagrangianEmbedding_tubeBrane hσ).2.1
  refine exists_isBoundaryLink ⟨isImmersion_of_injective_mfderiv (by simp) hi.contMDiff
    hi.injective_mfderiv, hi.isEmbedding⟩
    (StatementNotions.contMDiff_field fun i => contMDiff_const) hu hinj.injOn fun p hp => ?_
  obtain ⟨m, hm⟩ := u.mapsTo_boundary hp
  have h1 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => A (EuclideanSpace.single 1 1))
    (hasMFDerivAt_comp_val (A := fun z : Fin 3 → ℂ => z 0) (differentiableAt_apply _ _)
      (hu.mdifferentiableAt (by simp) (x := p))).mfderiv
  rw [(hasFDerivAt_apply (𝕜 := ℝ) _ _).fderiv] at h1
  refine ⟨m, hm, (LinearIndependent.pair_iff' fun h' => h p hp (h1.trans (congrFun h' 0))).2
    fun a ha => ?_⟩
  have h3 := (congrFun ha 0).trans (mfderiv_tubeBrane_vertical m)
  obtain rfl : a = 0 := (smul_eq_zero.1 h3).resolve_right fun h' => h p hp (h1.trans h')
  have h4 := hi.injective_mfderiv m (((zero_smul ℝ _).symm.trans ha).symm.trans (map_zero _).symm)
  have h5 : (vertical : R3) 2 = 0 := congrArg (fun v : R3 => v 2) h4
  simp [vertical] at h5

/-- In the second solid torus the first coordinate turns as the shadow. -/
theorem norm_eq_two_and_turn_eq {m : ℝ → thickening tubeRegion}
    (hm : Differentiable ℝ fun t => shadow (m t).1)
    (hz : Differentiable ℝ fun t => (tubeBrane (m t)).1 0)
    (h : ∀ t, shadow (m t).1 ∈ openRing 1) (t : ℝ) : ‖(tubeBrane (m t)).1 0‖ = 2 ∧
      (deriv (fun t => shadow (m t).1) t / shadow (m t).1).im =
        (deriv (fun t => (tubeBrane (m t)).1 0) t / (tubeBrane (m t)).1 0).im := by
  have h0 (t) : ‖shadow (m t).1‖ ≠ 0 := (zero_lt_one.trans (h t).1).ne'
  have h1 (t) : ‖(tubeBrane (m t)).1 0‖ = 2 ∧
      shadow (m t).1 = (‖shadow (m t).1‖ / 2 : ℝ) * (tubeBrane (m t)).1 0 := by
    have h2 : (‖shadow (m t).1‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (h0 t)
    rw [((tubeBrane_apply _).resolve_left fun h' => by linarith [(h t).1, h'.1.2]).2]
    constructor
    · simp [h0]
    · simp
      field_simp
  exact ⟨(h1 t).1, (congrArg (fun f : ℝ → ℂ => (deriv f t / f t).im)
    (funext fun s => (h1 s).2)).trans (im_deriv_mul_div
      (((hm t).norm ℝ (norm_ne_zero_iff.1 (h0 t))).div_const 2) (hz t) (by simpa using h0 t)
        (tube_apply_zero_ne_zero _))⟩

/-- In the first solid torus the first coordinate turns in the other direction. -/
theorem norm_eq_one_and_turn_eq {m : ℝ → thickening tubeRegion}
    (hm : Differentiable ℝ fun t => shadow (m t).1)
    (hz : Differentiable ℝ fun t => (tubeBrane (m t)).1 0)
    (h : ∀ t, shadow (m t).1 ∈ openRing (1 / 4)) (t : ℝ) : ‖(tubeBrane (m t)).1 0‖ = 1 ∧
      (deriv (fun t => shadow (m t).1) t / shadow (m t).1).im =
        -(deriv (fun t => (tubeBrane (m t)).1 0) t / (tubeBrane (m t)).1 0).im := by
  have h0 (t) : ‖shadow (m t).1‖ ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 4).trans (h t).1).ne'
  have h1 (t) : ‖(tubeBrane (m t)).1 0‖ = 1 ∧
      shadow (m t).1 = (‖shadow (m t).1‖ : ℝ) * conj ((tubeBrane (m t)).1 0) := by
    have h2 : (‖shadow (m t).1‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (h0 t)
    rw [((tubeBrane_apply _).resolve_right fun h' => by linarith [(h t).2, h'.1.1]).2]
    constructor
    · simp [h0]
    · simp
      field_simp
  have h3 := (hz t).hasDerivAt.star
  refine ⟨(h1 t).1, (congrArg (fun f : ℝ → ℂ => (deriv f t / f t).im)
    (funext fun s => (h1 s).2)).trans ((im_deriv_mul_div
      ((hm t).norm ℝ (norm_ne_zero_iff.1 (h0 t))) h3.differentiableAt (h0 t)
        (by simp [tube_apply_zero_ne_zero])).trans ?_)⟩
  refine (congrArg (fun w => (w / conj ((tubeBrane (m t)).1 0)).im) h3.deriv).trans ?_
  exact (congrArg im (map_div₀ (starRingEnd ℂ) _ _).symm).trans (conj_im _)

/-- The boundary link of a curve whose boundary runs round the solid tori without turning back
consists of two closed braids. -/
theorem exists_braids {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) {u : BareMap (range tubeBrane)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun)
    (h : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, 0 < (if ‖(u.toFun p).1 0‖ = 2 then 1 else -1) *
      (partialDeriv (fun q => (u.toFun q).1 0) 1 p / (u.toFun p).1 0).im) {k : ℕ}
    (hk : area u σ = k * (2 * π * Real.log 2 * c)) {L : ClosedLink tubeRegion}
    (hL : IsBoundaryLink tubeBrane (fun _ => vertical) u.toFun L) :
    ∃ (β β' : BraidGroup k) (D : Fin 2 → ClosedLink Annulus.region),
      Quot.mk _ (D 0) = Annulus.closureClass β ∧ Quot.mk _ (D 1) = Annulus.closureClass β' ∧
        L.1.points = (pushUnion tubePart fun j => (D j).1).points := by
  have hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (u.toFun p).1 0 :=
    (contDiff_apply ℝ ℂ 0).contMDiff.comp (contMDiff_subtype_val.comp hu)
  obtain ⟨γ, h1, h2, h3, h4⟩ := hL
  have hγ : IsBoundaryLoops γ := ⟨fun j => ⟨(h1 j).1, fun t => ⟨(h1 j).2 t, h2 j t⟩⟩, h3⟩
  choose m hm hcm hfm using h4
  have hc (j) : (L.1.2.2.2 j).1 = fun t => (m j t).1 := funext (hcm j)
  have hmd (j) : Differentiable ℝ fun t => shadow (m j t).1 := by
    have h5 := (contDiff_shadow.comp (L.2.2.1 j).1 : ContDiff ℝ ∞ _).differentiable (by simp)
    rwa [hc] at h5
  have hmz (j) : (fun t => (tubeBrane (m j t)).1 0) = fun t => (u.toFun (γ j t)).1 0 :=
    funext fun t => congrArg (fun z : tube => z.1 0) (hm j t)
  have hzd (j) : Differentiable ℝ fun t => (tubeBrane (m j t)).1 0 := by
    rw [hmz]
    exact (contMDiff_iff_contDiff.1 (hz.comp (h1 j).1)).differentiable (by simp)
  have hL' (j t) : shadow (m j t).1 ∈ openRing 1 ∪ openRing (1 / 4) := by
    rw [union_comm, ← tubeRegion_eq]
    exact interior_subset (m j t).2
  obtain ⟨J, hJ⟩ := exists_forall_mem_iff (isOpen_openRing 1) (isOpen_openRing (1 / 4))
    (disjoint_openRing (by norm_num)).symm (c := fun _ j t => (m j t).1)
    (fun j => ((hc j) ▸ (L.2.2.1 j).1.continuous).comp continuous_snd) fun _ _ => hL'
  replace hJ := hJ 0 (by simp)
  have hJ' (j t) : shadow (m j t).1 ∈ openRing (1 / 4) ↔ j ∈ Jᶜ := by
    rw [Finset.mem_compl, ← hJ j t]
    exact ⟨fun h => disjoint_left.1 (disjoint_openRing (by norm_num)) h, (hL' j t).resolve_left⟩
  -- the turns
  let T (j : Fin L.1.2.1) (t : ℝ) : ℝ :=
    (deriv (fun t => (tubeBrane (m j t)).1 0) t / (tubeBrane (m j t)).1 0).im
  have hT (j t) : 0 < (if ‖(tubeBrane (m j t)).1 0‖ = 2 then 1 else -1) * T j t := by
    refine (mul_pos (h2 j t).2 (h _ (h2 j t).1)).trans_eq ?_
    rw [mul_left_comm, ← im_ofReal_mul, ← mul_div_assoc, ← deriv_comp_loop hγ hz]
    simp only [T, hm]
  have ho (j) (hj : j ∈ J) := norm_eq_two_and_turn_eq (hmd j) (hzd j) fun t => (hJ j t).2 hj
  have hi (j) (hj : j ∈ Jᶜ) := norm_eq_one_and_turn_eq (hmd j) (hzd j) fun t => (hJ' j t).2 hj
  -- the numbers of turns
  have hsum : ∑ j, ∫ t in (0 : ℝ)..1, T j t = 0 := by
    simpa only [T, hm] using sum_turn_eq_zero hγ hz fun p => tube_apply_zero_ne_zero _
  have harea : c * ∑ j, ∫ t in (0 : ℝ)..1, Real.log ‖(tubeBrane (m j t)).1 0‖ * T j t =
      k * (2 * π * Real.log 2 * c) := by
    simpa only [T, hm] using (area_eq_sum hσ hu hγ).symm.trans hk
  rw [← Finset.sum_add_sum_compl J] at hsum harea
  have h5 (j) (hj : j ∈ J) : ∫ t in (0 : ℝ)..1, Real.log ‖(tubeBrane (m j t)).1 0‖ * T j t =
      Real.log 2 * ∫ t in (0 : ℝ)..1, T j t := by
    simp only [(ho j hj _).1, intervalIntegral.integral_const_mul]
  have h6 (j) (hj : j ∈ Jᶜ) :
      ∫ t in (0 : ℝ)..1, Real.log ‖(tubeBrane (m j t)).1 0‖ * T j t = 0 := by
    simp [(hi j hj _).1]
  rw [Finset.sum_congr rfl h5, Finset.sum_congr rfl h6, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum] at harea
  have h7 : ∑ j ∈ J, ∫ t in (0 : ℝ)..1, T j t = 2 * π * k := by
    refine mul_left_cancel₀ (mul_ne_zero hσ.1.ne' (Real.log_pos one_lt_two).ne') ?_
    rw [mul_assoc, harea]
    ring
  obtain ⟨D, β, hβ, hD⟩ := exists_closedBraid one_pos hcm hfm hJ (fun j hj t => by
    have h8 := hT j t
    rw [if_pos (ho j hj t).1, one_mul] at h8
    exact h8.trans_eq (ho j hj t).2.symm) (k := k)
      ((Finset.sum_congr rfl fun j hj => by simp only [(ho j hj _).2, T]).trans h7)
  obtain ⟨D', β', hβ', hD'⟩ := exists_closedBraid (by norm_num) hcm hfm hJ' (fun j hj t => by
    have h8 := hT j t
    rw [if_neg (by rw [(hi j hj t).1]; norm_num), neg_one_mul] at h8
    exact h8.trans_eq (hi j hj t).2.symm) (k := k) ((Finset.sum_congr rfl fun j hj => (by
      simp only [(hi j hj _).2, intervalIntegral.integral_neg, T] :
        _ = -∫ t in (0 : ℝ)..1, T j t)).trans (by
        rw [Finset.sum_neg_distrib, ← h7, neg_eq_iff_add_eq_zero, add_comm]
        exact hsum))
  refine ⟨β', β, ![D', D], hβ', hβ, ?_⟩
  rw [isEmbeddingFamily_tubePart.points_pushUnion fun i => (![D', D] i).2, tubePart_eq]
  refine Eq.trans ?_ (Set.ext fun q => by simp [Fin.exists_fin_two] :
    pushPoints (scale (1 / 4)) '' D'.1.points ∪ pushPoints (scale 1) '' D.1.points = _)
  rw [hD, hD', ← inter_union_distrib_left, left_eq_inter]
  intro q hq
  have h8 := shadow_mem hq
  rwa [tubeRegion_eq] at h8

/-- **The boundaries of the curves between the two tori are closed braids**, and the area gives the
number of strands. -/
theorem exists_hasBraids {l c c' : ℝ} (hl : 0 < l) {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) (k : ℕ) : ∃ ε > 0, ∀ (u : BareMap (range tubeBrane))
      (J' : u.carrier → EndoField (Fin 3 → ℂ) tube), IsClean (Fin 3 → ℂ) u → u.IsHolomorphic J' →
      (∀ p, IsWithin σ (productStructure l 1) ε (u.toFun p) (J' p (u.toFun p))
        (productStructure l 1 (u.toFun p))) →
      (∀ p, ‖(u.toFun p).1 0‖ ∉ Icc (5 / 4) (7 / 4) →
        J' p (u.toFun p) = productStructure l 1 (u.toFun p)) →
      (∃ A ∈ areaClass σ (k * (2 * Real.pi * Real.log 2 * c)),
        HasClass (range tubeBrane) u.toFun A) → ∃ β β' : BraidGroup k, HasBraids u β β' := by
  refine ⟨1 / 2, by norm_num, fun u J' hc hu hw hJ' ⟨A, hA, hA'⟩ => ?_⟩
  have hε : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  obtain ⟨hmem, hturn⟩ := norm_mem_Ioo_and_turn_pos hl hσ hε hu hw hJ'
  obtain ⟨L, hL⟩ := exists_isBoundaryLink_vertical hσ hu.1 hc.2.1 fun p hp h => by
    have h1 := hturn p hp
    rw [h, zero_div, zero_im, mul_zero] at h1
    exact h1.false
  obtain ⟨β, β', D, hβ, hβ', hD⟩ := exists_braids hσ hu.1 hturn (hA u hu.1 hA') hL
  exact ⟨β, β', hmem, nonempty_boundary hl hσ hε hu hw, D, L, hβ, hβ', hD, hL⟩

end BareCurves
