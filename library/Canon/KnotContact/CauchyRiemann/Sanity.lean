/-
Tests of the frame of conormal cones, of the linearised equation and of capping operators.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.Checks.KnotContact.ConormalCone
import Canon.Lemmas.KnotContact.OvalChords
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.KnotContact.DiscOrientation
import Canon.KnotContact.DiscWeight
import Canon.Knot.Standard
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.DiameterStrip
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.KnotContact.LinearisedStrip
import Canon.Lemmas.KnotContact.LongAxisCapping
import Canon.Lemmas.KnotContact.OrientedSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingExists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns
import Canon.KnotContact.Conormal.Sanity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Tests of Cauchy-Riemann operators on conormal cones

The frame is a basis of the tangent space of the cone, and along the torus it is homotopic to the
coordinate frame; the linearised operator of the strip over a chord for the standard structure; the
operator on holomorphic and antiholomorphic functions; Lagrangian boundary conditions; capping
operators at all nondegenerate chords, an explicit one, and what they satisfy: those at the negative
punctures of a disc add up with the disc to one at its positive puncture.
-/

noncomputable section

namespace KnotContact.CauchyRiemannSanity

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open StructureModels (standard)
open FurtherNotions.ConormalCaps

variable {K : SpaceKnot}

/-! ### The frame of the cone -/

private theorem cross_cross (u v w : Space) : cross u (cross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  fin_cases i <;> simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

private theorem inner_cross_self (u v : Space) : ⟪cross u v, u⟫ = 0 ∧ ⟪cross u v, v⟫ = 0 := by
  constructor <;> simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

private theorem inner_cross_swap (u v w : Space) : ⟪cross u v, w⟫ = -⟪v, cross u w⟫ := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A vector orthogonal to the unit vector `T` in the frame of `T × p` and `p`, for `p`
orthogonal to `T`. -/
private theorem exists_eq_cross {T p w : Space} (hT : ⟪T, T⟫ = 1) (hp : ⟪T, p⟫ = 0) (hp0 : p ≠ 0)
    (hw : ⟪T, w⟫ = 0) : ∃ b c : ℝ, w = b • cross T p + c • p := by
  have hpp : ⟪p, p⟫ ≠ 0 := inner_self_ne_zero.2 hp0
  have h1 : cross p w = ⟪T, cross p w⟫ • T := by
    have h2 := cross_cross T T (cross p w)
    rw [cross_cross T p w, hw, hp, zero_smul, zero_smul, sub_zero, hT, one_smul] at h2
    exact (sub_eq_zero.1 (by simpa [cross] using h2.symm)).symm
  have h3 := cross_cross p p w
  rw [h1] at h3
  have h4 : ∀ a : ℝ, cross p (a • T) = -(a • cross T p) := fun a => by
    ext i
    fin_cases i <;> simp [cross, crossProduct] <;> ring
  rw [h4] at h3
  refine ⟨⟪p, p⟫⁻¹ * ⟪T, cross p w⟫, ⟪p, p⟫⁻¹ * ⟪p, w⟫, ?_⟩
  have h5 : ⟪p, p⟫ • w = ⟪T, cross p w⟫ • cross T p + ⟪p, w⟫ • p := by
    linear_combination (norm := module) h3
  rw [mul_smul, mul_smul, ← smul_add, ← h5, smul_smul, inv_mul_cancel₀ hpp, one_smul]

/-- At a point of the cone the values of the frame, whichever parameter the point is given by. -/
theorem coneFrame_apply {s : ℝ} {x : Phase} (hx : x ∈ conormalCone K) (hs : K 0 s = x.1)
    (v : Fin 3 → ℝ) : coneFrame K x v = (v 0 • deriv (K 0) s,
      (v 0 * (-⟪x.2, deriv (deriv (K 0)) s⟫ / ⟪deriv (K 0) s, deriv (K 0) s⟫)) • deriv (K 0) s +
        v 1 • cross (unitTangent K s) x.2 + v 2 • x.2) := by
  obtain ⟨h1, h2⟩ := deriv_parameter K s
  rw [hs] at h1 h2
  simp only [coneFrame, if_pos hx, h1, h2]
  refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_three, unitTangent, smul_smul]

/-- Off the cone there is no frame. -/
theorem coneFrame_of_notMem {x : Phase} (hx : x ∉ conormalCone K) : coneFrame K x = 0 :=
  if_neg hx

private theorem unitTangent_spec {p : Space} {s : ℝ} (h : ⟪p, deriv (K 0) s⟫ = 0) :
    ⟪unitTangent K s, unitTangent K s⟫ = 1 ∧ ⟪unitTangent K s, p⟫ = 0 := by
  have h0 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)
  constructor
  · rw [unitTangent, real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ h0, one_pow]
  · rw [unitTangent, real_inner_smul_left, real_inner_comm, h, mul_zero]

/-- The frame consists of independent vectors. -/
theorem injective_coneFrame {x : Phase} (hx : x ∈ conormalCone K) :
    Function.Injective (coneFrame K x) := by
  obtain ⟨hp, s, hs, h⟩ := id hx
  obtain ⟨hT, hTp⟩ := unitTangent_spec h
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [coneFrame_apply hx hs] at hv
  have h0 : v 0 = 0 := (smul_eq_zero.1 (congrArg Prod.fst hv)).resolve_right (K.deriv_ne_zero 0 s)
  have hv2 : v 1 • cross (unitTangent K s) x.2 + v 2 • x.2 = 0 := by
    simpa [h0] using congrArg Prod.snd hv
  have h2 : v 2 = 0 := by
    have := congrArg (fun w => ⟪w, x.2⟫) hv2
    simpa [inner_add_left, real_inner_smul_left, (inner_cross_self _ _).2, hp] using this
  have h1 : v 1 = 0 := by
    refine Or.resolve_right (b := cross (unitTangent K s) x.2 = 0) (by simpa [h2] using hv2)
      fun e => hp ?_
    have := cross_cross (unitTangent K s) (unitTangent K s) x.2
    rw [e, hTp, hT] at this
    simpa [cross] using this
  ext i
  fin_cases i <;> assumption

/-- The frame is a basis of the tangent space of the cone. -/
theorem range_coneFrame {x : Phase} (hx : x ∈ conormalCone K) :
    Set.range (coneFrame K x) = tangentConeAt ℝ (conormalCone K) x := by
  obtain ⟨q, p⟩ := x
  obtain ⟨hp, s, rfl, h⟩ := id hx
  obtain ⟨hT, hTp⟩ := unitTangent_spec h
  have hv := K.deriv_ne_zero 0 s
  have hvv : ⟪deriv (K 0) s, deriv (K 0) s⟫ ≠ 0 := inner_self_ne_zero.2 hv
  have hTv (w : Space) : ⟪unitTangent K s, w⟫ = ‖deriv (K 0) s‖⁻¹ * ⟪w, deriv (K 0) s⟫ := by
    rw [unitTangent, real_inner_smul_left, real_inner_comm]
  have hcv : ⟪cross (unitTangent K s) p, deriv (K 0) s⟫ = 0 := by
    have h1 := (inner_cross_self (unitTangent K s) p).1
    rw [real_inner_comm, hTv] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hv))
  ext w
  rw [Checks.LagrangianProjection.mem_tangentConeAt_conormalCone hp h]
  constructor
  · rintro ⟨v, rfl⟩
    rw [coneFrame_apply hx rfl]
    refine ⟨v 0, rfl, ?_⟩
    simp only [inner_add_left, real_inner_smul_left, hcv, h]
    field_simp
    ring
  · rintro ⟨a, h1, h2⟩
    set κ := a * (-⟪p, deriv (deriv (K 0)) s⟫ / ⟪deriv (K 0) s, deriv (K 0) s⟫) with hκ
    obtain ⟨b, c, hbc⟩ := exists_eq_cross hT hTp hp (w := w.2 - κ • deriv (K 0) s) (by
      rw [hTv, inner_sub_left, real_inner_smul_left, hκ, mul_assoc, div_mul_cancel₀ _ hvv]
      simp only [mul_eq_zero]
      right
      linarith)
    refine ⟨![a, b, c], ?_⟩
    rw [coneFrame_apply hx rfl]
    refine Prod.ext h1.symm ?_
    simp only [Matrix.cons_val, ← hκ]
    rw [add_assoc, ← hbc, add_sub_cancel]

/-- The frame commutes with scaling of the fibres. -/
theorem coneFrame_scale (K : SpaceKnot) (x : Phase) {a : ℝ} (ha : a ≠ 0) (v : Fin 3 → ℝ) :
    coneFrame K (x.1, a • x.2) v = ((coneFrame K x v).1, a • (coneFrame K x v).2) := by
  have hx : (x.1, a • x.2) ∈ conormalCone K ↔ x ∈ conormalCone K := by
    simp [conormalCone, ha, real_inner_smul_left]
  by_cases h : x ∈ conormalCone K
  · obtain ⟨-, s, hs, -⟩ := id h
    have hc : ∀ u w : Space, cross u (a • w) = a • cross u w := fun u w => by
      simp [cross, map_smul]
    rw [coneFrame_apply h hs, coneFrame_apply (hx.2 h) hs]
    refine Prod.ext rfl ?_
    simp only [hc, real_inner_smul_left]
    module
  · rw [coneFrame_of_notMem h, coneFrame_of_notMem (mt hx.1 h)]
    exact Prod.ext rfl (smul_zero a).symm

/-- Values over the round circle. -/
theorem coneFrame_circle (v : Fin 3 → ℝ) :
    coneFrame Knot.unknot (!₂[1, 0, 0], !₂[1, 0, 0]) v =
      (!₂[0, v 0, 0], !₂[v 2, v 0, -v 1]) := by
  have hd : deriv (Knot.unknot 0) = fun t => !₂[-Real.sin t, Real.cos t, 0] :=
    funext fun t => (Knot.hasDerivAt_unknotCurve t).deriv
  have hdd : deriv (deriv (Knot.unknot 0)) 0 = !₂[-1, 0, 0] := by
    rw [hd]
    refine (hasDerivAt_vec (Real.hasDerivAt_sin 0).neg (Real.hasDerivAt_cos 0)
      (hasDerivAt_const 0 0)).deriv.trans ?_
    simp
  have hd0 : deriv (Knot.unknot 0) 0 = !₂[0, 1, 0] := by simp [hd]
  have hs : Knot.unknot 0 0 = !₂[1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Knot.unknot, Knot.unknotCurve]
  have hx : (!₂[1, 0, 0], !₂[1, 0, 0]) ∈ conormalCone Knot.unknot :=
    ⟨by simp, 0, hs, by rw [hd0]; simp [PiLp.inner_apply, Fin.sum_univ_three]⟩
  have hn : ‖(!₂[0, 1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  rw [coneFrame_apply hx hs, unitTangent, hd0, hdd, hn]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three, hn]

private theorem differentiableAt_cross {f g : ℝ → Space} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (hg : DifferentiableAt ℝ g s) : DifferentiableAt ℝ (fun r => cross (f r) (g r)) s := by
  rw [differentiableAt_euclidean] at *
  intro i
  fin_cases i
  exacts [((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1)), ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2)),
    ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))]

/-- Along the coordinates of the unit lift: the second vector of the frame is the velocity of the
meridian, and that of the longitude is the first up to a multiple of the second.  So on the lift
the first two are homotopic, through frames, to the coordinate frame of the torus. -/
theorem hasDerivAt_torusPoint {N : ℝ → Space} (h : IsSeifertNormal K N) (s θ : ℝ) :
    HasDerivAt (torusPoint K N s) (coneFrame K (torusPoint K N s θ) ![0, 1, 0]) θ ∧
      ∃ a : ℝ, HasDerivAt (fun r => torusPoint K N r θ)
        (coneFrame K (torusPoint K N s θ) ![1, a, 0]) s := by
  have hK : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have hTN (r : ℝ) := unitTangent_spec (h.inner_deriv r)
  have hTT (r : ℝ) : cross (unitTangent K r) (cross (unitTangent K r) (N r)) = -N r := by
    rw [cross_cross, (hTN r).2, (hTN r).1, zero_smul, one_smul, zero_sub]
  have hp (r : ℝ) : ⟪(torusPoint K N r θ).2, (torusPoint K N r θ).2⟫ = 1 := by
    have hc : ⟪cross (unitTangent K r) (N r), cross (unitTangent K r) (N r)⟫ = ⟪N r, N r⟫ := by
      rw [inner_cross_swap, hTT, inner_neg_right, neg_neg]
    have hN : ⟪N r, N r⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_eq_one, one_pow]
    simp only [torusPoint, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hc, hN, (inner_cross_self _ _).2,
      real_inner_comm (cross (unitTangent K r) (N r)) (N r)]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hpd (r : ℝ) : ⟪(torusPoint K N r θ).2, deriv (K 0) r⟫ = 0 := by
    have hT : deriv (K 0) r = ‖deriv (K 0) r‖ • unitTangent K r := by
      rw [unitTangent, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 r)),
        one_smul]
    simp only [torusPoint]
    rw [hT, real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (inner_cross_self _ _).1, real_inner_comm, (hTN r).2]
    ring
  have hx (r : ℝ) : torusPoint K N r θ ∈ conormalCone K :=
    ⟨fun e => by simpa [e] using hp r, r, rfl, hpd r⟩
  constructor
  · rw [coneFrame_apply (hx s) rfl]
    have h1 := ((Real.hasDerivAt_cos θ).smul_const (N s)).add
      ((Real.hasDerivAt_sin θ).smul_const (cross (unitTangent K s) (N s)))
    refine ((hasDerivAt_const θ (K 0 s)).prodMk h1).congr_deriv ?_
    have hl (a b : ℝ) (u v w : Space) :
        cross u (a • v + b • w) = a • cross u v + b • cross u w := by
      simp [cross, map_add, map_smul]
    refine Prod.ext (by simp) ?_
    simp only [torusPoint, hl, hTT, Matrix.cons_val]
    module
  · have hK1 : HasDerivAt (K 0) (deriv (K 0) s) s := (hK.differentiable (by simp) s).hasDerivAt
    have hd : DifferentiableAt ℝ (fun r => torusPoint K N r θ) s := by
      have hK2 := ((contDiff_infty_iff_deriv.1 hK).2.differentiable (by simp)) s
      have hN := (h.contDiff.differentiable (by simp)) s
      have hT : DifferentiableAt ℝ (unitTangent K) s :=
        ((hK2.norm ℝ (K.deriv_ne_zero 0 s)).inv
          (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))).smul hK2
      exact hK1.differentiableAt.prodMk
        ((hN.const_smul (Real.cos θ)).add ((differentiableAt_cross hT hN).const_smul (Real.sin θ)))
    have ht := Checks.LagrangianProjection.mem_tangentConeAt_of_hasDerivAt
      (L := conormalCone K) (x := torusPoint K N s θ)
      (HasDerivAt.comp_const_add s 0 ((add_zero s).symm ▸ hd.hasDerivAt)) (by simp)
      (.of_forall fun r => hx _)
    rw [← range_coneFrame (hx s)] at ht
    obtain ⟨b, hb⟩ := ht
    have hv := hd.hasDerivAt
    rw [show deriv (fun r => torusPoint K N r θ) s = coneFrame K (torusPoint K N s θ) b by
      rw [hb, add_zero]] at hv
    have hv' := hv
    rw [coneFrame_apply (hx s) rfl] at hv'
    have h0 : b 0 = 1 := by
      have h1 := hv'.hasFDerivAt.fst.hasDerivAt.unique hK1
      exact smul_left_injective ℝ (K.deriv_ne_zero 0 s) (by simpa using h1)
    have h2 : b 2 = 0 := by
      have h3 := hv'.hasFDerivAt.snd.hasDerivAt
      have h4 := (h3.inner ℝ h3).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (.of_forall hp))
      have h5 := (inner_cross_self (unitTangent K s) (torusPoint K N s θ).2).2
      simpa [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hpd, h5,
        (real_inner_comm _ _).trans h5, (hx s).1, real_inner_comm (torusPoint K N s θ).2] using h4
    refine ⟨b 1, ?_⟩
    rwa [show ![1, b 1, 0] = b by ext i; fin_cases i <;> simp [h0, h2]]

/-- Values at the two ends of the long axis of the ellipse, where the knot bends. -/
theorem coneFrame_longAxis (v : Fin 3 → ℝ) :
    coneFrame ellipse longAxis.start v = (!₂[0, v 0, 0], !₂[-v 2, -(2 * v 0), v 1]) ∧
      coneFrame ellipse longAxis.finish v = (!₂[0, -v 0, 0], !₂[-v 2, -(2 * v 0), -v 1]) := by
  have h1 : longAxis.start ∈ conormalCone ellipse :=
    ⟨chord_covector_ne_zero longAxis, 0, by simp [longAxis, ellipse_apply],
      by simp [longAxis, deriv_ellipse, PiLp.inner_apply, Fin.sum_univ_three]⟩
  have h2 : longAxis.finish ∈ conormalCone ellipse :=
    ⟨chord_covector_ne_zero longAxis, Real.pi, by rw [longAxis_finish]; simp [ellipse_apply],
      by simp [ReebChord.finish, reebFlow, longAxis, deriv_ellipse, PiLp.inner_apply,
        Fin.sum_univ_three]⟩
  have e2 : longAxis.finish.2 = !₂[-1, 0, 0] := rfl
  rw [coneFrame_apply h1 (s := 0) (by simp [longAxis, ellipse_apply]),
    coneFrame_apply h2 (s := Real.pi) (by rw [longAxis_finish]; simp [ellipse_apply]), unitTangent,
    unitTangent, deriv_ellipse, deriv_ellipse, deriv_deriv_ellipse, deriv_deriv_ellipse, e2,
    longAxis_start]
  have hn1 : ‖(!₂[0, 1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hn2 : ‖(!₂[0, -1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  constructor <;> refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three, hn1, hn2] <;> ring

/-! ### The linearised equation -/

/-- In the frame of the standard structure the radial vector is `-i p`. -/
theorem radialVector_standard (c : ReebChord K) :
    radialVector standard c = fun i => -I * (c.start.2 i : ℂ) := by
  obtain ⟨s, -, hn, -⟩ := c.start_mem
  refine inverse_complexFrame_standard (by simp [chord_covector_ne_zero c]) ?_
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp [complexFrame, horizontalRe, horizontalIm, StructureModels.standard_apply, hn]

/-- The term of order zero along the strip over a chord, for the standard structure: `i k` on the
imaginary parts across the chord and zero on the line of its covector. -/
theorem linearPotential_standard_cylinder (c : ReebChord K) {w : ℂ} (hw : w ∈ endStrip)
    (ζ : Vec) :
    linearPotential standard (chordCylinder c) endStrip w ζ = fun i =>
      I * ((c.length / Real.pi * ((ζ i).im - (∑ j, c.start.2 j * (ζ j).im) * c.start.2 i) : ℝ) :
        ℂ) :=
  linearisedStrip c hw ζ

/-- Translation in the symplectisation solves the linearised equation along the strip. -/
theorem linearPotential_radialVector (c : ReebChord K) {w : ℂ} (hw : w ∈ endStrip) :
    linearPotential standard (chordCylinder c) endStrip w (radialVector standard c) = 0 := by
  rw [linearPotential_standard_cylinder c hw, radialVector_standard]
  obtain ⟨s, -, hn, -⟩ := c.start_mem
  have h1 : ∑ j, c.start.2 j * c.start.2 j = 1 := by
    rw [show (∑ j, c.start.2 j * c.start.2 j) = ‖c.start.2‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => (sq _).symm, hn,
      one_pow]
  funext i
  simp [mul_neg, Finset.sum_neg_distrib, h1]

/-- Along a map through a field that grows linearly with the first coordinate the potential is the
rate of growth on the imaginary parts. -/
theorem linearPotential_varying {z : ℂ} (hz : z = 0) (ζ : Vec) :
    linearPotential (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
        (fun w : ℂ => (!₂[w.re + 1, 0, 0], !₂[0, 0, 1])) Set.univ z ζ =
      fun i => I * ((ζ i).im : ℂ) := by
  subst hz
  exact linearisedVarying_aux ζ

/-- Along a map whose first coordinate grows with the imaginary part the change of the frame gives
minus the imaginary parts, and the change of the field gives `i` times the first real part. -/
theorem linearPotential_varying_im (ζ : Vec) :
    linearPotential (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
        (fun w : ℂ => (!₂[w.im + 1, 0, 0], !₂[0, 0, 1])) Set.univ 0 ζ =
      fun i => -((ζ i).im : ℂ) + I * (if i = 0 then (ζ 0).re else 0 : ℝ) := by
  set S := standard ((0 : Space), !₂[0, 0, 1])
  have hn : ‖(!₂[0, 0, 1] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hu : HasFDerivAt (fun w : ℂ => ((!₂[w.im + 1, 0, 0], !₂[0, 0, 1]) : Phase))
      (Complex.imCLM.smulRight ((!₂[1, 0, 0], 0) : Phase)) 0 := by
    refine ((Complex.imCLM.hasFDerivAt.smul_const ((!₂[1, 0, 0], 0) : Phase)).add_const
      ((!₂[1, 0, 0], !₂[0, 0, 1]) : Phase)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
  have hF : HasFDerivAt (fun w : ℂ => complexFrame (fun x : Phase => x.1 0 • S)
      (!₂[w.im + 1, 0, 0], !₂[0, 0, 1])) (Complex.imCLM.smulRight (S.comp horizontalIm)) 0 := by
    refine ((Complex.imCLM.hasFDerivAt.smul_const (S.comp horizontalIm)).add_const
      (horizontalRe + S.comp horizontalIm)).congr_of_eventuallyEq (.of_forall fun w => ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp [complexFrame, add_smul]
    abel
  have hJ (A : Phase →L[ℝ] Phase) (x v : Phase) :
      fderiv ℝ (fun x : Phase => x.1 0 • A) x v = v.1 0 • A := by
    have h : HasFDerivAt (fun x : Phase => x.1 0 • A) _ x :=
      (((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ Space Space)
        ).hasFDerivAt (x := x)).smul_const A
    rw [h.fderiv]
    rfl
  have hx : complexFrame (fun x : Phase => x.1 0 • S) (!₂[(0 : ℂ).im + 1, 0, 0], !₂[0, 0, 1]) =
      complexFrame standard (0, !₂[0, 0, 1]) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [complexFrame, S, StructureModels.standard_apply]
  unfold linearPotential
  rw [fderivWithin_univ, fderivWithin_univ, hF.fderiv, hu.fderiv, hx]
  refine inverse_complexFrame_standard (fun e => by simp at e) ?_
  rw [complexFrame_standard_apply]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [hJ, S, hn, StructureModels.standard_apply, horizontalIm, complexFrame_standard_apply]

/-- Holomorphic functions are killed by the operator without a term of order zero. -/
theorem dbarOperator_holomorphic {k : ℕ} (x : Fin k → ℝ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (v : Vec) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    dbarOperator x (fun _ => 0) (fun w => g w • v) z = 0 := by
  have hu : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz.1
  have hd := (((hg z).hasDerivAt.smul_const v).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    (s := upperHalf)
  simp [dbarOperator, hz, hd.fderivWithin hu, smul_smul, ← mul_assoc]

/-- On `z ↦ z̄` the operator has the value two. -/
theorem dbarOperator_conj {k : ℕ} (x : Fin k → ℝ) (v : Vec) {z : ℂ}
    (hz : z ∈ puncturedHalf x) :
    dbarOperator x (fun _ => 0) (fun w => (starRingEnd ℂ) w • v) z = (2 : ℂ) • v := by
  have hu : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz.1
  have hd := ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).smul_const
    v).hasFDerivWithinAt (s := upperHalf)
  rw [dbarOperator, if_pos hz, show (fun w => (starRingEnd ℂ) w • v) =
    fun w => Complex.conjCLE.toContinuousLinearMap w • v from rfl, hd.fderivWithin hu]
  simp [smul_smul, two_smul]

/-! ### Lagrangian boundary conditions -/

/-- A frame is Lagrangian, for some form, exactly if it is totally real. -/
theorem isLagrangianFrame_iff {L : (Fin 3 → ℝ) →L[ℝ] Vec} :
    IsLagrangianFrame L ↔ LinearIndependent ℂ fun i => L (Pi.single i 1) :=
  ⟨fun h => h.linearIndependent, isLagrangianFrame⟩

/-- The Lagrangian subspaces of `ℂ³` with its standard form, for example `ℝ³`. -/
theorem isLagrangianFrame_standard {L : (Fin 3 → ℝ) →L[ℝ] Vec} (hL : Function.Injective L)
    (h : ∀ v w, (∑ i, (starRingEnd ℂ) (L v i) * L w i).im = 0) : IsLagrangianFrame L := by
  obtain ⟨h1, h2, h3⟩ := isCompatible_standardForm
  refine ⟨standardForm, fun v w => ⟨h1 v w, h2 v w⟩, h3, hL, fun v w => ?_⟩
  rw [standardForm_apply, ← h v w, Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- A Lagrangian subspace contains no complex line. -/
theorem smul_I_notMem_range {L : (Fin 3 → ℝ) →L[ℝ] Vec} (h : IsLagrangianFrame L) {v : Fin 3 → ℝ}
    (hv : v ≠ 0) : I • L v ∉ Set.range L := by
  obtain ⟨Ω, -, hpos, hL, h0⟩ := h
  rintro ⟨w, hw⟩
  have h1 := hpos (L v) fun e => hv (hL (e.trans (map_zero _).symm))
  rw [← hw, h0] at h1
  exact lt_irrefl _ h1

/-- The boundary condition at a point of the cone is Lagrangian for `d(p dq)`, written in the frame
of a cylindrical structure. -/
theorem isLagrangianFrame_coneCondition {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {x : Phase} (hx : x ∈ conormalCone K) : IsLagrangianFrame (coneCondition K J x) := by
  obtain ⟨h1, h2, h3⟩ := isCompatible_chordForm hJ hx.1
  refine ⟨chordForm J x, fun v w => ⟨h1 v w, h2 v w⟩, h3, fun v w e => ?_,
    chordForm_coneCondition hJ hx⟩
  have h : (complexFrame J x).IsInvertible := ⟨(LinearEquiv.ofBijective
    (complexFrame J x).toLinearMap (bijective_complexFrame hJ hx.1)).toContinuousLinearEquiv, rfl⟩
  refine injective_coneFrame hx ?_
  simpa [coneCondition, h.self_apply_inverse] using congrArg (complexFrame J x) e

/-! ### Capping operators -/

variable {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

/-- The data of the cylinder, switched at the origin, are static. -/
theorem isStatic_switch (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K) :
    IsStatic J c (fun s => if 0 ≤ s then coneCondition K J c.start else coneCondition K J c.finish)
      fun z => ((starRingEnd ℂ) z)⁻¹ •
        linearPotential J (chordCylinder c) endStrip (z.arg * I) :=
  ⟨1, fun s hs => if_pos (zero_le_one.trans hs), fun s hs => if_neg (by linarith),
    fun z _ _ v => rfl⟩

/-- The ends of a chord have unit covectors. -/
private theorem norm_chord_covector (c : ReebChord K) : ‖c.start.2‖ = 1 ∧ ‖c.finish.2‖ = 1 := by
  obtain ⟨-, -, h, -⟩ := c.start_mem
  exact ⟨h, h⟩

/-- Data that vanish far out are not static at the long axis of the ellipse. -/
theorem not_isStatic_cutoff : ¬ IsStatic standard longAxis
    (fun s => if 0 ≤ s then coneCondition ellipse standard longAxis.start
      else coneCondition ellipse standard longAxis.finish)
    fun z => if ‖z‖ ≤ 1 then ((starRingEnd ℂ) z)⁻¹ •
      linearPotential standard (chordCylinder longAxis) endStrip (z.arg * I) else 0 := by
  rintro ⟨R, -, -, h⟩
  set r := max R 2
  have hr : 2 ≤ r := le_max_right _ _
  have hn : ‖(r : ℂ) * I‖ = r := by simp [abs_of_pos (show (0 : ℝ) < r by linarith)]
  have := h ((r : ℂ) * I) (by simp [upperHalf]; linarith) (by rw [hn]; exact le_max_left _ _)
    ![0, I, 0]
  simp only at this
  rw [if_neg (by rw [hn]; linarith), zero_apply, eq_comm, smul_eq_zero] at this
  have harg : ((r : ℂ) * I).arg = Real.pi / 2 := by
    rw [Complex.arg_real_mul I (by linarith), Complex.arg_I]
  rw [harg, linearPotential_standard_cylinder longAxis
    ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩] at this
  rcases this with e | e
  · simp [Complex.I_ne_zero] at e
    linarith
  · have e1 := congrFun e 1
    simp [longAxis, Fin.sum_univ_three, Complex.I_ne_zero] at e1

/-- At the long axis of the ellipse there are smooth Lagrangian boundary conditions and smooth terms
of order zero that are static, as the data of a capping operator are. -/
theorem exists_static_data :
    ∃ (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec),
      ContDiff ℝ ∞ F ∧ (∀ s, IsLagrangianFrame (F s)) ∧
      ContDiffOn ℝ ∞ B upperHalf ∧ IsStatic standard longAxis F B := by
  set t : ℝ → ℝ := fun s => Real.smoothTransition ((s + 1) / 2) with ht
  have htc : ContDiff ℝ ∞ t :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  set a : ℝ → ℂ := fun s => ((2 * t s - 1 : ℝ) : ℂ) + 2 * I with ha
  set b : ℝ → ℂ := fun s => I * Complex.exp ((Real.pi * t s : ℝ) * I) with hb
  have hac : ContDiff ℝ ∞ a :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul htc).sub contDiff_const)).add
      contDiff_const
  have hbc : ContDiff ℝ ∞ b :=
    contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul htc)).mul contDiff_const))
  set F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec := fun s => ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight I,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (a s),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight (b s)] with hF
  set L := linearPotential standard (chordCylinder longAxis) endStrip 0 with hL
  refine ⟨F, fun z => Real.smoothTransition (‖z‖ - 1) • ((starRingEnd ℂ) z)⁻¹ • L,
    ?_, fun s => isLagrangianFrame_standard ?_ fun v w => ?_, ?_, ?_⟩
  · refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp [F]
    · exact contDiff_const
    · exact contDiff_const.mul hac
    · exact contDiff_const.mul hbc
  · have ha0 : a s ≠ 0 := fun e => by simpa [a] using congrArg Complex.im e
    have hb0 : b s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have g0 := congrFun hv 1
    have g1 := congrFun hv 2
    have g2 := congrFun hv 0
    simp [F, ha0, hb0, Complex.I_ne_zero] at g0 g1 g2
    ext i
    fin_cases i <;> assumption
  · simp [F, Fin.sum_univ_three]
    ring
  · intro z _
    refine ContDiffAt.contDiffWithinAt ?_
    rcases eq_or_ne z 0 with rfl | hz
    · refine (contDiffAt_const (c := (0 : Vec →L[ℝ] Vec))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
      rw [mem_ball_zero_iff] at hw
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : ‖w‖ - 1 ≤ 0)]
      exact zero_smul ℝ (((starRingEnd ℂ) w)⁻¹ • L)
    · exact ((Real.smoothTransition.contDiff.contDiffAt.comp z
        ((contDiffAt_norm ℝ hz).sub contDiffAt_const))).smul
        ((Complex.conjCLE.contDiff.contDiffAt.inv (by simpa using hz)).smul contDiffAt_const)
  · refine ⟨2, fun s hs => ?_, fun s hs => ?_, fun z hz hr v => ?_⟩
    · have hts : t s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      refine ContinuousLinearMap.ext fun v => ?_
      rw [coneCondition, ContinuousLinearMap.comp_apply, (coneFrame_longAxis v).1,
        inverse_complexFrame_standard_apply (chord_covector_ne_zero longAxis),
        (norm_chord_covector longAxis).1]
      funext i
      fin_cases i <;> apply Complex.ext <;> simp [F, a, b, hts] <;> ring
    · have hts : t s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      refine ContinuousLinearMap.ext fun v => ?_
      rw [coneCondition, ContinuousLinearMap.comp_apply, (coneFrame_longAxis v).2,
        inverse_complexFrame_standard_apply (x := longAxis.finish)
          (chord_covector_ne_zero longAxis), (norm_chord_covector longAxis).2]
      funext i
      fin_cases i <;> apply Complex.ext <;> simp [F, a, b, hts]
      ring
    · have hone : Real.smoothTransition (‖z‖ - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have hw : (z.arg : ℂ) * I ∈ endStrip := by
        simp [endStrip, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi]
      have h0 : (0 : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
      show (Real.smoothTransition (‖z‖ - 1) • ((starRingEnd ℂ) z)⁻¹ • L) v = _
      rw [smul_apply, smul_apply, hone, one_smul, hL, linearPotential_standard_cylinder _ hw,
        linearPotential_standard_cylinder _ h0]

/-- The long axis of the ellipse has a capping operator for a cylindrical structure: the standard
one carried by the Reeb flow. -/
theorem exists_cappingOperator : ∃ (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord ellipse),
    IsCylindrical J ∧ c.degree = 2 ∧ Nonempty (CappingOperator J c) :=
  have h : longAxis.degree = 2 := ConormalSanity.degree_long_axis longAxis rfl
  have ⟨E⟩ := LongAxisCapping.nonempty_framedCapping h
  ⟨flowStructure, longAxis, isCylindrical_flowStructure, h, ⟨E.exists_framed_eq.choose⟩⟩

/-- For every cylindrical structure there is a capping operator at each chord of a knot whose chords
are nondegenerate. -/
theorem nonempty_cappingOperator (hJ : IsCylindrical J) (h : ∀ c : ReebChord K, c.hessian.det ≠ 0)
    (c : ReebChord K) : Nonempty (CappingOperator J c) := by
  obtain ⟨p, h1, h2⟩ := ((ae_forall_ne (K.contDiff 0)).and (ae_footHessian_ne_zero K)).exists
  exact KnotContact.nonempty_cappingOperator hJ ⟨h1, h, h2⟩ c

/-- Capping operators at a chord of odd and at one of even degree, the axes of the ellipse. -/
theorem nonempty_cappingOperator_ellipse (hJ : IsCylindrical J) :
    (∃ c : ReebChord ellipse, c.degree = 1 ∧ Nonempty (CappingOperator J c)) ∧
      ∃ c : ReebChord ellipse, c.degree = 2 ∧ Nonempty (CappingOperator J c) := by
  obtain ⟨⟨c, hc⟩, c', hc'⟩ := ConormalSanity.exists_axes
  exact ⟨⟨c', ConormalSanity.degree_short_axis c' hc',
    nonempty_cappingOperator hJ det_hessian_ellipse_ne_zero c'⟩, c,
    ConormalSanity.degree_long_axis c hc, nonempty_cappingOperator hJ det_hessian_ellipse_ne_zero c⟩

/-- The forms for which the boundary condition of a capping operator is Lagrangian can be chosen
smooth along the boundary and, far out, as `d(p dq)` at the ends of the chord. -/
theorem exists_smooth_forms (C : CappingOperator J c) :
    ∃ Ω : ℝ → Vec →L[ℝ] Vec →L[ℝ] ℝ, ContDiff ℝ ∞ Ω ∧
      (∀ s, FurtherNotions.ConormalCaps.IsCompatible (Ω s)) ∧
      (∃ R : ℝ, (∀ s ≥ R, Ω s = chordForm J c.start) ∧ ∀ s ≤ -R, Ω s = chordForm J c.finish) ∧
      ∀ s v w, Ω s (C.frame s v) (C.frame s w) = 0 := by
  obtain ⟨Ω, h1, h2, h3, h4⟩ := exists_forms C.cylindrical C.contDiff_frame C.totallyReal C.static
  exact ⟨Ω, h1, h2, h3, fun s => (h4 s).2⟩

/-- The boundary condition of a capping operator never degenerates. -/
theorem frame_ne_zero (C : CappingOperator J c) (s : ℝ) : C.frame s ≠ 0 := fun e =>
  (C.totallyReal s).ne_zero 0 (by simp [e])

/-- A field that is not almost complex has no capping operator. -/
theorem isEmpty_cappingOperator_zero (c : ReebChord K) :
    IsEmpty (CappingOperator (fun _ => 0) c) :=
  ⟨fun C => CylindricalStructureSanity.not_isCylindrical_zero C.cylindrical⟩

/-- Far out on either side the boundary condition is that of an end of the chord. -/
theorem eventually_frame (C : CappingOperator J c) :
    (∀ᶠ s in Filter.atTop, C.frame s = coneCondition K J c.start) ∧
      ∀ᶠ s in Filter.atBot, C.frame s = coneCondition K J c.finish := by
  obtain ⟨R, h1, h2, -⟩ := C.static
  exact ⟨Filter.eventually_atTop.2 ⟨R, h1⟩, Filter.eventually_atBot.2 ⟨-R, h2⟩⟩

/-- At the long axis of the ellipse the boundary condition turns: no capping operator has a constant
one. -/
theorem frame_ne_const (C : CappingOperator J longAxis) (L : (Fin 3 → ℝ) →L[ℝ] Vec) :
    C.frame ≠ fun _ => L := by
  intro hL
  obtain ⟨R, h1, h2, -⟩ := C.static
  simp only [hL] at h1 h2
  -- `L e₁` is the rotation of the covector about the knot, which is opposite at the two ends
  have key {x : Phase} (hx : x.2 ≠ 0) (hLx : L = coneCondition ellipse J x) {w : Space}
      (hw : w ≠ 0) (h : coneFrame ellipse x (Pi.single 1 1) = (0, w)) :
      ⟪w, (horizontalIm (L (Pi.single 1 1))).1⟫ < 0 := by
    have hi : (complexFrame J x).IsInvertible := ⟨(LinearEquiv.ofBijective
      (complexFrame J x).toLinearMap
      (bijective_complexFrame C.cylindrical hx)).toContinuousLinearEquiv, rfl⟩
    have h3 : complexFrame J x (L (Pi.single 1 1)) = (0, w) := by
      rw [hLx, coneCondition, ContinuousLinearMap.comp_apply, hi.self_apply_inverse, h]
    set ζ := L (Pi.single 1 1)
    have h4 : J x (horizontalIm ζ) = (0, w) - horizontalRe ζ := eq_sub_of_add_eq' h3
    have h5 := C.cylindrical.liouvillePairing_pos hx (v := horizontalIm ζ) fun e => hw (by
      rw [e, map_zero] at h4
      simpa [horizontalRe] using (congrArg Prod.snd h4).symm)
    rw [h4] at h5
    simpa [liouvillePairing, horizontalRe, horizontalIm] using h5
  have h3 := key (chord_covector_ne_zero longAxis) (h1 R le_rfl) (w := !₂[0, 0, 1])
    (fun e => by simpa using congrArg (fun v : Space => v 2) e)
    (by rw [(coneFrame_longAxis _).1]; ext i <;> fin_cases i <;> simp)
  have h4 := key (x := longAxis.finish) (chord_covector_ne_zero longAxis) (h2 (-R) le_rfl)
    (w := !₂[0, 0, -1]) (fun e => by simpa using congrArg (fun v : Space => v 2) e)
    (by rw [(coneFrame_longAxis _).2]; ext i <;> fin_cases i <;> simp)
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h3 h4
  linarith

/-- The solutions form a vector space, so that they are all that `halfPlaneSolutions` spans. -/
theorem mem_halfPlaneSolutions_iff {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {r : Vec} {ξ : ℂ → Vec} : ξ ∈ halfPlaneSolutions F B r ↔
      ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r ∧
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ = 0 :=
  mem_halfPlaneSolutions

/-! ### The orientation of a capping operator -/

/-- One basis decides which orientation linear equations carry. -/
theorem carryOrientation_iff {n : ℕ} {S : Submodule ℝ (ℂ → Vec)}
    (Q : Fin n → (ℂ → Vec) →ₗ[ℝ] ℝ) (b : Module.Basis (Fin n) ℝ S) :
    CarryOrientation (fun i ξ => Q i ξ) b.orientation ↔
      0 < (Matrix.of fun i j => Q i (b j)).det := by
  refine ⟨fun h => h b rfl, fun h b' hb => ?_⟩
  have e : (Matrix.of fun i j => Q i (b' j)) =
      (Matrix.of fun i j => Q i (b j)) * b.toMatrix b' := by
    ext i j
    have := congrArg (Q i ∘ₗ S.subtype) (b.sum_toMatrix_smul_self b' j)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [e, Matrix.det_mul]
  exact mul_pos h ((b.orientation_eq_iff_det_pos b').1 hb.symm)

/-- **The opposite orientation** of a capping operator is carried by the same equations with one of
them negated. -/
theorem isPositive_reverse_iff (C : CappingOperator J c) {P : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (i : Fin (c.degree + 2)) :
    CappingOperator.IsPositive { C with orientation := -C.orientation }
      (fun k ξ => if k = i then -P k ξ else P k ξ) ↔ C.IsPositive P := by
  set P' : Fin (c.degree + 2) → (ℂ → Vec) → ℝ := fun k ξ => if k = i then -P k ξ else P k ξ
  have h1 : (∀ k, P' k ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) ↔
      ∀ k, P k ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := by
    refine forall_congr' fun k => ?_
    by_cases h : k = i
    · rw [show P' k = -P k from funext fun ξ => if_pos h]
      exact Submodule.neg_mem_iff _
    · rw [show P' k = P k from funext fun ξ => if_neg h]
  refine (and_congr_left fun _ => h1).trans (and_congr_right fun hP => ?_)
  let Q k : (ℂ → Vec) →ₗ[ℝ] ℝ := (isLinearMap_discForm (hP k)).mk' (P k)
  obtain ⟨b, hb⟩ := C.exists_basis
  have e : P' = fun k ξ => (if k = i then -Q k else Q k) ξ := by
    funext k ξ
    by_cases h : k = i <;> simp [P', h, Q]
  have e' : -C.orientation = (b.unitsSMul (Function.update 1 i (-1))).orientation := by
    rw [Module.Basis.orientation_neg_single, hb]
  rw [e]
  change CarryOrientation _ (-C.orientation) ↔ CarryOrientation (fun k ξ => Q k ξ) C.orientation
  rw [e', carryOrientation_iff (fun k => if k = i then -Q k else Q k), ← hb, carryOrientation_iff Q]
  refine iff_of_eq (congrArg (0 < ·) ?_)
  let w : Fin (c.degree + 2) → ℝ := fun j => if j = i then -1 else 1
  have e2 : (Matrix.of fun k j => (if k = i then -Q k else Q k)
      (b.unitsSMul (Function.update 1 i (-1)) j : ℂ → Vec)) = Matrix.of fun k j =>
        w k * (Matrix.of fun k j => w j * (Matrix.of fun k j => Q k (b j)) k j) k j := by
    ext k j
    by_cases h : k = i <;> by_cases h' : j = i <;>
      simp [h, h', w, Module.Basis.unitsSMul_apply]
  rw [e2, Matrix.det_mul_column, Matrix.det_mul_row]
  simp [w]

/-- The two orientations of a capping operator are different. -/
theorem reverse_ne (C : CappingOperator J c) : { C with orientation := -C.orientation } ≠ C :=
  fun h => by
    cases C
    rw [CappingOperator.mk.injEq] at h
    exact Module.Ray.ne_neg_self _ (eq_of_heq h.2.2).symm

/-- No equations carry both orientations. -/
theorem not_isPositive_reverse {C : CappingOperator J c} {Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (hQ : C.IsPositive Q) :
    ¬ CappingOperator.IsPositive { C with orientation := -C.orientation } Q := fun h => by
  have h1 : C.IsPositive fun k ξ => if k = 0 then -Q k ξ else Q k ξ := by
    refine (isPositive_reverse_iff C 0).1 ?_
    convert h using 3
    split_ifs <;> simp
  obtain ⟨b, hb⟩ := C.exists_basis
  have h2 := hQ.2 b hb
  have h3 := h1.2 b hb
  let w : Fin (c.degree + 2) → ℝ := fun j => if j = 0 then -1 else 1
  have e : (Matrix.of fun i j => if i = 0 then -Q i (b j) else Q i (b j)) =
      Matrix.of fun i j => w i * (Matrix.of fun i j => Q i (b j)) i j := by
    ext i j
    by_cases h : i = 0 <;> simp [h, w]
  rw [e, Matrix.det_mul_column, show ∏ i, w i = -1 by simp [w]] at h3
  linarith

/-- The operator is onto and its kernel has the dimension `degree + 2`: over each right-hand side
equations that carry the orientation take all values, each at exactly one solution. -/
theorem existsUnique_solution (C : CappingOperator J c)
    {Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ} (hQ : C.IsPositive Q) {f : ℂ → Vec}
    (hf : f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (a : Fin (c.degree + 2) → ℝ) :
    ∃! ξ, ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) C.frame (radialVector J c) ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential ξ = f ∧ ∀ i, Q i ξ = a i := by
  obtain ⟨-, -, -, -, h⟩ := hQ.isFraming
  have hext (v : ℂ → Vec) (e : Fin 0 → ℝ) : SingularInstanton.Border.extend
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential) (Fin.elim0 : Fin 0 → ℂ → Vec)
      (fun w i => Q i w) (0 : Matrix (Fin (c.degree + 2)) (Fin 0) ℝ) (v, e) =
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential v, fun i => Q i v) := by
    simp [SingularInstanton.Border.extend]
  obtain ⟨⟨ξ, e⟩, ⟨h1, h2⟩, huniq⟩ := h f hf a
  refine ⟨ξ, ⟨h1, ?_⟩, fun ζ hζ => ?_⟩
  · have := (hext ξ e).symm.trans h2
    exact ⟨congrArg Prod.fst this, congrFun (congrArg Prod.snd this)⟩
  · exact congrArg Prod.fst (huniq (ζ, e) ⟨hζ.1,
      (hext ζ e).trans (Prod.ext hζ.2.1 (funext hζ.2.2))⟩)

/-- **The indices add up**, and with them the windings of the boundary conditions: a rigid regular
disc with any number of negative punctures has exactly one sign, whatever capping operators are
glued in. -/
theorem existsUnique_hasSign (h : ∀ c : ReebChord K, c.hessian.det ≠ 0)
    (cap : ∀ c : ReebChord K, CappingOperator J c) (D : ConeDisc K J) (hreg : D.IsRegular)
    (hrig : D.IsRigid) : ∃! σ : ℤˣ, D.HasSign cap σ :=
  D.existsUnique_hasSign h hreg hrig cap

end KnotContact.CauchyRiemannSanity

end
