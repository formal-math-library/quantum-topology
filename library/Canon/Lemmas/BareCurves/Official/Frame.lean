/-
Lemmas only: the shifted conormal of a framed knot in the flat part of the resolved conifold.
-/
import Canon.Lemmas.BareCurves.Brane.Ring
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.FurtherProofs.SkeinCount.FramedKnot
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereFrame

/-!
# The frame of the shifted conormal

Stereographic projection takes the unit normal fields of a framed knot of three-space to the frame
of its shifted conormal.  So the shifted conormal lies in the flat part of the resolved conifold.

## Main results

* `BareCurves.exists_isSpaceFrame`: the negative frame of a framed knot.
* `BareCurves.exists_isFlatConormal`: its shifted conormal.
-/

open ConifoldTransition Function KnotContact Manifold Set SkeinCount
open Homfly (Annulus.region)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

private theorem det_smul_smul (a b c : ℝ) (u v w : Space) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a • u, b • v, c • w] =
      a * b * c * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] := by
  simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  simp
  ring

/-- **The frame of a framed knot** of three-space. -/
theorem exists_isSpaceFrame (K : Knot.FramedLink Space 1) : ∃ N N' : ℝ → Space,
    IsSpaceFrame K.toLink N N' ∧ (∀ t, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![deriv (K.toFun 0) t, N t, N' t] < 0) ∧
    ∀ t, ∃ r c : ℝ, 0 < r ∧ K.framing 0 t = r • N t + c • deriv (K.toFun 0) t := by
  obtain ⟨u, hu⟩ : ∃ u, u = deriv (K.toFun 0) := ⟨_, rfl⟩
  have hus : ContDiff ℝ ∞ u := hu ▸ (contDiff_infty_iff_deriv.1 (K.toLink.contDiff 0)).2
  have hup : u.Periodic (2 * Real.pi) :=
    hu ▸ Knot.Link.deriv_periodic_of_periodic (K.toLink.periodic 0)
  have hu0 (t) : u t ≠ 0 := hu ▸ K.toLink.deriv_ne_zero 0 t
  have huu (t) : ⟪u t, u t⟫ ≠ 0 := inner_self_ne_zero.2 (hu0 t)
  let a t := K.framing 0 t - (⟪u t, K.framing 0 t⟫ / ⟪u t, u t⟫) • u t
  have ha : ContDiff ℝ ∞ a := (K.contDiff_framing 0).sub
    (((hus.inner ℝ (K.contDiff_framing 0)).div (hus.inner ℝ hus) huu).smul hus)
  have hap : a.Periodic (2 * Real.pi) := fun t => by simp [a, hup t, K.periodic_framing 0 t]
  have ha0 (t) : a t ≠ 0 := fun h => K.not_tangent 0 t _ (hu ▸ sub_eq_zero.1 h)
  have hua (t) : ⟪a t, u t⟫ = 0 := by
    rw [real_inner_comm, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (huu t), sub_self]
  have hn (t) := inner_cross₃ (a t) (u t)
  have hn0 (t) : cross₃ (a t) (u t) ≠ 0 := fun h => by
    have h1 := (hn t).2.2
    rw [h, inner_zero_left, hua, zero_pow two_ne_zero, sub_zero] at h1
    exact mul_ne_zero (inner_self_ne_zero.2 (ha0 t)) (huu t) h1.symm
  have hns : ContDiff ℝ ∞ fun t => cross₃ (a t) (u t) := by
    have h1 (j) : ContDiff ℝ ∞ fun t => u t j := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hus
    have h2 (j) : ContDiff ℝ ∞ fun t => a t j := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ha
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [cross₃] <;> fun_prop
  refine ⟨fun t => ‖a t‖⁻¹ • a t, fun t => ‖cross₃ (a t) (u t)‖⁻¹ • cross₃ (a t) (u t),
    ⟨⟨((ha.norm ℝ ha0).inv fun t => norm_ne_zero_iff.2 (ha0 t)).smul ha,
      ((hns.norm ℝ hn0).inv fun t => norm_ne_zero_iff.2 (hn0 t)).smul hns⟩,
      ⟨fun t => by simp only [hap t], fun t => by simp only [hap t, hup t]⟩, fun t => ?_,
      fun t => ?_⟩, fun t => ?_, fun t => ?_⟩
  · simp [orthonormal_vecCons_iff, norm_smul, real_inner_smul_left,
      real_inner_smul_right, (hn t).1, ha0 t, hn0 t]
  · change ⟪_, deriv (K.toFun 0) t⟫ = 0 ∧ ⟪_, deriv (K.toFun 0) t⟫ = 0
    rw [← hu, real_inner_smul_left, real_inner_smul_left, hua, real_inner_comm, (hn t).2.1]
    simp
  · have h1 := norm_pos_iff.2 (hn0 t)
    have h2 := norm_pos_iff.2 (ha0 t)
    rw [← hu, ← one_smul ℝ (u t), det_smul_smul, det_cross₃]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith [pow_pos h1 2])
  · refine ⟨‖a t‖, ⟪u t, K.framing 0 t⟫ / ⟪u t, u t⟫, norm_pos_iff.2 (ha0 t), ?_⟩
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 (ha0 t)), ← hu, sub_add_cancel]

/-- Stereographic projection takes the negative frame of a framed knot to the frame of its shifted
conormal. -/
private theorem apply_eq_of_isShiftedConormal {K : Knot.FramedLink Space 1} {N N' : ℝ → Space}
    (hN : IsSpaceFrame K.toLink N N') (hd : ∀ t, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![deriv (K.toFun 0) t, N t, N' t] < 0)
    (hw : ∀ t, ∃ r c : ℝ, 0 < r ∧ K.framing 0 t = r • N t + c • deriv (K.toFun 0) t)
    {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : IsShiftedConormal (fun t => spherePoint (K.toFun 0 t)) F)
    (hF' : ∀ t, ∃ r b : ℝ, 0 < r ∧ fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t) =
      r • ((F (t, 1)).2 - (F (t, 0)).2) + b • deriv (fun t => spherePoint (K.toFun 0 t)) t) :
    ∃ s : ℝ, 0 < s ∧ ∀ t v, F (t, v) = (spherePoint (K.toFun 0 t),
      ((1 + ‖K.toFun 0 t‖ ^ 2) / 2) • fderiv ℝ spherePoint (K.toFun 0 t)
        ((s / ‖deriv (K.toFun 0) t‖) • deriv (K.toFun 0) t + v.re • N t + v.im • N' t)) := by
  obtain ⟨s, hs, hF⟩ := hF.exists_frame
  refine ⟨s, hs, fun t v => ?_⟩
  obtain ⟨T, M, M', ho, hdet, hT, hv⟩ := hF t
  have hM : ∃ r b : ℝ, 0 < r ∧ fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t) =
      r • M + b • T := by
    obtain ⟨r, b, hr, h⟩ := hF' t
    obtain ⟨a, -, ha⟩ := hT
    exact ⟨r, b * a, hr, by rw [h, ha, hv, hv]; simp [smul_smul]⟩
  obtain ⟨u, hu⟩ : ∃ u, u = deriv (K.toFun 0) t := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = K.toFun 0 t := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + ‖x‖ ^ 2) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ by positivity
  have hu0 : u ≠ 0 := hu ▸ K.toLink.deriv_ne_zero 0 t
  have hS' := (contDiff_spherePoint.differentiable (by simp) x).hasFDerivAt
  have h1 := inner_fderiv_spherePoint x
  have hdetS := det_fderiv_spherePoint x
  have h7 : deriv (fun t => spherePoint (K.toFun 0 t)) t = fderiv ℝ spherePoint x u := by
    rw [hx] at hS'
    rw [hu, hx]
    exact (hS'.comp_hasDerivAt t
      ((K.toLink.contDiff 0).differentiable (by simp) t).hasDerivAt).deriv
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ spherePoint x := ⟨_, rfl⟩
  rw [← hL] at h1 hdetS h7 hS'
  replace h1 (v w) : ⟪ρ • L v, ρ • L w⟫ = ⟪v, w⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, h1, hρ]
    field_simp
  have h2 (v) : ⟪spherePoint x, ρ • L v⟫ = 0 := by
    have h3 := hS'.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (.of_forall
      fun y => by simp [norm_spherePoint]))
    have h4 := DFunLike.congr_fun h3 v
    rw [real_inner_smul_right, mul_eq_zero]
    simpa using Or.inr (a := ρ = 0) h4
  have h3 (v) : ‖ρ • L v‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, h1,
      real_inner_self_eq_norm_sq]
  obtain ⟨h4, h5⟩ := hN.inner_deriv t
  obtain ⟨r, c, hr, hw⟩ := hw t
  have h6 := norm_pos_iff.2 hu0
  have key := frame_unique ho hdet hT hM (T₁ := ρ • L (‖u‖⁻¹ • u)) (N₁ := ρ • L (N t))
    (M₁ := ρ • L (N' t)) ?_ ?_
    ⟨‖u‖ / ρ, div_pos h6 hρ0, by
      rw [h7, map_smul, smul_smul, smul_smul]
      field_simp
      rw [one_smul]⟩
    ⟨r / ρ, c * ‖u‖ / ρ, div_pos hr hρ0, by
      beta_reduce
      rw [hw, ← hu, ← hx, ← hL, map_add, map_smul, map_smul, map_smul, smul_smul, smul_smul,
        smul_smul]
      field_simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ := key
    rw [hv, ← hx, ← hρ, ← hu, ← hL]
    refine Prod.ext rfl ?_
    simp only [map_add, map_smul]
    module
  · have h9 := norm_spherePoint x
    have h10 : ‖N t‖ = 1 := (hN.orthonormal t).1 0
    have h11 : ‖N' t‖ = 1 := (hN.orthonormal t).1 1
    have h12 : ⟪N t, N' t⟫ = 0 := (hN.orthonormal t).2 (i := 0) (j := 1) (by decide)
    have h13 : ⟪u, N t⟫ = 0 := hu ▸ (real_inner_comm _ _).trans h4
    have h14 : ⟪u, N' t⟫ = 0 := hu ▸ (real_inner_comm _ _).trans h5
    beta_reduce
    simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, ← hx, h1, h2, h3, h9]
    simp [norm_smul, hu0, real_inner_smul_left, h10, h11, h12, h13, h14]
  · beta_reduce
    rw [← hx]
    simp only [← map_smul]
    rw [hdetS, smul_smul, det_smul_smul, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) (hu ▸ hd t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **The shifted conormal of a framed knot** lies in the flat part of the resolved conifold. -/
theorem exists_isFlatConormal {K : Knot.FramedLink Space 1}
    (hF : IsShiftedConormal (fun t => spherePoint (K.toFun 0 t)) F)
    (hF' : ∀ t, ∃ r b : ℝ, 0 < r ∧ fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t) =
      r • ((F (t, 1)).2 - (F (t, 0)).2) + b • deriv (fun t => spherePoint (K.toFun 0 t)) t)
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hi : ∀ x, e (i (torusPoint x)) = conifoldMap (F x)) :
    ∃ (b g : ℝ → ℝ) (N N' : ℝ → Space) (R h : ℝ), IsFlatConormal E K.toLink b g N N' R h e i ∧
      ∀ t, ∃ r c : ℝ, 0 < r ∧ K.framing 0 t = r • N t + c • deriv (K.toFun 0) t := by
  obtain ⟨N, N', hN, hd, hw⟩ := exists_isSpaceFrame K
  obtain ⟨s, hs, hF⟩ := apply_eq_of_isShiftedConormal hN hd hw hF hF'
  obtain ⟨R, hR⟩ := (Function.Periodic.compact_of_continuous (K.toLink.periodic 0) (by positivity)
    (K.toLink.contDiff 0).continuous).isBounded.exists_norm_le
  let g t := 2 / (1 + ‖K.toFun 0 t‖ ^ 2)
  have hg0 (t) : 0 < g t := by positivity
  have hg : ContDiff ℝ ∞ g := contDiff_const.div
    (contDiff_const.add ((K.toLink.contDiff 0).norm_sq ℝ)) fun t => by positivity
  have hgp : g.Periodic (2 * Real.pi) := fun t => by
    change 2 / (1 + ‖K.toLink 0 (t + 2 * Real.pi)‖ ^ 2) = _
    rw [K.toLink.periodic 0 t]
  have hu : ContDiff ℝ ∞ (deriv (K.toFun 0)) := (contDiff_infty_iff_deriv.1 (K.toLink.contDiff 0)).2
  have hu0 (t) : deriv (K.toFun 0) t ≠ 0 := K.toLink.deriv_ne_zero 0 t
  have hup := Knot.Link.deriv_periodic_of_periodic (K.toLink.periodic 0)
  have hc : IsConormalFrame K.toLink (fun t => s * g t * ‖deriv (K.toFun 0) t‖) g N N' :=
    ⟨hN, ⟨(contDiff_const.mul hg).mul (hu.norm ℝ hu0), hg⟩, ⟨fun t => by
      simp only [hgp t, show deriv (K.toFun 0) (t + 2 * Real.pi) = _ from hup t], hgp⟩,
      fun t => ⟨mul_pos (mul_pos hs (hg0 t)) (norm_pos_iff.2 (hu0 t)), hg0 t⟩, hd⟩
  refine ⟨_, g, N, N', R + 1, s / (2 * (1 + R ^ 2)), ⟨hc, by positivity, fun t =>
    (hR _ (mem_range_self t)).trans_lt (lt_add_one R), ?_, he, hr, fun m => ?_⟩, hw⟩
  · rintro q ⟨t, -, hq⟩
    have h1 := real_inner_le_norm q.2 (deriv (K.toLink 0) t)
    rw [hq] at h1
    refine le_trans ?_ (le_of_mul_le_mul_right h1 (norm_pos_iff.2 (hu0 t)))
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hR _ (mem_range_self t)) 2) hs.le
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have h1 := hi (torusCoord 0 m)
    rw [torusPoint_torusCoord] at h1
    rw [h1, conormalPoint_zero hc]
    generalize torusCoord 0 (m : EuclideanSpace ℝ (Fin 3)) = x
    refine congrArg conifoldMap ((hF x.1 x.2).trans (Prod.ext rfl ?_))
    change _ = ((1 + ‖K.toFun 0 x.1‖ ^ 2) / 2) ^ 2 • fderiv ℝ spherePoint (K.toFun 0 x.1)
      ((g x.1 * x.2.re) • N x.1 + (g x.1 * x.2.im) • N' x.1 + (s * g x.1 * ‖deriv (K.toFun 0) x.1‖ /
        ‖deriv (K.toFun 0) x.1‖ ^ 2) • deriv (K.toFun 0) x.1)
    have h2 := norm_ne_zero_iff.2 (hu0 x.1)
    simp only [map_add, map_smul, g]
    match_scalars <;> field_simp

end BareCurves
