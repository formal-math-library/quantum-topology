/-
The simple curves in the model around the standard tube are rigid.
-/
import Canon.Lemmas.Analysis.SmoothTransitionConcave
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Tube.FibreEquation
import Canon.Lemmas.BareCurves.Tube.ModelTangents
import Canon.Lemmas.BareCurves.Tube.RigidFunctions

/-!
# Rigid curves in the model

The curves with boundary on the third Lagrangian of the model are annuli and discs in the fibres
where `z 0` is constant. They are rigid.

## Main results

* `BareCurves.modelPoints_cases`: the slopes in the fibres with curves.
* `BareCurves.isRigid_model`: the curves are rigid.
-/

open Complex Filter Manifold Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

theorem modelSlope_zero (v : ℝ) : modelSlope 0 v = 1 := by
  simp [modelSlope]

theorem modelSlope_one {v : ℝ} (hv : v ∈ Icc (1 / 2) 4) : modelSlope 1 v = 1 / 4 := by
  rw [modelSlope, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le]
  · norm_num
  · linarith [hv.2]
  · linarith [hv.1]

/-- Where the slope is `1 / 2`, it changes. -/
theorem exists_hasDerivAt_modelSlope {x : ℝ} (h : modelSlope 1 x = 1 / 2) :
    ∃ r ≠ 0, HasDerivAt (modelSlope 1) r x := by
  have hd {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c x) (hc : c ≠ 0)
      (h1 : modelSlope 1 =ᶠ[𝓝 x] fun v => 1 - 3 / 4 * Real.smoothTransition (f v)) :
      ∃ r ≠ 0, HasDerivAt (modelSlope 1) r x := by
    have h2 : Real.smoothTransition (f x) = 2 / 3 := by
      rw [h1.self_of_nhds] at h
      linarith
    have h3 : 0 < f x := not_le.1 fun h3 => by
      rw [Real.smoothTransition.zero_of_nonpos h3] at h2
      norm_num at h2
    have h4 : f x < 1 := not_le.1 fun h3 => by
      rw [Real.smoothTransition.one_of_one_le h3] at h2
      norm_num at h2
    have h5 := Real.smoothTransition.deriv_pos_of_mem_Ioo h3 h4
    refine ⟨_, ?_, HasDerivAt.congr_of_eventuallyEq
      (((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp x
        hf).const_mul (3 / 4)).const_sub 1) h1⟩
    exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (mul_ne_zero h5.ne' hc))
  have h1 : x ∉ Icc (1 / 2) 4 := fun h1 => by
    rw [modelSlope_one h1] at h
    norm_num at h
  rcases lt_or_ge x (1 / 2) with h2 | h2
  · refine hd (((hasDerivAt_id x).const_mul 4).sub_const 1) (by norm_num) ?_
    filter_upwards [Iio_mem_nhds h2] with v hv
    rw [mem_Iio] at hv
    rw [modelSlope, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le
      (x := 2 - v / 4) (by linarith)]
    simp
  · have h3 : 4 < x := not_le.1 fun h3 => h1 ⟨h2, h3⟩
    refine hd (((hasDerivAt_id x).div_const 4).const_sub 2) (by norm_num) ?_
    filter_upwards [Ioi_mem_nhds h3] with v hv
    rw [mem_Ioi] at hv
    rw [modelSlope, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le
      (x := 4 * v - 1) (by linarith)]
    simp

/-- The slopes in the fibres with curves. For discs the slope changes. -/
theorem modelPoints_cases {t : ℝ} (ht : t = 0 ∨ t = 1) {x : ℝ} (hx : x ∈ modelPoints t) :
    x = 1 ∧ modelSlope t x = 1 ∨ x = 2 ∧ modelSlope t x = 1 / 4 ∨
      0 < x ∧ x ≠ 1 ∧ x ≠ 2 ∧ modelSlope t x = 1 / 2 ∧
        ∃ r ≠ 0, HasDerivAt (modelSlope t) r x := by
  rcases ht with rfl | rfl
  · rcases hx with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl ⟨rfl, modelSlope_zero 1⟩
    · rw [modelSlope_zero] at h
      norm_num at h
    · rw [modelSlope_zero] at h
      norm_num at h
  · rcases hx with ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨h0, h⟩
    · rw [modelSlope_one ⟨by norm_num, by norm_num⟩] at h
      norm_num at h
    · exact .inr (.inl ⟨rfl, modelSlope_one ⟨by norm_num, by norm_num⟩⟩)
    · have h1 : x ∉ Icc (1 / 2) 4 := fun h1 => by
        rw [modelSlope_one h1] at h
        norm_num at h
      refine .inr (.inr ⟨h0, fun h2 => h1 ?_, fun h2 => h1 ?_, h, exists_hasDerivAt_modelSlope h⟩)
      · rw [h2]
        constructor <;> norm_num
      · rw [h2]
        constructor <;> norm_num

theorem differentiable_modelSlope (t : ℝ) : Differentiable ℝ (modelSlope t) := by
  have h := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  exact ((((h.comp (by fun_prop)).const_mul _).mul (h.comp (by fun_prop))).const_mul _).const_sub _

/-- Tangent vectors of the third Lagrangian, at the points where `ζ₀² + ζ₁²` is real. -/
theorem IsOnMeridian.re_mul_add_mul {l : ℝ} {z v : Fin 2 → ℂ} (h : IsOnMeridian 2 l z)
    (h0 : (z 0 ^ 2 + z 1 ^ 2).im = 0) (h1 : (z 0).re * (v 0).re + (z 1).re * (v 1).re = 0)
    (h2 : (z 0).re * (v 1).im - (z 1).re * (v 0).im + (v 0).re * (z 1).im -
      (v 1).re * (z 0).im = 0) : (z 0 * v 0 + z 1 * v 1).re = 0 := by
  obtain ⟨h3, -⟩ := h
  simp only [sq, add_im, mul_im, add_re, mul_re] at h0 ⊢
  linear_combination (1 + ((z 0).re * (z 1).im - (z 1).re * (z 0).im) ^ 2 / 16) * h1 +
    (-((z 0).re * (v 0).im + (z 1).re * (v 1).im) / 8 -
      ((z 0).re * (z 1).im - (z 1).re * (z 0).im) *
        ((z 0).re * (v 1).re - (z 1).re * (v 0).re) / 32) * h0 -
    ((z 0).re * (z 1).im - (z 1).re * (z 0).im) / 4 * h2 +
    (((z 0).im * (v 0).im + (z 1).im * (v 1).im) / 4 -
      ((z 0).re * (z 1).im - (z 1).re * (z 0).im) *
        ((v 0).re * (z 1).im - (v 1).re * (z 0).im) / 16) * h3

/-- Tangent vectors of the three Lagrangians in a fibre, in its coordinates. -/
theorem threefoldDeriv_modelBrane {ρ x : ℝ} (hx : 0 < x) {m : thickening modelRegion}
    (hmx : (modelBrane m).1 0 = x) {v : EuclideanSpace ℝ (Fin 3)} {w : Fin 3 → ℂ}
    (hw : w = threefoldDeriv modelBrane m v) {ζ η : Fin 2 → ℂ}
    (hζ : ∀ j, ζ j = slopeCoordinate ρ ((modelBrane m).1 (Fin.succ j)))
    (hη : ∀ j, η j = slopeCoordinate ρ (w (Fin.succ j))) {Q : ℝ} (hQ : ζ 0 ^ 2 + ζ 1 ^ 2 = Q) :
    ((x = 1 ∨ x = 2) ∧ ‖ζ 0 + I * ζ 1‖ ^ 2 = |Q| ∧ (w 0).re = 0 ∧
        (ζ 0 * η 0 + ζ 1 * η 1).im = 0) ∨
      (IsOnMeridian 2 ρ⁻¹ ζ ∧ (w 0).im = 0 ∧ (ζ 0 * η 0 + ζ 1 * η 1).re = 0) := by
  have h := mfderiv_modelBrane hw
  generalize (modelBrane m).1 = z at hmx hζ h
  simp only [slopeCoordinate_apply] at hζ hη
  have hz : ‖z 0‖ = x := by rw [hmx, norm_real, Real.norm_of_nonneg hx.le]
  have h0 (h : (conj (z 0) * w 0).re = 0) : (w 0).re = 0 := by
    rw [hmx, conj_ofReal, re_ofReal_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hx.ne'
  have hQ' := congrArg re hQ
  rw [ofReal_re] at hQ'
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · have h7 := norm_sq_of_im_eq_zero (z := ζ) (Fin.forall_fin_two.2 ⟨by simp [hζ, h2], by
      simp [hζ, h3]⟩)
    refine .inl ⟨.inl (hz.symm.trans h1), ?_, h0 h4, ?_⟩
    · rw [h7.1, hQ', abs_of_nonneg]
      rw [← hQ', ← h7.1]
      positivity
    · simp [hζ, hη, h2, h3, h5, h6]
  · have h7 := norm_sq_of_re_eq_zero (z := ζ) (Fin.forall_fin_two.2 ⟨by simp [hζ, h2], by
      simp [hζ, h3]⟩)
    refine .inl ⟨.inr (hz.symm.trans h1), ?_, h0 h4, ?_⟩
    · rw [h7.1, hQ', abs_of_nonpos]
      rw [← neg_nonneg, ← hQ', ← h7.1]
      positivity
    · simp [hζ, hη, h2, h3, h5, h6]
  · have h7 : IsOnMeridian 2 ρ⁻¹ ζ := by
      refine ⟨?_, ?_⟩
      · simpa [hζ] using h3.1
      · have h8 : (z 1).re * (z 2).im - (z 2).re * (z 1).im = 2 * 1 := h3.2
        simp [hζ]
        linear_combination ρ⁻¹ * h8
    refine .inr ⟨h7, h4, h7.re_mul_add_mul (by rw [hQ, ofReal_im]) ?_ ?_⟩
    · simpa [hζ, hη] using h5
    · simp [hζ, hη]
      linear_combination ρ⁻¹ * h6

/-- **The simple curves of the model are rigid.** -/
theorem isRigid_model {t : ℝ} (ht : t = 0 ∨ t = 1) {x : ℝ} (hx : x ∈ modelPoints t)
    {u : BareMap (range modelBrane)} (hu : u.IsHolomorphic fun _ => modelStructure t)
    (hu' : IsClean (Fin 3 → ℂ) u) (hux : ∀ p, u.toFun p ∈ modelPiece x (modelSlope t x)) :
    IsRigid (modelStructure t) modelBrane u.toFun := by
  intro w hw hb hD
  obtain ⟨-, hws⟩ := isSmoothAlong_opens_iff.1 hw
  have hux0 (p) : (u.toFun p).1 0 = x := (hux p).1
  have hd (p) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p :=
    hu.1.mdifferentiableAt (by simp)
  obtain ⟨r, hr⟩ : ∃ r, HasDerivAt (modelSlope t) r x :=
    ⟨_, (differentiable_modelSlope t x).hasDerivAt⟩
  obtain ⟨hx0, hρ⟩ : 0 < x ∧ 0 < modelSlope t x := by
    rcases modelPoints_cases ht hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h0, -, -, h, -⟩ <;> rw [h]
    · norm_num
    · norm_num
    · exact ⟨h0, by norm_num⟩
  have hE (p) := exists_of_linearisedEquation hx0 hρ.ne' (hd p) hux0 (hu.2 p) (fun z hz => hz) hr
    (hws.mdifferentiableAt (by simp)) (hD p (EuclideanSpace.single 1 1))
  have hrange (p) {c : ℂ} (h0 : w p 0 = 0) := mem_range_curveDeriv hx0 hρ.ne' (hd p) hux0 (hu.2 p)
    h0 (c := c)
  have hhol (p) {j : Fin 3} (hj : j ≠ 0) :=
    partialDeriv_slopeCoordinate_zero hx0 hρ.ne' (hd p) hux0 (hu.2 p) hj
  have hcases := modelPoints_cases ht hx
  generalize modelSlope t x = ρ at *
  let ζ (j : Fin 2) (p : u.carrier) : ℂ := slopeCoordinate ρ ((u.toFun p).1 j.succ)
  let η (j : Fin 2) (p : u.carrier) : ℂ := slopeCoordinate ρ (w p j.succ)
  have hZ {f : u.carrier → Fin 3 → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ f) (j : Fin 3) :
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => slopeCoordinate ρ (f p j) :=
    ((slopeCoordinate ρ).contDiff.comp (contDiff_apply ℝ ℂ j)).contMDiff.comp hf
  have hζ (j : Fin 2) : IsHolomorphicFunction (ζ j) :=
    ⟨hZ (contMDiff_subtype_val.comp hu.1) _, fun p => hhol p (Fin.succ_ne_zero j)⟩
  have hη (j : Fin 2) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (η j) := hZ hws _
  have hW : IsHolomorphicFunction fun p => w p 0 :=
    ⟨(contDiff_apply ℝ ℂ 0).contMDiff.comp hws, fun p => (hE p).1⟩
  have hζ' (p) : ∃ j, partialDeriv (ζ j) 1 p ≠ 0 := by
    by_contra! h
    have h1 : curveDeriv (E := Fin 3 → ℂ) u.toFun p (EuclideanSpace.single 1 1) = 0 := by
      refine funext (Fin.cases (curveDeriv_apply_zero (hd p) hux0 _) fun j =>
        injective_slopeCoordinate hρ.ne' ?_)
      rw [← partialDeriv_slopeCoordinate (hd p)]
      exact (h j).trans (map_zero _).symm
    have h2 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 :=
      hu'.2.2.1 p (h1.trans (map_zero _).symm)
    simp at h2
  have hQ (p) : ζ 0 p ^ 2 + ζ 1 p ^ 2 = (4 - (ρ ^ 2)⁻¹ : ℝ) ∧
      ‖ζ 0 p + I * ζ 1 p‖ ^ 2 ≤ |4 - (ρ ^ 2)⁻¹| := by
    obtain ⟨-, h1, h2, -⟩ := hux p
    have h3 (z : ℂ) : z.re + ρ⁻¹ * z.im * I = slopeCoordinate ρ z := by
      apply Complex.ext <;> simp [slopeCoordinate_apply]
    simp only [h3] at h1 h2
    exact ⟨h1, h2⟩
  have hE' (p) : ∃ c : ℂ, ∀ j, partialDeriv (η j) 1 p + I * partialDeriv (η j) 0 p =
      c * partialDeriv (ζ j) 1 p - (r / ρ : ℝ) * (w p 0).re * conj (partialDeriv (ζ j) 1 p) := by
    obtain ⟨-, c, hc⟩ := hE p
    exact ⟨c, fun j => hc j.succ (Fin.succ_ne_zero j)⟩
  have hb' (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : ((x = 1 ∨ x = 2) ∧
        ‖ζ 0 p + I * ζ 1 p‖ ^ 2 = |4 - (ρ ^ 2)⁻¹| ∧ (w p 0).re = 0 ∧
        (ζ 0 p * η 0 p + ζ 1 p * η 1 p).im = 0) ∨
      (IsOnMeridian 2 ρ⁻¹ (fun j => ζ j p) ∧ (w p 0).im = 0 ∧
        (ζ 0 p * η 0 p + ζ 1 p * η 1 p).re = 0) := by
    obtain ⟨m, hm, v, hv⟩ := hb p hp
    exact threefoldDeriv_modelBrane (ρ := ρ) hx0 (hm ▸ hux0 p) hv (ζ := fun j => ζ j p)
      (η := fun j => η j p) (fun j => by rw [hm]) (fun j => rfl) (hQ p).1
  have hrange' (p) (h0 : w p 0 = 0) (h : ∃ c : ℂ, ∀ j, η j p = c * partialDeriv (ζ j) 1 p) :
      w p ∈ range (curveDeriv (E := Fin 3 → ℂ) u.toFun p) := by
    obtain ⟨c, hc⟩ := h
    exact hrange p h0 fun j hj => by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact hc j
  have hann (h : 4 - (ρ ^ 2)⁻¹ ≠ 0) (h' : 2 - ρ⁻¹ ≠ 0) (p) :
      w p ∈ range (curveDeriv (E := Fin 3 → ℂ) u.toFun p) := by
    obtain ⟨h0, h1⟩ := eq_zero_of_quadric hζ hζ' h (fun p => (hQ p).1) hη hW hE'
      (m := √|4 - (ρ ^ 2)⁻¹|) (M := √((2 - ρ⁻¹) ^ 2)) (Real.sqrt_pos.2 (abs_pos.2 h))
      (Real.sqrt_pos.2 (by positivity)) (fun p hp => (hb' p hp).imp
        (fun h => ⟨by rw [← h.2.1, Real.sqrt_sq (norm_nonneg _)], h.2.2⟩)
        fun h => ⟨by
          have h1 := (h.1.norm_sq two_pos).1
          simp only [(hQ p).1, ofReal_re] at h1
          rw [← Real.sqrt_sq (norm_nonneg (ζ 0 p + I * ζ 1 p)), h1]
          congr 1
          ring, h.2⟩) p
    exact hrange' p h0 h1
  rcases hcases with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h1, h2, h3, r', hr0, hr'⟩
  · exact hann (by norm_num [h]) (by norm_num [h])
  · exact hann (by norm_num [h]) (by norm_num [h])
  · obtain rfl := hr.unique hr'
    have h4 (p) : ζ 1 p = I * ζ 0 p := by
      have h5 := (hQ p).2
      rw [h3] at h5
      norm_num at h5
      linear_combination -I * h5 + ζ 1 p * I_sq
    have h5 (p) : partialDeriv (ζ 1) 1 p = I * partialDeriv (ζ 0) 1 p := by
      rw [show ζ 1 = fun p => I * ζ 0 p from funext h4, partialDeriv_mul mdifferentiableAt_const
        ((hζ 0).1.mdifferentiableAt (by simp)), partialDeriv_const, mul_zero, add_zero]
    have h6 (p) : partialDeriv (ζ 0) 1 p ≠ 0 := fun h => by
      obtain ⟨j, hj⟩ := hζ' p
      revert j
      refine Fin.forall_fin_two.2 ⟨fun h1 => h1 h, fun h1 => h1 ?_⟩
      rw [h5, h, mul_zero]
    have h7 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => I * η 1 p :=
      (contDiff_const.mul contDiff_id).contMDiff.comp (hη 1)
    have h8 (p) (k) : partialDeriv (fun p => η 0 p + I * η 1 p) k p =
        partialDeriv (η 0) k p + I * partialDeriv (η 1) k p := by
      rw [partialDeriv_add ((hη 0).mdifferentiableAt (by simp)) (h7.mdifferentiableAt (by simp)),
        partialDeriv_mul mdifferentiableAt_const ((hη 1).mdifferentiableAt (by simp)),
        partialDeriv_const, mul_zero, add_zero]
    have h9 (p) : partialDeriv (fun p => η 0 p + I * η 1 p) 1 p +
        I * partialDeriv (fun p => η 0 p + I * η 1 p) 0 p =
          -(2 * (r / ρ : ℝ) * (w p 0).re * conj (partialDeriv (ζ 0) 1 p)) := by
      obtain ⟨c, hc⟩ := hE' p
      have h10 := hc 0
      have h11 := hc 1
      rw [h5, map_mul, conj_I] at h11
      rw [h8, h8]
      linear_combination h10 + I * h11 + (c * partialDeriv (ζ 0) 1 p +
        (r / ρ : ℝ) * (w p 0).re * conj (partialDeriv (ζ 0) 1 p)) * I_sq
    have h10 (p) (hp : p ∈ (𝓡∂ 2).boundary u.carrier) : ‖ζ 0 p‖ = 2 ∧ (w p 0).im = 0 ∧
        (ζ 0 p * (η 0 p + I * η 1 p)).re = 0 := by
      obtain ⟨h10, h11, h12⟩ := (hb' p hp).resolve_left fun h => h.1.elim h1 h2
      refine ⟨?_, h11, ?_⟩
      · have h13 := (h10.norm_sq two_pos).2.1
        have h14 : ζ 0 p - I * ζ 1 p = (2 : ℝ) * ζ 0 p := by
          rw [h4]
          push_cast
          linear_combination -ζ 0 p * I_sq
        simp only [(hQ p).1, ofReal_re, h14, norm_mul, norm_real, h3] at h13
        norm_num at h13
        nlinarith [norm_nonneg (ζ 0 p)]
      · rw [← h12, h4]
        congr 1
        ring
    intro p
    obtain ⟨h11, h12⟩ := eq_zero_of_disc (hζ 0) h6 ((hη 0).add h7) hW (div_ne_zero hr0 hρ.ne') h9
      two_pos h10 p
    refine hrange' p h11 ⟨η 0 p / partialDeriv (ζ 0) 1 p, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [div_mul_cancel₀ _ (h6 p)]
    · have h13 : η 0 p + I * η 1 p = 0 := h12
      rw [h5, mul_left_comm, div_mul_cancel₀ _ (h6 p)]
      linear_combination -I * h13 + η 1 p * I_sq

end BareCurves
