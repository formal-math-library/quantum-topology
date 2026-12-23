/-
Lemmas only: the areas of the curves in the model around the standard tube.
-/
import Canon.Lemmas.Analysis.WindingIntegral
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.Tube.Area
import Canon.Lemmas.BareCurves.Tube.Covers
import Canon.Lemmas.BareCurves.Tube.ModelTangents
import Canon.Lemmas.BareCurves.Tube.Structures
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair

/-!
# The areas of the curves in the model

The area of a map with boundary on the three Lagrangians of the model is `k + d * √2`, where `k` and
`d` are the numbers of turns of its boundary round the second torus and round the third Lagrangian.

## Main results

* `BareCurves.exists_area_eq_sum`: the areas of all maps.
* `BareCurves.exists_area_eq_intCast`: the areas of the maps to the standard tube.
* `BareCurves.exists_area_eq_mul`: the areas of the holomorphic curves in the fibres of the model.
-/

open Complex Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff Topology Real

noncomputable section

namespace BareCurves

/-- The number of turns of a closed curve without zeros is an integer. -/
theorem exists_int_turn {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (h0 : ∀ t, z t ≠ 0) (h1 : z 1 = z 0) :
    ∃ k : ℤ, ∫ t in (0 : ℝ)..1, (deriv z t / z t).im = 2 * π * k := by
  have hc := hz.continuous_deriv (by simp)
  obtain ⟨k, hk⟩ := WindingIntegral.exists_int_integral_div_eq
    (fun t => (hz.differentiable (by simp) t).hasDerivAt) hc h0 h1
  exact ⟨k, (imCLM.intervalIntegral_comp_comm
    ((hc.div hz.continuous h0).intervalIntegrable 0 1)).trans
      ((congrArg im hk).trans (by simp [mul_comm]))⟩

/-- A continuous function with two values on the line is constant. -/
theorem eq_of_forall_eq_or {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ t, f t = a ∨ f t = b)
    (s t : ℝ) : f s = f t :=
  isPreconnected_univ.constant_of_mapsTo (toFinite {a, b}).isDiscrete hf.continuousOn
    (fun t _ => h t) (mem_univ s) (mem_univ t)

/-- The form `y₁ dx₁ + y₂ dx₂` along the third Lagrangian is `-2 dφ`. -/
theorem integral_meridian {x y : ℝ → ℂ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx1 : x 1 = x 0) (hy1 : y 1 = y 0) (h : ∀ t, IsOnMeridian 2 1 ![x t, y t]) : ∃ m : ℤ,
      ∫ t in (0 : ℝ)..1, ((x t).im * (deriv x t).re + (y t).im * (deriv y t).re) = 4 * π * m := by
  have hr {x : ℝ → ℂ} (hx : ContDiff ℝ ∞ x) (t : ℝ) :
      HasDerivAt (fun t => (x t).re) (deriv x t).re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t (hx.differentiable (by simp) t).hasDerivAt
  have hc {x : ℝ → ℂ} (hx : ContDiff ℝ ∞ x) : Continuous fun t => (deriv x t).re :=
    continuous_re.comp (hx.continuous_deriv (by simp))
  simp only [IsOnMeridian, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨m, hm⟩ := WindingIntegral.exists_int_integral_eq (hr hx) (hr hy) (hc hx) (hc hy)
    (fun t => by
      by_contra! h0
      have h1 := (h t).1
      rw [h0.1, h0.2] at h1
      norm_num at h1) (congrArg re hx1) (congrArg re hy1)
  refine ⟨m, ?_⟩
  rw [show 4 * π * m = 2 * (m * (2 * π)) by ring, ← hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  obtain ⟨h1, h2⟩ := h t
  have h3 : (x t).re * (deriv x t).re + (y t).re * (deriv y t).re = 0 := by
    have h4 := (((hr hx t).pow 2).add ((hr hy t).pow 2)).unique
      ((hasDerivAt_const t (2 ^ 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun t => (h t).1))
    simp at h4
    linarith
  rw [h1]
  linear_combination -((x t).im * (deriv x t).re + (y t).im * (deriv y t).re) / 4 * h1 +
    ((x t).re * (deriv y t).re - (y t).re * (deriv x t).re) / 4 * h2 +
    ((x t).re * (x t).im + (y t).re * (y t).im) / 4 * h3

/-- **The area form along a closed curve on the three Lagrangians.** -/
theorem exists_loop_eq {z : Fin 3 → ℝ → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (z i)) (hz1 : ∀ i, z i 1 = z i 0)
    (h : ∀ t, (‖z 0 t‖ = 1 ∧ (z 1 t).im = 0 ∧ (z 2 t).im = 0) ∨
      (‖z 0 t‖ = 2 ∧ (z 1 t).re = 0 ∧ (z 2 t).re = 0) ∨
        ((z 0 t).im = 0 ∧ 0 < (z 0 t).re ∧ IsOnMeridian 2 1 ![z 1 t, z 2 t])) :
    ∃ k d : ℤ, (2 * π * Real.log 2)⁻¹ *
      (∫ t in (0 : ℝ)..1, Real.log ‖z 0 t‖ * (deriv (z 0) t / z 0 t).im) -
      √2 / (4 * π) * (∫ t in (0 : ℝ)..1,
        ((z 1 t).im * (deriv (z 1) t).re + (z 2 t).im * (deriv (z 2) t).re)) = k + d * √2 ∧
      ((∀ t, z 0 t = z 0 0) → k = 0) ∧ (¬IsOnMeridian 2 1 ![z 1 0, z 2 0] → d = 0) := by
  have hd (i t) : DifferentiableAt ℝ (z i) t := (hz i).differentiable (by simp) t
  let F (t : ℝ) : ℝ := (z 1 t).re * (z 2 t).im - (z 2 t).re * (z 1 t).im
  have hF : Continuous F :=
    ((continuous_re.comp (hz 1).continuous).mul (continuous_im.comp (hz 2).continuous)).sub
      ((continuous_re.comp (hz 2).continuous).mul (continuous_im.comp (hz 1).continuous))
  have hF1 (t) (ht : IsOnMeridian 2 1 ![z 1 t, z 2 t]) : F t = 2 := ht.2.trans (by norm_num)
  have hF2 := eq_of_forall_eq_or hF (a := 0) (b := 2) fun t => by
    rcases h t with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, -, h1⟩
    · exact .inl (by simp [F, h1, h2])
    · exact .inl (by simp [F, h1, h2])
    · exact .inr (hF1 t h1)
  by_cases h0 : IsOnMeridian 2 1 ![z 1 0, z 2 0]
  · -- the third Lagrangian
    have h1 (t) := ((h t).resolve_left fun h1 => by
      have h2 := (hF2 t 0).trans (hF1 0 h0)
      simp [F, h1.2] at h2).resolve_left fun h1 => by
      have h2 := (hF2 t 0).trans (hF1 0 h0)
      simp [F, h1.2] at h2
    obtain ⟨m, hm⟩ := integral_meridian (hz 1) (hz 2) (hz1 1) (hz1 2) fun t => (h1 t).2.2
    have h2 (t) : (deriv (z 0) t / z 0 t).im = 0 := by
      have h3 : (deriv (z 0) t).im = 0 :=
        apply_deriv_eq_zero (A := imCLM) (hd 0 t) (.of_forall fun t => (h1 t).1)
      simp [div_im, h3, (h1 t).1]
    refine ⟨0, -m, ?_, fun _ => rfl, fun h => (h h0).elim⟩
    simp only [h2, mul_zero, intervalIntegral.integral_zero, hm]
    push_cast
    field_simp
    ring
  · have h1 (t) := or_assoc.2 (h t) |>.resolve_right fun h1 => by
      have h2 := (hF2 0 t).trans (hF1 t h1.2.2)
      rcases h 0 with h3 | h3 | h3
      · simp [F, h3.2] at h2
      · simp [F, h3.2] at h2
      · exact h0 h3.2.2
    have hN := eq_of_forall_eq_or (hz 0).continuous.norm fun t => (h1 t).imp And.left And.left
    rcases h1 0 with h2 | h2
    · -- the first Lagrangian
      have h3 (t) := (h1 t).resolve_right fun h3 => by
        have h4 := (hN 0 t).symm.trans h2.1
        rw [h3.1] at h4
        norm_num at h4
      exact ⟨0, 0, by simp [h3], fun _ => rfl, fun _ => rfl⟩
    · -- the second Lagrangian
      have h3 (t) := (h1 t).resolve_left fun h3 => by
        have h4 := (hN 0 t).symm.trans h2.1
        rw [h3.1] at h4
        norm_num at h4
      obtain ⟨k, hk⟩ := exists_int_turn (hz 0) (fun t h4 => by
        have h5 := (h3 t).1
        rw [h4, norm_zero] at h5
        norm_num at h5) (hz1 0)
      have h4 (i t) (h : ∀ t, (z i t).re = 0) : (deriv (z i) t).re = 0 :=
        apply_deriv_eq_zero (A := reCLM) (hd i t) (.of_forall h)
      refine ⟨k, 0, ?_, fun h => ?_, fun _ => rfl⟩
      · simp only [h3, h4 1 _ fun t => (h3 t).2.1, h4 2 _ fun t => (h3 t).2.2,
          intervalIntegral.integral_const_mul, hk]
        have := Real.log_pos one_lt_two
        simp
        field_simp
      · have h5 : z 0 = fun _ => z 0 0 := funext h
        rw [h5] at hk
        simpa [Real.pi_ne_zero] using hk

variable {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}

/-- **The areas of the maps** with boundary on the three Lagrangians. -/
theorem exists_area_eq_sum (hσ : IsProductForm (2 * π * Real.log 2)⁻¹ (√2 / (4 * π)) σ)
    {u : BareMap (range modelBrane)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) {n : ℕ}
    {γ : Fin n → ℝ → u.carrier} (hγ : IsBoundaryLoops γ) :
    let z (i : Fin 3) (j : Fin n) (t : ℝ) : ℂ := (u.toFun (γ j t)).1 i
    ∃ k d : Fin n → ℤ, area u σ = ∑ j, (k j + d j * √2) ∧ ∀ j,
      ((∀ t, z 0 j t = z 0 j 0) → k j = 0) ∧ (¬IsOnMeridian 2 1 ![z 1 j 0, z 2 j 0] → d j = 0) := by
  intro z
  have hz (j) (i : Fin 3) : ContDiff ℝ ∞ (z i j) :=
    contMDiff_iff_contDiff.1 ((contDiff_apply ℝ ℂ i).contMDiff.comp
      (contMDiff_subtype_val.comp (hu.comp (hγ.1 j).1)))
  choose k d h h' using fun j => exists_loop_eq (z := fun i => z i j) (hz j)
    (fun i => congrArg (fun p => (u.toFun p).1 i) (by simpa using ((hγ.1 j).2 0).1))
    fun t => by
      obtain ⟨m, hm⟩ := u.mapsTo_boundary ((hγ.1 j).2 t).2.1
      obtain ⟨h1, h2, h3⟩ := hm ▸ modelBrane_apply m
      rcases lt_or_ge ‖Homfly.shadow m.1‖ (3 / 4) with h | h
      · exact .inl (h1 h)
      · exact .inr ((lt_or_ge ‖Homfly.shadow m.1‖ 3).imp (fun h' => h2 ⟨h, h'⟩) h3)
  refine ⟨k, d, (area_eq_sum_add (fun z hz => hz) hσ hu hγ).trans ?_, h'⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => h j

/-- **The areas of the maps to the standard tube** are integers. -/
theorem exists_area_eq_intCast
    (hσ : IsProductForm (2 * Real.pi * Real.log 2)⁻¹ (√2 / (4 * Real.pi)) σ) {ρ : ℝ}
    {u : BareMap (range modelBrane)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun)
    (hu' : ∀ p, u.toFun p ∈ range (modelTube ρ)) :
    ∃ k : ℤ, area u σ = k := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  obtain ⟨k, d, h, h'⟩ := exists_area_eq_sum hσ hu hγ
  refine ⟨∑ j, k j, h.trans ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h' j).2 fun hm => ?_, Int.cast_zero, zero_mul, add_zero]
  obtain ⟨w, hw⟩ := hu' (γ j 0)
  have h1 : (w.1 1).re ^ 2 + (w.1 2).re ^ 2 = 2 ^ 2 := by
    have h2 := hm.1
    simpa [← hw, modelTube] using h2
  have h2 {x : ℂ} (hx : ‖x‖ < 1) : x.re ^ 2 < 1 :=
    (sq_lt_one_iff_abs_lt_one _).2 ((abs_re_le_norm _).trans_lt hx)
  linarith [h2 w.2.2.1, h2 w.2.2.2]

theorem contDiff_modelSlope (t : ℝ) : ContDiff ℝ ∞ (modelSlope t) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul
    (h.comp (by fun_prop))).mul (h.comp (by fun_prop))))

variable {u : BareMap (range modelBrane)} {t : ℝ}

/-- Holomorphic curves in the model have positive area. -/
theorem area_pos_model {c c' : ℝ} (hσ : IsProductForm c c' σ)
    (hu : u.IsHolomorphic fun _ => modelStructure t) (p : u.carrier) : 0 < area u σ := by
  have h0 : ∀ z ∈ modelSpace, z 0 ≠ 0 := fun z hz => hz
  have hJ : IsAlmostComplexStructure (modelStructure t) := by
    obtain ⟨O, hO, h1, -⟩ := isSmoothFamily_productStructure h0 (l := fun _ => 1)
      contDiff_const (fun _ => one_pos) (ρ := fun _ => modelSlope t)
      ((contDiff_modelSlope t).comp contDiff_snd) (fun _ => modelSlope_pos t) 0
    exact h1 0 (mem_of_mem_nhds hO)
  have ht : σ.IsTamed (modelStructure t) :=
    isTamed_productStructure h0 one_pos (modelSlope_pos t) hσ hJ
  exact integral_pos_of_isHolomorphic hJ ht (fun z a b =>
    hσ.apply_productStructure_productStructure one_ne_zero (fun x => (modelSlope_pos t x).ne')
      (h0 z z.2) a b) (ε := 0) (by norm_num) (fun q x => isWithin_self ht 0 x _) hu p

/-- The first coordinate of a holomorphic curve in the model is a holomorphic function. -/
theorem isHolomorphicFunction_model (hu : u.IsHolomorphic fun _ => modelStructure t) :
    IsHolomorphicFunction fun p => (u.toFun p).1 0 := by
  refine ⟨(contDiff_apply ℝ ℂ 0).contMDiff.comp (contMDiff_subtype_val.comp hu.1), fun p => ?_⟩
  simpa [radialPower] using partialDeriv_radialPower (hu.1.mdifferentiableAt (by simp)) (hu.2 p)
    one_ne_zero (u.toFun p).2

/-- The areas of the curves in the fibres over the positive half line. -/
theorem exists_int_area_eq_mul (hσ : IsProductForm (2 * π * Real.log 2)⁻¹ (√2 / (4 * π)) σ)
    (hu : u.IsHolomorphic fun _ => modelStructure t) (h : ∀ p, ((u.toFun p).1 0).im = 0) :
    ∃ d : ℤ, area u σ = d * √2 := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  obtain ⟨k, d, h1, h2⟩ := exists_area_eq_sum hσ hu.1 hγ
  refine ⟨∑ j, d j, h1.trans ?_⟩
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h2 j).1 fun s => ?_, Int.cast_zero, zero_add]
  exact eq_of_im_eq_zero (isHolomorphicFunction_model hu) (fun p _ => h p) (γ j 0) (γ j s)
    ((isPreconnected_range (hγ.1 j).1.continuous).subset_connectedComponent ⟨0, rfl⟩ ⟨s, rfl⟩)

/-- **The areas of the holomorphic curves in the fibres** are the multiples of `√2`, and a curve of
area `√2` lies in one fibre. -/
theorem exists_area_eq_mul (hσ : IsProductForm (2 * Real.pi * Real.log 2)⁻¹ (√2 / (4 * Real.pi)) σ)
    (hu : u.IsHolomorphic fun _ => modelStructure t)
    (hu' : ∀ p, ∃ x ∈ modelPoints t, u.toFun p ∈ modelPiece x (modelSlope t x)) :
    ∃ d : ℕ, area u σ = d * √2 ∧
      (d = 1 → ∃ x ∈ modelPoints t, ∀ p, u.toFun p ∈ modelPiece x (modelSlope t x)) := by
  have him (p) : ((u.toFun p).1 0).im = 0 := by
    obtain ⟨x, -, hx⟩ := hu' p
    simp [hx.1]
  have h2 : 0 < √2 := by positivity
  obtain ⟨d, hd⟩ := exists_int_area_eq_mul hσ hu him
  rcases isEmpty_or_nonempty u.carrier with he | ⟨⟨p⟩⟩
  · obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
      (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
    have : IsEmpty (Fin n) := ⟨fun k => he.false (γ k 0)⟩
    have h3 := area_eq_sum_add (fun z hz => hz) hσ hu.1 hγ
    exact ⟨0, by simpa using h3, fun h => (zero_ne_one h).elim⟩
  have hd0 : 0 < d := by
    have h3 := area_pos_model hσ hu p
    rw [hd] at h3
    exact_mod_cast (mul_pos_iff_of_pos_right h2).1 h3
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd0.le
  refine ⟨d, hd, ?_⟩
  rintro rfl
  obtain ⟨x, hx, hpx⟩ := hu' p
  refine ⟨x, hx, fun q => ?_⟩
  obtain ⟨y, hy, hqy⟩ := hu' q
  suffices h : (u.toFun q).1 0 = (u.toFun p).1 0 by
    rw [hqy.1, hpx.1, ofReal_inj] at h
    exact h ▸ hqy
  by_contra hq
  -- the curve has two parts
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  let U : Opens u.carrier := ⟨{q | (u.toFun q).1 0 = (u.toFun p).1 0}, isOpen_iff_mem_nhds.2
    fun q hq => Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun r hr =>
        (eq_of_im_eq_zero (isHolomorphicFunction_model hu) (fun p _ => him p) q r hr).trans hq⟩
  have hU : IsClosed (U : Set u.carrier) :=
    isClosed_eq (isHolomorphicFunction_model hu).1.continuous continuous_const
  have key (W : Opens u.carrier) (hW : IsClosed (W : Set u.carrier)) (r : W) :
      √2 ≤ area (part (L' := range modelBrane) u W hW fun q _ hq => u.mapsTo_boundary hq) σ := by
    have hv : (part (L' := range modelBrane) u W hW fun q _ hq =>
        u.mapsTo_boundary hq).IsHolomorphic fun _ => modelStructure t := isHolomorphic_part hu
    obtain ⟨d, h3⟩ := exists_int_area_eq_mul hσ hv fun q : W => him q
    have h4 := area_pos_model hσ hv r
    rw [h3] at h4 ⊢
    have h5 : (1 : ℝ) ≤ d := by exact_mod_cast (mul_pos_iff_of_pos_right h2).1 h4
    exact le_mul_of_one_le_left h2.le h5
  have h3 := area_eq_add (V := ⟨(U : Set u.carrier)ᶜ, hU.isOpen_compl⟩) isCompl_compl hu.1 σ
    (hU := hU) (hV := U.isOpen.isClosed_compl) (h := fun q _ hq => u.mapsTo_boundary hq)
    (h' := fun q _ hq => u.mapsTo_boundary hq)
  have h4 := key U hU ⟨p, rfl⟩
  have h5 := key ⟨(U : Set u.carrier)ᶜ, hU.isOpen_compl⟩ U.isOpen.isClosed_compl ⟨q, hq⟩
  rw [hd] at h3
  push_cast at h3
  linarith

end BareCurves
