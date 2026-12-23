/-
An adapted exterior from frames along the components in which a surface has single points.
-/
import Canon.Knot.StateSurface.Proofs.Model.Lateral
import Canon.Lemmas.SkeinStructure.StateSurface.GraphExterior
import Canon.Lemmas.SkeinStructure.StateSurface.GraphFromSections
import Canon.Lemmas.SkeinStructure.StateSurface.PeriodicTube
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.Sphere

/-!
# Exteriors from frames

Along each component of a link over a diagram with boxes a frame `(A, B)` turns the lateral
coordinate and the height into coordinates `(r, s)` about the component. If a closed set lies in
`r ≥ 0` near the link, meets each short line `r = const` once at most and, for small `r ≥ 0`, near
the link, then the sphere has an exterior of the link adapted to it.

## Main definition

* `SkeinStructure.StateSurface.BoxSystem.framePoint`

## Main result

* `SkeinStructure.StateSurface.BoxSystem.exists_isExteriorAdaptedTo_of_frames`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The radial homeomorphism of `ℂ` which undoes the squeeze into the ball of radius `ρ` on the
ball of radius `ρ / 2`. -/
theorem exists_unsqueeze {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : ℂ ≃ₜ ℂ,
      ∀ w, ‖w‖ ≤ ρ / 2 → ((ρ / (1 + ‖h w‖) : ℝ) : ℂ) * h w = w := by
  have hpos : ∀ a, 0 < ρ - min a (ρ / 2) := fun a => by linarith [min_le_right a (ρ / 2)]
  have hpos' : ∀ a : ℝ, 0 ≤ a → 0 < 1 + min a 1 := fun a ha => by positivity
  refine ⟨{ toFun := fun w => (ρ - min ‖w‖ (ρ / 2))⁻¹ • w
            invFun := fun v => (ρ / (1 + min ‖v‖ 1)) • v
            left_inv := fun w => ?_
            right_inv := fun v => ?_
            continuous_toFun := ((continuous_const.sub (continuous_norm.min continuous_const)).inv₀
              fun w => (hpos _).ne').smul continuous_id
            continuous_invFun := (continuous_const.div
              (continuous_const.add (continuous_norm.min continuous_const))
              fun v => by exact (hpos' _ (norm_nonneg v)).ne').smul continuous_id },
    fun w hw => ?_⟩
  · simp only
    have hn : ‖(ρ - min ‖w‖ (ρ / 2))⁻¹ • w‖ = ‖w‖ / (ρ - min ‖w‖ (ρ / 2)) := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos _).le, inv_mul_eq_div]
    rw [hn, smul_smul]
    refine (congrArg (· • w) ?_).trans (one_smul ℝ w)
    rcases le_total ‖w‖ (ρ / 2) with hle | hle
    · rw [min_eq_left hle, min_eq_left ((div_le_one (by linarith)).2 (by linarith))]
      field_simp [(by linarith : ρ - ‖w‖ ≠ 0), hρ.ne']
      ring
    · rw [min_eq_right hle, min_eq_right ((one_le_div (by linarith)).2 (by linarith))]
      field_simp [hρ.ne']
      ring
  · simp only
    have hn : ‖(ρ / (1 + min ‖v‖ 1)) • v‖ = ρ / (1 + min ‖v‖ 1) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hρ (hpos' _ (norm_nonneg v))).le]
    rw [hn, smul_smul]
    refine (congrArg (· • v) ?_).trans (one_smul ℝ v)
    have h0 := norm_nonneg v
    rcases le_total ‖v‖ 1 with hle | hle
    · rw [min_eq_left hle, min_eq_left (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith)]
      field_simp
      ring
    · rw [min_eq_right hle, min_eq_right (by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 + 1)]
        nlinarith)]
      field_simp
      ring
  · show ((ρ / (1 + ‖(ρ - min ‖w‖ (ρ / 2))⁻¹ • w‖) : ℝ) : ℂ) *
      ((ρ - min ‖w‖ (ρ / 2))⁻¹ • w) = w
    rw [min_eq_left hw, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), ← Complex.real_smul,
      smul_smul]
    refine (congrArg (· • w) ?_).trans (one_smul ℝ w)
    field_simp [(by linarith : ρ - ‖w‖ ≠ 0), hρ.ne']
    ring

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (A B : Fin n → ℝ → ℝ)

/-- The point with frame coordinates `(r, s)` at the parameter `t` of a component. -/
def framePoint (i : Fin n) (t r s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  lift (X.lateral i t (B i t * r + A i t * s)) (L i t 2 + (A i t * r - B i t * s))

variable {L A B}

/-- **An adapted exterior from frames.** -/
theorem exists_isExteriorAdaptedTo_of_frames (hL : D.IsProjectionOf L)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hAper : ∀ i, Function.Periodic (A i) (2 * Real.pi))
    (hBper : ∀ i, Function.Periodic (B i) (2 * Real.pi))
    (hAB : ∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (hU : ∀ i t₀, ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0, 0),
      X.framePoint L A B i p.1 p.2.1 p.2.2.1 ∈ F → 0 ≤ p.2.1 ∧
        (X.framePoint L A B i p.1 p.2.1 p.2.2.2 ∈ F → p.2.2.1 = p.2.2.2))
    (hE : ∀ i t₀, ∀ ρ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0),
      0 ≤ p.2 → ∃ s, |s| ≤ ρ ∧ X.framePoint L A B i p.1 p.2 s ∈ F) :
    ∃ E, L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E := by
  have hlift : ∀ i t, L i t = lift (D i t) (L i t 2) := fun i t => by
    rw [hL.1 i t]
    exact (liftHomeo.apply_symm_apply (L i t)).symm
  let f : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i p => X.framePoint L A B i p.1 p.2.re p.2.im
  have hfc : ∀ i, Continuous (f i) := fun i => by
    have h1 := hA i
    have h2 := hB i
    have h3 : Continuous fun t => L i t 2 :=
      (PiLp.continuous_apply 2 _ 2).comp (L.contMDiff i).continuous
    have h4 : Continuous fun p : ℝ × ℂ =>
        ((p.1, B i p.1 * p.2.re + A i p.1 * p.2.im) : ℝ × ℝ) := by fun_prop
    have h5 : Continuous fun p : ℝ × ℂ =>
        L i p.1 2 + (A i p.1 * p.2.re - B i p.1 * p.2.im) :=
      (h3.comp continuous_fst).add (by fun_prop)
    have h6 : Continuous fun p : ℝ × ℂ =>
        X.lateral i p.1 (B i p.1 * p.2.re + A i p.1 * p.2.im) :=
      ((X.contDiff_lateral i).continuous).comp h4
    exact liftHomeo.continuous.comp (h6.prodMk h5)
  have hper : ∀ i r w, f i (r + 2 * Real.pi, w) = f i (r, w) := fun i r w => by
    simp only [f, framePoint, hAper i r, hBper i r, L.periodic i r]
    exact congrArg (fun q => lift q _) (X.lateral_periodic i _ r)
  have hloc : ∀ i r, ∃ U ∈ 𝓝 ((r, 0) : ℝ × ℂ), ContinuousOn (f i) U ∧ InjOn (f i) U := by
    intro i r
    obtain ⟨e, he, hev⟩ := X.exists_lateral_chart i r
    have hc : Continuous fun p : ℝ × ℂ => ((p.1, B i p.1 * p.2.re + A i p.1 * p.2.im) : ℝ × ℝ) := by
      have h1 := hA i
      have h2 := hB i
      fun_prop
    refine ⟨_, hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by simpa using he)),
      (hfc i).continuousOn, fun p hp q hq h => ?_⟩
    obtain ⟨h1, h2⟩ := lift_inj.1 h
    rw [← hev (_, _), ← hev (_, _)] at h1
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (e.injOn hp hq h1)
    simp only at e1 e2
    rw [← e1] at h2 e2
    have hd := hAB i p.1
    refine Prod.ext e1 (Complex.ext (mul_left_cancel₀ hd ?_) (mul_left_cancel₀ hd ?_))
    · linear_combination B i p.1 * e2 + A i p.1 * h2
    · linear_combination A i p.1 * e2 - B i p.1 * h2
  have hcore : ∀ i r, f i (r, 0) = L i r := fun i r => by
    simp only [f, framePoint, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, sub_zero,
      X.lateral_zero]
    exact (hlift i r).symm
  have hμex : ∀ i, ∃ μ : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding μ ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ r, μ (Circle.exp r, w) = f i (r, w) := by
    intro i
    obtain ⟨ρ, hρ, μ, hμ, hμf⟩ := exists_tube_of_local (hper i) (hloc i) fun r s h => by
      rw [hcore, hcore] at h
      obtain ⟨-, k, hk⟩ := L.injective h
      exact ⟨-k, by push_cast; linarith⟩
    obtain ⟨h, hh⟩ := exists_unsqueeze hρ
    refine ⟨μ ∘ Prod.map id h, hμ.comp (IsOpenEmbedding.id.prodMap h.isOpenEmbedding), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (half_pos hρ)] with w hw r
    rw [mem_closedBall_zero_iff] at hw
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hμf, hh w hw]
  choose μ hμ hμf using hμex
  have hgex : ∀ i, ∃ g : C(Circle × ℝ, ℝ), (∀ z, g (z, 0) = 0) ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ z, μ i (z, w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g (z, w.re) := by
    intro i
    refine exists_graph_of_sections (hμ i).continuous hF (fun z₀ => ?_) fun z₀ ρ hρ => ?_
    · obtain ⟨t₀, rfl⟩ : ∃ t₀, Circle.exp t₀ = z₀ := ⟨_, Circle.exp_arg z₀⟩
      have hmap : map (fun p : ℝ × ℝ × ℝ × ℝ => (Circle.exp p.1, p.2)) (𝓝 (t₀, 0, 0, 0)) =
          𝓝 (Circle.exp t₀, 0, 0, 0) := by
        rw [nhds_prod_eq, nhds_prod_eq (X := Circle), ← isLocalHomeomorph_circleExp.map_nhds_eq t₀]
        exact (prod_map_map_eq' _ id _ _).symm.trans (by rw [map_id])
      rw [← hmap, eventually_map]
      have hs : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0, 0),
          (∀ r, μ i (Circle.exp r, ⟨p.2.1, p.2.2.1⟩) = f i (r, ⟨p.2.1, p.2.2.1⟩)) ∧
          ∀ r, μ i (Circle.exp r, ⟨p.2.1, p.2.2.2⟩) = f i (r, ⟨p.2.1, p.2.2.2⟩) := by
        have hc1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (⟨p.2.1, p.2.2.1⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_snd.fst.prodMk continuous_snd.snd.fst)
        have hc2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (⟨p.2.1, p.2.2.2⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_snd.fst.prodMk continuous_snd.snd.snd)
        exact ((hc1.tendsto' (t₀, 0, 0, 0) 0 rfl).eventually (hμf i)).and
          ((hc2.tendsto' (t₀, 0, 0, 0) 0 rfl).eventually (hμf i))
      filter_upwards [hU i t₀, hs] with p hp hq
      simp only [hq.1, hq.2]
      exact hp
    · obtain ⟨t₀, rfl⟩ : ∃ t₀, Circle.exp t₀ = z₀ := ⟨_, Circle.exp_arg z₀⟩
      have hmap : map (fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) (𝓝 (t₀, 0)) =
          𝓝 (Circle.exp t₀, 0) := by
        rw [nhds_prod_eq, nhds_prod_eq (X := Circle), ← isLocalHomeomorph_circleExp.map_nhds_eq t₀]
        exact (prod_map_map_eq' _ id _ _).symm.trans (by rw [map_id])
      rw [← hmap, eventually_map]
      obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1 (hμf i)
      filter_upwards [hE i t₀ (min ρ (η / 3)) (lt_min hρ (by linarith)),
        Metric.ball_mem_nhds (t₀, (0 : ℝ)) (show (0 : ℝ) < η / 3 by linarith)] with p hp hb h0
      obtain ⟨s, hs, hm⟩ := hp h0
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hb
      refine ⟨s, hs.trans (min_le_left _ _), ?_⟩
      rw [hsub (y := (⟨p.2, s⟩ : ℂ)) ?_]
      · exact hm
      · rw [dist_zero_right]
        refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
        simp only
        linarith [hs.trans (min_le_right _ _)]
  choose g hg0 hgF using hgex
  refine exists_isExteriorAdaptedTo_of_graph (fun i p => Knot.stereoInv (μ i p))
    (fun i => Knot.isOpenEmbedding_stereoInv.comp (hμ i)) (fun i => ?_) g hg0 fun i => ?_
  · have h0 : ∀ r, μ i (Circle.exp r, 0) = L i r := fun r =>
      ((hμf i).self_of_nhds r).trans (hcore i r)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      exact ⟨t, by simp only [h0, Knot.Link.toSphere_apply]⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(Circle.exp t, 0), rfl, by simp only [h0, Knot.Link.toSphere_apply]⟩
  · simpa only [Knot.stereoInv_injective.mem_set_image] using hgF i

end BoxSystem

end SkeinStructure.StateSurface
