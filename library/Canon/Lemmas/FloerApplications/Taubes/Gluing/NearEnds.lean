/-
The framings of the ends of curves, read on other parametrisations, are near the pieces of the
surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.EndChange
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearPieces
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SectionModel
import Canon.Lemmas.FloerApplications.Taubes.Signs.NormalFrame
import Canon.Lemmas.FloerApplications.Taubes.Signs.Reparametrisation
import Canon.Lemmas.FloerApplications.Taubes.Signs.TurnedBorders

/-!
# The framings of the ends are near the pieces

The framing of an end of a curve, carried far out into the end in another parametrisation, is read
on functions on the curves.  Its functions and points move into the end, and in the coordinate there
they become those of the framing on the cylinder, turned like the frames.

## Main definition

* `FarFloer.Taubes.extendSum e i g`: a function on one of the curves as a function on their union.

## Main results

* `FarFloer.Taubes.exists_isNearVector`: functions on the cylinder in the end.
* `FarFloer.Taubes.SectionModel.formEquiv_toForm_eq`: they are read from the carried functions.
* `FarFloer.Taubes.SectionModel.isNearForm`: values at points.
* `FarFloer.Taubes.SectionModel.exists_isNearEnd`: the framings of the ends.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set Topology
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Curve

variable {M : Type u} {v v' : Parametrisation M} {f : v.Domain ≃ₜ v'.Domain}

/-- **Functions on the cylinder in an end** of another parametrisation. -/
theorem exists_isNearVector [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    [IsManifold 𝓘(ℂ) ω v'.Domain] (h : IsReparametrisation v v' f) {p : v.Domain}
    (hp : p ∈ v.punctures) {s : ℤˣ} {c θ : ℝ}
    (hA : Tendsto (fun z => exp (2 * Real.pi * (endCoordinate v' (f p) s (f z) -
      endCoordinate v p s z))) (𝓝[≠] p) (𝓝 (exp (2 * Real.pi * (c + θ * I)))))
    {F : CylinderField} (hF : IsPeriodicField F) {D : ℝ} (hD : ∀ a b, D < |a| → F a b = 0)
    (k m : ℤ) (τ : ℝ) {R : v.Domain → ℂ} (hR : Tendsto R (𝓝[≠] p) (𝓝 1)) {P : v.Domain → Prop}
    (hP : ∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ R z ∧ P z) {κ : Type*} {l : Filter κ}
    {t x : κ → ℝ} (hx : Tendsto (fun y => (s : ℤ) * x y) l atTop)
    (ht : Tendsto (fun y => t y - x y) l (𝓝 c)) :
    ∃ g : κ → v.Domain → ℂ,
      IsNearVector v p s m l x g (fun a b => exp (-(2 * Real.pi * k * b * I)) * F a (b + (θ + τ))) ∧
      ∀ᶠ y in l, ∀ z ∈ v.interior, let ζ := endCoordinate v' (f p) s (f z)
        (P z ∧ f z ∈ (chartAt ℂ (f p)).source ∧ endTurn v p s k z * endTurn v p s m z * g y z =
          starRingEnd ℂ (R z) * F (ζ.re - t y) (ζ.im + τ)) ∨
        g y z = 0 ∧ (f z ∈ (chartAt ℂ (f p)).source → F (ζ.re - t y) (ζ.im + τ) = 0) := by
  let Z (z : v.Domain) : ℂ := endCoordinate v' (f p) s (f z)
  let ζ (z : v.Domain) : ℂ := endCoordinate v p s z
  have hfp : Tendsto f (𝓝[≠] p) (𝓝[≠] (f p)) := (f.map_punctured_nhds_eq p).le
  have hre := tendsto_of_tendsto_exp continuous_re.continuousAt (fun w => by simp) hA
  have hQ : ∀ᶠ z in 𝓝[≠] p, (ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ R z ∧ P z) ∧
      z ∈ (chartAt ℂ p).source ∧ f z ∈ (chartAt ℂ (f p)).source ∧ z ∈ v.interior ∧
        |(Z z).re - (ζ z).re - c| ≤ 1 := by
    filter_upwards [hP, nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds
      (mem_chart_source ℂ p)), (hfp.mono_right nhdsWithin_le_nhds).eventually
        ((chartAt ℂ (f p)).open_source.mem_nhds (mem_chart_source ℂ (f p))),
      eventually_mem_interior p, hre.eventually (Metric.closedBall_mem_nhds _ one_pos)]
      with z h1 h2 h3 h4 (h5 : dist _ _ ≤ 1)
    rw [Real.dist_eq, sub_re, add_re, ofReal_re,
      re_ofReal_mul, I_re, mul_zero, add_zero] at h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨V, hV, hpV, hVQ⟩ := mem_nhdsWithin.1 hQ
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1
    (hV.mem_nhds hpV)
  let g (y : κ) (z : v.Domain) : ℂ := χ z • ((endTurn v p s k z * endTurn v p s m z)⁻¹ *
    (starRingEnd ℂ (R z) * F ((Z z).re - t y) ((Z z).im + τ)))
  have h0 (y : κ) (z : v.Domain) (hz : g y z ≠ 0) : z ∈ V ∧ |(Z z).re - t y| ≤ D := by
    refine ⟨hχ (subset_tsupport χ fun h => hz ?_), le_of_not_gt fun h => hz ?_⟩
    · simp only [g, h, zero_smul]
    · simp only [g, hD _ _ h, mul_zero, smul_zero]
  have hturn (k : ℤ) : ContDiff ℝ ∞ (fun ζ : ℂ => exp (2 * Real.pi * k * ζ.im * I)) ∧
      ∀ ζ : ℂ, exp (2 * Real.pi * k * (ζ + I).im * I) = exp (2 * Real.pi * k * ζ.im * I) := by
    refine ⟨((contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).mul contDiff_const).cexp,
      fun ζ => exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩⟩
    rw [add_im, I_im]
    push_cast
    ring
  have hs0 : |((s : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have htx : ∀ᶠ y in l, |t y - x y - c| ≤ 1 := by
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ one_pos)] with y (hy : dist _ _ ≤ 1)
    rwa [Real.dist_eq] at hy
  have htt : Tendsto (fun y => (s : ℤ) * t y) l atTop := by
    refine (hx.atTop_add ((ht.const_mul ((s : ℤ) : ℝ)))).congr fun y => ?_
    ring
  refine ⟨g, ⟨.of_forall fun y z hz => ContMDiffAt.contMDiffWithinAt ?_, ⟨D + 2, ?_⟩, ?_⟩, ?_⟩
  · have hzp : z ≠ p := fun e => hz (e ▸ hp)
    by_cases hzχ : z ∈ tsupport χ
    · obtain ⟨⟨h1, -⟩, h2, h3, -⟩ := hVQ ⟨hχ hzχ, hzp⟩
      have h4 := contMDiffAt_comp_endCoordinate (v := v)
        (G := fun ζ => (exp (2 * Real.pi * k * ζ.im * I) * exp (2 * Real.pi * m * ζ.im * I))⁻¹)
        (((hturn k).1.mul (hturn m).1).inv fun _ => mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
        (fun ζ => by rw [(hturn k).2, (hturn m).2]) s h2 hzp
      have h5 := (contMDiffAt_comp_endCoordinate (v := v')
        (G := fun ζ => F (ζ.re - t y) (ζ.im + τ)) (hF.smooth.comp
          ((reCLM.contDiff.sub contDiff_const).prodMk (imCLM.contDiff.add contDiff_const)))
        (fun ζ => by
          rw [add_re, I_re, add_zero, add_im, I_im, add_right_comm]
          exact hF.periodic _ _) s h3
          (f.injective.ne hzp)).comp z (contMDiff_of_holomorphic h.contMDiff z)
      have h6 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => starRingEnd ℂ (R z)) z :=
        conjCLE.contDiff.contMDiff.contMDiffAt.comp z h1
      exact χ.contMDiffAt.smul (contMDiffAt_mul h4 (contMDiffAt_mul h6 h5))
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzχ] with y hy
      simp only [g, hy, Pi.zero_apply, zero_smul]
  · filter_upwards [htx, htt.eventually_gt_atTop D] with y h1 h2 z hz
    obtain ⟨h3, h4⟩ := h0 y z hz
    have hzp : z ≠ p := by
      rintro rfl
      have h5 : Z z = 0 := by simp [Z, endCoordinate]
      rw [h5, zero_re, zero_sub, abs_neg] at h4
      have h6 := le_abs_self ((s : ℤ) * t y)
      rw [abs_mul, hs0, one_mul] at h6
      linarith
    obtain ⟨-, h5, -, h6, h7⟩ := hVQ ⟨h3, hzp⟩
    refine ⟨h6, h5, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [abs_le.1 h1, abs_le.1 h4, abs_le.1 h7]
  · let F₂ (w : ℂ) : ℂ := F w.re w.im
    have hF₂ : Continuous F₂ :=
      hF.smooth.continuous.comp (continuous_re.prodMk continuous_im)
    have hF₂p : Function.Periodic F₂ I := fun w => by
      simp only [F₂, add_re, I_re, add_zero, add_im, I_im]
      exact hF.periodic _ _
    obtain ⟨C, hC, hFC⟩ := exists_norm_le_of_periodic hF₂ hF₂p fun w hw => hD _ w.im hw
    let A (y : κ × v.Domain) : ℂ := Z y.2 - t y.1 + τ * I
    let B (y : κ × v.Domain) : ℂ := ζ y.2 - x y.1 + (θ + τ : ℝ) * I
    have h1 : Tendsto (fun y => exp (2 * Real.pi * (A y - B y))) (l ×ˢ 𝓝[≠] p) (𝓝 1) := by
      have h1 : Continuous fun r : ℝ => exp (-(2 * Real.pi * (r + θ * I))) := by fun_prop
      have h2 := (hA.comp tendsto_snd).mul (((h1.tendsto c).comp ht).comp tendsto_fst)
      rw [← exp_add, add_neg_cancel, exp_zero] at h2
      refine h2.congr fun y => ?_
      simp only [Function.comp_apply, A, B, Z, ζ, ← exp_add]
      push_cast
      ring_nf
    have h2 := tendsto_sub_of_periodic hF₂ hF₂p (fun w hw => hD _ w.im hw) h1
    have h3 : Tendsto (fun y => starRingEnd ℂ (R y.2) * F₂ (A y) - F₂ (B y)) (l ×ˢ 𝓝[≠] p)
        (𝓝 0) := by
      have h4 : Tendsto (fun z => starRingEnd ℂ (R z) - 1) (𝓝[≠] p) (𝓝 0) := by
        have h4 := ((continuous_conj.tendsto 1).comp hR).sub_const 1
        rwa [map_one, sub_self] at h4
      have h5 : Tendsto (fun y => (starRingEnd ℂ (R y.2) - 1) * F₂ (A y)) (l ×ˢ 𝓝[≠] p) (𝓝 0) := by
        have h5 := (h4.norm.mul_const C).comp (tendsto_snd (f := l))
        rw [norm_zero, zero_mul] at h5
        refine squeeze_zero_norm (fun y => ?_) h5
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hFC _) (norm_nonneg _)
      have h6 := h5.add h2
      rw [add_zero] at h6
      exact h6.congr fun y => by ring
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 h3)
    have h4 : ∀ᶠ z in 𝓝[≠] p, χ z = 1 := nhdsWithin_le_nhds χ.eventuallyEq_one
    filter_upwards [h4.prod_inr l] with y hy
    have h4 : endTurn v p s m y.2 * g y.1 y.2 - exp (-(2 * Real.pi * k * (ζ y.2).im * I)) *
        F ((ζ y.2).re - x y.1) ((ζ y.2).im + (θ + τ)) = (endTurn v p s k y.2)⁻¹ *
          (starRingEnd ℂ (R y.2) * F₂ (A y) - F₂ (B y)) := by
      have h5 : exp (-(2 * Real.pi * k * (ζ y.2).im * I)) = (endTurn v p s k y.2)⁻¹ := exp_neg _
      have h6 : F₂ (A y) = F ((Z y.2).re - t y.1) ((Z y.2).im + τ) := by simp [F₂, A]
      have h7 : F₂ (B y) = F ((ζ y.2).re - x y.1) ((ζ y.2).im + (θ + τ)) := by simp [F₂, B]
      have h8 : endTurn v p s m y.2 ≠ 0 := exp_ne_zero _
      have h9 : endTurn v p s k y.2 ≠ 0 := exp_ne_zero _
      simp only [g, hy, one_smul, h5, h6, h7]
      field_simp
    rw [h4, norm_mul, norm_inv, norm_endTurn, inv_one, one_mul]
  · have hfp' : Tendsto f.symm (𝓝[≠] (f p)) (𝓝[≠] p) := by
      have h1 := (f.symm.map_punctured_nhds_eq (f p)).le
      rwa [f.symm_apply_apply] at h1
    obtain ⟨R₀, hR₀⟩ := exists_forall_mem_source (v := v') (p := f p) s (hfp'.eventually
      (hP.and (nhdsWithin_le_nhds χ.eventuallyEq_one)))
    filter_upwards [htt.eventually_gt_atTop (R₀ + D)] with y hy z hz
    have hzp : z ≠ p := fun e => hz (e ▸ hp)
    by_cases hz1 : f z ∈ (chartAt ℂ (f p)).source ∧ F ((Z z).re - t y) ((Z z).im + τ) ≠ 0
    · have h1 : |(Z z).re - t y| ≤ D := le_of_not_gt fun h => hz1.2 (hD _ _ h)
      have h2 : R₀ < (s : ℤ) * (Z z).re := by
        have h2 := neg_abs_le ((s : ℤ) * ((Z z).re - t y))
        rw [abs_mul, hs0, one_mul] at h2
        linarith
      have h3 := hR₀ _ hz1.1 h2
      rw [f.symm_apply_apply] at h3
      refine .inl ⟨h3.1.2, hz1.1, ?_⟩
      have h4 : endTurn v p s m z ≠ 0 := exp_ne_zero _
      have h5 : endTurn v p s k z ≠ 0 := exp_ne_zero _
      simp only [g, h3.2, Pi.one_apply, one_smul]
      exact mul_inv_cancel_left₀ (mul_ne_zero h5 h4) _
    · right
      refine ⟨?_, fun h => not_not.1 fun h' => hz1 ⟨h, h'⟩⟩
      by_contra h1
      obtain ⟨-, -, h2, -⟩ := hVQ ⟨(h0 y z h1).1, hzp⟩
      exact h1 (by simp only [g, not_not.1 fun h' => hz1 ⟨h2, h'⟩, mul_zero, smul_zero])

/-- The differential of the coordinate of an end is complex linear. -/
theorem endCoordinateDeriv_mul [IsManifold 𝓘(ℂ) ω v.Domain] {p z : v.Domain} (s : ℤˣ)
    (hz : z ∈ (chartAt ℂ p).source) (c a : ℂ) :
    endCoordinateDeriv v p s z (c * a) = c * endCoordinateDeriv v p s z a := by
  have h1 : c * a = c.re • a + c.im • (I * a) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  rw [h1, map_add, map_smul, map_smul, endCoordinateDeriv_I_mul s hz, real_smul, real_smul,
    ← mul_assoc, ← add_mul, re_add_im]

end Curve

section Sum

variable {M : Type u} {ι : Type*} {u : ι → Parametrisation M} {n : ℕ} {e : Fin n ≃ ι} {i : Fin n}
  {p : (u (e i)).Domain}

/-- The charts of the union at a puncture. -/
theorem toSum_mem_source {z : (u (e i)).Domain} :
    toSum e u i z ∈ (chartAt ℂ (toSum e u i p)).source ↔ z ∈ (chartAt ℂ p).source :=
  (IsOpenEmbedding.sigmaMk (σ := fun k => (u (e k)).Domain)).injective.mem_set_image

variable (e i) in
open Classical in
/-- A function on one of the curves as a function on the union. -/
def extendSum (g : (u (e i)).Domain → ℂ) : (sumCurve e u).Domain → ℂ :=
  onSum e (Function.update 0 (e i) g)

theorem extendSum_toSum (g : (u (e i)).Domain → ℂ) (z : (u (e i)).Domain) :
    extendSum e i g ⟨i, z⟩ = g z := by
  classical exact congrFun (Function.update_self (β := fun k => (u k).Domain → ℂ) (e i) g 0) z

theorem extendSum_of_ne (g : (u (e i)).Domain → ℂ) {k : Fin n} (hk : k ≠ i) (z : (u (e k)).Domain) :
    extendSum e i g ⟨k, z⟩ = 0 := by
  classical exact congrFun (Function.update_of_ne (β := fun k => (u k).Domain → ℂ)
    (e.injective.ne hk) g 0) z

/-- Functions on one of the curves near an end. -/
theorem IsNearVector.sum {s : ℤˣ} {m : ℤ} {κ : Type*} {l : Filter κ} {x : κ → ℝ}
    {g : κ → (u (e i)).Domain → ℂ} {G : CylinderField}
    (h : IsNearVector (u (e i)) p s m l x g G) :
    IsNearVector (sumCurve e u) ⟨i, p⟩ s m l x (fun y => extendSum e i (g y)) G where
  contMDiffOn := by
    filter_upwards [h.contMDiffOn] with y hy
    refine contMDiffOn_sumCurve.2 fun k => ?_
    by_cases hk : k = i
    · subst hk
      exact hy.congr fun z _ => extendSum_toSum (g y) z
    · exact contMDiffOn_const.congr fun z _ => extendSum_of_ne (g y) hk z
  exists_support := by
    obtain ⟨D, hD⟩ := h.exists_support
    refine ⟨D, ?_⟩
    filter_upwards [hD] with y hy
    rintro ⟨k, z⟩ hz
    by_cases hk : k = i
    · subst hk
      rw [extendSum_toSum] at hz
      obtain ⟨h1, h2, h3⟩ := hy z hz
      exact ⟨toSum_mem_interior.2 h1, toSum_mem_source.2 h2, by rwa [endCoordinate_sumCurve]⟩
    · exact (hz (extendSum_of_ne (g y) hk z)).elim
  tendsto := by
    change Tendsto _ (l ×ˢ 𝓝[≠] toSum e u i p) _
    rw [nhdsNE_toSum, prod_map_right, tendsto_map'_iff]
    refine h.tendsto.congr fun ⟨y, z⟩ => ?_
    have h1 : endCoordinate (sumCurve e u) ⟨i, p⟩ s (toSum e u i z) = _ :=
      endCoordinate_sumCurve i p z s
    refine congrArg₂ (· - ·) (congrArg₂ (· * ·) (endTurn_sumCurve i p z s m).symm
      (extendSum_toSum (g y) z).symm) ?_
    exact (congrArg (fun ζ : ℂ => G (ζ.re - x y) ζ.im) h1).symm

end Sum

section Model

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u u' : ι → Parametrisation M} {n : ℕ}

/-- The frame of a section of the contact planes as a complex line. -/
theorem frameMap_eq_complexLine {ψ : (x : M) → TangentSpace (𝓡 3) x} {y : M}
    (hψ : α y (fun _ => ψ y) = 0) (c : ℂ) : frameMap J ψ y c = complexLine α J y (0, ψ y) c := by
  have h : complexStructure α J y (0, ψ y) = (0, J y (ψ y)) := by
    refine Prod.ext (neg_eq_zero.2 ((contactCovector_apply y _).trans hψ)) ?_
    exact (congrArg (· + J y (ψ y)) (zero_smul ℝ (reebVector α y))).trans (zero_add _)
  rw [complexLine_apply, h]
  rfl

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hu : ∀ k, (u k).IsCurve α J) (hu' : ∀ k, (u' k).IsCurve α J)
  {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain} (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k))
  {d : OrientationData α J} {lab : EndLabels u} {lab' : EndLabels u'} {e : Fin n ≃ ι}
  (S : SectionModel d lab e) {i : Fin n} {p : (u (e i)).Domain}
include hα hJ hu hu'

/-- Functions in an end carried to the forms of type `(0,1)` of another parametrisation. -/
theorem SectionModel.formEquiv_toForm_eq {s : ℤˣ} {C : Set M}
    (hs : lab'.sign (e i) (φ (e i) p) = s) (ho : lab'.orbit (e i) (φ (e i) p) = C)
    (hC : ∀ x, α x (fun _ => d.frame C x) = 0) {k m : ℤ} {R : (u (e i)).Domain → ℂ}
    {F : CylinderField} {T : ℝ} {g : (u (e i)).Domain → ℂ}
    (hg : extendSum e i g ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign))
    (h : ∀ z ∈ (u (e i)).interior,
      let ζ := endCoordinate (u' (e i)) (φ (e i) p) s (φ (e i) z)
      (((∀ a, endCoordinateDeriv (u' (e i)) (φ (e i) p) s (φ (e i) z)
            ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ (e i)) z) a) =
              R z * endCoordinateDeriv (u (e i)) p s z a) ∧ z ∈ (chartAt ℂ p).source ∧
          endCoordinateDeriv (u (e i)) p s z (S.field ⟨i, z⟩) = endTurn (u (e i)) p s m z ∧
          S.frame (e i) z = complexLine α J ((u (e i)).map z).2 (normalPart α J (u (e i)) z
            (0, d.frame C ((u (e i)).map z).2)) (endTurn (u (e i)) p s k z)) ∧
        φ (e i) z ∈ (chartAt ℂ (φ (e i) p)).source ∧
          endTurn (u (e i)) p s k z * endTurn (u (e i)) p s m z * g z =
            starRingEnd ℂ (R z) * F (ζ.re - T) (ζ.im + lab'.turn (e i) (φ (e i) p))) ∨
      g z = 0 ∧ (φ (e i) z ∈ (chartAt ℂ (φ (e i) p)).source →
        F (ζ.re - T) (ζ.im + lab'.turn (e i) (φ (e i) p)) = 0)) :
    formEquiv hφ (S.toForm (extendSum e i g)) = lab'.carryTarget d ⟨e i, φ (e i) p⟩ T F := by
  classical
  subst hs ho
  rw [← LinearEquiv.eq_symm_apply]
  have hT := S.isIdentification.bijOn'.mapsTo hg
  funext k' z
  obtain ⟨i', rfl⟩ := e.surjective k'
  have hz0 : z ∈ (u (e i')).punctures → φ (e i') z ∉ (u' (e i')).interior := fun hz h =>
    h (((hφ (e i')).mem_punctures_iff z).2 hz)
  -- the carried form on the other curves
  have hne (hi : i' ≠ i) : lab'.carryTarget d ⟨e i, φ (e i) p⟩ T F (e i') = 0 :=
    Function.update_of_ne (e.injective.ne hi) _ _
  set s := lab'.sign (e i) (φ (e i) p)
  set C := lab'.orbit (e i) (φ (e i) p)
  have hself (w : (u' (e i)).Domain) (a : ℂ) : lab'.carryTarget d ⟨e i, φ (e i) p⟩ T F (e i) w a =
      if w ∈ (u' (e i)).interior ∧ w ∈ (chartAt ℂ (φ (e i) p)).source then
        normalPart α J (u' (e i)) w (frameMap J (d.frame C) ((u' (e i)).map w).2
          (F ((endCoordinate (u' (e i)) (φ (e i) p) s w).re - T)
            ((endCoordinate (u' (e i)) (φ (e i) p) s w).im + lab'.turn (e i) (φ (e i) p)) *
              starRingEnd ℂ (endCoordinateDeriv (u' (e i)) (φ (e i) p) s w a))) else 0 := by
    simp only [EndLabels.carryTarget, Function.update_self]
    split_ifs <;> rfl
  -- the form of a function
  have hform (hz : z ∈ (u (e i')).interior) (a : ℂ) : S.toForm (extendSum e i g) (e i') z a =
      complexLine α J ((u (e i')).map z).2 (S.frame (e i') z)
        (starRingEnd ℂ (a / S.field ⟨i', z⟩) * extendSum e i g ⟨i', z⟩) := by
    have hX : S.field ⟨i', z⟩ ≠ 0 := S.isSurfaceField.ne_zero ⟨i', z⟩ (toSum_mem_interior.2 hz)
    have h1 := apply_mul_eq_complexLine (fun h => ((hT (e i')).2.2.1 z hz h).2)
      (a / S.field ⟨i', z⟩) (S.field ⟨i', z⟩)
    rwa [div_mul_cancel₀ _ hX, S.toForm_apply _ _ _ hz, complexLine_complexLine hα hJ] at h1
  refine ContinuousLinearMap.ext fun a => ?_
  change S.toForm (extendSum e i g) (e i') z a = lab'.carryTarget d ⟨e i, φ (e i) p⟩ T F (e i')
    (φ (e i') z) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ (e i')) z) a)
  by_cases hz : z ∈ (u (e i')).punctures
  · refine (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => L a) ((hT (e i')).1 z hz)).trans ?_
    by_cases hi : i' = i
    · subst hi
      rw [hself, if_neg fun h => hz0 hz h.1]
      rfl
    · rw [hne hi]
      rfl
  rw [hform hz]
  by_cases hi : i' = i
  swap
  · rw [hne hi, extendSum_of_ne g hi, mul_zero, map_zero]
    rfl
  subst hi
  rw [hself, extendSum_toSum]
  rcases h z hz with ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ | ⟨h1, h2⟩
  · have := (hu (e i')).2.2.2.1
    have hw : φ (e i') z ∈ (u' (e i')).interior := ((hφ (e i')).apply_mem_interior_iff z).2 hz
    have h7 := normalPart_comp_symm hα hJ (hφ (e i')) (hu _) (hu' _) hw
    rw [(φ (e i')).symm_apply_apply] at h7
    have h8 : endCoordinateDeriv (u (e i')) p s z a =
        a / S.field ⟨i', z⟩ * endTurn (u (e i')) p s m z := by
      rw [← h3, ← endCoordinateDeriv_mul s h2, div_mul_cancel₀]
      exact S.isSurfaceField.ne_zero ⟨i', z⟩ (toSum_mem_interior.2 hz)
    have h9 : endTurn (u (e i')) p s m z * starRingEnd ℂ (endTurn (u (e i')) p s m z) = 1 := by
      rw [mul_conj', norm_endTurn, ofReal_one, one_pow]
    rw [if_pos ⟨hw, h5⟩, h1, h7, (hφ (e i')).map_eq z hz, frameMap_eq_complexLine (hC _),
      normalPart_complexLine hα hJ ((hu (e i')).2.2.2.2.2.1 z hz), h4,
      complexLine_complexLine hα hJ, h8]
    congr 1
    rw [map_mul, map_mul]
    generalize starRingEnd ℂ (a / S.field ⟨i', z⟩) = b
    linear_combination b * starRingEnd ℂ (endTurn (u (e i')) p s m z) * h6 -
      b * g z * endTurn (u (e i')) p s k z * h9
  · rw [h1, mul_zero, map_zero]
    split_ifs with h3
    · rw [h2 h3.2, zero_mul, map_zero, map_zero]
    · rfl

include hn hφ

omit hu' in
/-- **Values at points of an end**, read in another parametrisation. -/
theorem SectionModel.isNearForm [CompactSpace M] [T2Space M] (h : lab.IsLabelling d)
    (hp : p ∈ (u (e i)).punctures) (hs : lab'.sign (e i) (φ (e i) p) = lab.sign (e i) p)
    (ho : lab'.orbit (e i) (φ (e i) p) = lab.orbit (e i) p) {c θ : ℝ}
    (hA : Tendsto (fun z => exp (2 * Real.pi * (endCoordinate (u' (e i)) (φ (e i) p)
        (lab.sign (e i) p) (φ (e i) z) - endCoordinate (u (e i)) p (lab.sign (e i) p) z))) (𝓝[≠] p)
      (𝓝 (exp (2 * Real.pi * (c + (θ - lab'.turn (e i) (φ (e i) p) : ℝ) * I))))) {κ : Type*}
    {l : Filter κ} {t x : κ → ℝ} (hx : Tendsto (fun y => (lab.sign (e i) p : ℤ) * x y) l atTop)
    (ht : Tendsto (fun y => t y - x y) l (𝓝 c)) (a b : ℝ) (w : ℂ →L[ℝ] ℝ) :
    IsNearForm (sumCurve e u) ⟨i, p⟩ (lab.sign (e i) p) l x (fun y ψ => w (lab'.readSection d
        ⟨e i, φ (e i) p⟩ (t y) (sectionEquiv φ (S.toSection ψ)) a b))
      fun f => w ((turnField (S.turns (e i) p) θ).symm f a b) := by
  have : T2Space (u (e i)).Domain := (hu (e i)).2.1
  have hC := (h (e i) p hp).1
  obtain ⟨hψ, hψα, hψ1⟩ := d.isFrame _ hC.mem_reebOrbits
  set s := lab.sign (e i) p
  set C := lab.orbit (e i) p
  set τ := lab'.turn (e i) (φ (e i) p) with hτ
  let z' (y : κ) : (u' (e i)).Domain :=
    endMap (u' (e i)) (φ (e i) p) s ((a + t y : ℝ) + (b - τ : ℝ) * I)
  let z (y : κ) : (u (e i)).Domain := (φ (e i)).symm (z' y)
  have hread (y : κ) (η : SectionAlong u') : lab'.readSection d ⟨e i, φ (e i) p⟩ (t y) η a b =
      quotientMap α J ((u' (e i)).map (z' y)).2 (0, d.frame C ((u' (e i)).map (z' y)).2)
        (η (e i) (z' y)) := by
    have h1 : (u' (e i)).endPoint (φ (e i) p) (lab'.sign (e i) (φ (e i) p))
        (Real.exp (-((lab'.sign (e i) (φ (e i) p) : ℤ) : ℝ) * (2 * Real.pi) * (a + t y)),
          b - τ) = z' y := by
      rw [hs]
      refine congrArg ((u' (e i)).endPoint (φ (e i) p) s) (Prod.ext (congrArg Real.exp ?_) ?_)
      · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
        ring
      · simp
    refine Eq.trans ?_ (frameCoordinate_eq_quotientMap hα hJ (hψα _) _)
    simp only [EndLabels.readSection]
    rw [h1, ho]
  obtain ⟨hz, hz'⟩ := tendsto_endCoordinate_symm hA hx ht a (b - τ) (z := z) fun y => rfl
  rw [sub_sub_sub_cancel_right] at hz'
  refine ⟨fun y => ⟨i, z y⟩, fun y => w.comp ((quotientMap α J ((u' (e i)).map (z' y)).2
    (0, d.frame C ((u' (e i)).map (z' y)).2)).comp
      (complexLine α J ((u (e i)).map (z y)).2 (S.frame (e i) (z y)))), a, b - θ,
    w.comp (exp (2 * Real.pi * S.turns (e i) p * (b - θ : ℝ) * I) • ContinuousLinearMap.id ℝ ℂ),
    fun y => funext fun ψ => ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg w (hread y _)).trans
      (congrArg (fun x => w (quotientMap α J _ _ x)) (S.toSection_apply ψ i (z y)))
  · funext f
    refine congrArg w ?_
    change exp (2 * Real.pi * S.turns (e i) p * (b - θ) * I) * f a (b - θ) =
      exp (2 * Real.pi * S.turns (e i) p * (b - θ : ℝ) * I) * f a (b - θ)
    rw [ofReal_sub]
  · filter_upwards [hz.eventually (eventually_mem_interior p), (hz.mono_right
      nhdsWithin_le_nhds).eventually ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with y h1 h2
    exact ⟨toSum_mem_interior.2 h1, toSum_mem_source.2 h2⟩
  · have h1 : Tendsto (fun y => endTurn (u (e i)) p s (S.turns (e i) p) (z y)) l
        (𝓝 (exp (2 * Real.pi * S.turns (e i) p * (b - θ : ℝ) * I))) := by
      have h1 := tendsto_of_tendsto_exp
        (F := fun ζ => exp (2 * Real.pi * S.turns (e i) p * ζ.im * I)) (by fun_prop)
        (fun ζ => exp_eq_exp_iff_exists_int.2 ⟨S.turns (e i) p, by
          rw [add_im, I_im]
          push_cast
          ring⟩) hz'
      simp only [sub_im, ofReal_im, sub_zero, add_im, im_ofReal_mul, I_im, mul_one, zero_add] at h1
      exact h1
    have h2 := (tendsto_frameCoordinate_normalPart hα hn hJ (hu (e i)) hψ hψα hC
      (fun y hy h0 => zero_ne_one ((ContinuousAlternatingMap.map_coord_zero _ 0 h0).symm.trans
        (hψ1 y hy))) 1).comp hz
    have h3 : Continuous fun c : ℂ => w.comp (c • ContinuousLinearMap.id ℝ ℂ) := by fun_prop
    have h4 := (h3.tendsto _).comp (h2.mul h1)
    rw [one_mul] at h4
    refine h4.congr' ?_
    filter_upwards [hz.eventually (S.frame_eq (e i) p hp),
      hz.eventually (eventually_mem_interior p)] with y h5 h6
    have h7 : (u' (e i)).map (z' y) = (u (e i)).map (z y) := by
      rw [← (hφ (e i)).map_eq _ h6, (φ (e i)).apply_symm_apply]
    refine congrArg w.comp (ContinuousLinearMap.ext fun c => ?_)
    change frameCoordinate α J (d.frame C) ((u (e i)).map (z y)).2
      (complexLine α J ((u (e i)).map (z y)).2 (normalPart α J (u (e i)) (z y)
        (0, d.frame C ((u (e i)).map (z y)).2)) 1).2 *
        endTurn (u (e i)) p s (S.turns (e i) p) (z y) * c =
      quotientMap α J ((u' (e i)).map (z' y)).2 (0, d.frame C ((u' (e i)).map (z' y)).2)
        (complexLine α J ((u (e i)).map (z y)).2 (S.frame (e i) (z y)) c)
    rw [h7, h5, complexLine_complexLine hα hJ, quotientMap_complexLine hα hJ,
      frameCoordinate_eq_quotientMap hα hJ (hψα _), quotientMap_complexLine hα hJ, one_mul]
    exact (mul_comm _ c).trans ((congrArg (c * ·) (mul_comm _ _)).trans (mul_assoc c _ _).symm)
  · refine hz'.congr fun y => ?_
    exact congrArg (fun ζ : ℂ => exp (2 * Real.pi * (ζ - x y)))
      (endCoordinate_sumCurve i p (z y) s).symm

/-- **The framings of the ends**, read in another parametrisation, are near the pieces. -/
theorem SectionModel.exists_isNearEnd [CompactSpace M] [T2Space M] (h : lab.IsLabelling d)
    (hp : p ∈ (u (e i)).punctures) (hm : IsEndCover α (lab.orbit (e i) p) (lab.cover (e i) p))
    (hs : lab'.sign (e i) (φ (e i) p) = lab.sign (e i) p)
    (ho : lab'.orbit (e i) (φ (e i) p) = lab.orbit (e i) p)
    (hc : lab'.cover (e i) (φ (e i) p) = lab.cover (e i) p) {c : ℝ} {j : ℤ}
    (hA : Tendsto (fun z => exp (2 * Real.pi * (endCoordinate (u' (e i)) (φ (e i) p)
        (lab.sign (e i) p) (φ (e i) z) - endCoordinate (u (e i)) p (lab.sign (e i) p) z))) (𝓝[≠] p)
      (𝓝 (exp (2 * Real.pi * (c + (lab.turn (e i) p - lab'.turn (e i) (φ (e i) p) +
        j / lab.cover (e i) p) * I))))) {κ : Type*} {l : Filter κ} {t x : κ → ℝ}
    (hx : Tendsto (fun y => (lab.sign (e i) p : ℤ) * x y) l atTop)
    (ht : Tendsto (fun y => t y - x y) l (𝓝 c)) :
    ∃ f : κ → Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ),
      (∀ᶠ y in l, IsReading ((sectionEquiv φ).toLinearMap ∘ₗ S.toSection)
        ((formEquiv hφ).toLinearMap ∘ₗ S.toForm) (f y)
        (lab'.endBorder d ⟨e i, φ (e i) p⟩ (t y))) ∧
      IsNearEnd (sumCurve e u) ⟨i, p⟩ (lab.sign (e i) p) (S.fieldTurns ⟨i, p⟩) l x f
        (turnBorder (S.turns (e i) p) (lab.turn (e i) p + j / lab.cover (e i) p)
          (d.framing (lab.orbit (e i) p) (lab.cover (e i) p))) := by
  have hT (k) : T2Space (u k).Domain := (hu k).2.1
  have hM (k) : IsManifold 𝓘(ℂ) ω (u k).Domain := (hu k).2.2.2.1
  have hM' : IsManifold 𝓘(ℂ) ω (u' (e i)).Domain := (hu' (e i)).2.2.2.1
  have hTs : T2Space (sumCurve e u).Domain := inferInstanceAs (T2Space (Σ k, (u (e k)).Domain))
  have hO := (h (e i) p hp).1.mem_reebOrbits
  obtain ⟨Φ, hΦ, -⟩ := id hn
  obtain ⟨γ, -, -, hγ⟩ := d.isReebOrbit _ hO
  obtain ⟨⟨hψ, hQ, -⟩, -, hD⟩ := d.isFraming _ hO _ hm Φ hΦ (γ 0) hγ
  choose D hD using hD
  have hA' : Tendsto (fun z => exp (2 * Real.pi * (endCoordinate (u' (e i)) (φ (e i) p)
        (lab.sign (e i) p) (φ (e i) z) - endCoordinate (u (e i)) p (lab.sign (e i) p) z))) (𝓝[≠] p)
      (𝓝 (exp (2 * Real.pi * (c + (lab.turn (e i) p + j / lab.cover (e i) p -
        lab'.turn (e i) (φ (e i) p) : ℝ) * I)))) := by
    convert hA using 6
    push_cast
    ring
  obtain ⟨R, hR, hR'⟩ := exists_endCoordinateDeriv_comp (hφ (e i)) p (lab.sign (e i) p)
  have hP : ∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ R z ∧
      (∀ a, endCoordinateDeriv (u' (e i)) (φ (e i) p) (lab.sign (e i) p) (φ (e i) z)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ (e i)) z) a) =
          R z * endCoordinateDeriv (u (e i)) p (lab.sign (e i) p) z a) ∧
      z ∈ (chartAt ℂ p).source ∧
      endCoordinateDeriv (u (e i)) p (lab.sign (e i) p) z (S.field ⟨i, z⟩) =
        endTurn (u (e i)) p (lab.sign (e i) p) (S.fieldTurns ⟨i, p⟩) z ∧
      S.frame (e i) z = complexLine α J ((u (e i)).map z).2 (normalPart α J (u (e i)) z
        (0, d.frame (lab.orbit (e i) p) ((u (e i)).map z).2))
          (endTurn (u (e i)) p (lab.sign (e i) p) (S.turns (e i) p) z) := by
    have h1 := S.isSurfaceField.eventually_eq ⟨i, p⟩ (toSum_mem_punctures.2 hp)
    change ∀ᶠ z in 𝓝[≠] toSum e u i p, _ at h1
    rw [nhdsNE_toSum, eventually_map] at h1
    filter_upwards [hR', h1, S.frame_eq (e i) p hp, nhdsWithin_le_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z h2 h3 h4 h5
    exact ⟨h2.1, h2.2, h5, (congrArg (fun L : ℂ →L[ℝ] ℂ => L (S.field ⟨i, z⟩))
      (endCoordinateDeriv_sumCurve i p z _)).symm.trans (h3.trans (endTurn_sumCurve i p z _ _)), h4⟩
  have key (q) := exists_isNearVector (hφ (e i)) hp hA' (isPeriodicField_of_mem (hψ q)) (hD q)
    (S.turns (e i) p) (S.fieldTurns ⟨i, p⟩) (lab'.turn (e i) (φ (e i) p)) hR hP hx ht
  choose g hg hg' using key
  refine ⟨fun y => ⟨_, _, fun q => extendSum e i (g q y), fun f =>
    (d.framing (lab.orbit (e i) p) (lab.cover (e i) p)).Q (lab'.readSection d ⟨e i, φ (e i) p⟩ (t y)
      (sectionEquiv φ (S.toSection f))), (d.framing (lab.orbit (e i) p) (lab.cover (e i) p)).M⟩, ?_,
    fun y q => extendSum e i (g q y), _, .of_forall fun _ => rfl, fun q => ?_, fun r => ?_⟩
  · have h1 (q) := ((hg q).sum.eventually_mem hx).and (hg' q)
    filter_upwards [eventually_all.2 h1] with y hy
    refine ⟨fun η => (d.framing (lab.orbit (e i) p) (lab.cover (e i) p)).Q
      (lab'.readSection d ⟨e i, φ (e i) p⟩ (t y) η), ?_, fun _ => rfl⟩
    have h2 (q) := S.formEquiv_toForm_eq hα hJ hu hu' hφ hs ho (d.isFrame _ hO).2.1
      (mem_decayingSpace_of_mem_surfaceTests (δ := 0) (hy q).1).1 (hy q).2
    refine Eq.trans ?_ (congrArg (fun ψ => (⟨_, _, ψ, _, _⟩ : Border _ _)) (funext h2)).symm
    dsimp only [EndLabels.endBorder]
    rw [ho, hc]
    rfl
  · have h1 := (hg q).sum (e := e)
    rw [sub_add_cancel] at h1
    exact h1
  · obtain ⟨a, b, w, hw⟩ := hQ r
    exact (congrArg₂ (IsNearForm (sumCurve e u) ⟨i, p⟩ (lab.sign (e i) p) l x)
      (funext₂ fun y f => congrFun hw _) (funext fun f => congrFun hw _)).mpr
        (S.isNearForm hα hn hJ hu hφ h hp hs ho hA' hx ht a b w)

end Model

end FarFloer.Taubes
