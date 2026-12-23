/-
The pieces that exhaust the non-constant holomorphic disks.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pieces of the moduli spaces

With the target embedded in a normed space by a map `e`, the piece of level `K` consists of the
disks whose strip form has gradient and distance to the values at the two ends at most
`K e^{-|t| / K}` and a value at distance at least `1 / K` from the first end.  Every non-constant
disk that is smooth up to the boundary and converges exponentially at its ends is in a piece, and
the pieces grow with the level.  Compactness of the moduli spaces restricted to a piece is what
makes the regular structures for that piece an open set.

## Main definitions and results

* `FloerAnalysis.IsPieceDisk e x y K u`: the disk `u` lies in the piece of level `K`.
* `FloerAnalysis.exists_isPieceDisk`: every non-constant disk is in a piece.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The disk `u` lies in the piece of level `K`: its strip form, measured by `e`, has gradient at
most `K e^{-|t| / K}`, distance to `x` for `t ≤ 0` and to `y` for `0 ≤ t` at most the same, and it
has a value at distance at least `1 / K` from `x`. -/
structure IsPieceDisk (e : X → W) (x y : X) (K : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) : Prop where
  norm_fderiv_le : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ K * Real.exp (-|z.2| / K)
  dist_left_le : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (0 : ℝ),
    dist (e (stripForm u z)) (e x) ≤ K * Real.exp (z.2 / K)
  dist_right_le : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ),
    dist (e (stripForm u z)) (e y) ≤ K * Real.exp (-z.2 / K)
  exists_far : ∃ w, 1 / K ≤ dist (e (u w)) (e x)

/-- A bound `C e^{-δ a}` for `R ≤ a` and a bound `M` for `a ≤ R` give the bound `K e^{-a / K}`
for large `K`. -/
theorem le_mul_exp_of_end {C δ M R K a v : ℝ}
    (hδ : 0 < δ) (hK₁ : 1 ≤ K) (hKδ : 1 / δ ≤ K) (hKR : R ≤ K) (hKC : C ≤ K)
    (hKM : Real.exp 1 * M ≤ K) (h1 : R ≤ a → 0 ≤ a → v ≤ C * Real.exp (-δ * a))
    (h2 : a < R ∨ a < 0 → v ≤ M) : v ≤ K * Real.exp (-a / K) := by
  have hK : 0 < K := by linarith
  by_cases ha : R ≤ a ∧ 0 ≤ a
  · refine (h1 ha.1 ha.2).trans (mul_le_mul hKC (Real.exp_le_exp.2 ?_) (by positivity) hK.le)
    have : 1 ≤ δ * K := by rwa [div_le_iff₀ hδ, mul_comm] at hKδ
    rw [le_div_iff₀ hK]
    nlinarith [ha.2, mul_nonneg ha.2 (sub_nonneg.2 this)]
  · have ha' : a < R ∨ a < 0 := by
      rw [not_and_or, not_le, not_le] at ha
      exact ha
    refine (h2 ha').trans ?_
    have hle : Real.exp (-1) ≤ Real.exp (-a / K) := by
      refine Real.exp_le_exp.2 ?_
      rw [le_div_iff₀ hK]
      rcases ha' with h | h <;> linarith
    calc M = Real.exp 1 * M * Real.exp (-1) := by
          rw [mul_right_comm, ← Real.exp_add]; simp
      _ ≤ K * Real.exp (-a / K) :=
          mul_le_mul hKM hle (Real.exp_pos _).le hK.le

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The pieces grow with the level. -/
theorem IsPieceDisk.mono {e : X → W} {x y : X} {K K' : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    (h : IsPieceDisk e x y K u) (hK : 0 < K) (hKK' : K ≤ K') : IsPieceDisk e x y K' u := by
  have hK' : 0 < K' := hK.trans_le hKK'
  have hfar : ∀ a : ℝ, 0 ≤ a → Real.exp (-a / K) ≤ Real.exp (-a / K') := fun a ha => by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ hK hK']
    nlinarith
  refine ⟨fun z hz => (h.norm_fderiv_le z hz).trans
    (mul_le_mul hKK' (hfar _ (abs_nonneg _)) (Real.exp_pos _).le hK'.le), fun z hz => ?_,
    fun z hz => ?_, ?_⟩
  · refine (h.dist_left_le z hz).trans (mul_le_mul hKK' ?_ (Real.exp_pos _).le hK'.le)
    simpa using hfar (-z.2) (neg_nonneg.2 hz.2)
  · exact (h.dist_right_le z hz).trans
      (mul_le_mul hKK' (hfar _ hz.2) (Real.exp_pos _).le hK'.le)
  · obtain ⟨w, hw⟩ := h.exists_far
    exact ⟨w, (one_div_le_one_div_of_le hK hKK').trans hw⟩

/-- Near the end a map that converges exponentially has, measured by a smooth `e`, exponentially
small gradient and distance to its limit. -/
theorem exists_end_bound {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {f : ℝ × ℝ → X}
    {y : X} (hf : ConvergesExponentially 𝓘(ℝ, E) f y) :
    ∃ δ > 0, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (f z)) (e y) ≤ C * Real.exp (-δ * z.2) ∧
      ‖fderivWithin ℝ (e ∘ f) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C * Real.exp (-δ * z.2) := by
  obtain ⟨δ, hδ, R, hmaps, hsm, hbd⟩ := hf
  set φ := extChartAt 𝓘(ℝ, E) y with hφ
  obtain ⟨C₀, hC₀⟩ := hbd 0
  obtain ⟨C₁, hC₁⟩ := hbd 1
  set g : E → W := e ∘ φ.symm with hg
  have hgs : ContDiffOn ℝ ∞ g φ.target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y)).contDiffOn
  have ht : φ.target ∈ 𝓝 (φ y) := extChartAt_target_mem_nhds y
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ᶠ a in 𝓝 (φ y), ‖fderiv ℝ g a‖ ≤ L := by
    refine ⟨‖fderiv ℝ g (φ y)‖ + 1, ?_⟩
    have hc : ContinuousAt (fderiv ℝ g) (φ y) :=
      (hgs.contDiffAt ht).continuousAt_fderiv (by simp)
    exact hc.norm.eventually (Iic_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hL.and (ht : ∀ᶠ a in 𝓝 (φ y), a ∈ φ.target))
  have hlim : Tendsto (fun a : ℝ => C₀ * Real.exp (-δ * a)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C₀
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hball _ (mem_ball_self hε)).1
  refine ⟨δ, hδ, max (L * max C₀ 0) (L * max C₁ 0), max (max R' (R + 1)) 0,
    le_max_of_le_left (mul_nonneg hL0 (le_max_right _ _)), le_max_right _ _, fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := hz
  have hzR : R < z.2 := by
    have := (le_max_left (max R' (R + 1)) 0).trans hz2
    linarith [le_max_right R' (R + 1)]
  have hzR' : R' ≤ z.2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hz2
  have hmem : z ∈ halfStrip R := ⟨hz1, hzR.le⟩
  have hd0 : ‖φ (f z) - φ y‖ ≤ C₀ * Real.exp (-δ * z.2) := by simpa using hC₀ z hmem
  have hin : φ (f z) ∈ ball (φ y) ε := mem_ball_iff_norm.2 (hd0.trans_lt (hR' _ hzR'))
  have hdiff : ∀ a ∈ ball (φ y) ε, DifferentiableAt ℝ g a := fun a ha =>
    (hgs.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds ha)
      fun b hb => (hball b hb).2)).differentiableAt (by simp)
  have hey : g (φ y) = e y := by simp [hg, hφ]
  have hez : g (φ (f z)) = e (f z) := by
    simp only [hg, Function.comp_apply, hφ, (extChartAt 𝓘(ℝ, E) y).left_inv (hmaps hmem)]
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, ← hey, ← hez]
    calc ‖g (φ (f z)) - g (φ y)‖ ≤ L * ‖φ (f z) - φ y‖ :=
          (convex_ball (φ y) ε).norm_image_sub_le_of_norm_fderiv_le hdiff
            (fun a ha => (hball a ha).1) (mem_ball_self hε) hin
      _ ≤ L * (max C₀ 0 * Real.exp (-δ * z.2)) := by
          gcongr
          exact hd0.trans (by gcongr; exact le_max_left _ _)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_left _ _
  · have hsets : (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =ᶠ[𝓝 z] halfStrip R := by
      filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds hzR)] with p hp
      exact propext ⟨fun h => ⟨h.1, le_of_lt hp⟩, fun h => ⟨h.1, trivial⟩⟩
    rw [fderivWithin_congr_set hsets]
    have heq : fderivWithin ℝ (e ∘ f) (halfStrip R) z =
        fderivWithin ℝ (g ∘ fun p => φ (f p)) (halfStrip R) z := by
      refine fderivWithin_congr (fun p hp => ?_) hez.symm
      simp only [hg, Function.comp_apply, hφ, (extChartAt 𝓘(ℝ, E) y).left_inv (hmaps hp)]
    have hu : UniqueDiffWithinAt ℝ (halfStrip R) z :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici R)) z hmem
    have hc : DifferentiableWithinAt ℝ (fun p => φ (f p)) (halfStrip R) z :=
      (hsm z hmem).differentiableWithinAt (by simp)
    rw [heq, fderiv_comp_fderivWithin z (hdiff _ hin) hc hu]
    have hd1 : ‖fderivWithin ℝ (fun p => φ (f p)) (halfStrip R) z‖ ≤
        C₁ * Real.exp (-δ * z.2) := by
      have h := hC₁ z hmem
      rwa [norm_iteratedFDerivWithin_one _ hu, fderivWithin_sub_const] at h
    calc ‖(fderiv ℝ g (φ (f z))).comp (fderivWithin ℝ (fun p => φ (f p)) (halfStrip R) z)‖
        ≤ L * (max C₁ 0 * Real.exp (-δ * z.2)) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hball _ hin).1
            (hd1.trans (by gcongr; exact le_max_left _ _)) (norm_nonneg _) hL0)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- **Every non-constant disk is in a piece.** -/
theorem exists_isPieceDisk {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hinj : Function.Injective e) {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hends : HasExponentialEnds 𝓘(ℝ, E) u x y) (hne : ∃ w, u w ≠ x) :
    ∃ K > 0, IsPieceDisk e x y K u := by
  obtain ⟨δy, hδy, Cy, Ry, hCy, hRy, hy⟩ := exists_end_bound he hends.2
  obtain ⟨δx, hδx, Cx, Rx, hCx, hRx, hx⟩ := exists_end_bound he hends.1
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hes : ContDiffOn ℝ ∞ (e ∘ stripForm u) S := (he.comp_contMDiffOn hsm).contDiffOn
  set R := max Rx Ry
  have hR0 : 0 ≤ R := hRx.trans (le_max_left _ _)
  have hS' : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
    ((hes.continuousOn_fderivWithin hS' (by simp)).mono (prod_mono_right (subset_univ _)))
  have hbd : Bornology.IsBounded (range fun w => e (u w)) :=
    (isCompact_range (he.continuous.comp u.continuous)).isBounded
  obtain ⟨B, hB⟩ := (hbd.insert (e x)).insert (e y) |>.subset_closedBall (e x)
  have hval : ∀ z, e (stripForm u z) ∈ range fun w => e (u w) := fun z => by
    unfold stripForm HeegaardFloer.diskExtension
    split_ifs with h
    · exact ⟨⟨_, h⟩, rfl⟩
    · exact ⟨_, rfl⟩
  have hdx : ∀ z, dist (e (stripForm u z)) (e x) ≤ B := fun z =>
    mem_closedBall.1 (hB (mem_insert_of_mem _ (mem_insert_of_mem _ (hval z))))
  have hdy : ∀ z, dist (e (stripForm u z)) (e y) ≤ B + B := fun z =>
    (dist_triangle_right _ _ (e x)).trans
      (add_le_add (hdx z) (mem_closedBall.1 (hB (mem_insert _ _))))
  obtain ⟨w, hw⟩ := hne
  have hw' : 0 < dist (e (u w)) (e x) := dist_pos.2 (hinj.ne hw)
  set M := max (max M₁ (B + B)) (max B 0)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ 1 / δx ≤ K ∧ 1 / δy ≤ K ∧ R ≤ K ∧ Cx ≤ K ∧ Cy ≤ K ∧
      Real.exp 1 * M ≤ K ∧ 1 / dist (e (u w)) (e x) ≤ K :=
    (((eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  obtain ⟨hK1, hKx, hKy, hKR, hKCx, hKCy, hKM, hKw⟩ := hK
  refine ⟨K, by linarith, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ⟨w, ?_⟩⟩⟩
  · rcases le_total 0 z.2 with ht | ht
    · rw [abs_of_nonneg ht]
      refine le_mul_exp_of_end (R := R) (M := M) hδy hK1 hKy hKR hKCy hKM
        (fun h _ => (hy z ⟨hz.1, (le_max_right _ _).trans h⟩).2) fun h => ?_
      refine (hM₁ z ⟨hz.1, ⟨by linarith [hR0], ?_⟩⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
      rcases h with h | h <;> linarith [hR0]
    · rw [abs_of_nonpos ht]
      refine le_mul_exp_of_end (R := R) (M := M) hδx hK1 hKx hKR hKCx hKM
        (fun h _ => ?_) fun h => ?_
      · have h' := (hx (z.1, -z.2) ⟨hz.1, (le_max_left _ _).trans h⟩).2
        let σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
          (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))
        have hσS : σ ⁻¹' S = S := by ext p; simp [σ, hS]
        have hcomp : fderivWithin ℝ ((e ∘ stripForm u) ∘ σ) S (σ z) =
            (fderivWithin ℝ (e ∘ stripForm u) S z).comp (σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
          have h := σ.comp_right_fderivWithin (f := e ∘ stripForm u) (s := S) (x := σ z)
            (by rw [hσS]; exact hS' _ ⟨by simpa [σ] using hz.1, trivial⟩)
          rw [hσS] at h
          rw [h]
          congr 2
          simp [σ]
        have hnorm : ‖fderivWithin ℝ (e ∘ stripForm u) S z‖ ≤
            ‖(fderivWithin ℝ (e ∘ stripForm u) S z).comp (σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          have := ((fderivWithin ℝ (e ∘ stripForm u) S z).comp
            (σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).le_opNorm (σ v)
          simpa [σ, Prod.norm_def] using this
        refine hnorm.trans ?_
        rw [← hcomp]
        simpa [σ, Function.comp_def] using h'
      · refine (hM₁ z ⟨hz.1, ⟨?_, by linarith [hR0]⟩⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _))
        rcases h with h | h <;> linarith [hR0]
  · rw [show z.2 / K = -(-z.2) / K by ring]
    refine le_mul_exp_of_end (R := R) (M := M) hδx hK1 hKx hKR hKCx hKM (fun h _ => ?_)
      fun _ => (hdx z).trans ((le_max_left _ _).trans (le_max_right _ _))
    simpa using (hx (z.1, -z.2) ⟨hz.1, (le_max_left _ _).trans h⟩).1
  · exact le_mul_exp_of_end (R := R) (M := M) hδy hK1 hKy hKR hKCy hKM
      (fun h _ => (hy z ⟨hz.1, (le_max_right _ _).trans h⟩).1)
      fun _ => (hdy z).trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hw'] at hKw
    linarith

/-- Gradients bounded by `M` have uniformly small energy on small squares. -/
theorem exists_forall_lintegral_sq_le {ι : Type*} {f : ι → ℝ × ℝ → W} {M : ℝ}
    (hM : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ (f i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ i (z : ℝ × ℝ) (s : ℝ), s ≤ r →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ (f i) w‖ ^ 2) ≤
        ENNReal.ofReal η := by
  have hM1 : 0 < |M| + 1 := by positivity
  refine ⟨min 1 (η / (4 * (|M| + 1) ^ 2)), lt_min one_pos (by positivity), fun i z s hs => ?_⟩
  rcases lt_or_ge s 0 with h | h
  · simp [closedBall_eq_empty.2 h]
  have hvol : volume (closedBall z s) = ENNReal.ofReal (4 * s ^ 2) := by
    rw [show z = (z.1, z.2) from rfl, ← closedBall_prod_same, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall
  calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ (f i) w‖ ^ 2)
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal ((|M| + 1) ^ 2) := by
        refine setLIntegral_mono measurable_const fun w hw => ENNReal.ofReal_le_ofReal ?_
        have hw' : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 w :=
          mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.1)
            (prod_mono Ioo_subset_Icc_self subset_rfl)
        have := hM i w ⟨Ioo_subset_Icc_self hw.1.1, trivial⟩
        rw [fderivWithin_of_mem_nhds hw'] at this
        gcongr
        linarith [le_abs_self M]
    _ ≤ ENNReal.ofReal ((|M| + 1) ^ 2) * volume (closedBall z s) := by
        rw [setLIntegral_const]
        gcongr
        exact inter_subset_right
    _ ≤ ENNReal.ofReal η := by
        rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : s ^ 2 ≤ η / (4 * (|M| + 1) ^ 2) := by
          nlinarith [hs.trans (min_le_left _ _), hs.trans (min_le_right _ _), h]
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith

end FloerAnalysis
