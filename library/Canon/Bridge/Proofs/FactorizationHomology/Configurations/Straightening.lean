/-
Loops of embeddings of planes straightened to loops of framed points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Planting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Straightening loops of embeddings

A loop of embeddings of planes in a plane whose derivative depends continuously on the time and the
point is homotopic, through loops, to a loop of planted discs at the images of the origins: squeeze
into small discs, dilate to the derivative at the origin, remove the antilinear part and change the
radius.

## Main results

* `FactorizationHomology.Bridge.exists_kills_iff_plant`
-/

universe u

open CategoryTheory Set Topology MeasureTheory
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- The dilation of `f` at the origin by `1 / v`, the derivative for `v = 0`. -/
def dilation (f : ℂ → ℂ) (v : ℝ) (y : ℂ) : ℂ :=
  ∫ θ : ℝ in 0..1, fderiv ℝ f ((θ * v) • y) y

theorem dilation_zero (f : ℂ → ℂ) : dilation f 0 = fderiv ℝ f 0 :=
  funext fun y => by simp [dilation]

theorem smul_dilation {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℝ) (y : ℂ) :
    v • dilation f v y = f (v • y) - f 0 := by
  have h : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ => f ((θ * v) • y))
      (v • fderiv ℝ f ((θ * v) • y) y) θ := fun θ _ => by
    have h1 := ((hasDerivAt_id θ).mul_const v).smul_const y
    have h2 := ((hf.differentiable (by simp)) ((θ * v) • y)).hasFDerivAt.comp_hasDerivAt θ h1
    rw [one_mul, map_smul] at h2
    exact h2
  have hc : Continuous fun θ : ℝ => v • fderiv ℝ f ((θ * v) • y) y :=
    (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const).const_smul v
  rw [dilation, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable 0 1)]
  simp

theorem isPlaneEmbedding_dilation {f : ℂ → ℂ} (hf : IsPlaneEmbedding f) (v : ℝ) :
    IsPlaneEmbedding (dilation f v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [dilation_zero]
    exact .of_linear _ (hf.det_pos 0)
  have e : dilation f v = (fun z : ℂ => v⁻¹ • z) ∘ (fun z => f z - f 0) ∘ fun y : ℂ => v • y :=
    funext fun y => by
      simp only [Function.comp_apply, ← smul_dilation hf.contDiff, inv_smul_smul₀ hv]
  exact e ▸ (isPlaneEmbedding_real_smul (inv_ne_zero hv)).comp
    ((hf.sub_const _).comp (isPlaneEmbedding_real_smul hv))

theorem norm_dilation_le {f : ℂ → ℂ} {M : ℝ} (hM : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ f z‖ ≤ M) {v : ℝ}
    (hv : |v| ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) : ‖dilation f v y‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun θ hθ => ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at hθ
  have h1 : ‖(θ * v) • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hθ.1]
    exact mul_le_one₀ (mul_le_one₀ hθ.2 (abs_nonneg _) hv) (norm_nonneg _) hy
  exact ((fderiv ℝ f _).le_of_opNorm_le (hM _ h1) y).trans (mul_le_of_le_one_right hM0 hy)

theorem continuous_dilation {T : Type*} [TopologicalSpace T] {f : T → ℂ → ℂ}
    (hf : Continuous fun q : T × ℂ => fderiv ℝ (f q.1) q.2) :
    Continuous fun q : T × ℝ × ℂ => dilation (f q.1) q.2.1 q.2.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : T × ℝ × ℂ) (θ : ℝ) => fderiv ℝ (f q.1) ((θ * q.2.1) • q.2.2) q.2.2)
    ((hf.comp (by fun_prop : Continuous fun x : (T × ℝ × ℂ) × ℝ =>
      (x.1.1, (x.2 * x.1.2.1) • x.1.2.2))).clm_apply (by fun_prop)) 0 1

variable {m : ℕ} {C : Type*} [Category C]

theorem toHom_ofComplex_congr {g g' : Fin m → ℂ → ℂ} (h : g = g')
    (hg : ∀ i, IsPlaneEmbedding (g i)) (ha : ∀ i i', i < i' → ∀ z w, g i z ≠ g i' w)
    (hg' : ∀ i, IsPlaneEmbedding (g' i)) (ha' : ∀ i i', i < i' → ∀ z w, g' i z ≠ g' i' w) :
    (ofComplex g hg ha).toHom.{u} = (ofComplex g' hg' ha').toHom := by
  subst h
  rfl

variable (Φ : FundamentalGroupoid (planes.{u} m ⟶ planes.{u} 1) ⥤ C)

theorem kills_iff_of_family (G : I × I → Fin m → ℂ → ℂ) (hG : ∀ x i, IsPlaneEmbedding (G x i))
    (ha : ∀ x i i', i < i' → ∀ z w, G x i z ≠ G x i' w)
    (hc : ∀ i, Continuous fun q : (I × I) × ℂ => G q.1 i q.2)
    (hloop : ∀ s, G (0, s) = G (1, s)) {g g' : I → (planes.{u} m ⟶ planes.{u} 1)}
    (h0 : ∀ t, (ofComplex (G (t, 0)) (hG _) (ha _)).toHom = g t)
    (h1 : ∀ t, (ofComplex (G (t, 1)) (hG _) (ha _)).toHom = g' t) :
    Kills Φ g ↔ Kills Φ g' := by
  obtain rfl : g = fun t => (ofComplex (G (t, 0)) (hG _) (ha _)).toHom := (funext h0).symm
  obtain rfl : g' = fun t => (ofComplex (G (t, 1)) (hG _) (ha _)).toHom := (funext h1).symm
  exact kills_iff_of_homotopy Φ (fun x => (ofComplex (G x) (hG x) (ha x)).toHom)
    (continuous_ofComplex_toHom G hG ha hc) fun s => toHom_ofComplex_congr (hloop s) _ _ _ _

theorem continuous_squeeze_one : Continuous (squeeze 1) :=
  (isPlaneEmbedding_squeeze 1).contDiff.continuous

variable (g : I → Fin m → ℂ → ℂ) (hg : ∀ t i, IsPlaneEmbedding (g t i))
  (ha : ∀ t i i', i < i' → ∀ z w, g t i z ≠ g t i' w)
  (hc : ∀ i, Continuous fun q : I × ℂ => g q.1 i q.2) (hloop : g 0 = g 1)

/-- The maps restricted to the disc of radius `u`. -/
def smallMap (g : I → Fin m → ℂ → ℂ) (u : ℝ) (t : I) (i : Fin m) : ℂ → ℂ :=
  g t i ∘ (fun z : ℂ => u • z) ∘ squeeze 1

include hg in
theorem isPlaneEmbedding_smallMap {u : ℝ} (hu : 0 < u) (t : I) (i : Fin m) :
    IsPlaneEmbedding (smallMap g u t i) :=
  (hg t i).comp ((isPlaneEmbedding_real_smul hu.ne').comp isPlaneEmbedding_squeeze_one)

include ha in
theorem smallMap_ne (u : ℝ) (t : I) :
    ∀ i i', i < i' → ∀ z w, smallMap g u t i z ≠ smallMap g u t i' w :=
  fun i i' h _ _ => ha t i i' h _ _

include hc hloop in
theorem kills_iff_smallMap {u : ℝ} (hu : 0 < u) :
    Kills Φ (fun t => (ofComplex (g t) (hg t) (ha t)).toHom) ↔ Kills Φ fun t =>
      (ofComplex (smallMap g u t) (isPlaneEmbedding_smallMap g hg hu t)
        (smallMap_ne g ha u t)).toHom := by
  let G : I × I → Fin m → ℂ → ℂ := fun x i z =>
    g x.1 i ((1 - (x.2 : ℝ) + x.2 * u) • squeeze x.2 z)
  have hs : ∀ s : I, (0 : ℝ) < 1 - s + s * u := fun s => by
    rcases s.2.2.eq_or_lt with h | h
    · simp [h, hu]
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg s.2.1 hu.le)
  have hG : ∀ x i, IsPlaneEmbedding (G x i) := fun x i =>
    (hg _ i).comp ((isPlaneEmbedding_real_smul (hs x.2).ne').comp (isPlaneEmbedding_squeeze _))
  refine kills_iff_of_family Φ G hG (fun x i i' h _ _ => ha _ i i' h _ _) (fun i => ?_)
    (fun s => by simp [G, hloop]) (fun t => toHom_ofComplex_congr ?_ _ _ _ _)
    fun t => toHom_ofComplex_congr ?_ _ _ _ _
  · have h1 : Continuous fun q : (I × I) × ℂ => squeeze q.1.2 q.2 :=
      continuous_squeeze (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
        continuous_snd
    have h2 : Continuous fun q : (I × I) × ℂ =>
        (1 - (q.1.2 : ℝ) + q.1.2 * u) • squeeze q.1.2 q.2 :=
      Continuous.smul
        (by fun_prop : Continuous fun q : (I × I) × ℂ => 1 - (q.1.2 : ℝ) + q.1.2 * u) h1
    exact (hc i).comp ((continuous_fst.comp continuous_fst).prodMk h2)
  · exact funext₂ fun i z => by simp [G]
  · exact funext₂ fun i z => by simp [G, smallMap]

/-- Discs of radius `u` at the points `c`, distorted by the linear maps `L`. -/
def linearMap (c : I → PlaneTuple m) (L : I → Fin m → ℂ →L[ℝ] ℂ) (u : ℝ) (t : I) (i : Fin m)
    (z : ℂ) : ℂ :=
  (c t).1 i + u • L t i (squeeze 1 z)

variable (c : I → PlaneTuple m) (L : I → Fin m → ℂ →L[ℝ] ℂ) {u : ℝ}

theorem norm_linearMap_sub_le (hu : 0 < u) (hu' : ∀ t i, u * ‖L t i‖ ≤ separation (c t) / 3)
    (t : I) (i : Fin m) (z : ℂ) :
    ‖linearMap c L u t i z - (c t).1 i‖ ≤ separation (c t) / 3 := by
  rw [linearMap, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.le]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hu.le) (hu' t i)
  exact ((L t i).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_squeeze_one_lt z).le)

theorem isPlaneEmbedding_linearMap (hu : 0 < u)
    (hL : ∀ t i, 0 < LinearMap.det (L t i : ℂ →ₗ[ℝ] ℂ)) (t : I) (i : Fin m) :
    IsPlaneEmbedding (linearMap c L u t i) :=
  ((isPlaneEmbedding_real_smul hu.ne').comp
    ((IsPlaneEmbedding.of_linear _ (hL t i)).comp isPlaneEmbedding_squeeze_one)).const_add _

include hloop in
theorem kills_smallMap_iff_linearMap (hcc : Continuous c) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hz : ∀ t i, (c t).1 i = g t i 0)
    (hc' : ∀ i, Continuous fun q : I × ℂ => fderiv ℝ (g q.1 i) q.2) {M : ℝ}
    (hM : ∀ t i z, ‖z‖ ≤ 1 → ‖fderiv ℝ (g t i) z‖ ≤ M)
    (huM : ∀ t, u * M ≤ separation (c t) / 3) (hL : ∀ t i, L t i = fderiv ℝ (g t i) 0)
    (hdet : ∀ t i, 0 < LinearMap.det (L t i : ℂ →ₗ[ℝ] ℂ))
    (hu' : ∀ t i, u * ‖L t i‖ ≤ separation (c t) / 3) :
    Kills Φ (fun t => (ofComplex (smallMap g u t) (isPlaneEmbedding_smallMap g hg hu t)
        (smallMap_ne g ha u t)).toHom) ↔ Kills Φ fun t =>
      (ofComplex (linearMap c L u t) (isPlaneEmbedding_linearMap c L hu hdet t)
        (ne_of_norm_sub_le _ (norm_linearMap_sub_le c L hu hu' t))).toHom := by
  let G : I × I → Fin m → ℂ → ℂ := fun x i z =>
    (c x.1).1 i + u • dilation (g x.1 i) ((1 - (x.2 : ℝ)) * u) (squeeze 1 z)
  have hG : ∀ x i, IsPlaneEmbedding (G x i) := fun x i =>
    ((isPlaneEmbedding_real_smul hu.ne').comp
      ((isPlaneEmbedding_dilation (hg _ i) _).comp isPlaneEmbedding_squeeze_one)).const_add _
  have hn : ∀ x i z, ‖G x i z - (c x.1).1 i‖ ≤ separation (c x.1) / 3 := fun x i z => by
    simp only [G]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.le]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hu.le) (huM x.1)
    refine norm_dilation_le (hM x.1 i) ?_ (norm_squeeze_one_lt z).le
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 x.2.2.2), abs_of_pos hu]
    exact mul_le_one₀ (sub_le_self _ x.2.2.1) hu.le hu₁
  refine kills_iff_of_family Φ G hG (fun x => ne_of_norm_sub_le _ (hn x)) (fun i => ?_)
    (fun s => ?_) (fun t => toHom_ofComplex_congr ?_ _ _ _ _)
    fun t => toHom_ofComplex_congr ?_ _ _ _ _
  · have h0 : Continuous fun q : (I × I) × ℂ => (q.1.1, (1 - (q.1.2 : ℝ)) * u, squeeze 1 q.2) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((by fun_prop : Continuous fun q : (I × I) × ℂ => (1 - (q.1.2 : ℝ)) * u).prodMk
          (continuous_squeeze_one.comp continuous_snd))
    have h1 := (continuous_dilation (f := fun t => g t i) (hc' i)).comp h0
    have h2 : Continuous fun q : (I × I) × ℂ => (c q.1.1).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (hcc.comp (continuous_fst.comp continuous_fst)))
    exact h2.add (h1.const_smul u)
  · funext i z
    simp [G, hloop, hz]
  · exact funext₂ fun i z => by
      simp only [G, smallMap, Function.comp_apply, Icc.coe_zero, sub_zero, one_mul,
        smul_dilation (hg t i).contDiff, hz, add_sub_cancel]
  · exact funext₂ fun i z => by simp [G, linearMap, dilation_zero, hL]

/-- A loop of small linearly distorted discs is killed exactly when the loop of planted discs
framed by the complex linear parts is. -/
theorem kills_linearMap_iff (a b : I → Fin m → ℂ) (hcc : Continuous c)
    (hca : ∀ i, Continuous fun t => a t i) (hcb : ∀ i, Continuous fun t => b t i)
    (ha0 : ∀ t i, a t i ≠ 0) (hab : ∀ t i, Complex.normSq (b t i) < Complex.normSq (a t i))
    (hc01 : c 0 = c 1) (ha01 : a 0 = a 1) (hb01 : b 0 = b 1)
    (hu : 0 < u) (hu' : ∀ t i, u * (‖a t i‖ + ‖b t i‖) ≤ separation (c t) / 3)
    (hL : ∀ t i, realLinear (a t i) (b t i) = L t i)
    (hdet : ∀ t i, 0 < LinearMap.det (L t i : ℂ →ₗ[ℝ] ℂ))
    (hsep : ∀ t i i', i < i' → ∀ z w, linearMap c L u t i z ≠ linearMap c L u t i' w) :
    Kills Φ (fun t => (ofComplex (linearMap c L u t) (isPlaneEmbedding_linearMap c L hu hdet t)
        (hsep t)).toHom) ↔
      Kills Φ fun t => plantHom m (c t, ⟨a t, ha0 t⟩) := by
  let γ : I → FramedTuple m := fun t => (c t, ⟨a t, ha0 t⟩)
  have hρc : Continuous fun t => plantRadius (γ t) :=
    continuous_plantRadius.comp (hcc.prodMk ((continuous_pi hca).subtype_mk _))
  have hci : ∀ i, Continuous fun q : (I × I) × ℂ => (c q.1.1).1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp
      (hcc.comp (continuous_fst.comp continuous_fst)))
  have hsq : Continuous fun q : (I × I) × ℂ => squeeze 1 q.2 :=
    continuous_squeeze_one.comp continuous_snd
  have hai : ∀ i, Continuous fun q : (I × I) × ℂ => a q.1.1 i := fun i =>
    (hca i).comp (continuous_fst.comp continuous_fst)
  -- remove the antilinear part
  let G₃ : I × I → Fin m → ℂ → ℂ := fun x i z =>
    (c x.1).1 i + u • realLinear (a x.1 i) (((1 - x.2 : ℝ) : ℂ) * b x.1 i) (squeeze 1 z)
  have hG₃ : ∀ x i, IsPlaneEmbedding (G₃ x i) := fun x i => by
    refine ((isPlaneEmbedding_real_smul hu.ne').comp ((IsPlaneEmbedding.of_linear _ ?_).comp
      isPlaneEmbedding_squeeze_one)).const_add _
    rw [det_realLinear, map_mul, Complex.normSq_ofReal]
    have h1 : (1 - (x.2 : ℝ)) * (1 - x.2) ≤ 1 :=
      mul_le_one₀ (sub_le_self _ x.2.2.1) (sub_nonneg.2 x.2.2.2) (sub_le_self _ x.2.2.1)
    nlinarith [hab x.1 i, mul_le_of_le_one_left (Complex.normSq_nonneg (b x.1 i)) h1]
  have hn₃ : ∀ x i z, ‖G₃ x i z - (c x.1).1 i‖ ≤ separation (c x.1) / 3 := fun x i z => by
    simp only [G₃]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.le]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hu.le) (hu' x.1 i)
    have hz := (norm_squeeze_one_lt z).le
    rw [realLinear_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hz
    · rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg (sub_nonneg.2 x.2.2.2)]
      exact (mul_le_of_le_one_right
        (mul_nonneg (sub_nonneg.2 x.2.2.2) (norm_nonneg _)) hz).trans
        (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ x.2.2.1))
  -- change the radius
  let G₄ : I × I → Fin m → ℂ → ℂ := fun x i z =>
    (c x.1).1 i + a x.1 i * (((1 - (x.2 : ℝ)) * u + x.2 * plantRadius (γ x.1)) • squeeze 1 z)
  have hρ : ∀ x : I × I, 0 < (1 - (x.2 : ℝ)) * u + x.2 * plantRadius (γ x.1) := fun x => by
    rcases x.2.2.2.eq_or_lt with h | h
    · simp [h, plantRadius_pos]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hu)
        (mul_nonneg x.2.2.1 (plantRadius_pos _).le)
  have hG₄ : ∀ x i, IsPlaneEmbedding (G₄ x i) := fun x i =>
    ((isPlaneEmbedding_mul (ha0 _ i)).comp ((isPlaneEmbedding_real_smul (hρ x).ne').comp
      isPlaneEmbedding_squeeze_one)).const_add _
  have hn₄ : ∀ x i z, ‖G₄ x i z - (c x.1).1 i‖ ≤ separation (c x.1) / 3 := fun x i z => by
    simp only [G₄]
    rw [add_sub_cancel_left, norm_mul, norm_smul, Real.norm_of_nonneg (hρ x).le, ← mul_assoc,
      mul_comm ‖a x.1 i‖]
    refine (mul_le_of_le_one_right (mul_nonneg (hρ x).le (norm_nonneg _))
      (norm_squeeze_one_lt z).le).trans ?_
    have h1 : plantRadius (γ x.1) * ‖a x.1 i‖ ≤ separation (c x.1) / 3 :=
      plantRadius_mul_le (γ x.1) i
    have h2 : u * ‖a x.1 i‖ ≤ separation (c x.1) / 3 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hu.le).trans (hu' x.1 i)
    rw [add_mul, mul_assoc, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left h1 x.2.2.1,
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 x.2.2.2)]
  refine (kills_iff_of_family Φ G₃ hG₃ (fun x => ne_of_norm_sub_le _ (hn₃ x)) (fun i => ?_)
      (fun s => ?_) (fun t => toHom_ofComplex_congr ?_ _ _ _ _)
      fun t => toHom_ofComplex_congr ?_ _ _ (hG₄ (t, 0))
        (ne_of_norm_sub_le _ (hn₄ (t, 0)))).trans
    (kills_iff_of_family Φ G₄ hG₄ (fun x => ne_of_norm_sub_le _ (hn₄ x)) (fun i => ?_)
      (fun s => ?_) (fun _ => rfl) fun t => toHom_ofComplex_congr ?_ _ _ _ _)
  · simp only [G₃, realLinear_apply]
    exact (hci i).add (Continuous.const_smul ((hai i).mul hsq |>.add
      (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst)))).mul
        ((hcb i).comp (continuous_fst.comp continuous_fst))).mul
          (Complex.continuous_conj.comp hsq))) u)
  · funext i z
    simp [G₃, hc01, ha01, hb01]
  · exact funext₂ fun i z => by simp [G₃, linearMap, ← hL]
  · exact funext₂ fun i z => by simp [G₃, G₄, mul_left_comm]
  · exact (hci i).add ((hai i).mul (Continuous.smul
      (((continuous_const.sub (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).mul continuous_const).add
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
            (hρc.comp (continuous_fst.comp continuous_fst)))) hsq))
  · funext i z
    simp [G₄, γ, hc01, ha01]
  · exact funext₂ fun i z => by simp [G₄, plantMap, γ]

include hc hloop in
/-- A loop of embeddings with derivative continuous in the time and the point is killed exactly
when a loop of planted discs at the images of the origins, framed by the complex linear parts of
the derivatives there, is. -/
theorem exists_kills_iff_plant
    (hc' : ∀ i, Continuous fun q : I × ℂ => fderiv ℝ (g q.1 i) q.2) :
    ∃ γ : I → FramedTuple m, Continuous γ ∧ γ 0 = γ 1 ∧ (∀ t i, (γ t).1.1 i = g t i 0) ∧
      (∀ t i, (γ t).2.1 i =
        (fderiv ℝ (g t i) 0 1 - Complex.I * fderiv ℝ (g t i) 0 Complex.I) / 2) ∧
      (Kills Φ (fun t => (ofComplex (g t) (hg t) (ha t)).toHom) ↔
        Kills Φ fun t => plantHom m (γ t)) := by
  -- the centres, their separation and a bound on the derivatives
  let c : I → PlaneTuple m := fun t => ⟨fun i => g t i 0, fun i i' e => by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    exacts [ha t i i' h _ _ e, ha t i' i h _ _ e.symm]⟩
  have hcc : Continuous c := (continuous_pi fun i =>
    (hc i).comp (continuous_id.prodMk continuous_const)).subtype_mk _
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_separation.comp hcc).continuousOn
  set D := separation (c t₀)
  have hD : ∀ t, D ≤ separation (c t) := fun t => ht₀ (mem_univ t)
  obtain ⟨M, hM'⟩ :=
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
      (f := fun q : I × ℂ => fun i => fderiv ℝ (g q.1 i) q.2) (continuous_pi hc').continuousOn
  have hM : ∀ t i z, ‖z‖ ≤ 1 → ‖fderiv ℝ (g t i) z‖ ≤ M := fun t i z hz =>
    (norm_le_pi_norm (fun i => fderiv ℝ (g t i) z) i).trans
      (hM' (t, z) ⟨trivial, by simpa using hz⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' (0, 0) ⟨trivial, by simp⟩)
  set u := min 1 (D / (6 * (M + 1)))
  have hu : 0 < u := lt_min one_pos (div_pos (separation_pos _) (by linarith))
  have hu₂ : u * (2 * (M + 1)) ≤ D / 3 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq ?_
    field_simp
    ring
  have hbound : ∀ t R, R ≤ 2 * (M + 1) → u * R ≤ separation (c t) / 3 := fun t R hR => by
    linarith [mul_le_mul_of_nonneg_left hR hu.le, hD t]
  -- the parts of the derivatives at the origins
  set L : I → Fin m → ℂ →L[ℝ] ℂ := fun t i => fderiv ℝ (g t i) 0
  set a : I → Fin m → ℂ := fun t i => (L t i 1 - Complex.I * L t i Complex.I) / 2
  set b : I → Fin m → ℂ := fun t i => (L t i 1 + Complex.I * L t i Complex.I) / 2
  have hL : ∀ t i, realLinear (a t i) (b t i) = L t i := fun t i => realLinear_eq _
  have hdet : ∀ t i, 0 < LinearMap.det (L t i : ℂ →ₗ[ℝ] ℂ) := fun t i => (hg t i).det_pos 0
  have hab : ∀ t i, Complex.normSq (b t i) < Complex.normSq (a t i) := fun t i => by
    have := hdet t i
    rw [← hL, det_realLinear] at this
    linarith
  have ha0 : ∀ t i, a t i ≠ 0 := fun t i e => by
    have := hab t i
    rw [e, map_zero] at this
    exact this.not_ge (Complex.normSq_nonneg _)
  have hab' : ∀ t i, ‖a t i‖ + ‖b t i‖ ≤ 2 * (M + 1) := fun t i => by
    have h1 : ‖L t i 1‖ ≤ M := by
      simpa using (L t i).le_of_opNorm_le (hM t i 0 (by simp)) 1
    have h2 : ‖Complex.I * L t i Complex.I‖ ≤ M := by
      simpa using (L t i).le_of_opNorm_le (hM t i 0 (by simp)) Complex.I
    simp only [a, b, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (L t i 1) (Complex.I * L t i Complex.I),
      norm_add_le (L t i 1) (Complex.I * L t i Complex.I)]
  have hcL : ∀ i, Continuous fun t => L t i := fun i =>
    (hc' i).comp (continuous_id.prodMk continuous_const)
  have hca : ∀ i, Continuous fun t => a t i := fun i => by
    simp only [a]
    fun_prop
  have hcb : ∀ i, Continuous fun t => b t i := fun i => by
    simp only [b]
    fun_prop
  have hc01 : c 0 = c 1 := Subtype.ext (funext fun i => by simp [c, hloop])
  have ha01 : a 0 = a 1 := funext fun i => by simp [a, L, hloop]
  refine ⟨fun t => (c t, ⟨a t, ha0 t⟩), hcc.prodMk ((continuous_pi hca).subtype_mk _),
    Prod.ext hc01 (Subtype.ext ha01), fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  have hLb : ∀ t i, u * ‖L t i‖ ≤ separation (c t) / 3 := fun t i =>
    hbound t _ (by linarith [hM t i 0 (by simp)])
  exact ((kills_iff_smallMap Φ g hg ha hc hloop hu).trans
    (kills_smallMap_iff_linearMap Φ g hg ha hloop c L hcc hu (min_le_left _ _)
      (fun _ _ => rfl) hc' hM (fun t => hbound t M (by linarith)) (fun _ _ => rfl) hdet hLb)).trans
    (kills_linearMap_iff Φ c L a b hcc hca hcb ha0 hab hc01 ha01
      (funext fun i => by simp [b, L, hloop]) hu (fun t i => hbound t _ (hab' t i)) hL hdet _)

end FactorizationHomology.Bridge

end
