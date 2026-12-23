/-
Tests for gauge equivalence of fields.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeEquivalence
import Canon.Lemmas.FurtherNotions.NahmPole.HalfSpaceGauge
import Canon.FurtherNotions.NahmPole.GaugeEquivalence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Tests for gauge equivalence

* It is an equivalence relation, and it keeps the solutions of the Kapustin–Witten equations.
* On a product bundle the gauge transformations are those of `Gauge.GaugeEquivalent` for the
  connections, with the condition at the boundary.
* On the half space a gauge transformation is a function `u` of the coordinates, smooth for `y > 0`
  with invertible values, for which `u` tends to `1` and `y du` to `0` at `y = 0`; it need not be
  smooth up to `y = 0`.
* The leading coefficients of poles of the one-form and of the connection do not change.
* The fields `A = 0`, `Φ = b` are carried to `e dy` and `(1 - y e) b (1 + y e)` when `e² = 0`.
* The flat connections `0` and `dx⁰` are not equivalent, since `exp x⁰` is not `1` at `y = 0`.
* The flat connections `0` and `d (y cos y⁻¹)` are not equivalent: the second one is as singular as
  `1 / y`, though `exp (y cos y⁻¹)` tends to `1`.
-/

noncomputable section

namespace FurtherNotions.NahmPole.GaugeEquivalenceSanity

open Set Filter KapustinWitten KapustinWitten.HalfSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe w

section General

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- Gauge equivalence is an equivalence relation. -/
theorem equivalence_isGaugeEquivalent : Equivalence (IsGaugeEquivalent (P := P)) :=
  ⟨.refl, .symm, .trans⟩

/-- Gauge equivalent fields solve the Kapustin–Witten equations at the same time. -/
theorem isSolution_iff {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W} {F F' : Fields P}
    (h : IsGaugeEquivalent F F') : IsSolution g o F ↔ IsSolution g o F' :=
  ⟨h.isSolution, h.symm.isSolution⟩

end General

/-- **The library's gauge transformations of a trivial bundle**: on the half space the fields are
gauge equivalent exactly when one that is the identity at the boundary carries the connections, and
the one-forms by conjugation, to each other. -/
theorem isGaugeEquivalent_iff_exists_carries {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {G : Submonoid 𝔸} {F F' : Fields (bundle G)}
    {A A' : Gauge.Connection (𝓡∂ 4) (interiorOpens Half) G}
    (hA : A.toFun = F.connection.form PUnit.unit)
    (hA' : A'.toFun = F'.connection.form PUnit.unit) :
    IsGaugeEquivalent F F' ↔ ∃ g : Gauge.GaugeTransformation (𝓡∂ 4) (interiorOpens Half) G,
      g.Carries A A' ∧
      (∀ x v, F'.higgs.1 PUnit.unit x v =
        Ring.inverse (g x) * F.higgs.1 PUnit.unit x v * g x) ∧
      ∀ x ∈ (𝓡∂ 4).boundary Half, Tendsto g (comap Subtype.val (𝓝 x)) (𝓝 1) ∧
        ∀ μ, Tendsto (fun y => position y 3 • mvfderiv (𝓡∂ 4) g y (reorder (Pi.single μ 1)))
          (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  have hi : ∀ i : (interiorBundle (bundle G)).ι, i = PUnit.unit := fun _ => rfl
  constructor
  · rintro ⟨h, h1, h2⟩
    have hu : ∀ x, x ∈ (interiorBundle (bundle G)).baseSet PUnit.unit ∩
        (interiorBundle (bundle G)).baseSet PUnit.unit ∩ univ := fun x => ⟨⟨trivial, trivial⟩, trivial⟩
    refine ⟨⟨h.toFun PUnit.unit PUnit.unit, ?_, fun x => h.mem _ _ x (hu x),
      fun x => h.isUnit _ _ x (hu x), fun x => h.inverse_mem _ _ x (hu x)⟩, fun x v => ?_,
      fun x v => (h1 PUnit.unit x trivial).2 v, fun x hx =>
        isTrivialAt_halfSpace_iff.1 (isTrivialAt_iff.2 fun i hi => h2 i x ⟨hi, hx⟩)⟩
    · exact contMDiffOn_univ.1 ((h.smoothOn PUnit.unit PUnit.unit).mono fun x _ => hu x)
    · have h3 := ((carries_iff (h := h)).1 h1 PUnit.unit x trivial v).1
      rw [← hA, ← hA'] at h3
      exact h3
  · rintro ⟨g, h1, h2, h3⟩
    have hinv : ∀ x, g x * Ring.inverse (g x) = 1 ∧ Ring.inverse (g x) * g x = 1 := fun x =>
      ⟨Ring.mul_inverse_cancel _ (g.isUnit' x), Ring.inverse_mul_cancel _ (g.isUnit' x)⟩
    set k := ofLocal (Q := interiorBundle (bundle G)) (fun _ x => g x)
      (fun _ x => Ring.inverse (g x)) (fun _ => g.smooth'.contMDiffOn)
      (fun _ x _ => ⟨g.mem' x, g.inverse_mem' x, hinv x⟩) fun i j x hx => by
        show g x = 1 * g x * 1
        rw [one_mul, mul_one]
    have hk : k.toFun PUnit.unit PUnit.unit = g.toFun := funext fun x => ofLocal_toFun trivial
    refine (carries_iff (h := k).2 fun i x _ v => ?_).isGaugeEquivalent fun x hx => ?_
    · obtain rfl := hi i
      rw [hk, ← hA, ← hA']
      exact ⟨h1 x v, h2 x ![v]⟩
    · rw [isTrivialAt_halfSpace_iff, hk]
      exact h3 x hx

section HalfSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {f h f' h' : Coord → Fin 4 → 𝔸} {hf : ContDiffOn ℝ ∞ f {z | 0 < z 3}} {hh : ContDiffOn ℝ ∞ h {z | 0 < z 3}}
  {hf' : ContDiffOn ℝ ∞ f' {z | 0 < z 3}} {hh' : ContDiffOn ℝ ∞ h' {z | 0 < z 3}}

/-- A function of the coordinates that is one at `y = 0` gives equivalent fields, if `y` times its
derivative is zero there. -/
theorem isGaugeEquivalent_of_gauge {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u {z | 0 < z 3})
    (huv : ∀ z, 0 < z 3 → u z * v z = 1 ∧ v z * u z = 1)
    (hA : ∀ z, 0 < z 3 → ∀ μ, f' z μ = v z * f z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
    (hΦ : ∀ z, 0 < z 3 → ∀ μ, h' z μ = v z * h z μ * u z)
    (h0 : ∀ z, z 3 = 0 → Tendsto u (𝓝[{w | 0 < w 3}] z) (𝓝 1) ∧
      ∀ μ, Tendsto (fun w => w 3 • fderiv ℝ u w (Pi.single μ 1)) (𝓝[{w | 0 < w 3}] z) (𝓝 0)) :
    IsGaugeEquivalent (halfFields f h hf hh) (halfFields f' h' hf' hh') := by
  obtain ⟨k, hk, hku⟩ := exists_carries_halfFields (hf := hf) (hh := hh) (hf' := hf') (hh' := hh')
    hu huv hA hΦ
  exact hk.isGaugeEquivalent fun x hx =>
    (isTrivialAt_iff_of_position hu hku).2 (h0 _ (coords_three_of_mem_boundary hx))

/-- **On the half space** the gauge transformations are the functions `u` of the coordinates that are
smooth and invertible for `y > 0`, such that `u` tends to one and `y du` to zero at `y = 0`. -/
theorem isGaugeEquivalent_halfFields_iff :
    IsGaugeEquivalent (halfFields f h hf hh) (halfFields f' h' hf' hh') ↔
      ∃ u v : Coord → 𝔸, ContDiffOn ℝ ∞ u {z | 0 < z 3} ∧
        (∀ z, 0 < z 3 → (u z * v z = 1 ∧ v z * u z = 1) ∧ ∀ μ,
          f' z μ = v z * f z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1) ∧
            h' z μ = v z * h z μ * u z) ∧
        ∀ z, z 3 = 0 → Tendsto u (𝓝[{w | 0 < w 3}] z) (𝓝 1) ∧
          ∀ μ, Tendsto (fun w => w 3 • fderiv ℝ u w (Pi.single μ 1)) (𝓝[{w | 0 < w 3}] z) (𝓝 0) := by
  constructor
  · rintro ⟨k, hk, h0⟩
    obtain ⟨u, v, hku, hu, huv⟩ := Carries.exists_halfFields hk
    refine ⟨u, v, hu, huv, fun z hz => ?_⟩
    have hzd : z ∈ domain chart := mem_domain_chart.2 hz.ge
    have hb : param chart z ∈ (𝓡∂ 4).boundary Half := by
      rw [← ModelWithCorners.compl_interior, mem_compl_iff,
        param_mem_interior_iff chart_mem_maximalAtlas hzd, hz]
      exact lt_irrefl 0
    have h1 := (isTrivialAt_iff_of_position hu hku (x := param chart z)).1
      (isTrivialAt_iff.2 fun i hi => h0 i _ ⟨hi, hb⟩)
    rwa [coe_param_chart hz.ge, ContinuousLinearEquiv.symm_apply_apply] at h1
  · rintro ⟨u, v, hu, huv, h0⟩
    exact isGaugeEquivalent_of_gauge hu (fun z hz => (huv z hz).1)
      (fun z hz μ => ((huv z hz).2 μ).1) (fun z hz μ => ((huv z hz).2 μ).2) h0

/-- **A non-commutative example**: when `e² = 0` the gauge transformation `1 + y e` carries `A = 0`
and `Φ = b` to `e dy` and `(1 - y e) b (1 + y e)`. -/
theorem isGaugeEquivalent_one_add_smul {e : 𝔸} (he : e * e = 0) (b : Fin 4 → 𝔸) :
    IsGaugeEquivalent (halfFields (fun _ => 0) (fun _ => b) contDiffOn_const contDiffOn_const)
      (halfFields (fun _ => Pi.single 3 e)
        (fun z μ => (1 - z 3 • e) * b μ * (1 + z 3 • e)) contDiffOn_const
        (ContDiff.contDiffOn (by fun_prop))) := by
  have hd : ∀ z : Coord, HasFDerivAt (fun w : Coord => 1 + w 3 • e)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight e) z := fun z =>
    ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).smul_const e).const_add 1
  refine isGaugeEquivalent_of_gauge (u := fun z => 1 + z 3 • e) (v := fun z => 1 - z 3 • e)
    (ContDiff.contDiffOn (by fun_prop)) (fun z _ => ⟨?_, ?_⟩) (fun z _ μ => ?_)
    (fun z _ μ => rfl) fun z hz => ⟨?_, fun μ => ?_⟩
  · simp [mul_sub, add_mul, he]
  · simp [sub_mul, mul_add, he]
  · rw [(hd z).fderiv]
    by_cases hμ : μ = 3
    · subst hμ; simp [sub_mul, he]
    · simp [Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne (Ne.symm hμ)]
  · exact (Continuous.tendsto' (by fun_prop) z 1 (by simp [hz])).mono_left nhdsWithin_le_nhds
  · simp only [(hd _).fderiv]
    exact (Continuous.tendsto' (by fun_prop) z 0 (by simp [hz])).mono_left nhdsWithin_le_nhds

/-- The derivative of `√y` is smooth for `y > 0`. -/
theorem contDiffOn_inv_sqrt : ContDiffOn ℝ ∞ (fun y : ℝ => 1 / (2 * √y)) (Ioi 0) :=
  contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hy => ne_of_gt hy))
    fun _ hy => mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 hy)

/-- The gauge transformation need not be smooth up to `y = 0`: the connections `0` and `d √y` are
equivalent. -/
theorem isGaugeEquivalent_sqrt :
    IsGaugeEquivalent (halfFields (𝔸 := ℝ) 0 0 contDiffOn_const contDiffOn_const)
      (halfFields (fun z => Pi.single 3 (1 / (2 * √(z 3)))) 0
        (contDiffOn_single contDiffOn_inv_sqrt) contDiffOn_const) := by
  have hs : ContDiffOn ℝ ∞ (fun z : Coord => √(z 3)) {z | 0 < z 3} := fun z hz =>
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.sqrt (ne_of_gt hz)).contDiffWithinAt
  have hd {z : Coord} (hz : 0 < z 3) := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ)
    3 z).sqrt hz.ne').exp
  refine isGaugeEquivalent_of_gauge (u := fun z => Real.exp √(z 3))
    (v := fun z => Real.exp (-√(z 3))) hs.exp (fun z _ => ⟨?_, ?_⟩) (fun z hz μ => ?_)
    (fun z _ μ => by simp) fun z hz => ⟨?_, fun μ => ?_⟩
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · rw [(hd hz).fderiv]
    by_cases hμ : μ = 3
    · subst hμ
      simp [← mul_assoc, ← Real.exp_add]
    · simp [Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne (Ne.symm hμ)]
  · exact (Continuous.tendsto' (by fun_prop) z 1 (by simp [hz])).mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun w : Coord => Real.exp √(w 3) * (√(w 3) / 2) * (Pi.single μ 1 : Coord) 3)
        (𝓝[{w | 0 < w 3}] z) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) z 0 (by simp [hz])).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(hd hw).fderiv]
    have h2 := Real.mul_self_sqrt (le_of_lt hw)
    have h3 : √(w 3) ≠ 0 := Real.sqrt_ne_zero'.2 hw
    show _ = w 3 * (Real.exp √(w 3) * (1 / (2 * √(w 3)) * (Pi.single μ 1 : Coord) 3))
    field_simp
    rw [sq, h2, mul_comm]

/-- **The condition at `y = 0`**: the flat connections `0` and `dx⁰` are not equivalent, since the
functions `c exp x⁰` are not one on the boundary. -/
theorem not_isGaugeEquivalent_flat :
    ¬ IsGaugeEquivalent (halfFields (𝔸 := ℝ) 0 0 contDiffOn_const contDiffOn_const)
      (halfFields (fun _ => Pi.single 0 1) 0 contDiffOn_const contDiffOn_const) := by
  rw [isGaugeEquivalent_halfFields_iff]
  rintro ⟨u, v, hu, huv, h0⟩
  let p : ℝ → ℝ → Coord := fun s y => s • Pi.single 0 1 + y • Pi.single 3 1
  have hp : ∀ s y, p s y 3 = y := fun s y => by simp [p]
  -- along `∂₀` the function is a multiple of the exponential function
  have hexp : ∀ y, 0 < y → u (p 1 y) * Real.exp (-1) = u (p 0 y) := fun y hy => by
    have hd : ∀ s, HasDerivAt (fun s => u (p s y) * Real.exp (-s)) 0 s := fun s => by
      have hpos : 0 < p s y 3 := by rwa [hp]
      have h1 : HasFDerivAt u (fderiv ℝ u (p s y)) (p s y) := ((hu.contDiffAt
        ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos)).differentiableAt
          (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun s => p s y) (Pi.single 0 1 : Coord) s := by
        have h4 := ((hasDerivAt_id s).smul_const (Pi.single 0 1 : Coord)).add_const
          (y • (Pi.single 3 1 : Coord))
        rwa [one_smul] at h4
      have h3 : fderiv ℝ u (p s y) (Pi.single 0 1) = u (p s y) := by
        have h4 := ((huv _ hpos).2 0).1
        simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add, Pi.single_eq_same] at h4
        calc fderiv ℝ u (p s y) (Pi.single 0 1)
            = u (p s y) * v (p s y) * fderiv ℝ u (p s y) (Pi.single 0 1) := by
              rw [(huv _ hpos).1.1, one_mul]
          _ = u (p s y) := by rw [mul_assoc, ← h4, mul_one]
      have h5 := (h1.comp_hasDerivAt s h2).mul (hasDerivAt_neg s).exp
      rw [h3] at h5
      refine h5.congr_deriv ?_
      show u (p s y) * Real.exp (-s) + u (p s y) * (Real.exp (-s) * -1) = 0
      ring
    have h6 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) 1 0
    simpa using h6
  have hlim : ∀ s, Tendsto (fun y => u (p s y)) (𝓝[>] 0) (𝓝 1) := fun s => by
    refine (h0 (p s 0) (hp s 0)).1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (Continuous.tendsto' (by fun_prop) 0 _ rfl).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < p s y 3
      rwa [hp]
  have h1 : Tendsto (fun y => u (p 1 y) * Real.exp (-1)) (𝓝[>] 0) (𝓝 1) :=
    (hlim 0).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (hexp y hy).symm)
  have h2 := tendsto_nhds_unique h1 ((hlim 1).mul_const _)
  rw [one_mul, eq_comm, Real.exp_eq_one_iff] at h2
  norm_num at h2

/-- **The derivative at `y = 0`**: the flat connections `0` and `d (y cos y⁻¹)` are not equivalent.
The functions `exp (y cos y⁻¹)` tend to one, but `y` times the second connection has no limit. -/
theorem not_isGaugeEquivalent_cos :
    ¬ IsGaugeEquivalent (halfFields (𝔸 := ℝ) 0 0 contDiffOn_const contDiffOn_const)
      (halfFields (fun z => Pi.single 3 (Real.cos (z 3)⁻¹ + (z 3)⁻¹ * Real.sin (z 3)⁻¹)) 0
        (contDiffOn_single contDiffOn_cos_inv_add) contDiffOn_const) := by
  rw [isGaugeEquivalent_halfFields_iff]
  rintro ⟨u, v, -, huv, h0⟩
  -- the points on the normal at which the sine is one
  let y : ℕ → ℝ := fun n => (Real.pi / 2 + n * (2 * Real.pi))⁻¹
  have hy0 : ∀ n, 0 < y n := fun n => by have := Real.pi_pos; positivity
  have hy : Tendsto y atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos))
  let p : ℕ → Coord := fun n => y n • Pi.single 3 1
  have hp3 : ∀ n, p n 3 = y n := fun n => by simp [p]
  have hp : Tendsto p atTop (𝓝[{w | 0 < w 3}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hy0 n).trans_eq (hp3 n).symm⟩
    simpa using hy.smul_const (Pi.single 3 1 : Coord)
  have h1 : Tendsto (fun n => u (p n) * (y n * Real.cos (y n)⁻¹ + 1)) atTop (𝓝 0) := by
    refine (((h0 0 rfl).2 3).comp hp).congr fun n => ?_
    have hpos : 0 < p n 3 := (hy0 n).trans_eq (hp3 n).symm
    have h2 := ((huv _ hpos).2 3).1
    have h3 : Real.sin (y n)⁻¹ = 1 := by
      rw [inv_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [Pi.single_eq_same, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add, hp3, h3] at h2
    calc p n 3 * fderiv ℝ u (p n) (Pi.single 3 1)
        = y n * (u (p n) * v (p n) * fderiv ℝ u (p n) (Pi.single 3 1)) := by
          rw [(huv _ hpos).1.1, one_mul, hp3]
      _ = u (p n) * (y n * Real.cos (y n)⁻¹ + 1) := by
          rw [mul_assoc (u _), ← h2]
          field_simp [(hy0 n).ne']
  have h2 : Tendsto (fun n => y n * Real.cos (y n)⁻¹) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n => ‖y n‖) (fun n => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) (by simpa using hy.norm)
  simpa using tendsto_nhds_unique h1 (((h0 0 rfl).1.comp hp).mul (h2.add_const 1))

/-- **The Nahm pole is kept**: the leading coefficients of the connection and of the one-form at
`y = 0` do not change. -/
theorem tendsto_smul_of_isGaugeEquivalent
    (h1 : IsGaugeEquivalent (halfFields f h hf hh) (halfFields f' h' hf' hh')) {z : Coord}
    (hz : z 3 = 0) {s t : Fin 4 → 𝔸} (hs : Tendsto (fun w => w 3 • f w) (𝓝[{w | 0 < w 3}] z) (𝓝 s))
    (ht : Tendsto (fun w => w 3 • h w) (𝓝[{w | 0 < w 3}] z) (𝓝 t)) :
    Tendsto (fun w => w 3 • f' w) (𝓝[{w | 0 < w 3}] z) (𝓝 s) ∧
      Tendsto (fun w => w 3 • h' w) (𝓝[{w | 0 < w 3}] z) (𝓝 t) := by
  obtain ⟨u, v, -, huv, h0⟩ := isGaugeEquivalent_halfFields_iff.1 h1
  obtain ⟨hu, hdu⟩ := h0 z hz
  have hv : Tendsto v (𝓝[{w | 0 < w 3}] z) (𝓝 1) := by
    have hc : ContinuousAt Ring.inverse ((1 : 𝔸ˣ) : 𝔸) := NormedRing.inverse_continuousAt 1
    have h3 := hc.tendsto.comp hu
    rw [Units.val_one, Ring.inverse_one] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact Ring.inverse_unit ⟨_, _, (huv w hw).1.1, (huv w hw).1.2⟩
  constructor <;> refine tendsto_pi_nhds.2 fun μ => ?_
  · have h2 := ((hv.mul (tendsto_pi_nhds.1 hs μ)).mul hu).add (hv.mul (hdu μ))
    rw [one_mul, mul_one, mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Pi.smul_apply, Pi.smul_apply, ((huv w hw).2 μ).1, smul_add, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm]
  · have h2 := (hv.mul (tendsto_pi_nhds.1 ht μ)).mul hu
    rw [one_mul, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Pi.smul_apply, Pi.smul_apply, ((huv w hw).2 μ).2, mul_smul_comm, smul_mul_assoc]

end HalfSpace

end FurtherNotions.NahmPole.GaugeEquivalenceSanity

end
