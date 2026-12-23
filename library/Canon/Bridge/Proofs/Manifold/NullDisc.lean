/-
A smooth thickened disc spanning a null core of an annulus.
-/
import Canon.Bridge.Proofs.Manifold.NullChart
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeDisc
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SpanningDisc
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A smooth disc for a null core of an annulus

The level `H = 0` of a side of a smooth three-manifold is an annulus with collar `ι`, and a map of
the disc into the side spans its core.  Then the core bounds a disc with a chart, which is a smooth
ball, and in this ball the loop theorem of the other part of the library gives a continuous thickened disc which
is standard next to its rim.  It is replaced by a smooth slab, and the result is a smooth thickened
disc which continues through the collar beyond its rim.  No regularity is asked of the map that
spans the core.

## Main results

* `Canon.Smoothing.exists_nullDisc`: the smooth thickened disc.
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- A continuous map whose composite with a local diffeomorphism is a local diffeomorphism is
one. -/
theorem isLocalDiffeomorphAt_of_comp {g : E3 → N} {u : ℂ × ℝ → E3} {x : ℂ × ℝ}
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (u x)) (hu : ContinuousAt u x)
    (hgu : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (g ∘ u) x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ u x := by
  refine (hgu.comp (K := 𝓡 3) (P := E3) hg.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
    ?_
  filter_upwards [hu.eventually hg.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

/-! ### Polar coordinates of a band -/

/-- The polar coordinates of a band about the unit circle, with radial scale `δ`. -/
def bandPolar (δ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  ((1 + δ * p.2) • ((‖p.1‖⁻¹ : ℝ) • p.1), 1 - ‖p.1‖)

/-- The direction of a nonzero complex number has norm one. -/
theorem norm_inv_norm_smul {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 :=
  norm_smul_inv_norm hz

/-- A point of a band at nonzero distance has the distance `1 + δ * s` from the origin. -/
theorem norm_bandPolar_fst {δ : ℝ} {p : ℂ × ℝ} (hp : p.1 ≠ 0) (hs : 0 ≤ 1 + δ * p.2) :
    ‖(bandPolar δ p).1‖ = 1 + δ * p.2 := by
  rw [bandPolar, norm_smul, norm_inv_norm_smul hp, mul_one, Real.norm_of_nonneg hs]

/-- The polar coordinates of a band are injective off the axis. -/
theorem eq_of_bandPolar_eq {δ : ℝ} (hδ : δ ≠ 0) {p q : ℂ × ℝ} (hp : p.1 ≠ 0) (hq : q.1 ≠ 0)
    (hps : 0 < 1 + δ * p.2) (hqs : 0 < 1 + δ * q.2) (h : bandPolar δ p = bandPolar δ q) :
    p = q := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 : ‖p.1‖ = ‖q.1‖ := by linarith
  have h4 := norm_bandPolar_fst hp hps.le
  rw [h, norm_bandPolar_fst hq hqs.le] at h4
  have h5 : p.2 = q.2 := mul_left_cancel₀ hδ (by linarith)
  rw [← h3, h5] at h1
  exact Prod.ext (smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hp))
    (smul_right_injective ℂ hqs.ne' h1)) h5

/-- The polar coordinates of a band are a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_bandPolar {δ : ℝ} (hδ : δ ≠ 0) {p : ℂ × ℝ} (hp : p.1 ≠ 0)
    (hs : 0 < 1 + δ * p.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (bandPolar δ) p := by
  let S : Set (ℂ × ℝ) := {q | q.1 ≠ 0 ∧ 0 < 1 + δ * q.2}
  let T : Set (ℂ × ℝ) := {q | q.1 ≠ 0 ∧ q.2 < 1}
  have hS : IsOpen S := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_const (show Continuous fun q : ℂ × ℝ => 1 + δ * q.2 by fun_prop))
  have hT : IsOpen T := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)
  have hnorm' : ∀ q ∈ T, ‖(1 - q.2) • ((‖q.1‖⁻¹ : ℝ) • q.1)‖ = 1 - q.2 := fun q hq => by
    rw [norm_smul, norm_inv_norm_smul hq.1, mul_one,
      Real.norm_of_nonneg (by linarith [show q.2 < 1 from hq.2])]
  have hcd : ∀ q : ℂ × ℝ, q.1 ≠ 0 →
      ContDiffAt ℝ ∞ (fun r : ℂ × ℝ => (‖r.1‖⁻¹ : ℝ) • r.1) q := fun q hq =>
    ((contDiffAt_fst.norm ℝ hq).inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_fst
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ :=
    { toFun := bandPolar δ
      invFun := fun q => ((1 - q.2) • ((‖q.1‖⁻¹ : ℝ) • q.1), (‖q.1‖ - 1) / δ)
      source := S
      target := T
      map_source' := fun q hq => by
        refine ⟨?_, ?_⟩
        · rw [← norm_pos_iff, norm_bandPolar_fst hq.1 hq.2.le]
          exact hq.2
        · change 1 - ‖q.1‖ < 1
          linarith [norm_pos_iff.2 hq.1]
      map_target' := fun q hq => by
        refine ⟨?_, ?_⟩
        · rw [← norm_pos_iff, hnorm' q hq]
          linarith [show q.2 < 1 from hq.2]
        · change 0 < 1 + δ * ((‖q.1‖ - 1) / δ)
          rw [mul_div_cancel₀ _ hδ, add_sub_cancel]
          exact norm_pos_iff.2 hq.1
      left_inv' := fun q hq => by
        refine Prod.ext ?_ ?_
        · change (1 - (bandPolar δ q).2) • ((‖(bandPolar δ q).1‖⁻¹ : ℝ) • (bandPolar δ q).1) = q.1
          rw [norm_bandPolar_fst hq.1 hq.2.le]
          simp only [bandPolar, sub_sub_cancel, smul_smul]
          field_simp [hq.2.ne', norm_ne_zero_iff.2 hq.1]
          simp
        · change (‖(bandPolar δ q).1‖ - 1) / δ = q.2
          rw [norm_bandPolar_fst hq.1 hq.2.le, add_sub_cancel_left, mul_div_cancel_left₀ _ hδ]
      right_inv' := fun q hq => by
        refine Prod.ext ?_ ?_
        · change (1 + δ * ((‖q.1‖ - 1) / δ)) •
            ((‖(1 - q.2) • ((‖q.1‖⁻¹ : ℝ) • q.1)‖⁻¹ : ℝ) • ((1 - q.2) • ((‖q.1‖⁻¹ : ℝ) • q.1))) =
              q.1
          rw [hnorm' q hq, mul_div_cancel₀ _ hδ, add_sub_cancel, smul_smul, smul_smul, smul_smul]
          have h1 : (1 - q.2) ≠ 0 := by linarith [show q.2 < 1 from hq.2]
          field_simp [norm_ne_zero_iff.2 hq.1]
          simp
        · change 1 - ‖(1 - q.2) • ((‖q.1‖⁻¹ : ℝ) • q.1)‖ = q.2
          rw [hnorm' q hq, sub_sub_cancel]
      open_source := hS
      open_target := hT
      contMDiffOn_toFun := ContDiffOn.contMDiffOn fun q hq =>
        (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).smul (hcd q hq.1)).prodMk
          (contDiffAt_const.sub (contDiffAt_fst.norm ℝ hq.1))).contDiffWithinAt
      contMDiffOn_invFun := ContDiffOn.contMDiffOn fun q hq =>
        (((contDiffAt_const.sub contDiffAt_snd).smul (hcd q hq.1)).prodMk
          (((contDiffAt_fst.norm ℝ hq.1).sub contDiffAt_const).div_const δ)).contDiffWithinAt }
  exact ⟨Φ, ⟨hp, hs⟩, fun _ _ => rfl⟩

/-! ### Charts of cylinders -/

/-- The ball of radius `R` times the interval of half width `τ`, as the target of a chart of the
whole of `ℂ × ℝ`, stretched by `M` in the first factor. -/
def cylinderChart (R τ : ℝ) {M : ℝ} (hM : M ≠ 0) : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
  ((ContinuousLinearEquiv.smulLeft (Units.mk0 M hM)).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ) :
        (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ).toHomeomorph.transOpenPartialHomeomorph
    ((OpenPartialHomeomorph.univBall (0 : ℂ) R).prod (OpenPartialHomeomorph.univBall (0 : ℝ) τ))

variable {R τ M : ℝ}

theorem cylinderChart_apply (hM : M ≠ 0) (x : ℂ × ℝ) :
    cylinderChart R τ hM x = (OpenPartialHomeomorph.univBall (0 : ℂ) R (M • x.1),
      OpenPartialHomeomorph.univBall (0 : ℝ) τ x.2) := by
  simp [cylinderChart]

theorem cylinderChart_source (hM : M ≠ 0) : (cylinderChart R τ hM).source = univ := by
  simp [cylinderChart, OpenPartialHomeomorph.univBall_source]

theorem cylinderChart_target (hR : 0 < R) (hτ : 0 < τ) (hM : M ≠ 0) :
    (cylinderChart R τ hM).target = ball (0 : ℂ) R ×ˢ ball (0 : ℝ) τ := by
  simp [cylinderChart, OpenPartialHomeomorph.univBall_target _ hR,
    OpenPartialHomeomorph.univBall_target _ hτ]

theorem isOpenEmbedding_cylinderChart (hM : M ≠ 0) : IsOpenEmbedding (cylinderChart R τ hM) :=
  (cylinderChart R τ hM).isOpenEmbedding (cylinderChart_source hM)

theorem cylinderChart_mem (hR : 0 < R) (hτ : 0 < τ) (hM : M ≠ 0) (x : ℂ × ℝ) :
    cylinderChart R τ hM x ∈ ball (0 : ℂ) R ×ˢ ball (0 : ℝ) τ :=
  cylinderChart_target hR hτ hM ▸
    (cylinderChart R τ hM).map_source (cylinderChart_source hM ▸ mem_univ x)

/-- The chart of a cylinder is a diffeomorphism onto the cylinder. -/
theorem contDiffOn_cylinderChart_symm (hR : 0 < R) (hτ : 0 < τ) (hM : M ≠ 0) :
    ContDiffOn ℝ ∞ (cylinderChart R τ hM).symm (cylinderChart R τ hM).target := by
  rw [cylinderChart_target hR hτ hM]
  exact ((ContinuousLinearEquiv.smulLeft (Units.mk0 M hM) : ℂ ≃L[ℝ] ℂ).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).symm.contDiff.comp_contDiffOn
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_fst fun _ hq => hq.1).prodMk
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiffOn_snd fun _ hq => hq.2))

theorem contDiff_cylinderChart (hM : M ≠ 0) : ContDiff ℝ ∞ (cylinderChart R τ hM) := by
  rw [show (cylinderChart R τ hM : ℂ × ℝ → ℂ × ℝ) = _ from funext (cylinderChart_apply hM)]
  exact (OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_fst.const_smul M)).prodMk
    (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)

/-- The chart of a cylinder as a partial diffeomorphism. -/
def cylinderDiffeomorph (hR : 0 < R) (hτ : 0 < τ) (hM : M ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toPartialEquiv := (cylinderChart R τ hM).toPartialEquiv
  open_source := (cylinderChart R τ hM).open_source
  open_target := (cylinderChart R τ hM).open_target
  contMDiffOn_toFun := (contDiff_cylinderChart hM).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiffOn_cylinderChart_symm hR hτ hM).contMDiffOn

/-- The distance from the axis in the chart of a cylinder. -/
theorem norm_cylinderChart_fst (hR : 0 < R) (hM : 0 < M) (x : ℂ × ℝ) :
    ‖(cylinderChart R τ hM.ne' x).1‖ = R * (M * ‖x.1‖ / Real.sqrt (1 + (M * ‖x.1‖) ^ 2)) := by
  rw [cylinderChart_apply]
  simp only [OpenPartialHomeomorph.univBall, dif_pos hR]
  simp only [OpenPartialHomeomorph.univUnitBall, Complex.real_smul, Complex.ofReal_inv,
    OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.trans'_apply,
    OpenPartialHomeomorph.coe_mk, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hM, Homeomorph.toOpenPartialHomeomorphOfImageEq_apply, Homeomorph.trans_apply,
    Homeomorph.smulOfNeZero_apply, IsometryEquiv.coe_toHomeomorph,
    IsometryEquiv.vaddConst_apply, vadd_eq_add, add_zero, abs_of_pos hR, norm_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_eq_mul_left_iff]
  exact Or.inl (inv_mul_eq_div _ _)

/-- The function `m ↦ m / √(1 + m ^ 2)` is strictly increasing on the nonnegative numbers. -/
theorem div_sqrt_one_add_sq_lt {m m' : ℝ} (hm : 0 ≤ m) (h : m < m') :
    m / Real.sqrt (1 + m ^ 2) < m' / Real.sqrt (1 + m' ^ 2) := by
  rw [div_lt_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (hm.trans h.le) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith

/-- A cylinder stretched by `8 / η + 1` takes the points far from the axis into the band of
width `η / 2`. -/
theorem lt_norm_cylinderChart_fst {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {x : ℂ × ℝ}
    (hx : 1 / 2 ≤ ‖x.1‖) (hM : 0 < 8 / η + 1) :
    1 - η / 2 < ‖(cylinderChart (1 - η / 8) τ hM.ne' x).1‖ := by
  rw [norm_cylinderChart_fst (by linarith) hM]
  set m := (8 / η + 1) * ‖x.1‖
  have hm : 4 / η ≤ m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hM.le)
    rw [show (8 / η + 1) * (1 / 2) = 4 / η + 1 / 2 by ring]
    linarith
  have hm0 : 0 < m := (div_pos four_pos hη).trans_le hm
  have hs : Real.sqrt (1 + m ^ 2) ≤ m + 1 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : 1 - η / 4 ≤ m / Real.sqrt (1 + m ^ 2) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left hm0.le (Real.sqrt_pos.2 (by positivity)) hs)
    rw [le_div_iff₀ (by linarith)]
    rw [div_le_iff₀ hη] at hm
    nlinarith
  have h3 : 1 - η / 2 < (1 - η / 8) * (1 - η / 4) := by nlinarith
  exact h3.trans_le (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- A thickened disc which is injective and standard next to its rim can be made smooth without
leaving its points next to the rim or its image.  Here `d` is standard where `1 - η / 2 ≤ ‖p.1‖`. -/
theorem exists_smooth_thickenedDisc {d : ℂ × ℝ → N} {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hdc : ContinuousOn d (ball 0 1 ×ˢ Ioo (-1) 1)) (hdi : InjOn d (ball 0 1 ×ˢ Ioo (-1) 1))
    {g : E3 → N} (hg : IsOpenEmbedding g) (hgd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g)
    (hdg : MapsTo d (ball 0 1 ×ˢ Ioo (-1) 1) (range g))
    (hreg : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1, 1 - η / 2 < ‖p.1‖ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ d p) :
    ∃ (R ρ τ : ℝ) (u : ℂ × ℝ → N), 1 - η / 2 < ρ ∧ ρ < R ∧ R < 1 ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧
      (∀ p ∈ ball (0 : ℂ) R ×ˢ Ioo (-τ) τ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ u p) ∧
      InjOn u (ball 0 R ×ˢ Ioo (-τ) τ) ∧
      (∀ p ∈ ball (0 : ℂ) R ×ˢ Ioo (-τ) τ, u p ∈ d '' (ball 0 R ×ˢ Ioo (-1) 1)) ∧
      ∀ p ∈ ball (0 : ℂ) R ×ˢ Ioo (-τ) τ, ρ ≤ ‖p.1‖ → u p = d p := by
  have hdopen : ∀ V ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1, IsOpen V → IsOpen (d '' V) :=
    fun V hV hVo => isOpen_image_of_injOn_of_chartedSpace (n := 3)
      (by simp [Complex.finrank_real_complex]) hVo (hdc.mono hV) (hdi.mono hV)
  have hemb : ∀ {R τ M : ℝ} (hM : M ≠ 0), 0 < R → R ≤ 1 → 0 < τ → τ ≤ 1 →
      IsOpenEmbedding (d ∘ cylinderChart R τ hM) ∧
        ∀ x, cylinderChart R τ hM x ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
    fun {R τ M} hM hR hR1 hτ hτ1 => by
    have hmem : ∀ x, cylinderChart R τ hM x ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun x => by
      obtain ⟨h1, h2⟩ := cylinderChart_mem hR hτ hM x
      rw [Real.ball_eq_Ioo] at h2
      exact ⟨ball_subset_ball hR1 h1, by linarith [h2.1], by linarith [h2.2]⟩
    refine ⟨.of_continuous_injective_isOpenMap
      (hdc.comp_continuous (isOpenEmbedding_cylinderChart hM).continuous hmem)
      (fun x y h => (isOpenEmbedding_cylinderChart hM).injective (hdi (hmem x) (hmem y) h))
      (fun V hV => ?_), hmem⟩
    rw [image_comp]
    exact hdopen _ (by rintro _ ⟨x, -, rfl⟩; exact hmem x)
      ((isOpenEmbedding_cylinderChart hM).isOpenMap _ hV)
  set R : ℝ := 1 - η / 8 with hRdef
  have hR : 0 < R := by linarith
  have hR1 : R < 1 := by linarith
  set M : ℝ := 8 / η + 1
  have hM : 0 < M := by positivity
  set Q := cylinderChart R (1 / 2) hM.ne'
  obtain ⟨hembQ, hmemQ⟩ := hemb (R := R) (τ := 1 / 2) hM.ne' hR hR1.le (by norm_num) (by norm_num)
  have hQball := cylinderChart_mem (τ := 1 / 2) hR (by norm_num) hM.ne'
  set gs := hg.toOpenPartialHomeomorph g
  set h : ℂ × ℝ → E3 := fun x => gs.symm (d (Q x))
  have hgh : g ∘ h = d ∘ Q := funext fun x => by
    obtain ⟨v, hv⟩ := hdg (hmemQ x)
    have : gs.symm (g v) = v := by simp [gs, hg.toOpenPartialHomeomorph_left_inv]
    change g (gs.symm (d (Q x))) = d (Q x)
    rw [← hv, this]
  have hhe : IsOpenEmbedding h := IsOpenEmbedding.of_comp _ hg (hgh ▸ hembQ)
  have hQd : ∀ x, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Q x := fun x =>
    ⟨cylinderDiffeomorph hR (by norm_num) hM.ne', (cylinderChart_source hM.ne').symm ▸ mem_univ x,
      fun _ _ => rfl⟩
  have hhreg : ∀ x : ℂ × ℝ, 1 / 2 ≤ ‖x.1‖ →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ h x := fun x hx =>
    isLocalDiffeomorphAt_of_comp (hgd _) hhe.continuous.continuousAt (hgh ▸
      (hQd x).comp (K := 𝓡 3) (P := N)
        (hreg _ (hmemQ x) (lt_norm_cylinderChart_fst hη hη1 hx hM)))
  obtain ⟨τ₁, G, hτ₁, -, hGd, hGi, hGfar, hGnear⟩ := exists_slabEmbedding hhe hhreg
  obtain ⟨τ, hτ, hτ2, hτpre⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧
      ∀ s, |s| < τ → |(OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 2)).symm s| < τ₁ := by
    have hc := (OpenPartialHomeomorph.continuousOn_univBall_symm (0 : ℝ) (1 / 2)).continuousAt
      (ball_mem_nhds (0 : ℝ) (by norm_num))
    rw [ContinuousAt, OpenPartialHomeomorph.univBall_symm_apply_center] at hc
    obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (ball_mem_nhds 0 hτ₁))
    refine ⟨min τ (1 / 2), lt_min hτ (by norm_num), min_le_right _ _, fun s hs => ?_⟩
    simpa [Real.dist_eq] using h (y := s)
      (by simpa [Real.dist_eq] using hs.trans_le (min_le_left _ _))
  have hsource : ∀ p ∈ ball (0 : ℂ) R ×ˢ Ioo (-τ) τ,
      p ∈ Q.target ∧ Q (Q.symm p) = p ∧ |(Q.symm p).2| < τ₁ := fun p hp => by
    have hs : |p.2| < τ := abs_lt.2 hp.2
    have hm : p ∈ Q.target := by
      rw [cylinderChart_target hR (by norm_num) hM.ne']
      exact ⟨hp.1, by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith⟩
    refine ⟨hm, Q.right_inv hm, ?_⟩
    have h2 : p.2 = OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 2) (Q.symm p).2 := by
      conv_lhs => rw [← Q.right_inv hm]
      rw [cylinderChart_apply]
    have h3 : (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 2)).symm p.2 = (Q.symm p).2 := by
      rw [h2, OpenPartialHomeomorph.left_inv _ (by simp [OpenPartialHomeomorph.univBall_source])]
    rw [← h3]
    exact hτpre _ hs
  set ρ : ℝ := R * (M * (5 / 4) / Real.sqrt (1 + (M * (5 / 4)) ^ 2))
  have hρQ : ∀ x : ℂ × ℝ, ρ ≤ ‖(Q x).1‖ → 5 / 4 ≤ ‖x.1‖ := fun x hx => by
    by_contra! hlt
    rw [norm_cylinderChart_fst hR hM] at hx
    exact (mul_lt_mul_of_pos_left (div_sqrt_one_add_sq_lt (by positivity)
      (mul_lt_mul_of_pos_left hlt hM)) hR).not_ge hx
  have hρeq : ρ = ‖(Q ((5 / 4 : ℂ), 0)).1‖ := by
    rw [norm_cylinderChart_fst hR hM]
    norm_num [ρ]
  have hρR : ρ < R := by
    rw [hρeq]
    exact mem_ball_zero_iff.1 (hQball _).1
  refine ⟨R, ρ, τ, fun p => g (G (Q.symm p)),
    hρeq ▸ lt_norm_cylinderChart_fst hη hη1 (by norm_num) hM, hρR, hR1, hτ, hτ2, fun p hp => ?_,
    fun p hp q hq heq => ?_, fun p hp => ?_, fun p hp hρp => ?_⟩
  · obtain ⟨hm, -, hx2⟩ := hsource p hp
    have hQl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ Q.symm p :=
      ⟨(cylinderDiffeomorph hR (by norm_num) hM.ne').symm, hm, fun _ _ => rfl⟩
    exact (hQl.comp (K := 𝓡 3) (P := E3) (hGd _ hx2)).comp (K := 𝓡 3) (P := N) (hgd _)
  · obtain ⟨-, hQp, hp2⟩ := hsource p hp
    obtain ⟨-, hQq, hq2⟩ := hsource q hq
    rw [← hQp, ← hQq, hGi hp2 hq2 (hg.injective heq)]
  · obtain ⟨-, -, hx2⟩ := hsource p hp
    have hin : ∀ x, Q x ∈ ball (0 : ℂ) R ×ˢ Ioo (-1 : ℝ) 1 := fun x => ⟨(hQball x).1, (hmemQ x).2⟩
    rcases lt_or_ge ‖(Q.symm p).1‖ (5 / 4) with hc | hc
    · obtain ⟨x, -, hx⟩ := hGnear ⟨hx2, hc⟩
      exact ⟨Q x, hin x, by
        change d (Q x) = g (G (Q.symm p))
        rw [← hx]
        exact (congrFun hgh x).symm⟩
    · exact ⟨Q (Q.symm p), hin _, by
        change d (Q (Q.symm p)) = g (G (Q.symm p))
        rw [hGfar _ hc]
        exact (congrFun hgh _).symm⟩
  · obtain ⟨-, hQp, -⟩ := hsource p hp
    change g (G (Q.symm p)) = d p
    rw [hGfar _ (hρQ _ (by rwa [hQp]))]
    exact (congrFun hgh _).trans (congrArg d hQp)

/-- A continuous injection of the plane along the rays which keeps the unit circle and moves along
each ray with speed `c⁻¹` next to it. -/
theorem exists_stretch_along_rays {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 < η) (hη1 : η < 1) :
    ∃ μ : ℂ → ℂ, Continuous μ ∧ Injective μ ∧ (∀ z, ‖z‖ ≤ 1 → ‖μ z‖ ≤ 1) ∧
      (∀ z, ‖μ z‖ = 1 ↔ ‖z‖ = 1) ∧ ∀ z : ℂ, 1 - c * η ≤ ‖z‖ → ‖z‖ ≤ 1 →
        μ z = (1 - (1 - ‖z‖) / c) • ((‖z‖⁻¹ : ℝ) • z) := by
  let m : ℝ → ℝ := fun r => max ((1 - η) * r) (1 - (1 - r) / c)
  have hm : StrictMono m := fun r s hrs => max_lt_max (mul_lt_mul_of_pos_left hrs (by linarith))
    (sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) hc) 1)
  have hm0 : m 0 = 0 := by
    have h1 : 1 ≤ 1 / c := (one_le_div hc).2 hc1
    simp only [m, mul_zero, sub_zero]
    exact max_eq_left (by linarith)
  have hm1 : m 1 = 1 := by
    simp only [m, mul_one, sub_self, zero_div, sub_zero]
    exact max_eq_right (by linarith)
  have hmc : Continuous m := by fun_prop
  have hnorm : ∀ z : ℂ, ‖m ‖z‖ • ((‖z‖⁻¹ : ℝ) • z)‖ = m ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [norm_zero, hm0, zero_smul, norm_zero]
    · rw [norm_smul, norm_inv_norm_smul hz, mul_one,
        Real.norm_of_nonneg (hm0 ▸ hm.monotone (norm_nonneg z))]
  refine ⟨fun z => m ‖z‖ • ((‖z‖⁻¹ : ℝ) • z), continuous_iff_continuousAt.2 fun z => ?_,
    fun z w hzw => ?_, fun z hz => ?_, fun z => ?_, fun z hz hz1 => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, norm_zero, hm0, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hnorm]
      exact (hmc.comp continuous_norm).tendsto' 0 0 (by simp [hm0])
    · exact (hmc.comp continuous_norm).continuousAt.smul
        ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hz)).smul continuousAt_id)
  · have h1 : ‖z‖ = ‖w‖ := hm.injective (by rw [← hnorm z, ← hnorm w]; exact congrArg norm hzw)
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (h1.symm.trans norm_zero)).symm
    · have h2 : 0 < ‖z‖ := norm_pos_iff.2 hz
      simp only [← h1] at hzw
      exact smul_right_injective ℂ (inv_ne_zero h2.ne')
        (smul_right_injective ℂ (hm0 ▸ hm h2).ne' hzw)
  · rw [hnorm, ← hm1]
    exact hm.monotone hz
  · rw [hnorm]
    exact ⟨fun h => hm.injective (h.trans hm1.symm), fun h => h ▸ hm1⟩
  · have h1 : (1 - ‖z‖) / c ≤ η := (div_le_iff₀' hc).2 (by linarith)
    exact congrArg (· • _) (max_eq_right (by nlinarith))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A continuous thickened disc for a null core, which is the band of the collar next to its rim
and is in a smooth ball. -/
theorem exists_disc_eq_bandPolar {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) {W : Set N}
    (hW : IsOpen W) {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) {ι : ℂ × ℝ → N}
    (hinj : InjOn ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1))
    (hd : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p)
    (hιW : MapsTo ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1) W)
    (hιH : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1, H (ι p) = p.2)
    (hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo a b ∧ ι (z, 0) = y)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y})
    (hFι : ∀ z ∈ sphere (0 : ℂ) 1, F z = ι (z, 0)) :
    ∃ (η δ : ℝ) (d : ℂ × ℝ → N) (g : E3 → N), 0 < η ∧ η < 1 / 2 ∧ 0 < δ ∧ a < 1 - δ ∧ 1 + δ < b ∧
      ContinuousOn d (closedBall 0 1 ×ˢ Icc (-1) 1) ∧ InjOn d (closedBall 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo d (closedBall 0 1 ×ˢ Icc (-1) 1) {y | y ∈ W ∧ 0 ≤ H y} ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, H (d p) = 0 ↔ ‖p.1‖ = 1) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 - η / 2 ≤ ‖p.1‖ →
        d p = ι (bandPolar δ p)) ∧
      IsOpenEmbedding g ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g ∧
      MapsTo d (closedBall 0 1 ×ˢ Icc (-1) 1) (range g) := by
  obtain ⟨e, he, he', hsrc, heW, hsides, hrim⟩ :=
    exists_nullChart ha ha1 hb hW hH hinj hd hιW hιH hlevel hF hFW hFι
  set A : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1
  have hA : IsOpen A := (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo
  have hcore : ∀ z : ℂ, ‖z‖ = 1 → ∃ w : ℂ, ‖w‖ = 1 ∧ e (w, 0) = ι (z, 0) := fun z hz => by
    obtain ⟨w, hw, h⟩ := hrim.superset (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))
    exact ⟨w, mem_sphere_zero_iff_norm.1 hw, h⟩
  -- a smooth ball about the disc
  obtain ⟨R, s, hR, hs, hRs⟩ : ∃ R s : ℝ, 1 < R ∧ 0 < s ∧
      ball (0 : ℂ) R ×ˢ ball (0 : ℝ) s ⊆ e.source := by
    obtain ⟨u, v, hu, hv, hDu, h0v, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
      (isCompact_singleton (x := (0 : ℝ))) e.open_source hsrc
    obtain ⟨ε, hε, hεu⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hu hDu
    obtain ⟨s, hs, hsv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    rw [thickening_closedBall hε zero_le_one] at hεu
    exact ⟨ε + 1, s, by linarith, hs, (prod_mono hεu hsv).trans huv⟩
  have hR0 : 0 < R := one_pos.trans hR
  let L : E3 ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Complex.finrank_real_complex])
  set ψ := cylinderChart R s (one_ne_zero (α := ℝ))
  have hψ : ∀ x, ψ x ∈ e.source := fun x => hRs (cylinderChart_mem hR0 hs one_ne_zero x)
  let g : E3 → N := fun x => e (ψ (L x))
  have hg : IsOpenEmbedding g := by
    refine ((L.toHomeomorph.transOpenPartialHomeomorph ψ).trans e).isOpenEmbedding
      (eq_univ_of_forall fun x => ⟨?_, hψ (L x)⟩)
    exact (cylinderChart_source (R := R) (τ := s) (one_ne_zero (α := ℝ))).superset (mem_univ (L x))
  have hgd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun x =>
    ((L.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓘(ℝ, ℂ × ℝ)) (P := ℂ × ℝ)
      ⟨cylinderDiffeomorph hR0 hs one_ne_zero,
        (cylinderChart_source one_ne_zero).superset (mem_univ (L x)), fun _ _ => rfl⟩).comp
      (K := 𝓡 3) (P := N)
      ⟨{ toPartialEquiv := e.toPartialEquiv
         open_source := e.open_source
         open_target := e.open_target
         contMDiffOn_toFun := he
         contMDiffOn_invFun := he' }, hψ (L x), fun _ _ => rfl⟩
  have hDg : ∀ z : ℂ, ‖z‖ ≤ 1 → e (z, 0) ∈ range g := fun z hz => by
    refine ⟨L.symm (ψ.symm (z, 0)), ?_⟩
    change e (ψ (L (L.symm _))) = _
    rw [L.apply_symm_apply, ψ.right_inv ((cylinderChart_target hR0 hs one_ne_zero).superset
      ⟨mem_ball_zero_iff.2 (hz.trans_lt hR), mem_ball_self hs⟩)]
  -- a thin collar in the ball
  obtain ⟨c₀, hc₀, hcg⟩ : ∃ c₀ > 0, ∀ r t : ℝ, |r - 1| < c₀ → |t| < c₀ → ∀ z : ℂ, ‖z‖ = 1 →
      ι (r • z, t) ∈ range g := by
    have hU : IsOpen (A ∩ ι ⁻¹' range g) := ContinuousOn.isOpen_inter_preimage
      (fun p hp => (hd p hp).contMDiffAt.continuousAt.continuousWithinAt) hA hg.isOpen_range
    obtain ⟨c₀, hc₀, h⟩ := Metric.eventually_nhds_iff.1
      ((isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
        (x₀ := ((1 : ℝ), (0 : ℝ))) (P := fun q z => (q.1 • z, q.2) ∈ A ∩ ι ⁻¹' range g)
        fun z hz => by
          have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
          obtain ⟨w, hw, hwz⟩ := hcore z hz1
          have hzU : (z, (0 : ℝ)) ∈ A ∩ ι ⁻¹' range g :=
            ⟨⟨show ‖z‖ ∈ Ioo a b from hz1.symm ▸ ⟨ha1, hb⟩, by simp⟩,
              show ι (z, 0) ∈ range g from hwz ▸ hDg w hw.le⟩
          exact (Continuous.tendsto (by fun_prop) ((((1 : ℝ), (0 : ℝ)), z) : (ℝ × ℝ) × ℂ)
            ).eventually_mem (hU.mem_nhds (by rwa [one_smul])))
    exact ⟨c₀, hc₀, fun r t hr ht z hz => (h (y := (r, t)) (max_lt
      (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq, sub_zero])) z
        (mem_sphere_zero_iff_norm.2 hz)).2⟩
  set c : ℝ := min c₀ (min (1 - a) (b - 1))
  have hc : 0 < c := lt_min hc₀ (lt_min (by linarith) (by linarith))
  have hcle : c ≤ c₀ ∧ c ≤ 1 - a ∧ c ≤ b - 1 := by simp [c]
  set A' : Set (ℂ × ℝ) := {z : ℂ | ‖z‖ ∈ Ioo (1 - c) (1 + c)} ×ˢ Ioo (-1) 1
  have hA' : IsOpen A' := (isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo
  have hcA : ∀ p ∈ A', (p.1, c * p.2) ∈ A ∧ ι (p.1, c * p.2) ∈ range g := fun p hp => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have hp0 : 0 < ‖p.1‖ := by linarith
    refine ⟨⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩, ?_⟩
    have h5 := hcg ‖p.1‖ (c * p.2) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) _ (norm_inv_norm_smul (norm_pos_iff.1 hp0))
    rwa [smul_smul, mul_inv_cancel₀ hp0.ne', one_smul] at h5
  have hinj' : InjOn (fun p => ι (p.1, c * p.2)) A' := fun p hp q hq hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj (hcA p hp).1 (hcA q hq).1 hpq)
    exact Prod.ext h1 (mul_left_cancel₀ hc.ne' h2)
  have hd' : ∀ p ∈ A', IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun p => ι (p.1, c * p.2)) p :=
    fun p hp => by
      let S : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne'))
      exact (S.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := N) (hd _ (hcA p hp).1)
  have : Nonempty N := ⟨F 0⟩
  obtain ⟨ch, hchs, hch⟩ := exists_collarChart hA' hinj' hd'
  -- the part of the ball which meets the level in the thin collar
  let W' : Set N := range g ∩ (W ∩ H ⁻¹' {0}ᶜ ∪ ch.target)
  have hW'W : W' ⊆ W := by
    rintro _ ⟨⟨x, rfl⟩, -⟩
    exact heW (e.map_source (hψ (L x)))
  have hW' : IsOpen W' := hg.isOpen_range.inter
    ((hH.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton).union ch.open_target)
  -- a disc for the core in the ball
  have hθ : ∀ z : ℂ, ‖z‖ = 1 → ι (z, 0) ∈ e.target ∧ ‖(e.symm (ι (z, 0))).1‖ = 1 ∧
      e ((e.symm (ι (z, 0))).1, 0) = ι (z, 0) := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hcore z hz
    have hws : (w, (0 : ℝ)) ∈ e.source := hsrc ⟨mem_closedBall_zero_iff.2 hw.le, rfl⟩
    rw [← hwz, e.left_inv hws]
    exact ⟨e.map_source hws, hw, rfl⟩
  obtain ⟨G, hG, hGθ⟩ := ContinuousMap.exists_forall_mem_restrict_eq (X := ℂ) (Y := ℂ)
    (isClosed_sphere (x := (0 : ℂ)) (ε := 1)) (t := closedBall (0 : ℂ) 1)
    ⟨fun z : sphere (0 : ℂ) 1 => (e.symm (ι (z, 0))).1, continuous_iff_continuousAt.2 fun z => by
      have hz := mem_sphere_zero_iff_norm.1 z.2
      have hzA : ((z : ℂ), (0 : ℝ)) ∈ A :=
        ⟨show ‖(z : ℂ)‖ ∈ Ioo a b from hz.symm ▸ ⟨ha1, hb⟩, by simp⟩
      exact continuousAt_fst.comp (ContinuousAt.comp (g := e.symm) (e.symm.continuousAt (hθ z hz).1)
        ((hd _ hzA).contMDiffAt.continuousAt.comp (f := fun z : sphere (0 : ℂ) 1 =>
          ((z : ℂ), (0 : ℝ))) (by fun_prop)))⟩
    fun z => mem_closedBall_zero_iff.2 (hθ z (mem_sphere_zero_iff_norm.1 z.2)).2.1.le
  have hGs : ∀ z, (G z, (0 : ℝ)) ∈ e.source := fun z => hsrc ⟨hG z, rfl⟩
  have hGe : ∀ z : ℂ, ‖z‖ = 1 → e (G z, 0) = ι (z, 0) := fun z hz => by
    have h : G z = (e.symm (ι (z, 0))).1 :=
      DFunLike.congr_fun hGθ (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : sphere (0 : ℂ) 1)
    rw [h, (hθ z hz).2.2]
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → (z, (0 : ℝ)) ∈ A' := fun z hz =>
    ⟨show ‖z‖ ∈ Ioo (1 - c) (1 + c) from hz.symm ▸ ⟨by linarith, by linarith⟩, by simp⟩
  obtain ⟨T, K, η, δ, d, hη, hη2, hδ, -, haδ, hδb, -, -, -, -, -, hT0, -, hdc, hdi, hdW, hdH,
    hdform, -, -⟩ := exists_edgeDisc (a := 1 - c) (b := 1 + c) (by linarith) (by linarith)
      (by linarith) hW' (H := fun y => c⁻¹ * H y) (contMDiffOn_const.mul (hH.mono hW'W)) hinj' hd'
      (fun p hp => ⟨(hcA p hp).2, Or.inr (hch p ▸ ch.map_source (hchs ▸ hp))⟩)
      (fun p hp => by rw [hιH _ (hcA p hp).1, inv_mul_cancel_left₀ hc.ne'])
      (fun y hy hy0 => by
        have hH0 : H y = 0 := (mul_eq_zero.1 hy0).resolve_left (inv_ne_zero hc.ne')
        have hyc := hy.2.resolve_left fun h => h.2 hH0
        have hq := hchs.subset (ch.map_target hyc)
        have hqy := (hch _).symm.trans (ch.right_inv hyc)
        have hq0 := hιH _ (hcA _ hq).1
        rw [hqy, hH0] at hq0
        refine ⟨(ch.symm y).1, hq.1, ?_⟩
        rw [mul_zero, hq0]
        exact hqy)
      (F := fun z => e (G z, 0)) (e.continuousOn.comp (by fun_prop) fun z _ => hGs z)
      (fun z _ => by
        obtain ⟨h1, h2⟩ := hsides _ (hGs z)
        have hle : ‖G z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hG z)
        have h0 : 0 ≤ H (e (G z, 0)) :=
          hle.lt_or_eq.elim (fun h => (h1.2 h).le) fun h => (h2.2 h).ge
        refine ⟨⟨hDg _ hle, ?_⟩, mul_nonneg (inv_pos.2 hc).le h0⟩
        by_cases h3 : H (e (G z, 0)) = 0
        · obtain ⟨w, hw, hwz⟩ :=
            hrim.subset (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (h2.1 h3)))
          have h4 := ch.map_source (hchs.superset (hcirc w (mem_sphere_zero_iff_norm.1 hw)))
          rw [hch, mul_zero] at h4
          exact Or.inr (show e (G z, 0) ∈ ch.target from
            (show ι (w, 0) = e (G z, 0) from hwz) ▸ h4)
        · exact Or.inl ⟨heW (e.map_source (hGs z)), h3⟩)
      (fun z hz => by
        rw [hGe z (mem_sphere_zero_iff_norm.1 hz), mul_zero])
  obtain ⟨μ, hμ, hμi, hμ1, hμ2, hμform⟩ :=
    exists_stretch_along_rays hc (by linarith) (half_pos hη) (by linarith)
  have hμD : MapsTo (fun p : ℂ × ℝ => (μ p.1, p.2)) (closedBall 0 1 ×ˢ Icc (-1) 1)
      (closedBall 0 1 ×ˢ Icc (-1) 1) := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 (hμ1 _ (mem_closedBall_zero_iff.1 hp.1)), hp.2⟩
  refine ⟨c * η, δ, fun p => d (μ p.1, p.2), g, mul_pos hc hη, by nlinarith, hδ, by linarith,
    by linarith, hdc.comp (by fun_prop) hμD, fun p hp q hq hpq => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp hp1 => ?_, hg, hgd, fun p hp => (hdW (hμD hp)).1.1⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hdi (hμD hp) (hμD hq) hpq)
    exact Prod.ext (hμi h1) h2
  · obtain ⟨h1, h2⟩ := hdW (hμD hp)
    exact ⟨hW'W h1, (mul_nonneg_iff_of_pos_left (inv_pos.2 hc)).1 h2⟩
  · rw [← hμ2, ← hdH _ (hμD hp), mul_eq_zero, or_iff_right (inv_ne_zero hc.ne')]
  · have hle : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1
    have hr : (1 - ‖p.1‖) / c ≤ η / 2 := (div_le_iff₀' hc).2 (by linarith)
    have h := hdform ((‖p.1‖⁻¹ : ℝ) • p.1) (norm_inv_norm_smul fun h => by
      rw [h, norm_zero] at hp1
      nlinarith) ((1 - ‖p.1‖) / c) ⟨div_nonneg (by linarith) hc.le, by linarith⟩ p.2 hp.2
    rw [hT0 _ hr, mul_div_cancel₀ _ hc.ne'] at h
    change d (μ p.1, p.2) = _
    rw [hμform _ (by linarith) hle]
    exact h

/-- **A smooth disc for a null core.**  The level `H = 0` in `W` is the annulus of a collar `ι`
and `F` spans its core in the side `0 ≤ H`.  Then there is a smooth thickened disc `e`, embedded
in `W`, defined on a thickened open disc of radius `2`, which is above the level inside the unit
disc and is the band of scale `δ` of the collar next to the unit circle and beyond it. -/
theorem exists_nullDisc {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) {W : Set N}
    (hW : IsOpen W) {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) {ι : ℂ × ℝ → N}
    (hinj : InjOn ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1))
    (hd : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p)
    (hιW : MapsTo ι ({z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1) 1) W)
    (hιH : ∀ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1, H (ι p) = p.2)
    (hlevel : ∀ y ∈ W, H y = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo a b ∧ ι (z, 0) = y)
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y})
    (hFι : ∀ z ∈ sphere (0 : ℂ) 1, F z = ι (z, 0)) :
    ∃ (r₀ δ τ : ℝ) (e : ℂ × ℝ → N), 0 < r₀ ∧ r₀ < 1 ∧ 0 < δ ∧ 0 < τ ∧
      (∀ p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ, 1 - r₀ ≤ ‖p.1‖ →
        bandPolar δ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1 ∧ e p = ι (bandPolar δ p)) ∧
      (∀ p ∈ ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e p) ∧
      InjOn e (ball 0 2 ×ˢ Ioo (-τ) τ) ∧
      MapsTo e (ball 0 2 ×ˢ Ioo (-τ) τ) W ∧
      ∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ, 0 < H (e p) := by
  obtain ⟨η, δ, d, g, hη, hη2, hδ, haδ, hδb, hdc, hdi, hdW, hdH, hband, hg, hgd, hdg⟩ :=
    exists_disc_eq_bandPolar ha ha1 hb hW hH hinj hd hιW hιH hlevel hF hFW hFι
  have hDsub : ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ closedBall 0 1 ×ˢ Icc (-1) 1 :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  -- the band
  have hdom : ∀ p : ℂ × ℝ, 1 - η / 2 < ‖p.1‖ → ‖p.1‖ < 2 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p.1 ≠ 0 ∧ 0 < 1 + δ * p.2 ∧
        bandPolar δ p ∈ {z : ℂ | ‖z‖ ∈ Ioo a b} ×ˢ Ioo (-1 : ℝ) 1 := fun p h1 h2 h3 => by
    have hn : p.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
    have hs : 0 < 1 + δ * p.2 := by nlinarith [h3.1]
    refine ⟨hn, hs, ?_, ?_, ?_⟩
    · change _ ∈ Ioo a b
      rw [norm_bandPolar_fst hn hs.le]
      constructor <;> nlinarith [h3.1, h3.2]
    · change -1 < 1 - ‖p.1‖
      linarith
    · change 1 - ‖p.1‖ < 1
      linarith
  have hpos : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1, 0 < H (d p) := fun p hp =>
    (hdW (hDsub hp)).2.lt_of_ne fun h =>
      (mem_ball_zero_iff.1 hp.1).ne ((hdH p (hDsub hp)).1 h.symm)
  have hbandreg : ∀ p : ℂ × ℝ, 1 - η / 2 < ‖p.1‖ → ‖p.1‖ < 2 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (ι ∘ bandPolar δ) p := fun p h1 h2 h3 => by
    obtain ⟨hn, hs, hm⟩ := hdom p h1 h2 h3
    exact (isLocalDiffeomorphAt_bandPolar hδ.ne' hn hs).comp (K := 𝓡 3) (P := N) (hd _ hm)
  obtain ⟨R, ρ, τ, u, hρ, hρR, hR1, hτ, hτ2, hud, hui, huim, hufar⟩ :=
    exists_smooth_thickenedDisc hη (by linarith) (hdc.mono hDsub) (hdi.mono hDsub) hg hgd
      (hdg.mono_left hDsub) fun p hp hp1 =>
        (hbandreg p hp1 (by linarith [mem_ball_zero_iff.1 hp.1]) hp.2).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp,
            (isOpen_lt continuous_const continuous_fst.norm).mem_nhds hp1] with y hy hy1
          exact hband y (hDsub hy) (le_of_lt hy1))
  set V := ball (0 : ℂ) 2 ×ˢ Ioo (-τ) τ
  have hV1 : ∀ p ∈ V, p.2 ∈ Ioo (-1 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let e : ℂ × ℝ → N := fun p => if ‖p.1‖ < R then u p else ι (bandPolar δ p)
  have hin : ∀ p ∈ V, ‖p.1‖ < R → p ∈ ball (0 : ℂ) R ×ˢ Ioo (-τ) τ := fun p hp h =>
    ⟨mem_ball_zero_iff.2 h, hp.2⟩
  have hsub : ball (0 : ℂ) R ×ˢ Ioo (-1 : ℝ) 1 ⊆ ball 0 1 ×ˢ Ioo (-1) 1 :=
    prod_mono_left (ball_subset_ball hR1.le)
  have hfar : ∀ p ∈ V, ρ ≤ ‖p.1‖ → e p = ι (bandPolar δ p) := fun p hp hp1 => by
    change ite _ _ _ = _
    split_ifs with hlt
    · rw [hufar p (hin p hp hlt) hp1]
      exact hband p ⟨mem_closedBall_zero_iff.2 (by linarith), Ioo_subset_Icc_self (hV1 p hp)⟩
        (by linarith)
    · rfl
  have hlt2 : ∀ p ∈ V, ‖p.1‖ < 2 := fun p hp => mem_ball_zero_iff.1 hp.1
  have hH' : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ, 0 < H (e p) := fun p hp => by
    have hpV : p ∈ V := ⟨ball_subset_ball one_le_two hp.1, hp.2⟩
    by_cases hlt : ‖p.1‖ < R
    · obtain ⟨x, hx, hxu⟩ := huim p (hin p hpV hlt)
      rw [show e p = u p from if_pos hlt, ← hxu]
      exact hpos x (hsub hx)
    · rw [hfar p hpV (by linarith),
        hιH _ (hdom p (by linarith) (hlt2 p hpV) (hV1 p hpV)).2.2]
      change 0 < 1 - ‖p.1‖
      linarith [mem_ball_zero_iff.1 hp.1]
  refine ⟨1 - ρ, δ, τ, e, by linarith, by linarith, hδ, hτ,
    fun p hp h => ⟨(hdom p (by linarith) (hlt2 p hp) (hV1 p hp)).2.2, hfar p hp (by linarith)⟩,
    fun p hp => ?_, ?_, fun p hp => ?_, hH'⟩
  · -- the disc is regular
    rcases lt_or_ge ‖p.1‖ R with hlt | hge
    · refine (hud p (hin p hp hlt)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hlt] with q hq
      exact if_pos hq
    · refine (hbandreg p (by linarith) (hlt2 p hp) (hV1 p hp)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp,
        (isOpen_lt continuous_const continuous_fst.norm).mem_nhds (hρR.trans_le hge)] with q hq hq1
      exact hfar q hq (le_of_lt hq1)
  · -- the disc is embedded
    have hout : ∀ p ∈ V, R ≤ ‖p.1‖ → ∀ q ∈ V, ‖q.1‖ < R → e p ≠ e q := by
      intro p hp hp1 q hq hq1 heq
      obtain ⟨x, hx, hxu⟩ := huim q (hin q hq hq1)
      rw [hfar p hp (hρR.le.trans hp1), show e q = u q from if_pos hq1, ← hxu] at heq
      rcases lt_or_ge 1 ‖p.1‖ with hp2 | hp2
      · have h0 := hpos x (hsub hx)
        rw [← heq, hιH _ (hdom p (by linarith) (hlt2 p hp) (hV1 p hp)).2.2] at h0
        linarith [show (0 : ℝ) < 1 - ‖p.1‖ from h0]
      · have hpD : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨mem_closedBall_zero_iff.2 hp2, Ioo_subset_Icc_self (hV1 p hp)⟩
        rw [← hband p hpD (by linarith)] at heq
        rw [hdi hpD (hDsub (hsub hx)) heq] at hp1
        linarith [mem_ball_zero_iff.1 hx.1]
    intro p hp q hq heq
    rcases lt_or_ge ‖p.1‖ R with hp1 | hp1 <;> rcases lt_or_ge ‖q.1‖ R with hq1 | hq1
    · rw [show e p = u p from if_pos hp1, show e q = u q from if_pos hq1] at heq
      exact hui (hin p hp hp1) (hin q hq hq1) heq
    · exact absurd heq.symm (hout q hq hq1 p hp hp1)
    · exact absurd heq (hout p hp hp1 q hq hq1)
    · rw [hfar p hp (hρR.le.trans hp1), hfar q hq (hρR.le.trans hq1)] at heq
      obtain ⟨hp0, hps, hpm⟩ := hdom p (by linarith) (hlt2 p hp) (hV1 p hp)
      obtain ⟨hq0, hqs, hqm⟩ := hdom q (by linarith) (hlt2 q hq) (hV1 q hq)
      exact eq_of_bandPolar_eq hδ.ne' hp0 hq0 hps hqs (hinj hpm hqm heq)
  · -- the disc is in the open set
    rcases lt_or_ge ‖p.1‖ R with hlt | hge
    · obtain ⟨x, hx, hxu⟩ := huim p (hin p hp hlt)
      rw [show e p = u p from if_pos hlt, ← hxu]
      exact (hdW (hDsub (hsub hx))).1
    · rw [hfar p hp (hρR.le.trans hge)]
      exact hιW (hdom p (by linarith) (hlt2 p hp) (hV1 p hp)).2.2

end Canon.Smoothing

end
