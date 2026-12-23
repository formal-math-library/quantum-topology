/-
Tubes about the rims of discs, in the coordinates of the discs.
-/
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold.LeftInverse

/-!
# Tubes about the rims of discs

A link whose components are the unit circles of charts with values in `ℂ × ℝ` has a tube that is a
standard solid torus in these charts: its circles of half the radius are round circles about the
points of the unit circle.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.rimMap`: the standard solid torus about the unit circle.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_preservesOrientation_reflect`: reflections of the discs of
  a tube make it preserve the orientation.
* `ComparisonTheorems.SkeinHermitianForm.exists_rimTube`: the tube.
-/

open Set Metric Function Topology Knot
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- The open disc of radius one half is shrunk onto the open disc of radius `1 / √(4 + S)`. -/
theorem exists_radialShrink_eq {S : ℝ} {z : ℂ} (hz : (4 + S) * Complex.normSq z < 1) :
    ∃ w, ‖w‖ < 1 / 2 ∧ radialShrink S w = z := by
  have h0 := Complex.normSq_nonneg z
  have h1 : 0 < 1 - S * Complex.normSq z := by nlinarith
  have h2 : Complex.normSq (radialGrow S z) = Complex.normSq z / (1 - S * Complex.normSq z) := by
    rw [radialGrow, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, inv_pow,
      Real.sq_sqrt h1.le]
    field_simp
  refine ⟨radialGrow S z, ?_, ?_⟩
  · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← Complex.normSq_eq_norm_sq, h2, div_lt_iff₀ h1]
    linarith
  · have h3 : 1 + S * Complex.normSq (radialGrow S z) = (1 - S * Complex.normSq z)⁻¹ := by
      rw [h2]
      field_simp
      ring
    rw [radialShrink, h3, Real.sqrt_inv, inv_inv, radialGrow, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- The circle of radius one half is shrunk to the circle of radius `1 / √(4 + S)`. -/
theorem radialShrink_half_exp {S : ℝ} (φ : ℝ) :
    radialShrink S (Complex.exp (φ * Complex.I) / 2) =
      ((√(4 + S))⁻¹ : ℝ) * Complex.exp (φ * Complex.I) := by
  have h1 : √(1 + S * Complex.normSq (Complex.exp (φ * Complex.I) / 2)) = √(4 + S) / 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_exp_ofReal_mul_I,
      show 1 + S * (1 / ‖(2 : ℂ)‖) ^ 2 = (4 + S) / 2 ^ 2 by norm_num; ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [radialShrink, h1, Complex.real_smul]
  push_cast
  field_simp

/-- The shrinking maps commute with the reflection in the imaginary axis. -/
theorem radialShrink_reflect {S δ : ℝ} (hδ : |δ| = 1) (w : ℂ) :
    radialShrink S ⟨δ * w.re, w.im⟩ = ⟨δ * (radialShrink S w).re, (radialShrink S w).im⟩ := by
  have h1 : δ * δ = 1 := by rw [← abs_mul_abs_self, hδ, one_mul]
  have h2 : Complex.normSq ⟨δ * w.re, w.im⟩ = Complex.normSq w := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    linear_combination (w.re * w.re) * h1
  rw [radialShrink, h2, radialShrink]
  exact Complex.ext (by simp [mul_left_comm]) (by simp)

/-- The coordinates of a tube about the unit circle `u` of the plane in `ℂ × ℝ`. -/
def rimMap (S : ℝ) (u : ℝ → ℂ) (p : ℝ × ℂ) : ℂ × ℝ :=
  ((1 + (radialShrink S p.2).im) • u p.1, (radialShrink S p.2).re)

section RimMap

variable {S : ℝ} {u : ℝ → ℂ}

/-- A shrunk point has norm less than `1 / √S`. -/
theorem norm_radialShrink_lt {τ : ℝ} (hτ : 0 < τ) (w : ℂ) : ‖radialShrink (τ ^ 2)⁻¹ w‖ < τ := by
  have h := mul_normSq_radialShrink_lt (s := (τ ^ 2)⁻¹) (by positivity) w
  rw [Complex.normSq_eq_norm_sq, inv_mul_lt_iff₀ (by positivity), mul_one] at h
  exact lt_of_pow_lt_pow_left₀ 2 hτ.le h

/-- The first coordinate of a point of the tube has positive norm. -/
theorem one_add_im_radialShrink_pos {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (w : ℂ) :
    0 < 1 + (radialShrink (τ ^ 2)⁻¹ w).im := by
  have h := (Complex.abs_im_le_norm _).trans_lt (norm_radialShrink_lt hτ w)
  linarith [(abs_lt.1 h).1]

/-- The coordinates are smooth. -/
theorem contDiff_rimMap (hS : 0 ≤ S) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (rimMap S u) := by
  have h := contDiff_radialShrink (g := fun _ : ℝ × ℂ => S) contDiff_const contDiff_snd fun _ => hS
  exact ((contDiff_const.add (Complex.imCLM.contDiff.comp h)).smul (hu.comp contDiff_fst)).prodMk
    (Complex.reCLM.contDiff.comp h)

/-- The coordinates have injective differential. -/
theorem fderiv_rimMap_injective (hS : 0 ≤ S) (hu : ContDiff ℝ ∞ u) (h1 : ∀ t, ‖u t‖ = 1)
    (hd : ∀ t, deriv u t ≠ 0) {p : ℝ × ℂ} (hp : 0 < 1 + (radialShrink S p.2).im) :
    Injective (fderiv ℝ (rimMap S u) p) := by
  have hR : HasFDerivAt (radialShrink S) (fderiv ℝ (radialShrink S) p.2) p.2 :=
    ((contDiff_radialShrink (g := fun _ : ℂ => S) contDiff_const contDiff_id
      (fun _ => hS)).differentiable (by simp) p.2).hasFDerivAt
  have hf : HasFDerivAt (rimMap S u) (fderiv ℝ (rimMap S u) p) p :=
    ((contDiff_rimMap hS hu).differentiable (by simp) p).hasFDerivAt
  rw [injective_iff_map_eq_zero]
  intro v hv
  -- the radius and the height determine the shrunk point
  have hv2 : v.2 = 0 := by
    let Q : ℂ × ℝ → ℂ := fun q => (q.2 : ℂ) + ((‖q.1‖ - 1 : ℝ) : ℂ) * Complex.I
    have hne : (rimMap S u p).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, rimMap, norm_smul, h1, mul_one]
      exact norm_ne_zero_iff.2 hp.ne'
    have hQ : DifferentiableAt ℝ Q (rimMap S u p) := by
      have h2 : DifferentiableAt ℝ (fun q : ℂ × ℝ => ‖q.1‖) (rimMap S u p) :=
        differentiableAt_fst.norm ℝ hne
      exact (Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd).add
        ((Complex.ofRealCLM.differentiableAt.comp _ (h2.sub_const 1)).mul_const _)
    have hev : Q ∘ rimMap S u =ᶠ[𝓝 p] fun q => radialShrink S q.2 := by
      have h2 : Continuous fun q : ℝ × ℂ => 1 + (radialShrink S q.2).im :=
        continuous_const.add (Complex.continuous_im.comp (contDiff_radialShrink (g := fun _ => S)
          contDiff_const contDiff_snd fun _ => hS).continuous)
      filter_upwards [h2.continuousAt.eventually_mem (Ioi_mem_nhds hp)] with q hq
      have h3 : ‖(1 + (radialShrink S q.2).im) • u q.1‖ - 1 = (radialShrink S q.2).im := by
        rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (le_of_lt hq), add_sub_cancel_left]
      show ((radialShrink S q.2).re : ℂ) +
        ((‖(1 + (radialShrink S q.2).im) • u q.1‖ - 1 : ℝ) : ℂ) * Complex.I = _
      rw [h3, Complex.re_add_im]
    have h4 := (hQ.hasFDerivAt.comp p hf).unique
      ((hR.comp p hasFDerivAt_snd).congr_of_eventuallyEq hev)
    have h5 := congrArg (fun D : ℝ × ℂ →L[ℝ] ℂ => D v) h4
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h5
    exact fderiv_radialShrink_injective hS p.2 (h5.symm.trans (map_zero _).symm)
  have h2 : HasDerivAt (fun t => rimMap S u (t, p.2)) (fderiv ℝ (rimMap S u) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 hf
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h3 : HasDerivAt (fun t => rimMap S u (t, p.2))
      ((1 + (radialShrink S p.2).im) • deriv u p.1, 0) p.1 :=
    ((hu.differentiable (by simp) p.1).hasDerivAt.const_smul (1 + (radialShrink S p.2).im)).prodMk
      (hasDerivAt_const p.1 (radialShrink S p.2).re)
  have h4 : v.1 • fderiv ℝ (rimMap S u) p (1, 0) = 0 := by
    rw [← map_smul, ← hv]
    exact congrArg _ (Prod.ext (by simp) (by simp [hv2]))
  rw [h2.unique h3] at h4
  have h5 := (smul_eq_zero.1 h4).resolve_right fun h6 =>
    smul_ne_zero hp.ne' (hd p.1) (congrArg Prod.fst h6)
  exact Prod.ext h5 hv2

end RimMap

section Flip

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The reflection of the disc coordinate in the imaginary axis. -/
def discReflect : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))

/-- The reflection reverses the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_discReflect (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      discReflect p := by
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ p _ _).2 (Or.inr ⟨?_, rfl⟩)
  rw [discReflect.fderiv, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [discReflect, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

/-- Reflecting the discs of some components makes a tube preserve a given orientation. -/
theorem exists_preservesOrientation_reflect (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (δ : Fin n → ℝ) (T' : Tube L), (∀ i, |δ i| = 1) ∧ T'.PreservesOrientation o ∧
      ∀ i t w, T' i (t, w) = T i (t, ⟨δ i * w.re, w.im⟩) := by
  classical
  let P : Fin n → Prop := fun i => (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).Preserves o (T i)
  let c : Fin n → (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := fun i =>
    if P i then ContinuousLinearEquiv.refl ℝ _ else discReflect
  have hc : ∀ i t w, c i (t, w) = (t, ⟨(if P i then 1 else -1) * w.re, w.im⟩) := fun i t w => by
    by_cases hi : P i
    · simp [c, hi]
    · simp only [c, if_neg hi, discReflect]
      exact Prod.ext rfl (Complex.ext (by simp) (by simp))
  let T' : Tube L :=
    { toFun := fun i p => T i (c i p)
      contMDiff' := fun i => Tube.contMDiff_comp_cle (T.contMDiff i) (c i)
      periodic' := fun i t w => by rw [hc, hc, T.periodic]
      mfderiv_injective' := fun i p =>
        Tube.mfderiv_comp_cle_injective (T.contMDiff i) (c i) p (T.mfderiv_injective i _)
      injective' := fun i j s t w w' h => by
        rw [hc, hc] at h
        obtain ⟨rfl, h1, h2⟩ := T.injective h
        refine ⟨rfl, ?_, h2⟩
        have h3 := congrArg Prod.snd ((c i).injective (a₁ := (0, w)) (a₂ := (0, w'))
          (by rw [hc, hc, h1]))
        exact h3
      core' := fun i t => by
        rw [hc, Complex.zero_re, Complex.zero_im, mul_zero]
        exact T.core i t }
  refine ⟨fun i => if P i then 1 else -1, T', fun i => ?_, fun i p => ?_, fun i t w =>
    congrArg (T i) (hc i t w)⟩
  · by_cases hi : P i <;> simp [hi]
  · by_cases hi : P i
    · have : T' i = T i := funext fun p => by
        show T i (c i p) = T i p
        simp [c, hi]
      rw [this]
      exact hi p
    · have : T' i = T i ∘ discReflect := funext fun p => by
        show T i (c i p) = T i (discReflect p)
        simp [c, hi]
      rw [this]
      have h := (T.preserves_or_preserves_neg i o Manifold3.stdOrientationRealComplex).resolve_left
        hi
      rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg] at h
      exact (h (discReflect p)).comp (preservesAt_discReflect p)
        ((T.contMDiff_self i _).mdifferentiableAt (by simp))
        discReflect.differentiableAt.mdifferentiableAt

end Flip

section Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A component of a link that is the rim of a disc, in the coordinates of the disc. -/
theorem exists_angle (L : Link (𝓡 3) M n) (i : Fin n) {e : OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target)
    (hs : closedBall (0 : ℂ) 1 ×ˢ {0} ⊆ e.source)
    (hr : (fun z : ℂ => e (z, 0)) '' sphere 0 1 = range (L i)) :
    ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ (∀ t, ‖u t‖ = 1) ∧ (∀ t, deriv u t ≠ 0) ∧
      (∀ t, e (u t, 0) = L i t) ∧ ∀ z, ‖z‖ = 1 → ∃ t, u t = z := by
  have hz : ∀ z : ℂ, ‖z‖ = 1 → (z, (0 : ℝ)) ∈ e.source := fun z hz =>
    hs ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  have hL : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ e (z, 0) = L i t := fun t => by
    obtain ⟨z, hz, hzt⟩ := hr.superset (mem_range_self t)
    exact ⟨z, mem_sphere_zero_iff_norm.1 hz, hzt⟩
  choose u hu1 hu using hL
  have hue : ∀ t, e.symm (L i t) = (u t, 0) := fun t => by
    rw [← hu t, e.left_inv (hz _ (hu1 t))]
  have htar : ∀ t, L i t ∈ e.target := fun t => hu t ▸ e.map_source (hz _ (hu1 t))
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ fun t => e.symm (L i t) := fun t =>
    (he'.contMDiffAt (e.open_target.mem_nhds (htar t))).comp t (L.contMDiff i t)
  have husm : ContDiff ℝ ∞ u := by
    have h1 := hsm.contDiff.fst
    simpa only [hue] using h1
  refine ⟨u, husm, hu1, fun t hd => ?_, hu, fun z hz1 => ?_⟩
  · have h1 : HasFDerivAt (fun s => (u s, (0 : ℝ))) (0 : ℝ →L[ℝ] ℂ × ℝ) t := by
      have h2 := ((husm.differentiable (by simp) t).hasDerivAt.prodMk
        (hasDerivAt_const t (0 : ℝ))).hasFDerivAt
      rw [hd] at h2
      exact h2.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))
    have h2 := ((he.contMDiffAt (e.open_source.mem_nhds (hz _ (hu1 t)))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp t h1.hasMFDerivAt
    rw [show e ∘ (fun s => (u s, (0 : ℝ))) = L i from funext hu] at h2
    exact L.mfderiv_ne_zero i t (h2.mfderiv.trans (ContinuousLinearMap.comp_zero _))
  · obtain ⟨t, ht⟩ := hr.subset ⟨z, mem_sphere_zero_iff_norm.2 hz1, rfl⟩
    refine ⟨t, ?_⟩
    have h1 := congrArg e.symm (hu t |>.trans ht)
    rw [e.left_inv (hz _ (hu1 t)), e.left_inv (hz _ hz1)] at h1
    exact congrArg Prod.fst h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of a link that are the rims of disjoint discs have a tube that is standard in the
coordinates of the discs. -/
theorem exists_rimTube (L : Link (𝓡 3) M n) (e : Fin n → OpenPartialHomeomorph (ℂ × ℝ) M)
    (he : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e i) (e i).source)
    (he' : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (e i).symm (e i).target) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ < 1) (hs : ∀ i, closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-τ) τ ⊆ (e i).source)
    (hd : ∀ i j, ∀ p ∈ closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-τ) τ,
      ∀ q ∈ closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-τ) τ, e i p = e j q → i = j ∧ p = q)
    (hr : ∀ i, (fun z : ℂ => e i (z, 0)) '' sphere 0 1 = range (L i)) :
    ∃ (u : Fin n → ℝ → ℂ) (T : Tube L), (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ i t, ‖u i t‖ = 1) ∧
      (∀ i t t', u i t = u i t' ↔ Complex.exp (t * Complex.I) = Complex.exp (t' * Complex.I)) ∧
      (∀ i z, ‖z‖ = 1 → ∃ t, u i t = z) ∧ ∀ i p, T i p = e i (rimMap (τ ^ 2)⁻¹ (u i) p) := by
  have hdisc : ∀ i, closedBall (0 : ℂ) 1 ×ˢ {0} ⊆ (e i).source := fun i p hp =>
    hs i ⟨closedBall_subset_closedBall (by linarith) hp.1, by
      rw [show p.2 = 0 from hp.2]; exact ⟨by linarith, hτ.le⟩⟩
  choose u hu hu1 hu' hue hus using fun i => exists_angle L i (he i) (he' i) (hdisc i) (hr i)
  have hS : (0 : ℝ) ≤ (τ ^ 2)⁻¹ := by positivity
  have hmem : ∀ i p, rimMap (τ ^ 2)⁻¹ (u i) p ∈ closedBall (0 : ℂ) (1 + τ) ×ˢ Icc (-τ) τ := by
    intro i p
    have h1 := norm_radialShrink_lt hτ p.2
    have h2 := one_add_im_radialShrink_pos hτ hτ1 p.2
    refine ⟨?_, abs_le.1 ((Complex.abs_re_le_norm _).trans h1.le)⟩
    rw [mem_closedBall_zero_iff, rimMap, norm_smul, hu1, mul_one, Real.norm_of_nonneg h2.le]
    linarith [(Complex.im_le_norm (radialShrink (τ ^ 2)⁻¹ p.2)).trans h1.le]
  have hz : ∀ i t, (u i t, (0 : ℝ)) ∈ (e i).source := fun i t =>
    hdisc i ⟨mem_closedBall_zero_iff.2 (hu1 i t).le, rfl⟩
  have huper : ∀ i t t', u i t = u i t' ↔ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := fun i t t' => by
    constructor
    · intro h
      have h1 : L i t = L i t' := by rw [← hue, ← hue, h]
      exact (L.injective h1).2
    · rintro ⟨k, hk⟩
      have h1 : L i t = L i t' := by
        rw [show t = t' + k * (2 * Real.pi) by linarith]
        exact (L.periodic i).int_mul k t'
      rw [← hue, ← hue] at h1
      exact congrArg Prod.fst ((e i).injOn (hz i t) (hz i t') h1)
  have hat : ∀ i p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (e i) (rimMap (τ ^ 2)⁻¹ (u i) p) := fun i p =>
    (he i).contMDiffAt ((e i).open_source.mem_nhds (hs i (hmem i p)))
  have hrim : ∀ i, ContDiff ℝ ∞ (rimMap (τ ^ 2)⁻¹ (u i)) := fun i => contDiff_rimMap hS (hu i)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => e i (rimMap (τ ^ 2)⁻¹ (u i) p) :=
    fun i p => (hat i p).comp p (hrim i).contMDiff.contMDiffAt
  have hinj : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (fun p => e i (rimMap (τ ^ 2)⁻¹ (u i) p)) p) := fun i p => by
    have h1 := mfderiv_comp p ((hat i p).mdifferentiableAt (by simp))
      ((hrim i).contMDiff.mdifferentiableAt (by simp) (x := p))
    rw [show (fun p => e i (rimMap (τ ^ 2)⁻¹ (u i) p)) = e i ∘ rimMap (τ ^ 2)⁻¹ (u i) from rfl,
      h1, mfderiv_eq_fderiv]
    have h2 := (Manifold.bijective_mfderiv_of_leftInverse
      ((hat i p).mdifferentiableAt (by simp)) (((he' i).contMDiffAt ((e i).open_target.mem_nhds
        ((e i).map_source (hs i (hmem i p))))).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem ((e i).open_source.mem_nhds (hs i (hmem i p)))
        fun q hq => (e i).left_inv hq) (by simp)).1
    exact h2.comp (fderiv_rimMap_injective hS (hu i) (hu1 i) (hu' i)
      (one_add_im_radialShrink_pos hτ hτ1 p.2))
  let T : Tube L :=
    { toFun := fun i p => e i (rimMap (τ ^ 2)⁻¹ (u i) p)
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hsm i
      periodic' := fun i t w => by
        rw [rimMap, (huper i (t + 2 * Real.pi) t).2 ⟨1, by ring⟩]
        rfl
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hinj i p
      injective' := fun i j s t w w' h => by
        obtain ⟨rfl, h1⟩ := hd i j _ (hmem i (s, w)) _ (hmem j (t, w')) h
        obtain ⟨h2, h3⟩ := Prod.mk.inj h1
        have h4 := congrArg norm h2
        simp only [norm_smul, hu1, mul_one, Real.norm_of_nonneg
          (one_add_im_radialShrink_pos hτ hτ1 _).le, add_right_inj] at h4
        have h5 := radialShrink_injective hS (Complex.ext h3 h4)
        subst h5
        exact ⟨rfl, rfl, (huper i s t).1 (smul_right_injective ℂ
          (one_add_im_radialShrink_pos hτ hτ1 w).ne' h2)⟩
      core' := fun i t => by
        rw [rimMap, radialShrink_zero, Complex.zero_im, Complex.zero_re, add_zero, one_smul, hue] }
  refine ⟨u, T, hu, hu1, fun i t t' => (huper i t t').trans ?_, hus, fun i p => rfl⟩
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · rw [show t = t' + k * (2 * Real.pi) by linarith]
    push_cast
    ring
  · have h1 := congrArg Complex.im h
    simp at h1
    linarith

end Tube

end ComparisonTheorems.SkeinHermitianForm
