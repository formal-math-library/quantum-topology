/-
Almost complex structures in coordinates.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation
import Canon.Lemmas.BareCurves.NearStandard
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Almost complex structures in coordinates

Structures that converge at a point, with a common Lipschitz constant, are nearly standard in small
balls, in coordinates in which the limit is standard at this point.

## Main definition

* `BareCurves.structureIn Φ J`: the field `J` of endomorphisms in the coordinates `Φ`.

## Main results

* `BareCurves.structureIn_mfderiv`: it acts on the coordinates of tangent vectors.
* `BareCurves.eventually_isNearStandard`: structures in small balls are nearly standard.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- The field `J` of endomorphisms in the coordinates `Φ`. -/
def structureIn (Φ : OpenPartialHomeomorph X V) (J : EndoField E X) (y : V) : V →L[ℝ] V :=
  (show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (Φ.symm y)).comp ((structureAt J (Φ.symm y)).comp
    (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm y))

section Change

variable [IsManifold 𝓘(ℝ, E) ∞ X] {Φ : OpenPartialHomeomorph X V}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [NormedSpace ℝ V] in
variable (Φ) in
private theorem isOpen_comp_extChartAt_symm (x₁ : X) : IsOpen ((extChartAt 𝓘(ℝ, E) x₁).target ∩
    (extChartAt 𝓘(ℝ, E) x₁).symm ⁻¹' Φ.source) :=
  (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage (isOpen_extChartAt_target x₁)
    Φ.open_source

private theorem contDiffOn_comp_extChartAt_symm
    (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ Φ.source) (x₁ : X) :
    ContDiffOn ℝ ∞ (Φ ∘ (extChartAt 𝓘(ℝ, E) x₁).symm) ((extChartAt 𝓘(ℝ, E) x₁).target ∩
      (extChartAt 𝓘(ℝ, E) x₁).symm ⁻¹' Φ.source) :=
  (hΦ.comp ((contMDiffOn_extChartAt_symm x₁).mono inter_subset_left) fun _ hy => hy.2).contDiffOn

private theorem contDiffAt_extChartAt_comp_symm (hΦ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Φ.symm Φ.target)
    {x₁ : X} {y : V} (hy : y ∈ Φ.target) (hyx : Φ.symm y ∈ (extChartAt 𝓘(ℝ, E) x₁).source) :
    ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, E) x₁ ∘ Φ.symm) y :=
  ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp y
    (hΦ.contMDiffAt (Φ.open_target.mem_nhds hy))).contDiffAt

end Change

variable {Φ : OpenPartialHomeomorph X V} {J : EndoField E X}
  (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ Φ.source)
  (hΦ' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ Φ.symm Φ.target)

include hΦ hΦ'

private theorem mdifferentiable : Φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, V) :=
  ⟨hΦ.mdifferentiableOn (by simp), hΦ'.mdifferentiableOn (by simp)⟩

/-- The field acts on the coordinates of tangent vectors. -/
theorem structureIn_mfderiv {x : X} (hx : x ∈ Φ.source) (a : E) :
    structureIn Φ J (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ x a) =
      (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ x (structureAt J x a)) := by
  have key : ∀ y : X, y = x → ∀ b : E, b = a →
      (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ y (structureAt J y b)) =
        (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ x (structureAt J x a)) := by
    rintro y rfl b rfl
    rfl
  exact key _ (Φ.left_inv hx) _ (DFunLike.congr_fun ((mdifferentiable hΦ hΦ').symm_comp_deriv hx) a)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The field in the coordinates `Φ` and in a chart. -/
theorem structureIn_eq {x₁ : X} {y : V} (hy : y ∈ Φ.target)
    (hyx : Φ.symm y ∈ (extChartAt 𝓘(ℝ, E) x₁).source) : structureIn Φ J y =
      (fderiv ℝ (Φ ∘ (extChartAt 𝓘(ℝ, E) x₁).symm) (extChartAt 𝓘(ℝ, E) x₁ (Φ.symm y))).comp
        ((structureInChart J x₁ (extChartAt 𝓘(ℝ, E) x₁ (Φ.symm y))).comp
          (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₁ ∘ Φ.symm) y)) := by
  set χ := extChartAt 𝓘(ℝ, E) x₁
  set x := Φ.symm y
  have hx : x ∈ Φ.source := Φ.map_target hy
  have hxc : x ∈ (chartAt E x₁).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
  let B : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm y
  have hB : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm y B :=
    ((hΦ'.contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  let T : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x x₁ x
  have hT : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) χ x T := by
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hxc).hasMFDerivAt
    rwa [mfderiv_extChartAt_eq_tangentCoordChange hxc] at h1
  have h1 : HasFDerivAt (χ ∘ Φ.symm) (T.comp B) y := (hT.comp y hB).hasFDerivAt
  have h2 : (show E →L[ℝ] V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ x) =
      (fderiv ℝ (Φ ∘ χ.symm) (χ x)).comp T := by
    have h3 : DifferentiableAt ℝ (Φ ∘ χ.symm) (χ x) :=
      ((contDiffOn_comp_extChartAt_symm hΦ x₁).contDiffAt
        ((isOpen_comp_extChartAt_symm Φ x₁).mem_nhds
          ⟨χ.map_source hyx, by rwa [mem_preimage, χ.left_inv hyx]⟩)).differentiableAt (by simp)
    have h4 : Φ =ᶠ[𝓝 x] (Φ ∘ χ.symm) ∘ χ := by
      filter_upwards [(isOpen_extChartAt_source x₁).mem_nhds hyx] with z hz
      exact congrArg Φ (χ.left_inv hz).symm
    exact ((h3.hasFDerivAt.hasMFDerivAt.comp x hT).congr_of_eventuallyEq h4).mfderiv
  have h6 : structureInChart J x₁ (χ x) =
      T.comp ((structureAt J x).comp (tangentCoordChange 𝓘(ℝ, E) x₁ x x)) := by
    simp only [structureInChart]
    rw [χ.left_inv hyx]
  refine ContinuousLinearMap.ext fun a => ?_
  have h7 : tangentCoordChange 𝓘(ℝ, E) x₁ x x (T (B a)) = B a := by
    have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x
    rw [tangentCoordChange_comp ⟨⟨hx, hyx⟩, hx⟩, tangentCoordChange_self hx]
  rw [structureIn, h2, h1.fderiv, h6]
  simp only [ContinuousLinearMap.comp_apply, h7]
  rfl

/-- An almost complex structure is smooth in coordinates. -/
theorem contDiffOn_structureIn (hJ : IsAlmostComplexStructure J) :
    ContDiffOn ℝ ∞ (structureIn Φ J) Φ.target := by
  intro y hy
  set x₁ := Φ.symm y with hx₁
  set χ := extChartAt 𝓘(ℝ, E) x₁
  have hx : x₁ ∈ Φ.source := Φ.map_target hy
  have hm : ContDiffAt ℝ ∞ (χ ∘ Φ.symm) y :=
    contDiffAt_extChartAt_comp_symm hΦ' hy (mem_extChartAt_source x₁)
  have hn : ContDiffAt ℝ ∞ (Φ ∘ χ.symm) (χ x₁) :=
    (contDiffOn_comp_extChartAt_symm hΦ x₁).contDiffAt ((isOpen_comp_extChartAt_symm Φ x₁).mem_nhds
      ⟨mem_extChartAt_target x₁, by rwa [mem_preimage, extChartAt_to_inv]⟩)
  have h1 : ContDiffAt ℝ ∞ (fun y => structureInChart J x₁ ((χ ∘ Φ.symm) y)) y :=
    ContDiffAt.comp (g := structureInChart J x₁) y
      (contDiffAt_structureInChart hJ (mem_extChartAt_source x₁)) hm
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (Φ ∘ χ.symm) ((χ ∘ Φ.symm) y)) y :=
    ContDiffAt.comp (g := fderiv ℝ (Φ ∘ χ.symm)) y (hn.fderiv_right (m := ∞) (by simp)) hm
  refine ((h2.clm_comp (h1.clm_comp (hm.fderiv_right (m := ∞)
    (by simp)))).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Φ.open_target.mem_nhds hy, (Φ.symm.continuousAt hy).preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₁)] with z hz hzx
    using structureIn_eq hΦ hΦ' hz hzx

omit hΦ hΦ' [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem norm_comp_comp_sub_le {a a' : E →L[ℝ] V} {S S' : E →L[ℝ] E} {b b' : V →L[ℝ] E}
    {K M d : ℝ} (hM : 0 ≤ M) (ha' : ‖a'‖ ≤ M) (hS : ‖S‖ ≤ M) (hS' : ‖S'‖ ≤ M) (hb : ‖b‖ ≤ M)
    (ha : ‖a - a'‖ ≤ K * d) (hSS : ‖S - S'‖ ≤ K * d) (hbb : ‖b - b'‖ ≤ K * d) :
    ‖a.comp (S.comp b) - a'.comp (S'.comp b')‖ ≤ 3 * M ^ 2 * K * d := by
  have h1 : a.comp (S.comp b) - a'.comp (S'.comp b') = (a - a').comp (S.comp b) +
      a'.comp ((S - S').comp b) + a'.comp (S'.comp (b - b')) := by
    ext v
    simp
  have h2 {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] (f : G →L[ℝ] H) (g : F →L[ℝ] G)
      {s t : ℝ} (hs : 0 ≤ s) (hf : ‖f‖ ≤ s) (hg : ‖g‖ ≤ t) : ‖f.comp g‖ ≤ s * t :=
    (f.opNorm_comp_le g).trans (mul_le_mul hf hg (norm_nonneg _) hs)
  have hd : 0 ≤ K * d := (norm_nonneg _).trans ha
  rw [h1]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add (h2 _ _ hd ha (h2 _ _ hM hS hb))
    (h2 _ _ hM ha' (h2 _ _ hd hSS hb))) (h2 _ _ hM ha' (h2 _ _ hM hS' hbb))).trans_eq ?_)
  ring

/-- Structures with one Lipschitz constant in a chart have one in the coordinates. -/
theorem exists_norm_structureIn_sub_le {x₁ : X} (hx : x₁ ∈ Φ.source) {ι : Type*} {l : Filter ι}
    {J' : ι → EndoField E X} {A : E →L[ℝ] E}
    (hJJ : Tendsto (fun k => structureAt (J' k) x₁) l (𝓝 A))
    (hJL : ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₁ x₁), ∀ᶠ k in l,
      LipschitzOnWith C (structureInChart (J' k) x₁) N) :
    ∃ L > 0, ∃ ρ > 0, ∀ᶠ k in l, ∀ y ∈ ball (Φ x₁) ρ, ∀ y' ∈ ball (Φ x₁) ρ,
      ‖structureIn Φ (J' k) y - structureIn Φ (J' k) y'‖ ≤ L * ‖y - y'‖ := by
  set χ := extChartAt 𝓘(ℝ, E) x₁
  obtain ⟨C, N, hN, hC⟩ := hJL
  have hy := Φ.map_source hx
  have hyx : Φ.symm (Φ x₁) ∈ χ.source := by
    rw [Φ.left_inv hx]
    exact mem_extChartAt_source x₁
  let m := χ ∘ Φ.symm
  have hm1 : m (Φ x₁) = χ x₁ := congrArg χ (Φ.left_inv hx)
  have hm : ContDiffAt ℝ ∞ m (Φ x₁) := contDiffAt_extChartAt_comp_symm hΦ' hy hyx
  have hn : ContDiffAt ℝ ∞ (Φ ∘ χ.symm) (m (Φ x₁)) := by
    rw [hm1]
    exact (contDiffOn_comp_extChartAt_symm hΦ x₁).contDiffAt
      ((isOpen_comp_extChartAt_symm Φ x₁).mem_nhds ⟨mem_extChartAt_target x₁, by
        rwa [mem_preimage, extChartAt_to_inv]⟩)
  let f (y : V) : (E →L[ℝ] V) × (V →L[ℝ] E) × E :=
    (fderiv ℝ (Φ ∘ χ.symm) (m y), fderiv ℝ m y, m y)
  have hf : ContDiffAt ℝ ∞ f (Φ x₁) :=
    (ContDiffAt.comp (g := fderiv ℝ (Φ ∘ χ.symm)) _ (hn.fderiv_right (m := ∞) (by simp)) hm).prodMk
      ((hm.fderiv_right (m := ∞) (by simp)).prodMk hm)
  obtain ⟨K, t, ht, hK⟩ := (hf.of_le (n := ∞) (m := 1) (by simp)).exists_lipschitzOnWith
  let M : ℝ := ‖f (Φ x₁)‖ + 1 + (‖A‖ + 1 + C)
  have h1 : ∀ᶠ y in 𝓝 (Φ x₁), y ∈ t ∧ y ∈ Φ.target ∧ Φ.symm y ∈ χ.source ∧
      ‖f y‖ < ‖f (Φ x₁)‖ + 1 ∧ m y ∈ N ∧ ‖m y - χ x₁‖ < 1 := by
    have h2 : Tendsto m (𝓝 (Φ x₁)) (𝓝 (χ x₁)) := hm1 ▸ hm.continuousAt.tendsto
    filter_upwards [ht, Φ.open_target.mem_nhds hy, (Φ.symm.continuousAt hy).preimage_mem_nhds
      ((isOpen_extChartAt_source x₁).mem_nhds hyx), hf.continuousAt.norm.eventually_lt
        continuousAt_const (lt_add_one _), h2.eventually hN,
          h2.eventually (ball_mem_nhds _ one_pos)]
      with y h3 h4 h5 h6 h7 h8 using ⟨h3, h4, h5, h6, h7, mem_ball_iff_norm.1 h8⟩
  obtain ⟨ρ, hρ, hρy⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨3 * M ^ 2 * (K * (1 + C)) + 1, by positivity, ρ, hρ, ?_⟩
  filter_upwards [hC, hJJ.norm.eventually_lt_const (lt_add_one _)] with k hk hkA y hyρ y' hyρ'
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := hρy y hyρ
  obtain ⟨h3', h4', h5', h6', h7', h8'⟩ := hρy y' hyρ'
  have hkA' {y : V} (h7 : m y ∈ N) (h8 : ‖m y - χ x₁‖ < 1) :
      ‖structureInChart (J' k) x₁ (m y)‖ ≤ ‖A‖ + 1 + C := by
    have h9 := hk.norm_sub_le h7 (mem_of_mem_nhds hN)
    rw [structureInChart_self] at h9
    have h10 := norm_le_norm_add_norm_sub (structureAt (J' k) x₁) (structureInChart (J' k) x₁ (m y))
    have h11 : C * ‖m y - χ x₁‖ ≤ C * 1 := by gcongr
    rw [norm_sub_rev] at h10
    linarith
  have h9 : ‖f y - f y'‖ ≤ K * ‖y - y'‖ := hK.norm_sub_le h3 h3'
  have h10 : K * ‖y - y'‖ ≤ K * (1 + C) * ‖y - y'‖ := by
    have : 0 ≤ K * C * ‖y - y'‖ := by positivity
    linarith
  have h11 : ‖structureInChart (J' k) x₁ (m y) - structureInChart (J' k) x₁ (m y')‖ ≤
      K * (1 + C) * ‖y - y'‖ := by
    have h12 : ‖m y - m y'‖ ≤ K * ‖y - y'‖ :=
      ((norm_snd_le _).trans (norm_snd_le (f y - f y'))).trans h9
    have h13 := (hk.norm_sub_le h7 h7').trans (mul_le_mul_of_nonneg_left h12 C.2)
    have : 0 ≤ K * ‖y - y'‖ := by positivity
    linarith
  have hM : ‖f (Φ x₁)‖ + 1 ≤ M ∧ ‖A‖ + 1 + C ≤ M :=
    ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)⟩
  rw [structureIn_eq hΦ hΦ' h4 h5, structureIn_eq hΦ hΦ' h4' h5']
  refine (norm_comp_comp_sub_le (K := K * (1 + C)) (M := M) (d := ‖y - y'‖) (by positivity)
    ((norm_fst_le (f y')).trans (h6'.le.trans hM.1)) ((hkA' h7 h8).trans hM.2)
    ((hkA' h7' h8').trans hM.2)
    (((norm_fst_le _).trans (norm_snd_le (f y))).trans (h6.le.trans hM.1))
    ((norm_fst_le (f y - f y')).trans (h9.trans h10)) h11
    (((norm_fst_le _).trans (norm_snd_le (f y - f y'))).trans (h9.trans h10))).trans ?_
  linarith [norm_nonneg (y - y')]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- In coordinates an almost complex structure has the square `-1`. -/
theorem structureIn_structureIn (hJ : ∀ x v, structureAt J x (structureAt J x v) = -v) {y : V}
    (hy : y ∈ Φ.target) (v : V) : structureIn Φ J y (structureIn Φ J y v) = -v := by
  let A : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (Φ.symm y)
  let B : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm y
  have h1 : A (B v) = v := DFunLike.congr_fun ((mdifferentiable hΦ hΦ').comp_symm_deriv hy) v
  have h2 (a : E) : B (A a) = a := by
    have key : ∀ z, z = y → (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) Φ.symm z) = B := by
      rintro _ rfl
      rfl
    exact (DFunLike.congr_fun (key _ (Φ.right_inv hy)) (A a)).symm.trans
      (DFunLike.congr_fun ((mdifferentiable hΦ hΦ').symm_comp_deriv (Φ.map_target hy)) a)
  change A (structureAt J _ (B (A (structureAt J _ (B v))))) = -v
  rw [h2, hJ, map_neg, h1]

omit hΦ hΦ' in
/-- **Near a point at which they are nearly standard**, structures with one Lipschitz constant are
nearly standard also after a dilation of the coordinates. -/
theorem eventually_isNearStandard {Φ : OpenPartialHomeomorph X Along}
    (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Along) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn 𝓘(ℝ, Along) 𝓘(ℝ, E) ∞ Φ.symm Φ.target) {x₁ : X} (hx : x₁ ∈ Φ.source)
    (hx0 : Φ x₁ = 0) {ι : Type*} {l : Filter ι} {J' : ι → EndoField E X}
    (hJ' : ∀ᶠ k in l, IsAlmostComplexStructure (J' k))
    (hJJ : Tendsto (fun k => structureAt (J' k) x₁) l (𝓝 (structureAt J x₁)))
    (hJL : ∃ C, ∃ N ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₁ x₁), ∀ᶠ k in l,
      LipschitzOnWith C (structureInChart (J' k) x₁) N)
    (hJI : ∀ v, (show Along from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ x₁ (J x₁ v)) =
      Complex.I • (show Along from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ x₁ v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k in l, IsNearStandard (fun y => structureIn Φ (J' k) (r • y)) ε := by
  obtain ⟨L, hL, ρ, hρ, hLρ⟩ := exists_norm_structureIn_sub_le hΦ hΦ' hx hJJ hJL
  rw [hx0] at hLρ
  have h0 : (0 : Along) ∈ Φ.target := hx0 ▸ Φ.map_source hx
  obtain ⟨ρ', hρ', hρt⟩ := Metric.isOpen_iff.1 Φ.open_target 0 h0
  have hx1 : Φ.symm 0 = x₁ := by rw [← hx0, Φ.left_inv hx]
  let A : E →L[ℝ] Along := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ x₁
  let B : Along →L[ℝ] E := mfderiv 𝓘(ℝ, Along) 𝓘(ℝ, E) Φ.symm 0
  have h1 (J : EndoField E X) : structureIn Φ J 0 = A.comp ((structureAt J x₁).comp B) := by
    have key : ∀ x, x = x₁ → (show E →L[ℝ] Along from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ x).comp
        ((structureAt J x).comp B) = A.comp ((structureAt J x₁).comp B) := by
      rintro _ rfl
      rfl
    exact key _ hx1
  have h2 (v : Along) : A (B v) = v := by
    have key : ∀ x, x = x₁ → (show E →L[ℝ] Along from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Along) Φ x) = A := by
      rintro _ rfl
      rfl
    exact (DFunLike.congr_fun (key _ hx1) (B v)).symm.trans
      (DFunLike.congr_fun ((mdifferentiable hΦ hΦ').comp_symm_deriv h0) v)
  have h3 : Tendsto (fun k => structureIn Φ (J' k) 0) l
      (𝓝 (A.comp ((structureAt J x₁).comp B))) := by
    simp only [h1]
    exact ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).tendsto
      (structureAt J x₁)).comp hJJ
  have h4 : ∀ᶠ k in l, ‖structureIn Φ (J' k) 0 - A.comp ((structureAt J x₁).comp B)‖ < ε / 2 :=
    (h3.eventually (ball_mem_nhds _ (half_pos hε))).mono fun k hk => mem_ball_iff_norm.1 hk
  have h5 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r * 2 < min ρ ρ' ∧ L * (r * 2) < ε / 2 := by
    have h6 : Tendsto (fun r : ℝ => r * 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_mul_const 2).tendsto' 0 0 (zero_mul 2)).mono_left nhdsWithin_le_nhds
    have h7 : Tendsto (fun r : ℝ => L * (r * 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h6.const_mul L
    filter_upwards [self_mem_nhdsWithin, h6.eventually_lt_const (lt_min hρ hρ'),
      h7.eventually_lt_const (half_pos hε)] with r h8 h9 h10 using ⟨h8, h9, h10⟩
  filter_upwards [h5] with r ⟨hr, hr1, hr2⟩
  have h6 {x : Along} (hx : x ∈ ball (0 : Along) 2) : ‖r • x‖ < r * 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    gcongr
    exact mem_ball_zero_iff.1 hx
  have h7 {x : Along} (hx : x ∈ ball (0 : Along) 2) : r • x ∈ Φ.target :=
    hρt (mem_ball_zero_iff.2 ((h6 hx).trans (hr1.trans_le (min_le_right _ _))))
  have h8 {x : Along} (hx : x ∈ ball (0 : Along) 2) : r • x ∈ ball 0 ρ :=
    mem_ball_zero_iff.2 ((h6 hx).trans (hr1.trans_le (min_le_left _ _)))
  filter_upwards [hJ', hLρ, h4] with k hk hkL hk0
  refine ⟨(contDiffOn_structureIn hΦ hΦ' hk).comp (contDiff_const_smul r).contDiffOn fun x hx =>
    h7 hx, fun x hx y => structureIn_structureIn hΦ hΦ' (fun x v => DFunLike.congr_fun
      (hk.comp_self x) v) (h7 hx) y, fun x hx y => ?_, fun x hx x' hx' y => ?_⟩
  · have h9 := hkL _ (h8 hx) 0 (mem_ball_self hρ)
    rw [sub_zero] at h9
    have h10 : ‖structureIn Φ (J' k) (r • x) - A.comp ((structureAt J x₁).comp B)‖ ≤ ε := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (structureIn Φ (J' k) 0) _).trans ?_
      have h11 : L * ‖r • x‖ ≤ L * (r * 2) := mul_le_mul_of_nonneg_left (h6 hx).le hL.le
      linarith
    have h11 : A (structureAt J x₁ (B y)) = Complex.I • y := (hJI (B y)).trans (by
      exact congrArg (Complex.I • ·) (h2 y))
    rw [← h11]
    exact (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right h10 (norm_nonneg _))
  · have h9 := hkL _ (h8 hx) _ (h8 hx')
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at h9
    refine ((structureIn Φ (J' k) (r • x) - structureIn Φ (J' k) (r • x')).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h9.trans ?_) (norm_nonneg _))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : 0 < L * r := mul_pos hL hr
    linarith

end BareCurves
