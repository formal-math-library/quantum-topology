import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Geometry.Hyperbolic.IdealTetrahedron.Widening.Agreement
import Canon.Hyperbolic.HalfSpaceModel.Sanity
import Canon.Hyperbolic.IdealSimplex.Sanity
import Canon.Hyperbolic.PoincareExtension
import Canon.Lemmas.Geometry.Hyperbolic.HalfSpaceDistance
import Canon.Lemmas.Hyperbolic.UpperHalfSpaceVolume
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section

open scoped MatrixGroups OnePoint Quaternion
open Complex UpperHalfSpace Matrix MeasureTheory

namespace UpperHalfSpace.Sanity

def pt (x y z : ℝ) (hz : 0 < z) : UpperHalfSpace := ⟨!₂[x, y, z], by simpa using hz⟩

def scale (c : ℝ) (hc : 0 < c) (p : UpperHalfSpace) : UpperHalfSpace :=
  ⟨c • p.1, by simpa using mul_pos hc p.2⟩

@[simp] theorem toQuaternion_re (p : UpperHalfSpace) : p.toQuaternion.re = p.1 0 := rfl
@[simp] theorem toQuaternion_imI (p : UpperHalfSpace) : p.toQuaternion.imI = p.1 1 := rfl
@[simp] theorem toQuaternion_imJ (p : UpperHalfSpace) : p.toQuaternion.imJ = p.1 2 := rfl
@[simp] theorem toQuaternion_imK (p : UpperHalfSpace) : p.toQuaternion.imK = 0 := rfl

@[simp] theorem pt_apply (x y z : ℝ) (hz : 0 < z) :
    (pt x y z hz).1 0 = x ∧ (pt x y z hz).1 1 = y ∧ (pt x y z hz).1 2 = z := ⟨rfl, rfl, rfl⟩

def basePoint : UpperHalfSpace := pt 0 0 1 one_pos

theorem basePoint_toQuaternion : basePoint.toQuaternion = ⟨0, 0, 1, 0⟩ :=
  QuaternionAlgebra.ext rfl rfl rfl rfl

theorem basePoint_height : (basePoint : EuclideanSpace ℝ (Fin 3)) 2 = 1 := rfl

theorem riemannianMetric_scale (c : ℝ) (hc : 0 < c) (p : UpperHalfSpace)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    riemannianMetric (scale c hc p) (c • v) (c • w) = riemannianMetric p v w := by
  have riemannianMetric_apply : ∀ (q : UpperHalfSpace) (v w : EuclideanSpace ℝ (Fin 3)),
      riemannianMetric q v w = (q.1 2 ^ 2)⁻¹ * inner ℝ v w := fun _ _ _ => rfl
  have hz := p.2.ne'
  simp only [riemannianMetric_apply, scale, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  field_simp

theorem riemannianMetric_pos (p : UpperHalfSpace) (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    0 < riemannianMetric p v v := by
  have riemannianMetric_apply : ∀ (q : UpperHalfSpace) (v w : EuclideanSpace ℝ (Fin 3)),
      riemannianMetric q v w = (q.1 2 ^ 2)⁻¹ * inner ℝ v w := fun _ _ _ => rfl
  rw [riemannianMetric_apply]
  exact mul_pos (inv_pos.2 (pow_pos p.2 2)) (real_inner_self_pos.2 hv)

theorem volumeDensity_sq (p : UpperHalfSpace) :
    volumeDensity p ^ 2 =
      riemannianMetric p (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
      riemannianMetric p (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) *
      riemannianMetric p (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) := by
  have riemannianMetric_apply : ∀ (q : UpperHalfSpace) (v w : EuclideanSpace ℝ (Fin 3)),
      riemannianMetric q v w = (q.1 2 ^ 2)⁻¹ * inner ℝ v w := fun _ _ _ => rfl
  simp only [riemannianMetric_apply, EuclideanSpace.inner_single_left,
    PiLp.single_apply, if_true, map_one, mul_one, volumeDensity]
  rw [show Fin.last 2 = (2 : Fin 3) from rfl]
  ring

theorem volumeDensity_scale (c : ℝ) (hc : 0 < c) (p : UpperHalfSpace) :
    c ^ 3 * volumeDensity (scale c hc p) = volumeDensity p := by
  have hz := p.2.ne'
  simp only [volumeDensity, scale, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem measurableEmbedding_coe {n : ℕ} :
    MeasurableEmbedding (UpperHalfSpace.coe (n := n)) := by
  have hrange : Set.range (UpperHalfSpace.coe (n := n)) =
      {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 < v (Fin.last n)} := by
    ext v; exact ⟨fun ⟨p, hp⟩ => hp ▸ p.last_pos, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 < v (Fin.last n)} :=
    isOpen_lt continuous_const (by fun_prop)
  refine ⟨fun p q h => UpperHalfSpace.ext h, Measurable.of_comap_le le_rfl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Set.image_preimage_eq_inter_range, hrange]
  exact ht.inter hopen.measurableSet

/-- The plane `ℝ²` as the complex numbers. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans Complex.measurableEquivPi.symm

theorem planeEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) : planeEquiv x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [planeEquiv]

theorem measurePreserving_planeEquiv : MeasurePreserving planeEquiv :=
  Complex.volume_preserving_equiv_pi.symm.comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- In dimension two the half-space is Mathlib's upper half-plane, with the same measure. -/
theorem exists_homeomorph_upperHalfPlane : ∃ e : UpperHalfSpace 1 ≃ₜ UpperHalfPlane,
    (∀ p, (e p : ℂ) = ⟨p.1 0, p.1 1⟩) ∧ MeasurePreserving e hyperbolicMeasure volume := by
  have hcoe : Continuous (UpperHalfSpace.coe (n := 1)) := continuous_induced_dom
  let e : UpperHalfSpace 1 ≃ₜ UpperHalfPlane :=
    { toFun p := ⟨⟨p.1 0, p.1 1⟩, p.2⟩
      invFun z := ⟨!₂[z.re, z.im], z.im_pos⟩
      left_inv p := by ext i; fin_cases i <;> rfl
      right_inv z := rfl
      continuous_toFun := by
        refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (((EuclideanSpace.proj 0).continuous.comp hcoe).prodMk
            ((EuclideanSpace.proj 1).continuous.comp hcoe))
      continuous_invFun := continuous_induced_rng.2 <| by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        exacts [UpperHalfPlane.continuous_re, UpperHalfPlane.continuous_im] }
  have hcomp : UpperHalfPlane.coe ∘ e = planeEquiv ∘ UpperHalfSpace.coe :=
    funext fun p => (planeEquiv_apply p.1).symm
  have he : Measurable e := UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.1 <|
    hcomp ▸ planeEquiv.measurable.comp measurableEmbedding_coe.measurable
  refine ⟨e, fun _ => rfl, he, Measure.ext fun s hs => ?_⟩
  have hpre : UpperHalfSpace.coe '' (e ⁻¹' s) = planeEquiv ⁻¹' (UpperHalfPlane.coe '' s) := by
    rw [← planeEquiv.image_symm, Set.image_image, ← e.image_symm, Set.image_image]
    refine Set.image_congr fun z _ => planeEquiv.injective ?_
    rw [planeEquiv.apply_symm_apply, planeEquiv_apply]
    rfl
  have hmp : MeasurePreserving (UpperHalfSpace.coe (n := 1)) (volume.comap UpperHalfSpace.coe)
      (volume.restrict (Set.range UpperHalfSpace.coe)) :=
    ⟨measurableEmbedding_coe.measurable, measurableEmbedding_coe.map_comap _⟩
  rw [Measure.map_apply he hs, UpperHalfPlane.volume_eq_lintegral, hyperbolicMeasure,
    withDensity_apply _ (he hs),
    ← measurePreserving_planeEquiv.setLIntegral_comp_preimage_emb planeEquiv.measurableEmbedding,
    ← hpre, ← Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _),
    ← Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
    ← hmp.setLIntegral_comp_emb measurableEmbedding_coe]
  refine lintegral_congr fun p => ?_
  have hp : 0 < p.1 1 := p.2
  rw [planeEquiv_apply, ENNReal.ofReal, ENNReal.coe_inj, ← NNReal.coe_inj, volumeDensity,
    Real.coe_toNNReal _ (inv_nonneg.2 (pow_nonneg p.2.le _))]
  simp [abs_of_pos hp]

theorem integrableOn_Ioi_one_inv_pow_three :
    IntegrableOn (fun z : ℝ => (z ^ 3)⁻¹) (Set.Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) one_pos).congr_fun
    (fun z hz => ?_) measurableSet_Ioi
  have hz : (0 : ℝ) < z := lt_trans one_pos hz
  show z ^ (-3 : ℝ) = (z ^ 3)⁻¹
  rw [Real.rpow_neg hz.le]
  norm_cast

theorem integral_Ioi_one_inv_pow_three : ∫ z in Set.Ioi (1 : ℝ), (z ^ 3)⁻¹ = 1 / 2 := by
  have h := integral_Ioi_rpow_of_lt (a := -3) (by norm_num) one_pos
  norm_num at h
  rw [← h]

theorem lintegral_box (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    ∫⁻ x in Set.univ.pi ![Set.Icc a b, Set.Icc c d, Set.Ici 1], ENNReal.ofReal ((x 2 ^ 3)⁻¹) =
      ENNReal.ofReal ((b - a) * (d - c) / 2) := by
  set F : Fin 3 → ℝ → ℝ := ![(Set.Icc a b).indicator 1, (Set.Icc c d).indicator 1,
    (Set.Ici 1).indicator fun z => (z ^ 3)⁻¹] with hF
  have hT : MeasurableSet (Set.univ.pi ![Set.Icc a b, Set.Icc c d, Set.Ici (1 : ℝ)]) :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> simp [measurableSet_Icc, measurableSet_Ici]
  have hpt : ∀ x : Fin 3 → ℝ,
      (Set.univ.pi ![Set.Icc a b, Set.Icc c d, Set.Ici 1]).indicator
        (fun x => ENNReal.ofReal ((x 2 ^ 3)⁻¹)) x = ENNReal.ofReal (∏ i, F i (x i)) := by
    intro x
    have hmem : x ∈ Set.univ.pi ![Set.Icc a b, Set.Icc c d, Set.Ici 1] ↔
        x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d ∧ x 2 ∈ Set.Ici 1 := by
      simp only [Set.mem_univ_pi, Fin.forall_fin_succ]
      simp
    rw [Fin.prod_univ_three]
    simp only [hF]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    by_cases h0 : x 0 ∈ Set.Icc a b <;> by_cases h1 : x 1 ∈ Set.Icc c d <;>
      by_cases h2 : x 2 ∈ Set.Ici 1 <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h0, h1, h2, hmem]
  have hint : ∀ i, Integrable (F i) volume := by
    intro i
    fin_cases i
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · exact (integrable_indicator_iff measurableSet_Ici).2
        ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 integrableOn_Ioi_one_inv_pow_three)
  have hnn : ∀ i z, 0 ≤ F i z := by
    intro i z
    fin_cases i <;> simp [hF, Set.indicator_apply] <;> split_ifs with h <;> simp_all
    all_goals exact pow_nonneg (le_trans zero_le_one h) 3
  have hI : Integrable (fun x : Fin 3 → ℝ => ∏ i, F i (x i)) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) hint
  rw [← lintegral_indicator hT, lintegral_congr fun x => hpt x,
    ← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hnn i (x i)),
    integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  simp only [hF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_one_inv_pow_three]
  simp [hab, hcd]
  ring_nf

theorem hyperbolicMeasure_box (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    hyperbolicMeasure {p : UpperHalfSpace | p.1 0 ∈ Set.Icc a b ∧ p.1 1 ∈ Set.Icc c d ∧
      1 ≤ p.1 2} = ENNReal.ofReal ((b - a) * (d - c) / 2) := by
  set T : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Icc a b, Set.Icc c d, Set.Ici 1] with hTdef
  have hT : MeasurableSet T :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> simp [measurableSet_Icc, measurableSet_Ici]
  have e := measurableEmbedding_coe (n := 2)
  have hTE : MeasurableSet (WithLp.ofLp ⁻¹' T : Set (EuclideanSpace ℝ (Fin 3))) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable hT
  have hS : {p : UpperHalfSpace | p.1 0 ∈ Set.Icc a b ∧ p.1 1 ∈ Set.Icc c d ∧ 1 ≤ p.1 2} =
      UpperHalfSpace.coe ⁻¹' (WithLp.ofLp ⁻¹' T) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hTdef, Set.mem_univ_pi, Fin.forall_fin_succ]
    simp
  have hsub : (WithLp.ofLp ⁻¹' T : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Set.range UpperHalfSpace.coe := fun v hv =>
    ⟨⟨v, lt_of_lt_of_le one_pos (hv 2 trivial)⟩, rfl⟩
  rw [hS, hyperbolicMeasure, withDensity_apply _ (e.measurable hTE), ← e.comap_restrict]
  change ∫⁻ p : UpperHalfSpace,
      (fun v : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal ((v 2 ^ 3)⁻¹)) p.coe ∂_ = _
  rw [← e.lintegral_map
      (f := fun v : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal ((v 2 ^ 3)⁻¹)),
    e.map_comap, Measure.restrict_restrict e.measurableSet_range,
    Set.inter_eq_self_of_subset_right hsub,
    (PiLp.volume_preserving_ofLp (Fin 3)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun x : Fin 3 → ℝ => ENNReal.ofReal ((x 2 ^ 3)⁻¹)) T]
  exact lintegral_box a b c d hab hcd

theorem hyperbolicMeasure_univ : hyperbolicMeasure (Set.univ : Set UpperHalfSpace) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have h := hyperbolicMeasure_box 0 (2 * r) 0 1 (by positivity) zero_le_one
  rw [show (2 * (r : ℝ) - 0) * (1 - 0) / 2 = r by ring, ENNReal.ofReal_coe_nnreal] at h
  exact h ▸ measure_mono (Set.subset_univ _)

/-- In every dimension the metric at `p` is the Euclidean inner product divided by the square of
the last coordinate of `p`, so that a vector of Euclidean length `l` at height `h` has hyperbolic
length `l / h`. -/
theorem riemannianMetric_self_eq {n : ℕ} (p : UpperHalfSpace n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    riemannianMetric p v v = (‖v‖ / p.1 (Fin.last n)) ^ 2 := by
  rw [div_pow, div_eq_inv_mul, ← real_inner_self_eq_norm_sq]
  rfl

/-- In dimension `1` the hyperbolic volume is the hyperbolic length: the segment from `1` to `e`
of the half-line has length `1`. -/
theorem hyperbolicMeasure_segment :
    hyperbolicMeasure {p : UpperHalfSpace 0 | p.1 0 ∈ Set.Icc 1 (Real.exp 1)} = 1 := by
  set T : Set (Fin 1 → ℝ) := MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Set.Icc 1 (Real.exp 1)
    with hTdef
  have hT : MeasurableSet T :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable measurableSet_Icc
  have e := measurableEmbedding_coe (n := 0)
  have hTE : MeasurableSet (WithLp.ofLp ⁻¹' T : Set (EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.volume_preserving_ofLp (Fin 1)).measurable hT
  have hsub : (WithLp.ofLp ⁻¹' T : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      Set.range UpperHalfSpace.coe := fun v hv =>
    ⟨⟨v, lt_of_lt_of_le one_pos hv.1⟩, rfl⟩
  change hyperbolicMeasure (UpperHalfSpace.coe (n := 0) ⁻¹' (WithLp.ofLp ⁻¹' T)) = 1
  rw [hyperbolicMeasure, withDensity_apply _ (e.measurable hTE), ← e.comap_restrict]
  change ∫⁻ p : UpperHalfSpace 0,
      (fun v : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal ((v 0 ^ 1)⁻¹)) p.coe ∂_ = _
  rw [← e.lintegral_map
      (f := fun v : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal ((v 0 ^ 1)⁻¹)),
    e.map_comap, Measure.restrict_restrict e.measurableSet_range,
    Set.inter_eq_self_of_subset_right hsub,
    (PiLp.volume_preserving_ofLp (Fin 1)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
      (fun x : Fin 1 → ℝ => ENNReal.ofReal ((x 0 ^ 1)⁻¹)) T]
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun z : ℝ => ENNReal.ofReal ((z ^ 1)⁻¹)) (Set.Icc 1 (Real.exp 1))
  refine h.trans ?_
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hi : IntegrableOn (fun z : ℝ => z⁻¹) (Set.Icc 1 (Real.exp 1)) :=
    (ContinuousOn.inv₀ continuousOn_id fun z hz => (lt_of_lt_of_le one_pos hz.1).ne').integrableOn_Icc
  simp only [pow_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun z hz =>
      inv_nonneg.2 (zero_le_one.trans hz.1))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
    integral_inv_of_pos one_pos (Real.exp_pos 1)]
  simp

/-- At height `1` over the origin the metric is the Euclidean one and the volume density is `1`. -/
theorem riemannianMetric_basePoint (v w : EuclideanSpace ℝ (Fin 3)) :
    riemannianMetric basePoint v w = inner ℝ v w ∧ volumeDensity basePoint = 1 :=
  ⟨by show ((1 : ℝ) ^ 2)⁻¹ * inner ℝ v w = inner ℝ v w; norm_num,
    by show ((1 : ℝ) ^ 3)⁻¹ = (1 : ℝ); norm_num⟩

def diagI : SL(2, ℂ) := ⟨!![I, 0; 0, -I], by simp [det_fin_two_of]⟩

def lowerUnipotent : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩

def upperUnipotent : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩

theorem diagI_apply : diagI 0 0 = I ∧ diagI 0 1 = 0 ∧ diagI 1 0 = 0 ∧ diagI 1 1 = -I :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem moebius_diagI :
    diagI.moebiusQuaternion (pt 1 0 1 one_pos).toQuaternion =
      (pt (-1) 0 1 one_pos).toQuaternion := by
  obtain ⟨h00, h01, h10, h11⟩ := diagI_apply
  ext <;> simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11, Quaternion.inv_def,
    Quaternion.normSq_def']

theorem moebius_lowerUnipotent :
    lowerUnipotent.moebiusQuaternion (pt 0 0 1 one_pos).toQuaternion =
      (pt (1 / 2) 0 (1 / 2) (by norm_num)).toQuaternion := by
  have h00 : lowerUnipotent 0 0 = 1 := rfl
  have h01 : lowerUnipotent 0 1 = 0 := rfl
  have h10 : lowerUnipotent 1 0 = 1 := rfl
  have h11 : lowerUnipotent 1 1 = 1 := rfl
  ext <;> simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11, Quaternion.inv_def,
    Quaternion.normSq_def'] <;> norm_num

theorem moebius_upperUnipotent (q : Quaternion ℝ) :
    upperUnipotent.moebiusQuaternion q = q + 1 := by
  have h00 : upperUnipotent 0 0 = 1 := rfl
  have h01 : upperUnipotent 0 1 = 1 := rfl
  have h10 : upperUnipotent 1 0 = 0 := rfl
  have h11 : upperUnipotent 1 1 = 1 := rfl
  simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11]

theorem mem_idealSimplex :
    pt (1 / 4) (1 / 4) 1 one_pos ∈ idealSimplex ![∞, (0 : ℂ), (1 : ℂ), I] := by
  refine ⟨![5 / 8, 1 / 2, 1 / 4, 1 / 4], fun i => by fin_cases i <;> norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four, Complex.ext_iff] <;> norm_num

/-- The point `(1/2, 1/4, 11/16)` lies above the hemisphere over the circle through `0`, `1`,
`i`, so in the ideal simplex with vertices `∞`, `0`, `1`, `i`. -/
theorem mem_idealSimplex_above_hemisphere :
    pt (1 / 2) (1 / 4) (11 / 16) (by norm_num) ∈ idealSimplex ![∞, (0 : ℂ), (1 : ℂ), I] := by
  refine ⟨![9 / 176, 4 / 11, 8 / 11, 4 / 11], fun i => by fin_cases i <;> norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four, Complex.ext_iff] <;> norm_num

theorem not_mem_idealSimplex :
    pt (1 / 4) (1 / 4) (1 / 100) (by norm_num) ∉ idealSimplex ![∞, (0 : ℂ), (1 : ℂ), I] := by
  rintro ⟨c, hc, h⟩
  have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
  have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
  have h01' := congrArg Complex.im (congrFun (congrFun h 0) 1)
  simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four] at h00 h11 h01 h01'
  norm_num at h00 h11 h01 h01'
  linarith [hc 0]

theorem not_exists_idealTetrahedron_collinear :
    ¬ ∃ T : IdealTetrahedron, T.vertex = ![∞, (0 : ℂ), (1 : ℂ), (2 : ℂ)] := by
  rintro ⟨⟨v, hv⟩, rfl : v = _⟩
  have h := Fintype.linearIndependent_iff.1 hv ![-2, 1, -2, 1] (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [idealPointMatrix, Fin.sum_univ_four, Complex.ext_iff] <;> norm_num) 0
  norm_num at h

/-- The labels of the vertices do not matter for the tetrahedron in `H³`: a relabelling spans the
same simplex. -/
theorem idealSimplex_comp_equiv (v : Fin 4 → OnePoint ℂ) (e : Equiv.Perm (Fin 4)) :
    idealSimplex (v ∘ e) = idealSimplex v := by
  ext p
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c ∘ e.symm, fun i => hc _, h.trans ?_⟩
    exact Fintype.sum_equiv e _ _ fun i => by simp
  · rintro ⟨c, hc, h⟩
    refine ⟨c ∘ e, fun i => hc _, h.trans ?_⟩
    exact (Fintype.sum_equiv e _ _ fun i => by simp).symm

theorem angleVertex_regular :
    angleVertex (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) = ⟨1 / 2, √3 / 2⟩ := by
  simp [angleVertex, Real.cos_pi_div_three, Real.sin_pi_div_three]

theorem angleVertex_right_at_one :
    angleVertex (Real.pi / 4) (Real.pi / 2) (Real.pi / 4) = 1 + I := by
  have h : (0 : ℝ) < √2 := by positivity
  apply Complex.ext <;>
    simp [angleVertex, Real.cos_pi_div_four, Real.sin_pi_div_four] <;> field_simp <;>
    exact Real.sq_sqrt (by norm_num)

theorem exists_idealTetrahedron_regular : ∃ T : IdealTetrahedron,
    T.toSet = idealTetrahedronOfAngles (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  refine ⟨⟨![∞, (0 : ℂ), (1 : ℂ), (angleVertex (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) : ℂ)],
    ?_⟩, rfl⟩
  rw [angleVertex_regular, Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
  have h01 := congrArg Complex.re (congrFun (congrFun hc 0) 1)
  have h01' := congrArg Complex.im (congrFun (congrFun hc 0) 1)
  simp [idealPointMatrix, Fin.sum_univ_four] at h00 h11 h01 h01'
  rw [h01'] at h00 h11 h01
  intro i
  fin_cases i <;> simp <;> linarith

def regularIdealTetrahedron : IdealTetrahedron :=
  ⟨![∞, (0 : ℂ), (1 : ℂ), (angleVertex (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) : ℂ)], by
    rw [angleVertex_regular, Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
    have h11 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
    have h01 := congrArg Complex.re (congrFun (congrFun hc 0) 1)
    have h01' := congrArg Complex.im (congrFun (congrFun hc 0) 1)
    simp [idealPointMatrix, Fin.sum_univ_four] at h00 h11 h01 h01'
    rw [h01'] at h00 h11 h01
    intro i
    fin_cases i <;> simp <;> linarith⟩

theorem regularIdealTetrahedron_toSet :
    regularIdealTetrahedron.toSet =
      idealTetrahedronOfAngles (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := rfl

theorem mem_idealTetrahedronOfAngles_regular :
    pt (1 / 2) (√3 / 6) 1 one_pos ∈
      idealTetrahedronOfAngles (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [idealTetrahedronOfAngles, angleVertex_regular]
  refine ⟨![2 / 3, 1 / 3, 1 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four, Complex.ext_iff,
      Complex.normSq_apply, -Complex.ofReal_div, -Complex.ofReal_add, -Complex.ofReal_pow] <;>
    and_intros <;> nlinarith [h3]

def northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def fig8 (z : Circle) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (stereographic' 3 northPole).symm
    !₂[(2 + ((z : ℂ) ^ 2).re) * ((z : ℂ) ^ 3).re, (2 + ((z : ℂ) ^ 2).re) * ((z : ℂ) ^ 3).im,
      ((z : ℂ) ^ 4).im]

theorem not_isEmbedding_const :
    ¬ Topology.IsEmbedding (fun _ : Circle => northPole) := by
  intro he
  have h := congrArg (fun z : Circle => (z : ℂ))
    (he.injective (a₁ := Circle.exp 0) (a₂ := Circle.exp Real.pi) rfl)
  simp [Circle.coe_exp, Complex.ext_iff] at h
  norm_num at h

theorem toQuaternion_injective {p q : UpperHalfSpace} (h : p.toQuaternion = q.toQuaternion) :
    p = q := by
  have h0 := congrArg (fun x : Quaternion ℝ => x.re) h
  have h1 := congrArg (fun x : Quaternion ℝ => x.imI) h
  have h2 := congrArg (fun x : Quaternion ℝ => x.imJ) h
  simp only [toQuaternion] at h0 h1 h2
  apply UpperHalfSpace.ext
  ext i
  fin_cases i <;> assumption

theorem orbitRel_bot (p q : UpperHalfSpace) : OrbitRel ⊥ p q ↔ p = q := by
  constructor
  · rintro ⟨g, hg, h⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact toQuaternion_injective (by simpa [SpecialLinearGroup.moebiusQuaternion] using h)
  · rintro rfl
    exact ⟨1, Subgroup.one_mem _, by simp [SpecialLinearGroup.moebiusQuaternion]⟩

theorem covolume_bot : covolume ⊥ = hyperbolicMeasure (Set.univ : Set UpperHalfSpace) := by
  apply le_antisymm
  · exact iInf₂_le Set.univ ⟨MeasurableSet.univ, fun p =>
      ⟨p, ⟨trivial, (orbitRel_bot p p).2 rfl⟩, fun q hq => ((orbitRel_bot p q).1 hq.2).symm⟩⟩
  · refine le_iInf₂ fun F hF => ?_
    have hF' : F = Set.univ := Set.eq_univ_of_forall fun p => by
      obtain ⟨q, ⟨hq, hpq⟩, -⟩ := hF.2 p
      obtain rfl := (orbitRel_bot p q).1 hpq
      exact hq
    rw [hF']

theorem covolume_bot_eq_top : covolume ⊥ = ⊤ :=
  covolume_bot.trans hyperbolicMeasure_univ

theorem mem_zpowers_neg_one {g : SL(2, ℂ)} (hg : g ∈ Subgroup.zpowers (-1)) :
    g = 1 ∨ g = -1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  rcases Int.even_or_odd k with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

theorem isFreeDiscontinuous_zpowers_neg_one : IsFreeDiscontinuous (Subgroup.zpowers (-1)) := by
  refine ⟨fun K _ => (Set.toFinite ({1, -1} : Set SL(2, ℂ))).subset ?_,
    fun g hg _ _ => mem_zpowers_neg_one hg⟩
  rintro g ⟨hg, -⟩
  rcases mem_zpowers_neg_one hg with rfl | rfl <;> simp

theorem not_isFreeDiscontinuous_top : ¬ IsFreeDiscontinuous (⊤ : Subgroup SL(2, ℂ)) := by
  rintro ⟨-, hfree⟩
  obtain ⟨h00, h01, h10, h11⟩ := diagI_apply
  have hfix : diagI.moebiusQuaternion (pt 0 0 1 one_pos).toQuaternion =
      (pt 0 0 1 one_pos).toQuaternion := by
    ext <;> simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11,
      Quaternion.inv_def, Quaternion.normSq_def']
  rcases hfree diagI (Subgroup.mem_top _) _ hfix with h | h
  · have := congrArg (fun g : SL(2, ℂ) => g 0 0) h
    simp [h00, Complex.ext_iff] at this
  · have := congrArg (fun g : SL(2, ℂ) => g 0 0) h
    simp [h00, Complex.ext_iff] at this

def realTranslation (t : ℝ) : SL(2, ℂ) := ⟨!![1, (t : ℂ); 0, 1], by simp [det_fin_two_of]⟩

theorem moebius_realTranslation (t : ℝ) (q : Quaternion ℝ) :
    (realTranslation t).moebiusQuaternion q = q + t := by
  have h00 : realTranslation t 0 0 = 1 := rfl
  have h01 : realTranslation t 0 1 = t := rfl
  have h10 : realTranslation t 1 0 = 0 := rfl
  have h11 : realTranslation t 1 1 = 1 := rfl
  simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11]

theorem not_isFreeDiscontinuous_realTranslations :
    ¬ IsFreeDiscontinuous (Subgroup.closure (Set.range realTranslation)) := by
  rintro ⟨hprop, -⟩
  let γ : ℝ → UpperHalfSpace := fun t => pt t 0 1 one_pos
  have hγ : Continuous γ := continuous_induced_rng.2 <|
    (PiLp.continuous_toLp 2 _).comp (by fun_prop : Continuous fun t : ℝ => ![t, 0, 1])
  have hsub : realTranslation '' Set.Icc 0 1 ⊆
      {g ∈ Subgroup.closure (Set.range realTranslation) | ∃ p ∈ γ '' Set.Icc 0 1,
        ∃ q ∈ γ '' Set.Icc 0 1, g.moebiusQuaternion p.toQuaternion = q.toQuaternion} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Subgroup.subset_closure ⟨t, rfl⟩, γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, γ t,
      ⟨t, ht, rfl⟩, ?_⟩
    rw [moebius_realTranslation]
    ext <;> simp [γ, pt]
  have hinj : Function.Injective realTranslation := fun s t h => by
    have := congrArg (fun g : SL(2, ℂ) => g 0 1) h
    simpa [realTranslation] using this
  exact Set.Icc_infinite (zero_lt_one' ℝ)
    (((hprop _ (isCompact_Icc.image hγ)).subset hsub).of_finite_image hinj.injOn)

theorem mem_regularIdealTetrahedron :
    pt (1 / 2) (√3 / 6) 1 one_pos ∈ regularIdealTetrahedron.toSet :=
  mem_idealTetrahedronOfAngles_regular

end UpperHalfSpace.Sanity

end

namespace UpperHalfSpace.Sanity

open scoped MatrixGroups Matrix

theorem normSq_coe_mul_toQuaternion_add (c d : ℂ) (p : UpperHalfSpace) :
    Quaternion.normSq ((c : Quaternion ℝ) * p.toQuaternion + (d : Quaternion ℝ)) =
      Complex.normSq (c * ⟨p.1 0, p.1 1⟩ + d) + Complex.normSq c * p.1 2 ^ 2 := by
  rw [Quaternion.normSq_def', Complex.normSq_apply, Complex.normSq_apply]
  simp only [UpperHalfSpace.toQuaternion_re, UpperHalfSpace.toQuaternion_imI,
    UpperHalfSpace.toQuaternion_imJ, UpperHalfSpace.toQuaternion_imK,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
    Quaternion.imK_coeComplex, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

theorem coe_mul_toQuaternion_add_ne_zero (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g 1 0 : Quaternion ℝ) * p.toQuaternion + (g 1 1 : Quaternion ℝ) ≠ 0 := by
  intro h
  have ht := p.height_pos
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hJ := congrArg (·.imJ) h
  have hK := congrArg (·.imK) h
  have hR := congrArg (·.re) h
  have hI := congrArg (·.imI) h
  simp only [UpperHalfSpace.toQuaternion_re, UpperHalfSpace.toQuaternion_imI,
    UpperHalfSpace.toQuaternion_imJ, UpperHalfSpace.toQuaternion_imK,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
    Quaternion.imK_coeComplex, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero] at hJ hK hR hI
  have hc1 : (g 1 0).re = 0 := by nlinarith
  have hc2 : (g 1 0).im = 0 := by nlinarith
  have hc : g 1 0 = 0 := Complex.ext hc1 hc2
  have hd : g 1 1 = 0 := Complex.ext (by rw [hc1, hc2] at hR; rw [Complex.zero_re]; linarith)
    (by rw [hc1, hc2] at hI; rw [Complex.zero_im]; linarith)
  rw [hc, hd, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

theorem isEmbedding_toQuaternion_and_range :
    Topology.IsEmbedding UpperHalfSpace.toQuaternion ∧
      Set.range UpperHalfSpace.toQuaternion = {q : Quaternion ℝ | 0 < q.imJ ∧ q.imK = 0} := by
  constructor
  · have h1 : Continuous fun p : UpperHalfSpace =>
        (!₂[p.1 0, p.1 1, p.1 2, 0] : EuclideanSpace ℝ (Fin 4)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp continuous_induced_dom
        · exact (PiLp.continuous_apply 2 _ 1).comp continuous_induced_dom
        · exact (PiLp.continuous_apply 2 _ 2).comp continuous_induced_dom
        · exact continuous_const)
    have hf : Continuous UpperHalfSpace.toQuaternion :=
      Quaternion.linearIsometryEquivTuple.symm.continuous.comp h1
    have hg : Continuous fun q : Quaternion ℝ =>
        (!₂[q.re, q.imI, q.imJ] : EuclideanSpace ℝ (Fin 3)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact Quaternion.continuous_re
        · exact Quaternion.continuous_imI
        · exact Quaternion.continuous_imJ)
    refine Topology.IsEmbedding.of_comp hf hg ?_
    have hcomp : (fun q : Quaternion ℝ => (!₂[q.re, q.imI, q.imJ] : EuclideanSpace ℝ (Fin 3))) ∘
        UpperHalfSpace.toQuaternion = UpperHalfSpace.coe := by
      funext p
      ext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact ⟨⟨rfl⟩, fun p q h => UpperHalfSpace.ext h⟩
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.height_pos, rfl⟩
    · rintro ⟨hJ, hK⟩
      exact ⟨⟨!₂[q.re, q.imI, q.imJ], hJ⟩, QuaternionAlgebra.ext rfl rfl rfl hK.symm⟩

theorem toQuaternion_smul (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g • p).toQuaternion = g.moebiusQuaternion p.toQuaternion := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_im, Complex.mul_im, Complex.one_im] at him
  refine QuaternionAlgebra.ext rfl rfl rfl ?_
  change 0 = (g.moebiusQuaternion p.toQuaternion).imK
  rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm]
  simp only [Quaternion.imK_smul, smul_eq_mul, UpperHalfSpace.toQuaternion_re,
    UpperHalfSpace.toQuaternion_imI, UpperHalfSpace.toQuaternion_imJ,
    UpperHalfSpace.toQuaternion_imK, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  refine (mul_eq_zero_of_right _ ?_).symm
  linear_combination (↑p : EuclideanSpace ℝ (Fin 3)) 2 * him

theorem smul_pt (g : SL(2, ℂ)) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    (⟨(g • pt z.re z.im r hr).1 0, (g • pt z.re z.im r hr).1 1⟩ : ℂ) =
        ((g 0 0 * z + g 0 1) * (starRingEnd ℂ) (g 1 0 * z + g 1 1) +
            g 0 0 * (starRingEnd ℂ) (g 1 0) * r ^ 2) /
          (Complex.normSq (g 1 0 * z + g 1 1) + Complex.normSq (g 1 0) * r ^ 2 : ℝ) ∧
      (g • pt z.re z.im r hr).1 2 =
        r / (Complex.normSq (g 1 0 * z + g 1 1) + Complex.normSq (g 1 0) * r ^ 2) := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hre := congrArg Complex.re hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.one_re] at hre
  have hP0 : (pt z.re z.im r hr).1 0 = z.re := rfl
  have hP1 : (pt z.re z.im r hr).1 1 = z.im := rfl
  have hP2 : (pt z.re z.im r hr).1 2 = r := rfl
  have hN := normSq_coe_mul_toQuaternion_add (g 1 0) (g 1 1) (pt z.re z.im r hr)
  rw [hP0, hP1, hP2, Complex.eta] at hN
  have h0 : (g • pt z.re z.im r hr).1 0 =
      (g.moebiusQuaternion (pt z.re z.im r hr).toQuaternion).re := rfl
  have h1 : (g • pt z.re z.im r hr).1 1 =
      (g.moebiusQuaternion (pt z.re z.im r hr).toQuaternion).imI := rfl
  have h2 : (g • pt z.re z.im r hr).1 2 =
      (g.moebiusQuaternion (pt z.re z.im r hr).toQuaternion).imJ := rfl
  rw [h0, h1, h2, Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm,
    hN]
  simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, smul_eq_mul,
    UpperHalfSpace.toQuaternion_re, UpperHalfSpace.toQuaternion_imI,
    UpperHalfSpace.toQuaternion_imJ, UpperHalfSpace.toQuaternion_imK,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hP0, hP1, hP2]
  refine ⟨Complex.ext ?_ ?_, ?_⟩
  · simp only [Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [div_eq_inv_mul]
    congr 1
    ring
  · simp only [Complex.div_ofReal_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im]
    rw [div_eq_inv_mul]
    congr 1
    ring
  · rw [div_eq_inv_mul]
    congr 1
    linear_combination r * hre

theorem hermitianMatrix_smul (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g • p).hermitianMatrix =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * p.hermitianMatrix * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  obtain ⟨z, r, hr, rfl⟩ : ∃ (z : ℂ) (r : ℝ) (hr : 0 < r), p = pt z.re z.im r hr :=
    ⟨⟨p.1 0, p.1 1⟩, p.1 2, p.height_pos, by
      apply UpperHalfSpace.ext; ext i; fin_cases i <;> rfl⟩
  obtain ⟨hz, ht⟩ := smul_pt g z r hr
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Complex.normSq (g 1 0 * z + g 1 1) +
    Complex.normSq (g 1 0) * r ^ 2 := ⟨_, rfl⟩
  rw [← hN] at hz ht
  have hx := congrArg Complex.re hz
  have hy := congrArg Complex.im hz
  have htpos := (g • pt z.re z.im r hr).height_pos
  rw [ht] at htpos
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [div_zero] at htpos
    exact lt_irrefl 0 htpos
  have hr0 : r ≠ 0 := hr.ne'
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hre := congrArg Complex.re hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.sub_im, Complex.mul_im,
    Complex.one_im] at hre him
  have hP0 : (pt z.re z.im r hr).1 0 = z.re := rfl
  have hP1 : (pt z.re z.im r hr).1 1 = z.im := rfl
  have hP2 : (pt z.re z.im r hr).1 2 = r := rfl
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im] at hx hy
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im] at hN
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [UpperHalfSpace.hermitianMatrix, Fin.isValue, one_div, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hP0, hP1, hP2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.ext_iff, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, mul_zero, sub_zero, mul_neg, sub_neg_eq_add, zero_add]
  · rw [hx, hy, ht]
    constructor
    · field_simp
      subst hN
      linear_combination
        (-(r ^ 2) * ((g 0 0).re * (g 1 1).re - (g 0 0).im * (g 1 1).im -
          ((g 0 1).re * (g 1 0).re - (g 0 1).im * (g 1 0).im) + 1)) * hre +
        (-(r ^ 2) * ((g 0 0).re * (g 1 1).im + (g 0 0).im * (g 1 1).re -
          ((g 0 1).re * (g 1 0).im + (g 0 1).im * (g 1 0).re))) * him
    · field_simp
      ring
  · rw [hx, hy, ht]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  · rw [hx, hy, ht]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  · rw [ht]
    constructor
    · field_simp
      subst hN
      ring
    · field_simp
      ring

end UpperHalfSpace.Sanity

/-! ### The examples of the source for the quaternionic Möbius transformations

The holonomy group of the figure-eight knot complement, generated by `ρ(a) = !![1, 1; 0, 1]` and
`ρ(b) = !![1, 0; (1 - √-3) / 2, 1]`, and the holonomy group of the Euclidean BTZ black hole,
generated by two diagonal matrices. -/

noncomputable section

open scoped MatrixGroups OnePoint Quaternion
open Complex UpperHalfSpace Matrix MeasureTheory

namespace UpperHalfSpace.Sanity

/-- The entries of a matrix of `SL(2, ℂ)` given as `!![a, b; c, d]`. -/
theorem entries_of_coe_eq {g : SL(2, ℂ)} {a b c d : ℂ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d]) :
    g 0 0 = a ∧ g 0 1 = b ∧ g 1 0 = c ∧ g 1 1 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [hg]
    rfl

/-- **The figure-eight knot, `ρ(a)`.** The matrix `ρ(a) = !![1, 1; 0, 1]` of the holonomy of the
figure-eight knot complement sends the quaternion `x + y i + z j` of the point `(x, y, z)` to the
quaternion of the point `(x + 1, y, z)`: it is the horizontal translation by `1` in the first
coordinate. -/
theorem moebiusQuaternion_toQuaternion_figureEight_a :
    ∀ (g : SL(2, ℂ)) (p p' : UpperHalfSpace), (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] →
      (p' : EuclideanSpace ℝ (Fin 3)) = !₂[p.1 0 + 1, p.1 1, p.1 2] →
      g.moebiusQuaternion p.toQuaternion = p'.toQuaternion := by
  intro g p p' hg hp'
  obtain ⟨h00, h01, h10, h11⟩ := entries_of_coe_eq hg
  have e : g.moebiusQuaternion p.toQuaternion = p.toQuaternion + 1 := by
    simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11]
  have h0 : p'.1 0 = p.1 0 + 1 := by rw [hp']; rfl
  have h1 : p'.1 1 = p.1 1 := by rw [hp']; rfl
  have h2 : p'.1 2 = p.1 2 := by rw [hp']; rfl
  rw [e]
  ext <;> simp [h0, h1, h2]

/-- **The figure-eight knot, `ρ(b)`.** The matrix `ρ(b) = !![1, 0; ω, 1]`, `ω = (1 - √-3) / 2`, of
the holonomy of the figure-eight knot complement sends the quaternion `j` of the point `(0, 0, 1)`
to `(ω̄ + j) / 2`, the quaternion of the point `(1/4, √3/4, 1/2)`. With the inverse on the left
of the numerator the result would be `(ω + j) / 2`, the quaternion of `(1/4, -√3/4, 1/2)`. -/
theorem moebiusQuaternion_toQuaternion_figureEight_b :
    ∀ (g : SL(2, ℂ)) (p p' : UpperHalfSpace),
      (g : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; ⟨1 / 2, -(√3 / 2)⟩, 1] →
      (p : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 1] →
      (p' : EuclideanSpace ℝ (Fin 3)) = !₂[1 / 4, √3 / 4, 1 / 2] →
      g.moebiusQuaternion p.toQuaternion = p'.toQuaternion := by
  intro g p p' hg hp hp'
  obtain ⟨h00, h01, h10, h11⟩ := entries_of_coe_eq hg
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have a0 : p.1 0 = 0 := by rw [hp]; rfl
  have a1 : p.1 1 = 0 := by rw [hp]; rfl
  have a2 : p.1 2 = 1 := by rw [hp]; rfl
  have b0 : p'.1 0 = 1 / 4 := by rw [hp']; rfl
  have b1 : p'.1 1 = √3 / 4 := by rw [hp']; rfl
  have b2 : p'.1 2 = 1 / 2 := by rw [hp']; rfl
  ext <;> simp [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11, Quaternion.inv_def,
    Quaternion.normSq_def', a0, a1, a2, b0, b1, b2] <;> ring_nf <;> norm_num [h3]
  ring

/-- For every matrix of `SL(2, ℂ)`, the quaternion `(a q + b) (c q + d)⁻¹` of the quaternion `q` of
a point of `H³` is the quaternion of exactly one point of `H³`. -/
theorem existsUnique_toQuaternion_eq_moebiusQuaternion (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    ∃! p' : UpperHalfSpace, p'.toQuaternion = g.moebiusQuaternion p.toQuaternion :=
  ⟨g • p, toQuaternion_smul g p,
    fun _ h => toQuaternion_injective (h.trans (toQuaternion_smul g p).symm)⟩

/-- The identity matrix fixes the quaternion of every point of `H³`, and a product of matrices
acts as the composite: the quaternionic Möbius transformations are an action of `SL(2, ℂ)` on
`H³`. -/
theorem moebiusQuaternion_one_and_mul (g h : SL(2, ℂ)) (p : UpperHalfSpace) :
    (1 : SL(2, ℂ)).moebiusQuaternion p.toQuaternion = p.toQuaternion ∧
      (g * h).moebiusQuaternion p.toQuaternion =
        g.moebiusQuaternion (h.moebiusQuaternion p.toQuaternion) := by
  refine ⟨?_, ?_⟩
  · rw [← toQuaternion_smul, one_smul]
  · rw [← toQuaternion_smul, ← toQuaternion_smul, ← toQuaternion_smul, mul_smul]

/-- The matrices `g` and `-g` give the same transformation of the quaternions: the action is one
of `PSL(2, ℂ)`. -/
theorem moebiusQuaternion_neg (g : SL(2, ℂ)) (q : Quaternion ℝ) :
    (-g).moebiusQuaternion q = g.moebiusQuaternion q := by
  have e : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [Matrix.SpecialLinearGroup.coe_neg]
  have hneg : ∀ c : ℂ, ((-c : ℂ) : Quaternion ℝ) = -(c : Quaternion ℝ) := fun c => by
    ext <;> simp
  simp only [SpecialLinearGroup.moebiusQuaternion, e, hneg, neg_mul]
  rw [← neg_add, ← neg_add, inv_neg, neg_mul_neg]

/-- On the boundary plane `ℂ ⊆ ℍ` the transformation is the Möbius transformation
`w ↦ (a w + b) / (c w + d)` of the complex numbers. -/
theorem moebiusQuaternion_coeComplex (g : SL(2, ℂ)) (w : ℂ) (h : g 1 0 * w + g 1 1 ≠ 0) :
    g.moebiusQuaternion (w : Quaternion ℝ) =
      (((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) : ℂ) : Quaternion ℝ) := by
  have hinv : ((g 1 0 * w + g 1 1 : ℂ) : Quaternion ℝ) *
      (((g 1 0 * w + g 1 1)⁻¹ : ℂ) : Quaternion ℝ) = 1 := by
    rw [← Quaternion.coeComplex_mul, mul_inv_cancel₀ h, Quaternion.coeComplex_one]
  rw [SpecialLinearGroup.moebiusQuaternion, ← Quaternion.coeComplex_mul,
    ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add, ← Quaternion.coeComplex_add,
    div_eq_mul_inv, Quaternion.coeComplex_mul, eq_inv_of_mul_eq_one_right hinv]

/-- **The holonomy group of the figure-eight knot complement.** The matrices
`ρ(a) = !![1, 1; 0, 1]` and `ρ(b) = !![1, 0; ω, 1]`, `ω = (1 - √-3) / 2`, satisfy the relation
`a⁻¹ b a b⁻¹ a b = b a⁻¹ b a` of the knot group, and every element `γ` of the group that they
generate acts on `H³`: the quaternion `(a q + b) (c q + d)⁻¹` of the quaternion `q` of a point is
the quaternion of exactly one point. -/
theorem moebiusQuaternion_toQuaternion_figureEight_group :
    ∀ a b : SL(2, ℂ), (a : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] →
      (b : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; ⟨1 / 2, -(√3 / 2)⟩, 1] →
      a⁻¹ * b * a * b⁻¹ * a * b = b * a⁻¹ * b * a ∧
        ∀ γ ∈ Subgroup.closure {a, b}, ∀ p : UpperHalfSpace,
          ∃! p' : UpperHalfSpace, p'.toQuaternion = γ.moebiusQuaternion p.toQuaternion := by
  intro a b hA hB
  refine ⟨?_, fun γ _ p => existsUnique_toQuaternion_eq_moebiusQuaternion γ p⟩
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = ⟨1 / 2, -(√3 / 2)⟩ := ⟨_, rfl⟩
  have h : ω ^ 2 = ω - 1 := by
    rw [hω]
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re]
      nlinarith
    · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im]
      ring
  rw [← hω] at hB
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hA, hB,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | ring1
    | linear_combination h
    | linear_combination ω * h
    | linear_combination (-ω) * h

/-- A diagonal matrix `!![e^w, 0; 0, e^(-w)]` of `SL(2, ℂ)` sends the quaternion of the point with
complex coordinate `ζ = x + i y` and height `z` to the quaternion of the point with complex
coordinate `e^(2w) ζ` and height `e^(2 Re w) z`: a dilation composed with a rotation about the
vertical axis. -/
theorem moebiusQuaternion_toQuaternion_diagonal :
    ∀ (w : ℂ) (g : SL(2, ℂ)) (p p' : UpperHalfSpace),
      (g : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.exp w, 0; 0, Complex.exp (-w)] →
      (⟨p'.1 0, p'.1 1⟩ : ℂ) = Complex.exp (2 * w) * ⟨p.1 0, p.1 1⟩ →
      p'.1 2 = Real.exp (2 * w.re) * p.1 2 →
      g.moebiusQuaternion p.toQuaternion = p'.toQuaternion := by
  intro w g p p' hg hζ hz
  obtain ⟨h00, h01, h10, h11⟩ := entries_of_coe_eq hg
  have hinv : ((Complex.exp (-w) : ℂ) : Quaternion ℝ)⁻¹ = ((Complex.exp w : ℂ) : Quaternion ℝ) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← Quaternion.coeComplex_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      Quaternion.coeComplex_one]
  have e : g.moebiusQuaternion p.toQuaternion =
      ((Complex.exp w : ℂ) : Quaternion ℝ) * p.toQuaternion *
        ((Complex.exp w : ℂ) : Quaternion ℝ) := by
    simp only [SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11, Quaternion.coeComplex_zero,
      zero_mul, add_zero, zero_add, hinv]
  have hE : Complex.exp (2 * w) = Complex.exp w * Complex.exp w := by
    rw [two_mul, Complex.exp_add]
  have hN : Real.exp (2 * w.re) = (Complex.exp w).re * (Complex.exp w).re +
      (Complex.exp w).im * (Complex.exp w).im := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add,
      two_mul]
  rw [hE] at hζ
  have h0 := congrArg Complex.re hζ
  have h1 := congrArg Complex.im hζ
  simp only [Complex.mul_re, Complex.mul_im] at h0 h1
  rw [hN] at hz
  rw [e]
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex, toQuaternion_re, toQuaternion_imI, toQuaternion_imJ,
      toQuaternion_imK]
  · rw [h0]; ring
  · rw [h1]; ring
  · rw [hz]; ring
  · ring

/-- In the spherical coordinates `(R, θ, χ)` of `H³`, `x = R cos θ cos χ`, `y = R sin θ cos χ`,
`z = R sin χ`, the diagonal matrix `!![e^(u + i v), 0; 0, e^(-(u + i v))]` sends the point
`(R, θ, χ)` to the point `(R e^(2u), θ + 2v, χ)`. -/
theorem moebiusQuaternion_toQuaternion_diagonal_spherical :
    ∀ (u v R θ χ : ℝ) (g : SL(2, ℂ)) (p p' : UpperHalfSpace),
      (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![Complex.exp (u + v * I), 0; 0, Complex.exp (-(u + v * I))] →
      (p : EuclideanSpace ℝ (Fin 3)) =
        !₂[R * Real.cos θ * Real.cos χ, R * Real.sin θ * Real.cos χ, R * Real.sin χ] →
      (p' : EuclideanSpace ℝ (Fin 3)) =
        !₂[R * Real.exp (2 * u) * Real.cos (θ + 2 * v) * Real.cos χ,
          R * Real.exp (2 * u) * Real.sin (θ + 2 * v) * Real.cos χ,
          R * Real.exp (2 * u) * Real.sin χ] →
      g.moebiusQuaternion p.toQuaternion = p'.toQuaternion := by
  intro u v R θ χ g p p' hg hp hp'
  have a0 : p.1 0 = R * Real.cos θ * Real.cos χ := by rw [hp]; rfl
  have a1 : p.1 1 = R * Real.sin θ * Real.cos χ := by rw [hp]; rfl
  have a2 : p.1 2 = R * Real.sin χ := by rw [hp]; rfl
  have b0 : p'.1 0 = R * Real.exp (2 * u) * Real.cos (θ + 2 * v) * Real.cos χ := by rw [hp']; rfl
  have b1 : p'.1 1 = R * Real.exp (2 * u) * Real.sin (θ + 2 * v) * Real.cos χ := by rw [hp']; rfl
  have b2 : p'.1 2 = R * Real.exp (2 * u) * Real.sin χ := by rw [hp']; rfl
  have hre : (2 * ((u : ℂ) + v * I)).re = 2 * u := by simp
  have him : (2 * ((u : ℂ) + v * I)).im = 2 * v := by simp
  refine moebiusQuaternion_toQuaternion_diagonal (u + v * I) g p p' hg ?_ ?_
  · rw [a0, a1, b0, b1]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.exp_re, Complex.exp_im, hre, him, Real.cos_add]
      ring
    · rw [Complex.mul_im, Complex.exp_re, Complex.exp_im, hre, him, Real.sin_add]
      ring
  · rw [a2, b2]
    have : ((u : ℂ) + v * I).re = u := by simp
    rw [this]
    ring

/-- **The Euclidean BTZ black hole, `ρ(a)`.** In the spherical coordinates `(R, θ, χ)` of `H³`,
`x = R cos θ cos χ`, `y = R sin θ cos χ`, `z = R sin χ`, the matrix
`ρ(a) = !![e^(π (r₊ + i |r₋|)), 0; 0, e^(-π (r₊ + i |r₋|))]` sends the point `(R, θ, χ)` to
`(R e^(2π r₊), θ + 2π |r₋|, χ)`: it realises the identification (a) of the black hole. -/
theorem moebiusQuaternion_toQuaternion_btz_a :
    ∀ (rp rm R θ χ : ℝ) (g : SL(2, ℂ)) (p p' : UpperHalfSpace),
      (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![Complex.exp (Real.pi * (rp + |rm| * I)), 0;
          0, Complex.exp (-(Real.pi * (rp + |rm| * I)))] →
      (p : EuclideanSpace ℝ (Fin 3)) =
        !₂[R * Real.cos θ * Real.cos χ, R * Real.sin θ * Real.cos χ, R * Real.sin χ] →
      (p' : EuclideanSpace ℝ (Fin 3)) =
        !₂[R * Real.exp (2 * Real.pi * rp) * Real.cos (θ + 2 * Real.pi * |rm|) * Real.cos χ,
          R * Real.exp (2 * Real.pi * rp) * Real.sin (θ + 2 * Real.pi * |rm|) * Real.cos χ,
          R * Real.exp (2 * Real.pi * rp) * Real.sin χ] →
      g.moebiusQuaternion p.toQuaternion = p'.toQuaternion := by
  intro rp rm R θ χ g p p' hg hp hp'
  have hw : (Real.pi : ℂ) * (rp + |rm| * I) =
      ((Real.pi * rp : ℝ) : ℂ) + ((Real.pi * |rm| : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hw] at hg
  refine moebiusQuaternion_toQuaternion_diagonal_spherical (Real.pi * rp) (Real.pi * |rm|) R θ χ g
    p p' hg hp ?_
  rw [hp']
  simp only [← mul_assoc]

/-- **The off-shell Euclidean BTZ black hole, `ρ(b')`.** In the same spherical coordinates the
matrix `ρ(b') = !![e^((Σ + i Θ) / 2), 0; 0, e^(-(Σ + i Θ) / 2)]` sends the point `(R, θ, χ)` to
`(e^Σ R, θ + Θ, χ)`: it realises the identification (b') of the off-shell black hole. -/
theorem moebiusQuaternion_toQuaternion_btz_b :
    ∀ (σ τ R θ χ : ℝ) (g : SL(2, ℂ)) (p p' : UpperHalfSpace),
      (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![Complex.exp ((σ + τ * I) / 2), 0; 0, Complex.exp (-((σ + τ * I) / 2))] →
      (p : EuclideanSpace ℝ (Fin 3)) =
        !₂[R * Real.cos θ * Real.cos χ, R * Real.sin θ * Real.cos χ, R * Real.sin χ] →
      (p' : EuclideanSpace ℝ (Fin 3)) =
        !₂[Real.exp σ * R * Real.cos (θ + τ) * Real.cos χ,
          Real.exp σ * R * Real.sin (θ + τ) * Real.cos χ, Real.exp σ * R * Real.sin χ] →
      g.moebiusQuaternion p.toQuaternion = p'.toQuaternion := by
  intro σ τ R θ χ g p p' hg hp hp'
  have hw : ((σ : ℂ) + τ * I) / 2 = ((σ / 2 : ℝ) : ℂ) + ((τ / 2 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hw] at hg
  refine moebiusQuaternion_toQuaternion_diagonal_spherical (σ / 2) (τ / 2) R θ χ g p p' hg hp ?_
  rw [hp']
  have e1 : 2 * (σ / 2) = σ := by ring
  have e2 : 2 * (τ / 2) = τ := by ring
  rw [e1, e2]
  simp only [mul_comm R]

/-- **The mass shell `Σ = 0`, `Θ = 2π`.** There the matrix `ρ(b')` is `-1`, and it fixes every
quaternion. -/
theorem moebiusQuaternion_btz_massShell :
    ∀ g : SL(2, ℂ),
      (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![Complex.exp (((0 : ℝ) + (2 * Real.pi : ℝ) * I) / 2), 0;
          0, Complex.exp (-(((0 : ℝ) + (2 * Real.pi : ℝ) * I) / 2))] →
      g = -1 ∧ ∀ q : Quaternion ℝ, g.moebiusQuaternion q = q := by
  intro g hg
  have h1 : Complex.exp ((((0 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) / 2) = -1 := by
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (-((((0 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) / 2)) = -1 := by
    rw [Complex.exp_neg, h1]
    norm_num
  have h : g = -1 := by
    apply Subtype.ext
    rw [hg, h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨h, fun q => ?_⟩
  rw [h, moebiusQuaternion_neg]
  simp [SpecialLinearGroup.moebiusQuaternion]

/-- **The other model.** The quaternionic Möbius transformation is the Poincaré extension
`Hyperbolic.poincareExtension` of the model `Hyperbolic.UpperHalfSpace ⊆ ℂ × ℝ` of hyperbolic
3-space: if `P` is the point `(x + i y, z)` of that model, the quaternion `(a q + b) (c q + d)⁻¹`
of the quaternion `q` of `(x, y, z)` is `u + v i + t j` for the Poincaré extension `(u + i v, t)`
of `P`. -/
theorem moebiusQuaternion_toQuaternion_eq_poincareExtension (g : SL(2, ℂ)) (p : UpperHalfSpace)
    (P : Hyperbolic.UpperHalfSpace) (hz : P.z = ⟨p.1 0, p.1 1⟩) (ht : P.t = p.1 2) :
    g.moebiusQuaternion p.toQuaternion =
      ⟨(Hyperbolic.poincareExtension g P).z.re, (Hyperbolic.poincareExtension g P).z.im,
        (Hyperbolic.poincareExtension g P).t, 0⟩ := by
  obtain ⟨z, r, hr, rfl⟩ : ∃ (z : ℂ) (r : ℝ) (hr : 0 < r), p = pt z.re z.im r hr :=
    ⟨⟨p.1 0, p.1 1⟩, p.1 2, p.height_pos, by
      apply UpperHalfSpace.ext; ext i; fin_cases i <;> rfl⟩
  obtain ⟨h1, h2⟩ := smul_pt g z r hr
  have hPz : P.z = z := by rw [hz]; rfl
  have hPt : P.t = r := by rw [ht]; rfl
  rw [← toQuaternion_smul]
  have e1 : (Hyperbolic.poincareExtension g P).z =
      ⟨(g • pt z.re z.im r hr).1 0, (g • pt z.re z.im r hr).1 1⟩ := by
    rw [h1]
    simp only [Hyperbolic.poincareExtension, Hyperbolic.UpperHalfSpace.mk_z, hPz, hPt]
  have e2 : (Hyperbolic.poincareExtension g P).t = (g • pt z.re z.im r hr).1 2 := by
    rw [h2]
    simp only [Hyperbolic.poincareExtension, Hyperbolic.UpperHalfSpace.mk_t, hPz, hPt]
  rw [e1, e2]
  rfl

/-- Vertices `∞`, `0`, `1` and a point off the real axis span an ideal tetrahedron. -/
theorem linearIndependent_of_im_ne_zero {v : ℂ} (hv : v.im ≠ 0) :
    LinearIndependent ℝ fun i => idealPointMatrix (![∞, (0 : ℂ), (1 : ℂ), (v : ℂ)] i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun hc 1) 1)
  have h01 := congrArg Complex.re (congrFun (congrFun hc 0) 1)
  have h01' := congrArg Complex.im (congrFun (congrFun hc 0) 1)
  simp [idealPointMatrix, Fin.sum_univ_four] at h00 h11 h01 h01'
  have h3 : c 3 = 0 := h01'.resolve_right hv
  rw [h3] at h00 h11 h01
  intro i
  fin_cases i <;> simp <;> linarith

/-- The ideal tetrahedron with vertices `∞, 0, 1, i` contains a point above the hemisphere through
`0, 1, i` and over their triangle, also one that is below the unit sphere about `0`; it contains
neither a point below that hemisphere nor a point high over a place outside the triangle. -/
theorem mem_toSet_right_isosceles (T : IdealTetrahedron)
    (hT : T.vertex = ![∞, (0 : ℂ), (1 : ℂ), I]) :
    pt (1 / 4) (1 / 4) 1 one_pos ∈ T.toSet ∧
      pt (1 / 2) (1 / 4) (11 / 16) (by norm_num) ∈ T.toSet ∧
      pt (1 / 4) (1 / 4) (1 / 100) (by norm_num) ∉ T.toSet ∧
      pt (3 / 4) (3 / 4) 5 (by norm_num) ∉ T.toSet := by
  simp only [IdealTetrahedron.toSet, hT]
  refine ⟨mem_idealSimplex, mem_idealSimplex_above_hemisphere, not_mem_idealSimplex, ?_⟩
  rintro ⟨c, hc, h⟩
  have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
  have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
  have h01' := congrArg Complex.im (congrFun (congrFun h 0) 1)
  simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four] at h11 h01 h01'
  norm_num at h11 h01 h01'
  linarith [hc 1]

theorem exists_idealTetrahedron_right_isosceles :
    ∃ T : IdealTetrahedron, T.vertex = ![∞, (0 : ℂ), (1 : ℂ), I] :=
  ⟨⟨_, linearIndependent_of_im_ne_zero (v := I) (by simp)⟩, rfl⟩

theorem sin_pos_of_angles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) : 0 < Real.sin α ∧ 0 < Real.sin β ∧ 0 < Real.sin γ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hα (by linarith), Real.sin_pos_of_pos_of_lt_pi hβ (by linarith),
    Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)⟩

theorem one_sub_angleVertex {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) :
    1 - angleVertex α β γ =
      ⟨Real.sin α / Real.sin γ * Real.cos β, -(Real.sin α / Real.sin γ * Real.sin β)⟩ := by
  have hs := (sin_pos_of_angles hα hβ hγ h).2.2.ne'
  have e : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [← Real.sin_add, ← Real.sin_pi_sub, show Real.pi - γ = α + β by linarith]
  apply Complex.ext <;> simp [angleVertex] <;> field_simp
  linear_combination e

theorem arg_eq_of_eq_mul {z : ℂ} {r θ : ℝ} (hr : 0 < r) (h0 : 0 < θ) (h1 : θ < Real.pi)
    (hre : z.re = r * Real.cos θ) (him : z.im = r * Real.sin θ) : z.arg = θ := by
  have e : z = r * (Complex.cos θ + Complex.sin θ * I) := by
    apply Complex.ext <;> simp [hre, him, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [e]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], h1.le⟩

/-- For positive angles of sum `π` the definition gives an ideal tetrahedron: its vertices are
`∞, 0, 1` and a point `v` of the upper half plane, and the triangle `0, 1, v` that is seen from
above has the angle `α` at `0`, `β` at `1` and `γ` at `v`. -/
theorem exists_idealTetrahedron_of_angles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) :
    ∃ (T : IdealTetrahedron) (v : ℂ), T.vertex = ![∞, (0 : ℂ), (1 : ℂ), (v : ℂ)] ∧
      T.toSet = idealTetrahedronOfAngles α β γ ∧ 0 < v.im ∧
      v.arg = α ∧ (1 / (1 - v)).arg = β ∧ ((v - 1) / v).arg = γ := by
  obtain ⟨sa, sb, sc⟩ := sin_pos_of_angles hα hβ hγ h
  have him : 0 < (angleVertex α β γ).im := by simp [angleVertex]; positivity
  have hv : Complex.normSq (angleVertex α β γ) = (Real.sin β / Real.sin γ) ^ 2 := by
    simp [angleVertex, Complex.normSq_apply]
    linear_combination (Real.sin β / Real.sin γ) ^ 2 * Real.sin_sq_add_cos_sq α
  have hw : Complex.normSq (1 - angleVertex α β γ) = (Real.sin α / Real.sin γ) ^ 2 := by
    rw [one_sub_angleVertex hα hβ hγ h]
    simp [Complex.normSq_apply]
    linear_combination (Real.sin α / Real.sin γ) ^ 2 * Real.sin_sq_add_cos_sq β
  refine ⟨⟨_, linearIndependent_of_im_ne_zero him.ne'⟩, angleVertex α β γ, rfl, rfl, him,
    ?_, ?_, ?_⟩
  · exact arg_eq_of_eq_mul (r := Real.sin β / Real.sin γ) (by positivity) hα (by linarith) rfl rfl
  · refine arg_eq_of_eq_mul (r := Real.sin γ / Real.sin α) (by positivity) hβ (by linarith) ?_ ?_
      <;> simp only [one_div, Complex.inv_re, Complex.inv_im, hw] <;>
      simp [one_sub_angleVertex hα hβ hγ h] <;> field_simp
  · have e : angleVertex α β γ - 1 = -(1 - angleVertex α β γ) := by ring
    refine arg_eq_of_eq_mul (r := Real.sin α / Real.sin β) (by positivity) hγ (by linarith) ?_ ?_
    · rw [Complex.div_re, e, one_sub_angleVertex hα hβ hγ h, hv,
        show γ = Real.pi - (α + β) by linarith, Real.cos_pi_sub, Real.cos_add]
      simp [angleVertex, Real.sin_pi_sub]
      have := sc.ne'
      rw [show γ = Real.pi - (α + β) by linarith, Real.sin_pi_sub] at this
      field_simp
      ring
    · have eγ : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
        rw [← Real.sin_add, ← Real.sin_pi_sub, show Real.pi - γ = α + β by linarith]
      rw [Complex.div_im, e, one_sub_angleVertex hα hβ hγ h, hv]
      simp [angleVertex]
      field_simp
      linear_combination -eγ

open scoped Pointwise in
/-- An ideal tetrahedron with vertices `∞, a, b, c` whose triangle `a, b, c` is similar, with the
same orientation, to the triangle `0, 1, v` of `Δ(α, β, γ)` is an isometric image of `Δ(α, β, γ)`:
the similarity class of the triangle determines it, wherever it stands. -/
theorem exists_smul_idealTetrahedronOfAngles_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) (T : IdealTetrahedron) (a b c : ℂ)
    (hT : T.vertex = ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)])
    (hsim : c - a = angleVertex α β γ * (b - a)) :
    ∃ g : SL(2, ℂ), g • idealTetrahedronOfAngles α β γ = T.toSet := by
  obtain ⟨sa, sb, sc⟩ := sin_pos_of_angles hα hβ hγ h
  have him : (angleVertex α β γ).im ≠ 0 :=
    ne_of_gt (by simp [angleVertex]; positivity)
  have hba : b - a ≠ 0 := by
    intro e
    have hi : Function.Injective T.vertex :=
      Function.Injective.of_comp (f := idealPointMatrix) T.linearIndependent.injective
    exact absurd (hi (a₁ := 2) (a₂ := 1) (by rw [hT]; simp [sub_eq_zero.1 e])) (by decide)
  obtain ⟨s, hs⟩ : ∃ s : ℂ, b - a = s * s :=
    ⟨(b - a) ^ ((1 : ℂ) / 2), by rw [← Complex.cpow_add _ _ hba]; norm_num⟩
  have hs0 : s ≠ 0 := fun e => hba (by rw [hs, e, mul_zero])
  let g : SL(2, ℂ) := ⟨!![s, a / s; 0, 1 / s], by simp [det_fin_two_of]; field_simp⟩
  obtain ⟨T', hv, hS⟩ := IdealTetrahedron.exists_vertex_eq_smul_and_smul_toSet_eq g
    ⟨_, linearIndependent_of_im_ne_zero him⟩
  refine ⟨g, hS.trans (congrArg idealSimplex ?_)⟩
  have hgm : ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![s, a / s; 0, 1 / s] := rfl
  have hg : ∀ z : ℂ, (g : GL (Fin 2) ℂ) • (z : OnePoint ℂ) = ((z * (b - a) + a : ℂ) : ℂ) := by
    intro z
    rw [OnePoint.smul_some_eq_ite, if_neg (by simp [hgm, hs0])]
    simp [hgm]
    rw [hs]
    field_simp
  funext i
  rw [hv i, hT]
  fin_cases i
  · show (g : GL (Fin 2) ℂ) • (∞ : OnePoint ℂ) = ∞
    rw [OnePoint.smul_infty_eq_ite, if_pos (by simp [hgm])]
  · show (g : GL (Fin 2) ℂ) • ((0 : ℂ) : OnePoint ℂ) = a
    rw [hg]; simp
  · show (g : GL (Fin 2) ℂ) • ((1 : ℂ) : OnePoint ℂ) = b
    rw [hg]; simp
  · show (g : GL (Fin 2) ℂ) • ((angleVertex α β γ : ℂ) : OnePoint ℂ) = c
    rw [hg, ← hsim]; simp

open scoped Pointwise in
/-- Which vertex of the triangle is put at `0` does not matter: turning the angles round gives an
isometric tetrahedron. -/
theorem exists_smul_idealTetrahedronOfAngles_rotate {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (h : α + β + γ = Real.pi) :
    ∃ g : SL(2, ℂ), g • idealTetrahedronOfAngles β γ α = idealTetrahedronOfAngles α β γ := by
  obtain ⟨sa, sb, sc⟩ := sin_pos_of_angles hα hβ hγ h
  have him : (angleVertex α β γ).im ≠ 0 :=
    ne_of_gt (by simp [angleVertex]; positivity)
  let e : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
  let v : Fin 4 → OnePoint ℂ := ![∞, (0 : ℂ), (1 : ℂ), (angleVertex α β γ : ℂ)]
  have hli : LinearIndependent ℝ fun i => idealPointMatrix ((v ∘ e) i) :=
    (linearIndependent_of_im_ne_zero him).comp e e.injective
  have hT : v ∘ e = ![∞, ((1 : ℂ) : OnePoint ℂ), (angleVertex α β γ : ℂ), ((0 : ℂ) : OnePoint ℂ)] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨g, hg⟩ := exists_smul_idealTetrahedronOfAngles_eq hβ hγ hα (by linarith)
    ⟨v ∘ e, hli⟩ 1 (angleVertex α β γ) 0 hT (by
    rw [show angleVertex α β γ - 1 = -(1 - angleVertex α β γ) by ring,
      one_sub_angleVertex hα hβ hγ h]
    apply Complex.ext
    · simp [angleVertex]
      field_simp
      linear_combination Real.sin_sq_add_cos_sq β
    · simp [angleVertex]
      ring)
  exact ⟨g, hg.trans (idealSimplex_comp_equiv v e)⟩

theorem mem_idealSimplex_mirror {v : ℂ} (p : UpperHalfSpace)
    (hp : p ∈ idealSimplex ![∞, (0 : ℂ), (1 : ℂ), (v : ℂ)]) :
    pt (1 - p.1 0) (p.1 1) (p.1 2) p.2 ∈
      idealSimplex ![∞, (0 : ℂ), (1 : ℂ), ((1 - starRingEnd ℂ v : ℂ) : ℂ)] := by
  obtain ⟨c, hc, h⟩ := hp
  rw [IdealTetrahedron.hermitianMatrix_eq_sum_iff] at h
  have hz := p.2.ne'
  refine ⟨![c 0, c 2, c 1, c 3], fun i => by fin_cases i <;> simp [hc], ?_⟩
  rw [IdealTetrahedron.hermitianMatrix_eq_sum_iff]
  simp [pt, Complex.normSq_apply] at h ⊢
  obtain ⟨e00, e01, e01', e11⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp at e00 e01 e01' e11 ⊢
  · linear_combination e00 - 2 * e01 + e11
  · linear_combination e11 - e01
  · linear_combination e01'
  · linear_combination e11

/-- The mirror image `(x, y, z) ↦ (1 - x, y, z)` carries `Δ(α, β, γ)` to `Δ(β, α, γ)`: up to
isometry the order of the angles does not matter either. -/
theorem mem_idealTetrahedronOfAngles_swap {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) (p : UpperHalfSpace) :
    p ∈ idealTetrahedronOfAngles α β γ ↔
      pt (1 - p.1 0) (p.1 1) (p.1 2) p.2 ∈ idealTetrahedronOfAngles β α γ := by
  have hv : angleVertex β α γ = 1 - starRingEnd ℂ (angleVertex α β γ) := by
    have hw := congrArg (starRingEnd ℂ) (one_sub_angleVertex hα hβ hγ h)
    rw [map_sub, map_one] at hw
    rw [hw]
    apply Complex.ext <;> simp [angleVertex]
  rw [idealTetrahedronOfAngles, idealTetrahedronOfAngles, hv]
  constructor
  · exact mem_idealSimplex_mirror p
  · intro hp
    have hq := mem_idealSimplex_mirror _ hp
    convert hq using 1
    · simp
    · apply UpperHalfSpace.ext
      ext i
      fin_cases i <;> simp [pt]

theorem notMem_idealTetrahedronOfAngles_regular :
    pt (1 / 2) (√3 / 6) (1 / 100) (by norm_num) ∉
      idealTetrahedronOfAngles (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  rw [idealTetrahedronOfAngles, angleVertex_regular]
  rintro ⟨c, hc, h⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h00 := congrArg Complex.re (congrFun (congrFun h 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
  have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
  simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four, Complex.normSq_apply,
    -Complex.ofReal_div, -Complex.ofReal_add, -Complex.ofReal_pow] at h00 h11 h01
  have h01' := congrArg Complex.im (congrFun (congrFun h 0) 1)
  simp [hermitianMatrix, idealPointMatrix, pt, Fin.sum_univ_four,
    -Complex.ofReal_div, -Complex.ofReal_add, -Complex.ofReal_pow] at h01'
  have hs : 0 < √3 := by positivity
  have h03 : c 3 = 100 / 3 := by
    apply mul_right_cancel₀ hs.ne'
    nlinarith [h01']
  rw [div_pow, h3, div_mul_div_comm, ← pow_two √3, h3, h03] at h00
  rw [h03] at h01
  norm_num at h00 h01
  linarith [hc 0]

/-- The coordinate change `(x, y, t) ↦ (x + i y, t)` to the other upper half-space model carries
the measure to the volume of that model. -/
theorem hyperbolicMeasure_eq_hyperbolicVolume :
    Measure.map (fun p : UpperHalfSpace =>
      (⟨((⟨p.1 0, p.1 1⟩ : ℂ), p.1 2), p.2⟩ : Hyperbolic.UpperHalfSpace)) hyperbolicMeasure =
        Hyperbolic.UpperHalfSpace.hyperbolicVolume :=
  map_hyperbolicMeasure _ (fun _ => rfl) fun _ => rfl

/-- The upper half-plane, the case `n = 1`: the real Möbius transformation `(a b; c d)` of
determinant `1` maps it into itself and its derivative `1 / (c z + d)²` preserves the metric, so
`PSL(2, ℝ)` acts by isometries. -/
theorem riemannianMetric_moebius_real (a b c d : ℝ) (h : a * d - b * c = 1)
    (p : UpperHalfSpace 1) (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ (q : UpperHalfSpace 1) (w : EuclideanSpace ℝ (Fin 2)) (D : ℂ),
      HasDerivAt (fun z : ℂ => (a * z + b) / (c * z + d)) D ⟨p.1 0, p.1 1⟩ ∧
      (⟨q.1 0, q.1 1⟩ : ℂ) = (a * ⟨p.1 0, p.1 1⟩ + b) / (c * ⟨p.1 0, p.1 1⟩ + d) ∧
      (⟨w 0, w 1⟩ : ℂ) = D * ⟨v 0, v 1⟩ ∧
      riemannianMetric q w w = riemannianMetric p v v := by
  set z : ℂ := ⟨p.1 0, p.1 1⟩ with hz
  have hy : 0 < z.im := p.2
  have hden : (c : ℂ) * z + d ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    rcases h2 with h2 | h2
    · subst h2
      simp at h1
      subst h1
      simp at h
    · exact hy.ne' h2
  have hdet : (a : ℂ) * d - b * c = 1 := by exact_mod_cast h
  have hD : HasDerivAt (fun z : ℂ => (a * z + b) / (c * z + d)) (1 / (c * z + d) ^ 2) z := by
    refine (((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)).div
      (((hasDerivAt_id z).const_mul (c : ℂ)).add_const (d : ℂ)) hden |>.congr_deriv ?_
    simp only [id, mul_one]
    congr 1
    linear_combination hdet
  set u : ℂ := (a * z + b) / (c * z + d) with hu
  have him : u.im = z.im / Complex.normSq (c * z + d) := by
    rw [hu, Complex.div_im]
    simp
    linear_combination (z.im / Complex.normSq (c * z + d)) * h
  have hpos : 0 < u.im := him ▸ div_pos hy (Complex.normSq_pos.2 hden)
  set x : ℂ := 1 / (c * z + d) ^ 2 * ⟨v 0, v 1⟩ with hx
  refine ⟨⟨!₂[u.re, u.im], by simpa using hpos⟩, !₂[x.re, x.im], _, hD, ?_, ?_, ?_⟩
  · exact Complex.ext (by simp) (by simp)
  · exact Complex.ext (by simp [hx]) (by simp [hx])
  · have hn : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = ‖(⟨e 0, e 1⟩ : ℂ)‖ := fun e => by
      rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply, Fin.sum_univ_two]
      simp [pow_two]
    rw [riemannianMetric_self_eq, riemannianMetric_self_eq, hn, hn v]
    have hp : p.1 1 = z.im := rfl
    simp only [show (Fin.last 1 : Fin 2) = 1 from rfl, hp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (⟨![x.re, x.im] 0, x.im⟩ : ℂ) = x from Complex.ext rfl rfl, hx,
      norm_mul, norm_div, norm_one, norm_pow, him, Complex.normSq_eq_norm_sq]
    have : ‖(c : ℂ) * z + d‖ ≠ 0 := norm_ne_zero_iff.2 hden
    field_simp

/-- Hemispheres are planes: the inversion in the unit sphere about a point of the boundary
preserves the metric in every dimension, and its fixed points are those of the unit hemisphere. -/
theorem riemannianMetric_inversion {n : ℕ} (p : UpperHalfSpace n) :
    ∃ q : UpperHalfSpace n, q.1 = EuclideanGeometry.inversion 0 1 p.1 ∧
      (∀ u v, riemannianMetric q (fderiv ℝ (EuclideanGeometry.inversion 0 1) p.1 u)
          (fderiv ℝ (EuclideanGeometry.inversion 0 1) p.1 v) = riemannianMetric p u v) ∧
      (q = p ↔ ‖p.1‖ = 1) := by
  obtain ⟨y, hy⟩ := Hyperbolic.HalfSpaceModel.exists_eq_inversion ⟨p.1, p.2⟩
  refine ⟨⟨y.1, y.2⟩, hy,
    fun u v => Hyperbolic.HalfSpaceModel.metric_of_eq_inversion ⟨p.1, p.2⟩ y hy u v, ?_⟩
  have hl := Hyperbolic.HalfSpaceModel.inversion_apply_last p.1
  constructor
  · intro e
    have e1 : y.1 (Fin.last n) = p.1 (Fin.last n) :=
      congrArg (fun r : UpperHalfSpace n => r.1 (Fin.last n)) e
    rw [hy, hl] at e1
    have hne : ‖p.1‖ ≠ 0 := fun h0 => by
      rw [norm_eq_zero.1 h0] at e1
      exact absurd p.2 (by simp [norm_eq_zero.1 h0])
    rw [div_eq_iff (pow_ne_zero 2 hne)] at e1
    have h2 : ‖p.1‖ ^ 2 = 1 :=
      mul_left_cancel₀ p.last_pos.ne' (e1.symm.trans (mul_one _).symm)
    nlinarith [norm_nonneg p.1]
  · intro h1
    refine UpperHalfSpace.ext ?_
    simp [hy, EuclideanGeometry.inversion, dist_zero_right, h1]

end UpperHalfSpace.Sanity

end

namespace UpperHalfSpace.Sanity

open scoped MatrixGroups OnePoint
open Complex MeasureTheory

/-- Four points of the unit circle span no tetrahedron, although no three of them are collinear. -/
theorem not_exists_idealTetrahedron_concyclic :
    ¬ ∃ T : IdealTetrahedron, T.vertex = ![((1 : ℂ) : OnePoint ℂ), (I : ℂ), (-1 : ℂ), (-I : ℂ)] := by
  rintro ⟨⟨v, hv⟩, rfl : v = _⟩
  have h := Fintype.linearIndependent_iff.1 hv ![1, -1, 1, -1] (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [idealPointMatrix, Fin.sum_univ_four]) 0
  norm_num at h

/-- Two points are related exactly when an element of the group carries the first to the second. -/
theorem orbitRel_iff_exists_smul (Γ : Subgroup SL(2, ℂ)) (p q : UpperHalfSpace) :
    OrbitRel Γ p q ↔ ∃ g ∈ Γ, g • p = q := by
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [← toQuaternion_smul]
  exact ⟨toQuaternion_injective, fun h => h ▸ rfl⟩

/-- Lying in one orbit is an equivalence relation. -/
theorem orbitRel_equivalence (Γ : Subgroup SL(2, ℂ)) : Equivalence (OrbitRel Γ) where
  refl p := (orbitRel_iff_exists_smul Γ p p).2 ⟨1, Γ.one_mem, one_smul _ p⟩
  symm {p q} h := by
    obtain ⟨g, hg, rfl⟩ := (orbitRel_iff_exists_smul Γ p q).1 h
    exact (orbitRel_iff_exists_smul Γ _ _).2 ⟨g⁻¹, Γ.inv_mem hg, inv_smul_smul g p⟩
  trans {p q r} h h' := by
    obtain ⟨g, hg, rfl⟩ := (orbitRel_iff_exists_smul Γ p q).1 h
    obtain ⟨g', hg', rfl⟩ := (orbitRel_iff_exists_smul Γ _ r).1 h'
    exact (orbitRel_iff_exists_smul Γ _ _).2 ⟨g' * g, Γ.mul_mem hg' hg, mul_smul g' g p⟩

theorem realTranslation_add (s t : ℝ) :
    realTranslation (s + t) = realTranslation s * realTranslation t := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [realTranslation, add_comm]

theorem upperUnipotent_zpow (k : ℤ) : upperUnipotent ^ k = realTranslation k := by
  let f : Multiplicative ℝ →* SL(2, ℂ) :=
    MonoidHom.mk' (fun t => realTranslation t.toAdd) fun s t => realTranslation_add _ _
  have h1 : f (Multiplicative.ofAdd 1) = upperUnipotent := by
    apply Subtype.ext
    show (realTranslation 1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    simp [realTranslation, upperUnipotent]
  rw [← h1, ← map_zpow]
  simp [f]

/-- The orbit of a point under the group of one parabolic element: its translates by integers. -/
theorem orbitRel_zpowers_upperUnipotent_iff (p q : UpperHalfSpace) :
    OrbitRel (Subgroup.zpowers upperUnipotent) p q ↔
      ∃ k : ℤ, q.1 0 = p.1 0 + k ∧ q.1 1 = p.1 1 ∧ q.1 2 = p.1 2 := by
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rw [upperUnipotent_zpow, moebius_realTranslation] at h
    have h0 := congrArg (·.re) h
    have h1 := congrArg (·.imI) h
    have h2 := congrArg (·.imJ) h
    simp at h0 h1 h2
    exact ⟨k, h0.symm, h1.symm, h2.symm⟩
  · rintro ⟨k, h0, h1, h2⟩
    refine ⟨_, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k, ?_⟩
    rw [upperUnipotent_zpow, moebius_realTranslation]
    ext <;> simp [h0, h1, h2]

/-- An infinite discrete group: the integer translations act freely and properly discontinuously. -/
theorem isFreeDiscontinuous_zpowers_upperUnipotent :
    IsFreeDiscontinuous (Subgroup.zpowers upperUnipotent) := by
  refine ⟨fun K hK => ?_, fun g hg p hp => ?_⟩
  · have hc : Continuous fun p : UpperHalfSpace => p.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_induced_dom
    obtain ⟨R, hR⟩ := (hK.image hc).isBounded.exists_norm_le
    refine ((Set.finite_Icc (⌈-2 * R⌉) (⌊2 * R⌋)).image
      fun k : ℤ => upperUnipotent ^ k).subset ?_
    rintro g ⟨hg, p, hp, q, hq, h⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rw [upperUnipotent_zpow, moebius_realTranslation] at h
    have h0 := congrArg (·.re) h
    simp at h0
    have h1 := abs_le.1 (hR _ ⟨p, hp, rfl⟩)
    have h2 := abs_le.1 (hR _ ⟨q, hq, rfl⟩)
    exact ⟨k, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rw [upperUnipotent_zpow, moebius_realTranslation] at hp
    have h0 := congrArg (·.re) hp
    simp at h0
    subst h0
    exact Or.inl (zpow_zero _)

/-- A finite group of rotations does not act freely. -/
theorem not_isFreeDiscontinuous_zpowers_diagI :
    ¬ IsFreeDiscontinuous (Subgroup.zpowers diagI) := by
  rintro ⟨-, hfree⟩
  obtain ⟨h00, h01, h10, h11⟩ := diagI_apply
  have hfix : diagI.moebiusQuaternion (pt 0 0 1 one_pos).toQuaternion =
      (pt 0 0 1 one_pos).toQuaternion := by
    ext <;> simp [Matrix.SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11,
      Quaternion.inv_def, Quaternion.normSq_def']
  rcases hfree diagI (Subgroup.mem_zpowers _) _ hfix with h | h <;>
  · have := congrArg (fun g : SL(2, ℂ) => g 0 0) h
    simp [h00, Complex.ext_iff] at this

theorem hyperbolicMeasure_singleton (p : UpperHalfSpace) :
    hyperbolicMeasure ({p} : Set UpperHalfSpace) = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [measurableEmbedding_coe.comap_apply, Set.image_singleton]
  exact measure_singleton _

/-- The whole group acts transitively, so the volume of its quotient, one point, is `0`. -/
theorem covolume_top : covolume (⊤ : Subgroup SL(2, ℂ)) = 0 := by
  have htr : ∀ p : UpperHalfSpace, OrbitRel ⊤ basePoint p := fun p => by
    have hs : (√(p.1 2) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 p.height_pos).ne'
    let g : SL(2, ℂ) := ⟨!![(√(p.1 2) : ℂ), ⟨p.1 0, p.1 1⟩ / (√(p.1 2) : ℂ);
      0, (√(p.1 2) : ℂ)⁻¹], by simp [Matrix.det_fin_two_of, hs]⟩
    obtain ⟨h00, h01, h10, h11⟩ := entries_of_coe_eq (g := g) rfl
    refine ⟨g, Subgroup.mem_top _, ?_⟩
    have hd : Real.sqrt (p.1 2) * Real.sqrt (p.1 2) = p.1 2 :=
      Real.mul_self_sqrt p.height_pos.le
    have hne : Real.sqrt (p.1 2) ≠ 0 := (Real.sqrt_pos.2 p.height_pos).ne'
    ext <;> simp [Matrix.SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11, basePoint,
      Quaternion.inv_def, Quaternion.normSq_def', Complex.div_re, Complex.div_im,
      Complex.normSq_apply, pow_two] <;> field_simp <;> linarith
  refine le_antisymm ((iInf₂_le {basePoint} ⟨?_, fun p => ?_⟩).trans_eq
    (hyperbolicMeasure_singleton _)) bot_le
  · rw [show ({basePoint} : Set UpperHalfSpace) = UpperHalfSpace.coe ⁻¹' {basePoint.1} from
      Set.ext fun q => ⟨congrArg _, fun h => UpperHalfSpace.ext h⟩]
    exact measurableEmbedding_coe.measurable (measurableSet_singleton _)
  · exact ⟨basePoint, ⟨rfl, (orbitRel_equivalence ⊤).symm (htr p)⟩, fun q hq => hq.1⟩

/-- The covolume depends only on the orbits: `±1` moves no point. -/
theorem covolume_zpowers_neg_one : covolume (Subgroup.zpowers (-1 : SL(2, ℂ))) = ⊤ := by
  have h : ∀ p q, OrbitRel (Subgroup.zpowers (-1)) p q ↔ OrbitRel ⊥ p q := fun p q => by
    rw [orbitRel_bot]
    refine ⟨fun ⟨g, hg, hgp⟩ => toQuaternion_injective ?_,
      fun h => h ▸ (orbitRel_equivalence _).refl p⟩
    rcases mem_zpowers_neg_one hg with rfl | rfl
    · simpa [Matrix.SpecialLinearGroup.moebiusQuaternion] using hgp
    · rw [moebiusQuaternion_neg] at hgp
      simpa [Matrix.SpecialLinearGroup.moebiusQuaternion] using hgp
  rw [← covolume_bot_eq_top]
  simp only [covolume, h]

/-- The link with `Hyperbolic.idealTetrahedronOfAngles`: reading a point `(x, y, t)` as
`(x + i y, t)`, the two tetrahedra `Δ(α, β, γ)` are the same set. -/
theorem idealTetrahedronOfAngles_eq_preimage (α β γ : ℝ) :
    idealTetrahedronOfAngles α β γ =
      Hyperbolic.ofTriple ⁻¹' Hyperbolic.idealTetrahedronOfAngles α β γ :=
  Set.ext fun p => (Hyperbolic.ofTriple_mem_idealTetrahedronOfAngles_iff α β γ p).symm

/-- The lengths of the `C¹` curves from `p` to `q`. -/
def lengths (p q : UpperHalfSpace) : Set ℝ :=
  {L | ∃ γ : ℝ → UpperHalfSpace, γ 0 = p ∧ γ 1 = q ∧
    ContDiffOn ℝ 1 (fun t => (γ t).coe) (Set.Icc 0 1) ∧
    L = ∫ t in (0 : ℝ)..1, √(riemannianMetric (γ t) (deriv (fun t => (γ t).coe) t)
      (deriv (fun t => (γ t).coe) t))}

/-- **The distance of hyperbolic 3-space**: the least length of a curve from `p` to `q` has the
hyperbolic cosine `1 + |p - q|² / (2 p₂ q₂)`. -/
theorem exists_isLeast_lengths (p q : UpperHalfSpace) : ∃ d, IsLeast (lengths p q) d ∧ 0 ≤ d ∧
    Real.cosh d = 1 + ‖p.coe - q.coe‖ ^ 2 / (2 * p.coe 2 * q.coe 2) := by
  have h : 1 ≤ 1 + ‖p.coe - q.coe‖ ^ 2 / (2 * p.coe 2 * q.coe 2) :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
      (mul_pos (mul_pos two_pos p.last_pos) q.last_pos).le)
  exact ⟨_, isLeast_length p q, Real.arcosh_nonneg h, Real.cosh_arcosh h⟩

/-- The Möbius transformations are isometries: they keep this distance. -/
theorem isLeast_lengths_smul (g : SL(2, ℂ)) (p q : UpperHalfSpace) (d : ℝ) :
    IsLeast (lengths (g • p) (g • q)) d ↔ IsLeast (lengths p q) d := by
  have h₁ : IsLeast (lengths (g • p) (g • q)) _ := isLeast_length (g • p) (g • q)
  have h₂ : IsLeast (lengths p q) _ := isLeast_length p q
  have e := congrArg (fun t => Real.arcosh (1 + t)) (norm_sub_sq_smul g p q)
  exact ⟨fun h => (h.unique h₁).trans e ▸ h₂, fun h => (h.unique h₂).trans e.symm ▸ h₁⟩

end UpperHalfSpace.Sanity
