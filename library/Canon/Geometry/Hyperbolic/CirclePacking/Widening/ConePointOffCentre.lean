import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Canon.Geometry.Hyperbolic.CirclePacking


noncomputable section

namespace CirclePackingWidening.ConePointOffCentre

open scoped MatrixGroups
open Topology UpperHalfSpace

def horoHomeomorph : ℂ × ℝ ≃ₜ UpperHalfSpace where
  toFun q := horosphericalCoordinates q.1 q.2
  invFun p := ((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I, Real.log (p.1 2))
  left_inv q := by
    obtain ⟨z, t⟩ := q
    refine Prod.ext ?_ ?_
    · show ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z
      exact Complex.re_add_im z
    · show Real.log (Real.exp t) = t
      exact Real.log_exp t
  right_inv p := by
    apply UpperHalfSpace.ext
    ext i
    fin_cases i
    · show (((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)).re = p.1 0
      simp
    · show (((p.1 0 : ℂ) + (p.1 1 : ℂ) * Complex.I)).im = p.1 1
      simp
    · show Real.exp (Real.log (p.1 2)) = p.1 2
      exact Real.exp_log p.height_pos
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp
      ((Complex.continuous_re.comp continuous_fst).matrixVecCons
        ((Complex.continuous_im.comp continuous_fst).matrixVecCons
          ((Real.continuous_exp.comp continuous_snd).matrixVecCons continuous_const)))
  continuous_invFun := by
    have hi : ∀ i, Continuous fun p : UpperHalfSpace => p.1 i := fun i =>
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_induced_dom)
    exact ((Complex.continuous_ofReal.comp (hi 0)).add
      ((Complex.continuous_ofReal.comp (hi 1)).mul continuous_const)).prodMk
      ((hi 2).log fun p => p.height_pos.ne')

theorem smul_val (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    (g • p).1 = !₂[(g.moebiusQuaternion p.toQuaternion).re,
      (g.moebiusQuaternion p.toQuaternion).imI, (g.moebiusQuaternion p.toQuaternion).imJ] := rfl

def euclideanMotion (a b : ℂ) (ha : a ≠ 0) : SL(2, ℂ) :=
  ⟨!![a, b; 0, a⁻¹], by simp [Matrix.det_fin_two, ha]⟩

theorem horosphericalCoordinates_euclideanMotion (a b : ℂ) (ha : ‖a‖ = 1) (z : ℂ) (t : ℝ) :
    horosphericalCoordinates (a ^ 2 * z + a * b) t =
      euclideanMotion a b (norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)) •
        horosphericalCoordinates z t := by
  have hn : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at this
    nlinarith
  have hinv : ((a⁻¹ : ℂ) : Quaternion ℝ)⁻¹ = (a : Quaternion ℝ) := by
    rw [← Quaternion.coe_ofComplex, map_inv₀, inv_inv]
  apply UpperHalfSpace.ext
  rw [smul_val]
  simp only [Matrix.SpecialLinearGroup.moebiusQuaternion, euclideanMotion,
    Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Quaternion.coeComplex_zero,
    zero_mul, zero_add, hinv]
  ext i; fin_cases i
  all_goals simp [horosphericalCoordinates,
      Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, sq, Complex.mul_re,
      Complex.mul_im]
  all_goals first | ring1 | linear_combination (-Real.exp t) * hn

def translationHom : Multiplicative ℂ →* SL(2, ℂ) where
  toFun b := euclideanMotion 1 b.toAdd one_ne_zero
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [euclideanMotion]
  map_mul' b c := by
    apply Subtype.ext
    show !![(1 : ℂ), (b * c).toAdd; 0, 1⁻¹] =
      !![(1 : ℂ), b.toAdd; 0, 1⁻¹] * !![(1 : ℂ), c.toAdd; 0, 1⁻¹]
    rw [Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem horosphericalCoordinates_translation (b : Multiplicative ℂ) (z : ℂ) (t : ℝ) :
    horosphericalCoordinates (b • z) t = translationHom b • horosphericalCoordinates z t := by
  have h : b • z = 1 ^ 2 * z + 1 * b.toAdd := by
    rw [one_pow, one_mul, one_mul, add_comm]; rfl
  rw [h]
  exact horosphericalCoordinates_euclideanMotion 1 b.toAdd (by simp) z t

theorem discreteTopology_of_subsingleton {α : Type*} [TopologicalSpace α] [Subsingleton α] :
    DiscreteTopology α :=
  discreteTopology_iff_forall_isOpen.2 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isOpen_empty
    · rw [show s = Set.univ from Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx]
      exact isOpen_univ

theorem tendsto_horosphericalCoordinates_atBot (z : ℂ) :
    Filter.Tendsto (fun t => (horosphericalCoordinates z t).1) Filter.atBot
      (𝓝 !₂[z.re, z.im, 0]) := by
  have hc : Continuous fun s : ℝ => (!₂[z.re, z.im, s] : EuclideanSpace ℝ (Fin 3)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_const.matrixVecCons (continuous_const.matrixVecCons
        (continuous_id.matrixVecCons continuous_const)))
  exact (hc.tendsto 0).comp Real.tendsto_exp_atBot

theorem target_subset_closure_interior {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : OpenPartialHomeomorph α β) :
    e.target ⊆ closure (interior e.target) := by
  rw [e.open_target.interior_eq]
  exact subset_closure

def puncturedAtTwo : TopologicalSpace.Opens ℂ := ⟨{2}ᶜ, isOpen_compl_singleton⟩

def inclChart : OpenPartialHomeomorph ↥({2} : Set ℂ)ᶜ ℂ :=
  puncturedAtTwo.openPartialHomeomorphSubtypeCoe ⟨⟨0, two_ne_zero.symm⟩⟩

def productChart : OpenPartialHomeomorph (↥({2} : Set ℂ)ᶜ × ℝ) UpperHalfSpace :=
  (inclChart.prod (OpenPartialHomeomorph.refl ℝ)).trans horoHomeomorph.toOpenPartialHomeomorph

theorem sphere_subset_compl_two : Metric.sphere (0 : ℂ) 1 ⊆ ({2} : Set ℂ)ᶜ := fun z hz h => by
  rw [Set.mem_singleton_iff.1 h] at hz
  norm_num at hz

def offCentreManifold :
    CirclePatternManifold (Multiplicative ℂ) ℂ ℂ Unit translationHom horosphericalCoordinates where
  equivariant := horosphericalCoordinates_translation
  traceEnd := Filter.atBot
  traceEnd_eq := Or.inr rfl
  trace := id
  tendsto_trace := tendsto_horosphericalCoordinates_atBot
  singular := {2}
  isClosed_singular := isClosed_singleton
  discreteTopology_singular := discreteTopology_of_subsingleton
  surface :=
    { atlas := {inclChart.toPartialHomeomorph}
      isOpen_source := by rintro _ rfl; exact inclChart.open_source
      target_subset_closure_interior := by
        rintro _ rfl; exact target_subset_closure_interior inclChart
      exists_mem_source := fun _ => ⟨_, rfl, trivial⟩
      transition := by
        rintro _ rfl _ rfl x -
        exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩ }
  hyperbolic :=
    { atlas := {productChart.toPartialHomeomorph}
      isOpen_source := by rintro _ rfl; exact productChart.open_source
      target_subset_closure_interior := by
        rintro _ rfl; exact target_subset_closure_interior productChart
      exists_mem_source := fun _ => ⟨_, rfl, by simp [productChart]; trivial⟩
      transition := by
        rintro _ rfl _ rfl x -
        exact ⟨1, Filter.Eventually.of_forall fun y => (one_smul _ _).symm⟩ }
  isLocallyProduct := by
    rintro _ rfl p -
    exact ⟨_, rfl, trivial, 1, Filter.Eventually.of_forall fun q => (one_smul _ _).symm⟩
  circle _ := Subtype.val ⁻¹' Metric.sphere 0 1
  circleRadius _ := 1
  circleRadius_pos _ := one_pos
  isCompact_circle _ := Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_sphere 0 1)
    (by rw [Subtype.range_coe]; exact sphere_subset_compl_two)
  isConnected_circle _ := by
    refine ⟨⟨⟨1, by norm_num⟩, by simp⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 sphere_subset_compl_two]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).2
  disc _ := Subtype.val ⁻¹' Metric.ball 0 1
  isOpen_disc _ := Metric.isOpen_ball.preimage continuous_subtype_val
  frontier_disc _ := by
    rw [← isOpen_compl_singleton.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, frontier_ball 0 one_ne_zero]
  isLocallyCircle _ x _ :=
    ⟨_, rfl, trivial, 0, Filter.Eventually.of_forall fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

theorem exists_offCentreManifold :
    ∃ M : CirclePatternManifold (Multiplicative ℂ) ℂ ℂ Unit translationHom
      horosphericalCoordinates, M.singular = {2} ∧
      M.circle () = Subtype.val ⁻¹' Metric.sphere 0 1 ∧ M.circleRadius () = 1 :=
  ⟨offCentreManifold, rfl, rfl, rfl⟩

theorem singular_not_centre :
    (2 : ℂ) ∈ offCentreManifold.singular ∧
      (∀ (i : Unit) (c : ℂ) (r : ℝ),
        Subtype.val '' offCentreManifold.circle i = Metric.sphere c r → c ≠ 2) ∧
      (2 : ℂ) ∉ Metric.closedBall 0 1 := by
  refine ⟨rfl, fun i c r h hc => ?_, by norm_num⟩
  have hS : Subtype.val '' offCentreManifold.circle i = Metric.sphere (0 : ℂ) 1 := by
    show Subtype.val '' (Subtype.val ⁻¹' Metric.sphere 0 1) = _
    rw [Subtype.image_preimage_coe]
    exact Set.inter_eq_right.2 sphere_subset_compl_two
  rw [hS, hc] at h
  have h1 : (1 : ℂ) ∈ Metric.sphere (2 : ℂ) r := h ▸ by simp
  have h2 : (-1 : ℂ) ∈ Metric.sphere (2 : ℂ) r := h ▸ by simp
  rw [Metric.mem_sphere, Complex.dist_eq] at h1 h2
  norm_num at h1 h2
  linarith

end CirclePackingWidening.ConePointOffCentre
