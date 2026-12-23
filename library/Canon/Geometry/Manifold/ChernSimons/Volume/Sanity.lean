import Canon.Geometry.Manifold.ChernSimons.Volume
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace ChernSimons.VolumeSanity

/-- The standard orientation of the inner product space `ℝⁿ`: that of the standard basis. -/
def stdOrientation (n : ℕ) : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation

/-- The volume form `dx⁰ ∧ ⋯ ∧ dxⁿ⁻¹` of `ℝⁿ`, the determinant in the standard basis, as a
continuous alternating `n`-form. -/
def volForm (n : ℕ) : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
  (stdOrientation n).volumeForm.mkContinuous 1 fun m ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using (stdOrientation n).abs_volumeForm_apply_le m

/-- The volume form is `1` on the standard basis `e₀, …, eₙ₋₁`. -/
theorem volForm_std (n : ℕ) : volForm n (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = 1 := by
  have hb : (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
    funext fun i ↦ by rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  unfold volForm
  rw [AlternatingMap.coe_mkContinuous,
    (stdOrientation n).volumeForm_robust (EuclideanSpace.basisFun (Fin n) ℝ) rfl, hb,
    Module.Basis.det_self]

/-- On the model space `ℝⁿ` the change of tangent coordinates between any two points is the
identity: the only chart is the identity. -/
theorem tangentCoordChange_euclidean (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) x y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.id_comp, id_eq, (𝓡 n).range_eq_univ, fderivWithin_univ, fderiv_id]

/-- The inverse of the single chart of `ℝⁿ` is the identity. -/
theorem symm_extChartAt_euclidean (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    (extChartAt (𝓡 n) x).symm y = y := by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

/-- The chart law, left side, for any measure on `ℝⁿ`: the single chart is the identity. -/
theorem map_extChartAt_euclidean (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (μ.restrict (chartAt (EuclideanSpace ℝ (Fin n)) x).source).map (extChartAt (𝓡 n) x) = μ := by
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Measure.restrict_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Measure.map_id]

/-- The chart coefficient `ν(∂₀, …, ∂ₙ₋₁)` of the standard form is `1` at every point of `ℝⁿ`. -/
theorem coeff_eq_one (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    volForm n (fun i ↦ tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y)
      ((extChartAt (𝓡 n) x).symm y) (EuclideanSpace.single i 1)) = 1 := by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    tangentCoordChange_euclidean, ContinuousLinearMap.id_apply, volForm_std]

/-- The chart law, right side: Lebesgue measure with density `|ν| = 1` is Lebesgue measure. -/
theorem volume_withDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (extChartAt (𝓡 n) x).target).withDensity (fun y ↦ ENNReal.ofReal |volForm n fun i ↦
        tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y) ((extChartAt (𝓡 n) x).symm y)
          (EuclideanSpace.single i 1)|) = volume := by
  simp only [coeff_eq_one, abs_one, ENNReal.ofReal_one]
  rw [withDensity_const, one_smul, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    Measure.restrict_univ]

/-- The standard orientation of the smooth manifold `ℝⁿ`: every chart has sign `+1`. -/
def euclideanOrientation (n : ℕ) : HQFT.ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    rw [tangentCoordChange_euclidean]
    simp

/-- Euclidean `ℝⁿ` with its standard orientation, the volume form `dx⁰ ∧ ⋯ ∧ dxⁿ⁻¹` and Lebesgue
measure `μ = |ν|`: an oriented volume; the chart coefficient of `ν` is the constant `1`, so the
continuity clause holds. -/
def euclideanVolume (n : ℕ) :
    OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) (euclideanOrientation n) where
  μ := volume
  ν _ := volForm n
  pos x := by
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * volForm n (fun i ↦ EuclideanSpace.single i 1)
    rw [volForm_std]
    simp
  map_chart x := (map_extChartAt_euclidean n volume x).trans (volume_withDensity n x).symm
  continuousOn_chart x := continuousOn_const.congr fun y _ ↦ coeff_eq_one n x y

/-- The form of the inhabitant is `1` on the standard frame at every point: not the zero form. -/
theorem euclideanVolume_ν_std (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanVolume n).ν x (fun i ↦ EuclideanSpace.single i 1) = 1 :=
  volForm_std n

/-- The measure of the inhabitant is Lebesgue measure: not the zero measure, and not carried by a
bounded set. -/
theorem euclideanVolume_μ (n : ℕ) : (euclideanVolume n).μ = volume := rfl

/-- Against the standard volume the integral of a form is the Lebesgue integral of its value on
the standard frame. -/
theorem integral_euclideanVolume (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ∀ x : EuclideanSpace ℝ (Fin n), (Fin n → TangentSpace (𝓡 n) x) → E) :
    (euclideanVolume n).integral f = ∫ x, f x (fun i ↦ EuclideanSpace.single i 1) := by
  simp only [OrientedVolumeN.integral, euclideanVolume_ν_std, inv_one, one_smul,
    euclideanVolume_μ]

/-- Not constantly zero: the standard form itself, cut off by the indicator of a measurable set
`s`, integrates to the Lebesgue measure of `s`. -/
theorem integral_euclideanVolume_indicator (n : ℕ) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) :
    (euclideanVolume n).integral (fun x v ↦ s.indicator (fun _ ↦ volForm n v) x) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real s := by
  rw [integral_euclideanVolume]
  simp only [volForm_std]
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

section General

variable {n : ℕ} {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M] [MeasurableSpace M]
  {o : HQFT.ManifoldOrientation IM M}

/-- For a real form the integral is `∫ (ω(e)/ν(e)) dμ`. -/
theorem integral_real_eq_div (V : OrientedVolumeN n IM M o)
    (f : ∀ x : M, (Fin n → TangentSpace IM x) → ℝ) :
    V.integral f = ∫ x, f x (fun i ↦ EuclideanSpace.single i 1) /
      V.ν x (fun i ↦ EuclideanSpace.single i 1) ∂V.μ := by
  simp only [OrientedVolumeN.integral, smul_eq_mul, div_eq_inv_mul]

/-- The integral of the zero form is zero. -/
theorem integral_zero_form (V : OrientedVolumeN n IM M o) :
    V.integral (fun _ _ ↦ (0 : ℝ)) = 0 := by
  simp only [OrientedVolumeN.integral, smul_zero, integral_zero]

/-- The form of an oriented volume vanishes nowhere on the standard frame. -/
theorem ν_std_ne_zero (V : OrientedVolumeN n IM M o) (x : M) :
    V.ν x (fun i ↦ EuclideanSpace.single i 1) ≠ 0 := fun h ↦ by
  have hp := V.pos x
  rw [h, mul_zero] at hp
  exact lt_irrefl _ hp

/-- The integral of the volume form itself is the total mass `μ(M)`. -/
theorem integral_ν (V : OrientedVolumeN n IM M o) :
    V.integral (fun x v ↦ V.ν x v) = V.μ.real univ := by
  have h (x : M) : (V.ν x fun i ↦ EuclideanSpace.single i 1)⁻¹ •
      V.ν x (fun i ↦ EuclideanSpace.single i 1) = 1 := by
    rw [smul_eq_mul, inv_mul_cancel₀ (ν_std_ne_zero V x)]
  simp only [OrientedVolumeN.integral, h, integral_const, smul_eq_mul, mul_one]

/-- `(−ν)(v) = −ν(v)`, at the model-space type of the frames that occur in integrands. -/
theorem neg_ν_apply (V : OrientedVolumeN n IM M o) (y : M)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) : (-V.ν y) v = -V.ν y v := rfl

/-- The oriented volume `(μ, −ν)` of the reversed orientation: the sign clause is the sign of the
orientation, not positivity of `ν` alone. -/
def reverse (V : OrientedVolumeN n IM M o) : OrientedVolumeN n IM M o.reverse where
  μ := V.μ
  ν x := -V.ν x
  pos x := by
    have h : ((o.reverse.sign x : ℤ) : ℝ) = -((o.sign x : ℤ) : ℝ) := by
      simp only [HQFT.ManifoldOrientation.reverse, Units.val_neg, Int.cast_neg]
    simp only [h, neg_ν_apply, neg_mul_neg]
    exact V.pos x
  map_chart x := by simpa only [neg_ν_apply, abs_neg] using V.map_chart x
  continuousOn_chart x := (V.continuousOn_chart x).neg

/-- Reversing the orientation negates the integral: the integral divides by the oriented `ν`, not
by the density `|ν|`. -/
theorem integral_reverse (V : OrientedVolumeN n IM M o)
    (f : ∀ x : M, (Fin n → TangentSpace IM x) → ℝ) :
    (reverse V).integral f = -V.integral f := by
  simp only [OrientedVolumeN.integral, reverse, neg_ν_apply, inv_neg, neg_smul, integral_neg]

/-- For a top form, alternating in its vectors, the frame does not matter: on any frame `b` with
`ν(b) ≠ 0` at each point the ratio is the one the integral uses. -/
theorem integral_form_eq_of_frame (V : OrientedVolumeN n IM M o)
    (om : ∀ x : M, TangentSpace IM x [⋀^Fin n]→L[ℝ] ℝ)
    (b : ∀ x : M, Fin n → TangentSpace IM x) (hb : ∀ x, V.ν x (b x) ≠ 0) :
    V.integral (fun x v ↦ om x v) = ∫ x, om x (b x) / V.ν x (b x) ∂V.μ := by
  refine (integral_real_eq_div V _).trans (integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ ?_))
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hB : ⇑B = fun i ↦ EuclideanSpace.single i (1 : ℝ) :=
    funext fun i ↦ by simp [B]
  have key : ∀ (g : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ)
      (v : Fin n → EuclideanSpace ℝ (Fin n)),
      g v = g (fun i ↦ EuclideanSpace.single i 1) * B.det v := by
    intro g v
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ ↦ f v)
      (g.toAlternatingMap.eq_smul_basis_det B)
    rw [← hB]
    simpa using h
  have hν : V.ν x (b x) = _ := key (V.ν x) (b x)
  have hom : om x (b x) = _ := key (om x) (b x)
  have hd : B.det (b x) ≠ 0 := fun h0 ↦ hb x (hν.trans (mul_eq_zero_of_right _ h0))
  show _ = om x (b x) / V.ν x (b x)
  rw [hom, hν, mul_div_mul_right _ _ hd]
  rfl

end General

section Model

variable (n : ℕ) {o : HQFT.ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n))}

/-- On the model the chart coefficient of the form at `y`, in the chart at `x`, is its value on
the standard frame at `y`. -/
theorem coeff_eq (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o)
    (x y : EuclideanSpace ℝ (Fin n)) :
    V.ν ((extChartAt (𝓡 n) x).symm y) (fun i ↦ tangentCoordChange (𝓡 n) x
      ((extChartAt (𝓡 n) x).symm y) ((extChartAt (𝓡 n) x).symm y) (EuclideanSpace.single i 1)) =
        V.ν y fun i ↦ EuclideanSpace.single i 1 := by
  have key : ∀ z : EuclideanSpace ℝ (Fin n), z = y →
      V.ν z (fun i ↦ tangentCoordChange (𝓡 n) x z z (EuclideanSpace.single i 1)) =
        V.ν y fun i ↦ EuclideanSpace.single i 1 := by
    intro z hz
    subst hz
    simp only [tangentCoordChange_euclidean, ContinuousLinearMap.id_apply]
  exact key _ (symm_extChartAt_euclidean n x y)

/-- On the model the density `y ↦ ν_y(∂₀, …, ∂ₙ₋₁)` of every oriented volume is continuous. -/
theorem continuous_density (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o) :
    Continuous fun y ↦ V.ν y fun i ↦ EuclideanSpace.single i 1 := by
  have h := V.continuousOn_chart 0
  rw [show (extChartAt (𝓡 n) (0 : EuclideanSpace ℝ (Fin n))).target = univ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target]] at h
  exact (continuousOn_univ.mp h).congr fun y ↦ coeff_eq n V 0 y

/-- On the model the density of every oriented volume is Borel measurable: a non-measurable density
is refused, a fortiori from `continuous_density`. -/
theorem measurable_density (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o) :
    Measurable fun y ↦ V.ν y fun i ↦ EuclideanSpace.single i 1 :=
  (continuous_density n V).measurable

/-- A positive density with a step: `1` inside the unit ball of `ℝ³`, `2` outside. -/
def stepDensity (y : EuclideanSpace ℝ (Fin 3)) : ℝ := if ‖y‖ < 1 then 1 else 2

theorem stepDensity_pos (y : EuclideanSpace ℝ (Fin 3)) : 0 < stepDensity y := by
  unfold stepDensity
  split_ifs <;> norm_num

/-- The step density is not continuous: it takes the values `1` and `2` only, on a connected
space. -/
theorem stepDensity_not_continuous : ¬ Continuous stepDensity := fun hc ↦ by
  have h0 : stepDensity 0 = 1 := by simp [stepDensity]
  have h1 : stepDensity (EuclideanSpace.single 0 1) = 2 := by simp [stepDensity]
  have hmem : (3 / 2 : ℝ) ∈ range stepDensity :=
    (isPreconnected_range hc).Icc_subset ⟨0, h0⟩ ⟨_, h1⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨y, hy⟩ := hmem
  unfold stepDensity at hy
  split_ifs at hy <;> norm_num at hy

/-- The form `c · dx⁰ ∧ dx¹ ∧ dx²` has the value `c` on the standard frame. -/
theorem smul_volForm_std (c : ℝ) :
    (c • volForm 3) (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = c := by
  rw [ContinuousAlternatingMap.smul_apply, volForm_std, smul_eq_mul, mul_one]

/-- The form `c · dx⁰ ∧ dx¹ ∧ dx²` with the step density `c` is positive on the standard frame at
every point (so it meets the sign clause for the standard orientation) and is the form of no
oriented volume on `ℝ³`, for any orientation and any measure: its density is not continuous. Before
the continuity clause it was the form of one (with the measure of density `c`). -/
theorem not_exists_volume_stepDensity (o : HQFT.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ ∃ V : OrientedVolumeN 3 (𝓡 3) (EuclideanSpace ℝ (Fin 3)) o,
      ∀ x, V.ν x = stepDensity x • volForm 3 := by
  rintro ⟨V, hV⟩
  refine stepDensity_not_continuous ((continuous_density 3 V).congr fun y ↦ ?_)
  rw [hV y]
  exact smul_volForm_std (stepDensity y)

/-- On the model the measure of an oriented volume is Lebesgue measure with the density `|ν|`:
the measure is determined by the form. -/
theorem μ_eq_withDensity (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o) :
    V.μ = (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun y ↦
      ENNReal.ofReal |V.ν y fun i ↦ EuclideanSpace.single i 1| := by
  have h := (map_extChartAt_euclidean n V.μ 0).symm.trans (V.map_chart 0)
  rw [show (extChartAt (𝓡 n) (0 : EuclideanSpace ℝ (Fin n))).target = univ by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target], Measure.restrict_univ] at h
  rw [h]
  refine congrArg (Measure.withDensity volume) (funext fun y ↦ ?_)
  rw [coeff_eq n V 0 y]

/-- Over `ℝⁿ` with any orientation and any oriented volume the integral is that of calculus: the
form `g dx¹ ∧ ⋯ ∧ dxⁿ` goes to `∫ ±g`, the sign that of the orientation. In particular it does not
depend on the chosen volume. -/
theorem integral_eq_sign_smul (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ∀ x : EuclideanSpace ℝ (Fin n), (Fin n → TangentSpace (𝓡 n) x) → E) :
    V.integral f =
      ∫ x, ((o.sign x : ℤ) : ℝ) • f x (fun i ↦ EuclideanSpace.single i 1) := by
  have hm : Measurable fun y ↦ Real.toNNReal |V.ν y fun i ↦ EuclideanSpace.single i 1| :=
    continuous_real_toNNReal.measurable.comp
      (continuous_abs.comp (continuous_density n V)).measurable
  simp only [OrientedVolumeN.integral, μ_eq_withDensity n V]
  refine (integral_withDensity_eq_integral_smul hm _).trans (integral_congr_ae ?_)
  refine Filter.Eventually.of_forall fun y ↦ ?_
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (abs_nonneg _), smul_smul]
  congr 1
  have hp := V.pos y
  have hne := ν_std_ne_zero V y
  rcases Int.units_eq_one_or (o.sign y) with h | h <;> rw [h] at hp ⊢ <;> push_cast at hp ⊢
  · rw [one_mul] at hp
    exact (congrArg₂ (· * ·) (abs_of_pos hp) rfl).trans (mul_inv_cancel₀ hne)
  · rw [neg_one_mul, neg_pos] at hp
    exact (congrArg₂ (· * ·) (abs_of_neg hp) rfl).trans
      ((neg_mul _ _).trans (congrArg Neg.neg (mul_inv_cancel₀ hne)))

/-- The form with value `1` on the standard frames goes to the integral of the sign of the
orientation: `± vol` on a domain of constant sign. -/
theorem integral_one_eq_sign (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o) :
    V.integral (fun _ _ ↦ (1 : ℝ)) = ∫ x, ((o.sign x : ℤ) : ℝ) := by
  simp [integral_eq_sign_smul]

/-- On the model two oriented volumes give every form the same integral. -/
theorem integral_eq_of_two_volumes
    (V V' : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ∀ x : EuclideanSpace ℝ (Fin n), (Fin n → TangentSpace (𝓡 n) x) → E) :
    V.integral f = V'.integral f := by
  rw [integral_eq_sign_smul, integral_eq_sign_smul]

/-- On the model the measure of an oriented volume gives positive mass to every nonempty open set:
it cannot vanish off a ball. -/
theorem μ_pos_of_isOpen (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty) : 0 < V.μ U := by
  have hm : Measurable fun y ↦ ENNReal.ofReal |V.ν y fun i ↦ EuclideanSpace.single i 1| :=
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_density n V))).measurable
  have hd (y : EuclideanSpace ℝ (Fin n)) :
      ENNReal.ofReal |V.ν y fun i ↦ EuclideanSpace.single i 1| ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos]
    exact ν_std_ne_zero V y
  rw [pos_iff_ne_zero, μ_eq_withDensity n V]
  intro h0
  rw [withDensity_apply_eq_zero' hm.aemeasurable] at h0
  have hs : {y | ENNReal.ofReal |V.ν y fun i ↦ EuclideanSpace.single i 1| ≠ 0} ∩ U = U := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, ne_eq, hd y, not_false_eq_true, true_and]
  rw [hs] at h0
  exact (hU.measure_pos volume hne).ne' h0

/-- An orientation of `ℝⁿ` has constant sign, so the integral over oriented `ℝⁿ` is the Lebesgue
integral of the coefficient on the standard frame, or its negative. -/
theorem integral_eq_or_eq_neg (V : OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n)) o)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ∀ x : EuclideanSpace ℝ (Fin n), (Fin n → TangentSpace (𝓡 n) x) → E) :
    V.integral f = ∫ x, f x (fun i ↦ EuclideanSpace.single i 1) ∨
      V.integral f = -∫ x, f x (fun i ↦ EuclideanSpace.single i 1) := by
  have hlc : IsLocallyConstant o.sign := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
    filter_upwards [o.eventually_coherent x] with y hy
    rw [tangentCoordChange_euclidean] at hy
    simp at hy
    rcases Int.units_eq_one_or (o.sign x) with h | h <;>
      rcases Int.units_eq_one_or (o.sign y) with h' | h' <;> simp [h, h'] at hy ⊢ <;> linarith
  have h0 := fun x ↦ hlc.apply_eq_of_preconnectedSpace x 0
  rw [integral_eq_sign_smul]
  rcases Int.units_eq_one_or (o.sign 0) with h | h
  · left; simp [h0, h]
  · right; simp [h0, h, integral_neg]

end Model

end ChernSimons.VolumeSanity
