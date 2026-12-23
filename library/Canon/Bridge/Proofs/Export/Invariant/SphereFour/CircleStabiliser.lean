/-
Matrices of the classes of the plane that keep a circle round two of the three marked points.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.HalfTurnWords
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.TwistAction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Criterion
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The circle round two points and the matrices of half turn words

The picture functional turns a class of the plane into a conjugation by the product of the half
turn matrices of one of its words. The skein of the circle round `-1` and `0` is fixed by every
diffeomorphism that keeps the circle as a set, so the matrix of such a class commutes with that
of the left half turn. Letting the parameter tend to a primitive eighth root of unity, where the
half turn matrices are integral shears up to scalars, gives a lower triangular integral matrix.
So the class of a word is trivial exactly when its matrix is scalar.

## Main results

* `Export.SphereFour.zero_one_eq_zero_of_keeps`: the matrix of a class keeping the circle;
* `Export.SphereFour.turnClass_eq_one_iff`: the kernel;
* `Export.SphereFour.exists_eq_zpow_of_conj_keeps`: the classes that conjugate a twist about the
  circle into a class keeping it.
-/

noncomputable section

open Canon Canon.FourPuncturedSphere Canon.QuantumRep Matrix Filter
open scoped Manifold ContDiff Topology MatrixGroups

namespace Export.SphereFour

/-- The inverse of the matrix of a half turn, as an invertible matrix. -/
def stepUnit (A : ℂˣ) (b : Bool) : GL (Fin 2) ℂ where
  val := stepMatrix A⁻¹ b
  inv := stepMatrix A b
  val_inv := by simpa using stepMatrix_mul_inv A⁻¹ b
  inv_val := stepMatrix_mul_inv A b

/-- The matrix of a word in the half turns at a parameter. -/
def wordUnit (A : ℂˣ) : FreeGroup Bool →* GL (Fin 2) ℂ :=
  FreeGroup.lift (stepUnit A)

/-- The skeins of the plane with the three marked points removed. -/
abbrev PlaneSkein (A : ℂˣ) : Type _ :=
  SkeinAlgebra (Canon.Manifold.planeOrientation.restrict (puncturedOpens points)) ℂ A

/-- The action of a word on skeins. -/
def wordAction (A : ℂˣ) (u : FreeGroup Bool) : PlaneSkein A ≃ₐ[ℂ] PlaneSkein A :=
  skeinAction _ ℂ A (restrictClass _ points (turnClass u))

/-- The action of words is multiplicative. -/
theorem wordAction_mul (A : ℂˣ) (u v : FreeGroup Bool) (x : PlaneSkein A) :
    wordAction A (u * v) x = wordAction A u (wordAction A v x) := by
  simp [wordAction]

/-- The picture functional normalised at the empty skein. -/
def normalised (A : ℂˣ) (x : PlaneSkein A) : Matrix (Fin 2) (Fin 2) ℂ :=
  pictureFunctional A x * (pictureFunctional A 1)⁻¹

variable {A : ℂˣ} {r : ℕ}

/-- A half turn conjugates the normalised functional by its matrix. -/
theorem normalised_wordAction_of (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) (b : Bool)
    (x : PlaneSkein A) :
    normalised A (wordAction A (.of b) x) * (wordUnit A (.of b) : Matrix (Fin 2) (Fin 2) ℂ) =
      (wordUnit A (.of b) : Matrix (Fin 2) (Fin 2) ℂ) * normalised A x := by
  have hT : (wordUnit A (.of b) : Matrix (Fin 2) (Fin 2) ℂ) = stepMatrix A⁻¹ b := by
    rw [wordUnit, FreeGroup.lift_apply_of]
    rfl
  have hST : stepMatrix A b * stepMatrix A⁻¹ b = 1 := stepMatrix_mul_inv A b
  have hTS : stepMatrix A⁻¹ b * stepMatrix A b = 1 := by simpa using stepMatrix_mul_inv A⁻¹ b
  have key : ∀ y, stepMatrix A b * pictureFunctional A (wordAction A (.of b) y) =
      pictureFunctional A y * (stepMatrix A b)ᵀ := fun y => by
    rw [wordAction, show turnClass (.of b) = MappingClassGroup.mk _ _ (turn b) from
      congrArg (MappingClassGroup.mk _ _) FreeGroup.lift_apply_of]
    exact stepMatrix_mul_pictureFunctional A b y
  have hu : IsUnit (pictureFunctional A 1).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_pictureFunctional_one hA hr)
  have h1 := key 1
  rw [map_one] at h1
  -- move the transpose across the value at the empty skein
  have hcomm : (stepMatrix A b)ᵀ * (pictureFunctional A 1)⁻¹ =
      (pictureFunctional A 1)⁻¹ * stepMatrix A b := by
    calc (stepMatrix A b)ᵀ * (pictureFunctional A 1)⁻¹ = (pictureFunctional A 1)⁻¹ *
          (pictureFunctional A 1 * (stepMatrix A b)ᵀ) * (pictureFunctional A 1)⁻¹ := by
          rw [← mul_assoc, nonsing_inv_mul _ hu, one_mul]
      _ = _ := by rw [← h1, mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
  have hx : pictureFunctional A (wordAction A (.of b) x) =
      stepMatrix A⁻¹ b * (pictureFunctional A x * (stepMatrix A b)ᵀ) := by
    rw [← key x, ← mul_assoc, hTS, one_mul]
  rw [hT, normalised, normalised, hx]
  simp only [mul_assoc]
  rw [← mul_assoc (stepMatrix A b)ᵀ, hcomm, mul_assoc, hST, mul_one]

/-- A word conjugates the normalised functional by its matrix. -/
theorem normalised_wordAction (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) (u : FreeGroup Bool) :
    ∀ x : PlaneSkein A,
      normalised A (wordAction A u x) * (wordUnit A u : Matrix (Fin 2) (Fin 2) ℂ) =
        (wordUnit A u : Matrix (Fin 2) (Fin 2) ℂ) * normalised A x := by
  induction u using FreeGroup.induction_on with
  | C1 => intro x; simp [wordAction]
  | of b => exact normalised_wordAction_of hA hr b
  | inv_of b hb =>
    intro x
    have h := hb (wordAction A (FreeGroup.of b)⁻¹ x)
    rw [← wordAction_mul, mul_inv_cancel, show wordAction A 1 x = x by simp [wordAction]] at h
    rw [map_inv]
    refine (Units.inv_mul_cancel_left (wordUnit A (.of b)) _).symm.trans ?_
    rw [← mul_assoc ((wordUnit A (.of b) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ), ← h,
      Units.mul_inv_cancel_right]
  | mul u v hu hv =>
    intro x
    rw [wordAction_mul, map_mul, Units.val_mul, ← mul_assoc, hu, mul_assoc, hv, mul_assoc]

/-- The circle round `-1` and `0`, as a set of the plane. -/
def circleSet : Set ℂ := Set.range encirclingPoint

/-- The circle round `-1` and `0` is the sphere of radius `9 / 10` about `-1 / 2`. -/
theorem circleSet_eq : circleSet = Metric.sphere (-(1 / 2) : ℂ) (9 / 10) := by
  ext z
  rw [Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨t, rfl⟩
    rw [Complex.norm_def, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num), Complex.normSq_apply]
    simp [encirclingPoint]
    linear_combination (-(81 / 100) : ℝ) * Skein.Closure.sn_sq_add_cn_sq t
  · intro hz
    set w := z - -(1 / 2) with hw
    refine ⟨Complex.arg w / (2 * Real.pi), ?_⟩
    have hzw : z = w + -(1 / 2) := (sub_add_cancel _ _).symm
    have h := Complex.norm_mul_cos_add_sin_mul_I w
    rw [hz] at h
    set θ := Complex.arg w with hθ
    have he : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    have hre : w.re = 9 / 10 * Real.cos θ := by
      conv_lhs => rw [← h]
      simp [Complex.cos_ofReal_re]
    have him : w.im = 9 / 10 * Real.sin θ := by
      conv_lhs => rw [← h]
      simp [Complex.sin_ofReal_re]
    rw [hzw]
    apply Complex.ext <;> simp [encirclingPoint, Skein.Closure.sn, Skein.Closure.cn, he, hre, him]
    ring

/-- The left half turn keeps the circle. -/
theorem turn_false_image_circleSet : (turn false : ℂ ≃ₜ ℂ) '' circleSet = circleSet := by
  have hoff : ∀ y ∈ circleSet, ∀ side, (1 : ℝ) / 4 ≤ ‖y - pairPoint (-(1 / 2)) side‖ := by
    intro y hy side
    rw [circleSet_eq, Metric.mem_sphere, dist_eq_norm] at hy
    have h2 := (norm_pairPoint_sub (-(1 / 2)) side).2
    have h3 := norm_sub_le_norm_sub_add_norm_sub y (pairPoint (-(1 / 2)) side)
      (((-(1 / 2) : ℝ) : ℂ))
    have e : (((-(1 / 2) : ℝ) : ℂ)) = (-(1 / 2) : ℂ) := by push_cast; rfl
    rw [e] at h2 h3
    linarith
  have hval : ∀ y ∈ circleSet, (turn false : ℂ ≃ₜ ℂ) y =
      rotation ((-(1 / 2) : ℝ) : ℂ) discProfile contDiff_discProfile (1 / 2) y := fun y hy =>
    (turnPath_apply _ _ _).trans (congrArg _ (spins_of_forall_le (hoff y hy) _))
  have hrot : ∀ t, ∀ y ∈ circleSet,
      rotation ((-(1 / 2) : ℝ) : ℂ) discProfile contDiff_discProfile t y ∈ circleSet := by
    intro t y hy
    rw [circleSet_eq, Metric.mem_sphere, dist_eq_norm] at hy ⊢
    have e : (((-(1 / 2) : ℝ) : ℂ)) = (-(1 / 2) : ℂ) := by push_cast; rfl
    rw [← e] at hy ⊢
    rwa [norm_rotation_sub]
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [hval y hy]
    exact hrot _ y hy
  · set R := rotation ((-(1 / 2) : ℝ) : ℂ) discProfile contDiff_discProfile (1 / 2) with hR
    have hy' : R.symm y ∈ circleSet := hrot (-(1 / 2)) y hy
    exact ⟨_, hy', (hval _ hy').trans (R.apply_symm_apply y)⟩

/-- A diffeomorphism of the plane keeping the circle fixes its skein. -/
theorem skeinAction_encircling (A : ℂˣ)
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hg : (g : ℂ ≃ₜ ℂ) '' circleSet = circleSet) :
    skeinAction _ ℂ A (restrictClass _ points (MappingClassGroup.mk _ _ g))
        (SkeinAlgebra.mk _ ℂ A encirclingCurve.flatLift) =
      SkeinAlgebra.mk _ ℂ A encirclingCurve.flatLift := by
  rw [restrictClass_mk, skeinAction_mk_apply, SkeinAlgebra.inducedMap_mk]
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map]
  set G := puncturedMap g with hG
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G := contMDiff_puncturedMap g
  have hband : ∀ t s, (g : ℂ ≃ₜ ℂ) (encirclingPoint t) = encirclingPoint s →
      tangentMap (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ))
        (Prod.map G id : _ × openUnitInterval → _ × openUnitInterval)
          (encirclingCurve.flatBand t) = encirclingCurve.flatBand s := by
    intro t s hts
    have h₂ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval)
        middleHeight := mdifferentiableAt_id
    simp only [tangentMap, SimpleClosedCurve.flatBand, equivTangentBundleProd]
    refine Bundle.TotalSpace.ext (Prod.ext (Subtype.ext hts) rfl) (heq_of_eq ?_)
    rw [mfderiv_prodMap ((hsm (encirclingCurve t)).mdifferentiableAt (by simp)) h₂, mfderiv_id]
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (encirclingCurve t) 0, (1 : ℝ)) = ((0 : ℂ), (1 : ℝ))
    exact Prod.ext (map_zero _) rfl
  simp only [FramedLink.support, SimpleClosedCurve.flatLift, Set.iUnion_const, ← Set.range_comp]
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ?_)
    (Set.range_subset_iff.2 fun s => ?_)
  · obtain ⟨s, hs⟩ : (g : ℂ ≃ₜ ℂ) (encirclingPoint t) ∈ circleSet :=
      hg.subset ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨s, (hband t s hs.symm).symm⟩
  · obtain ⟨_, ⟨t, rfl⟩, hs⟩ : encirclingPoint s ∈ (g : ℂ ≃ₜ ℂ) '' circleSet :=
      hg.symm ▸ ⟨s, rfl⟩
    exact ⟨t, hband t s hs⟩

/-- The normalised functional is no scalar at the circle. -/
theorem normalised_encircling_ne_smul (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r) (c : ℂ) :
    normalised A (SkeinAlgebra.mk _ ℂ A encirclingCurve.flatLift) ≠ c • 1 := by
  intro h
  have hu : IsUnit (pictureFunctional A 1).det :=
    (isUnit_iff_isUnit_det _).1 (isUnit_pictureFunctional_one hA hr)
  have hΦ := congrArg (· * pictureFunctional A 1) h
  simp only [normalised, mul_assoc, nonsing_inv_mul _ hu, mul_one, smul_mul_assoc, one_mul] at hΦ
  have h0 := congrFun (congrFun hΦ 0) 0
  have h1 := congrFun (congrFun hΦ 1) 1
  rw [Matrix.smul_apply, pictureFunctional_one_diag, smul_eq_mul] at h0 h1
  rw [pictureFunctional_encircling_zero] at h0
  rw [pictureFunctional_encircling_one] at h1
  set a := (A : ℂ)
  set b := (↑A⁻¹ : ℂ)
  have hd := circleValue_ne_zero hA hr
  have hc : c = -(a ^ 2 + b ^ 2) :=
    mul_right_cancel₀ (pow_ne_zero 2 hd) (h0.symm.trans (pow_succ' _ _))
  subst hc
  have h2 : (-(a ^ 4 + b ^ 4)) ^ 2 = (-(a ^ 2 + b ^ 2)) ^ 2 :=
    mul_right_cancel₀ hd (h1.trans (mul_comm _ _))
  have e3 : ∀ n, a ^ n * b ^ n = 1 := fun n => by
    rw [← mul_pow, show a * b = 1 from A.mul_inv, one_pow]
  have e' : (a ^ 12 - 1) * (a ^ 4 - 1) = 0 := by
    linear_combination a ^ 8 * h2 - 2 * a ^ 8 * (e3 4) - (e3 8) + 2 * a ^ 8 * (e3 2) +
      a ^ 4 * (e3 4)
  rcases mul_eq_zero.1 e' with e' | e'
  · exact parameter_pow_ne_one hA hr three_pos (by norm_num) (sub_eq_zero.1 e')
  · exact parameter_pow_ne_one hA hr one_pos (by norm_num) (sub_eq_zero.1 e')

/-- The matrix of a class keeping the circle commutes with that of the left half turn. -/
theorem commute_wordUnit_of_keeps (hA : IsPrimitiveRoot (A ^ 4) r) (hr : 4 ≤ r)
    {u : FreeGroup Bool}
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hu : MappingClassGroup.mk _ _ g = turnClass u)
    (hg : (g : ℂ ≃ₜ ℂ) '' circleSet = circleSet) :
    wordUnit A (u * .of false) = wordUnit A (.of false * u) := by
  set N := normalised A (SkeinAlgebra.mk _ ℂ A encirclingCurve.flatLift)
  have key : ∀ {v : FreeGroup Bool}
      {h : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)},
      MappingClassGroup.mk _ _ h = turnClass v → (h : ℂ ≃ₜ ℂ) '' circleSet = circleSet →
        Commute (wordUnit A v : Matrix (Fin 2) (Fin 2) ℂ) N := fun {v h} hv hh => by
    have hn := normalised_wordAction hA hr v (SkeinAlgebra.mk _ ℂ A encirclingCurve.flatLift)
    rw [wordAction, ← hv, skeinAction_encircling A hh] at hn
    exact hn.symm
  refine Units.ext ?_
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
  exact (TwistMonodromy.commute_of_commute (normalised_encircling_ne_smul hA hr) (key hu hg)
    (key (v := .of false) (h := turn false)
      (congrArg (MappingClassGroup.mk _ _) FreeGroup.lift_apply_of.symm)
      turn_false_image_circleSet)).eq

/-- The matrix of a word depends continuously on the parameter. -/
theorem continuous_wordUnit (u : FreeGroup Bool) :
    Continuous fun A : ℂˣ => (wordUnit A u : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction u using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of b =>
    simp only [wordUnit, FreeGroup.lift_apply_of, stepUnit]
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun A : ℂˣ => (A : ℂ) := Units.continuous_val
    have h2 : Continuous fun A : ℂˣ => (↑A⁻¹ : ℂ) := Units.continuous_coe_inv
    cases b <;> fin_cases i <;> fin_cases j <;> simp [stepMatrix, -Units.val_inv_eq_inv_val] <;> fun_prop
  | inv_of b _ =>
    simp only [wordUnit, map_inv, FreeGroup.lift_apply_of, stepUnit]
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun A : ℂˣ => (A : ℂ) := Units.continuous_val
    have h2 : Continuous fun A : ℂˣ => (↑A⁻¹ : ℂ) := Units.continuous_coe_inv
    cases b <;> fin_cases i <;> fin_cases j <;> simp [stepMatrix, -Units.val_inv_eq_inv_val] <;> fun_prop
  | mul u v hu hv =>
    simp only [map_mul, Units.val_mul]
    exact hu.matrix_mul hv

/-- The primitive eighth root of unity `exp (π i / 4)`. -/
def eighthRoot : ℂˣ := Units.mk0 (Complex.exp (Real.pi / 4 * Complex.I)) (Complex.exp_ne_zero _)

/-- Parameters with `A ^ 4` of large odd order approach the eighth root. -/
theorem exists_tendsto_eighthRoot : ∃ A : ℕ → ℂˣ, Tendsto A atTop (𝓝 eighthRoot) ∧
    ∀ n, 2 ≤ n → IsPrimitiveRoot (A n ^ 4) (2 * n + 1) := by
  let θ : ℕ → ℝ := fun n => Real.pi * ((n : ℝ) / (2 * n + 1)) / 2
  refine ⟨fun n => Units.mk0 (Complex.exp (θ n * Complex.I)) (Complex.exp_ne_zero _), ?_,
    fun n hn => ?_⟩
  · have hlim : Tendsto θ atTop (𝓝 (Real.pi / 4)) := by
      have h : Tendsto (fun n : ℕ => (n : ℝ) / (2 * n + 1)) atTop (𝓝 (1 / 2)) := by
        have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
        have h2 : ∀ n : ℕ, (n : ℝ) / (2 * n + 1) = 1 / 2 - 1 / (2 * (2 * n + 1)) := fun n => by
          field_simp
          ring
        simp only [h2]
        have h3 : Tendsto (fun n : ℕ => 1 / (2 * (2 * (n : ℝ) + 1))) atTop (𝓝 0) := by
          refine squeeze_zero (fun n => by positivity) (fun n => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          gcongr
          linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        simpa only [sub_zero] using h3.const_sub (1 / 2)
      have := (h.const_mul Real.pi).div_const 2
      convert this using 1
      ring_nf
    rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
    have h := ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).tendsto _).comp hlim
    simpa [Function.comp_def, eighthRoot] using h
  · refine IsPrimitiveRoot.coe_units_iff.1 ?_
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
    convert Complex.isPrimitiveRoot_exp_of_coprime n (2 * n + 1) (by omega) ?_ using 2
    · simp only [θ]
      push_cast
      field_simp
      ring
    · rw [Nat.coprime_iff_gcd_eq_one]
      simp

/-- At the eighth root the matrix of a word is, up to a scalar and a diagonal change of basis, its
integral matrix. -/
theorem wordUnit_eighthRoot_mul (u : FreeGroup Bool) :
    (wordUnit eighthRoot u : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, Complex.I] =
      (FreeGroup.lift (fun _ => eighthRoot) u : ℂ) •
        (!![1, 0; 0, Complex.I] *
          (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ)) := by
  have h2 : (eighthRoot : ℂ) ^ 2 = Complex.I := by
    rw [eighthRoot, Units.val_mk0, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = (Real.pi / 2 : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hinv : (↑eighthRoot⁻¹ : ℂ) = -Complex.I * eighthRoot := by
    rw [Units.val_inv_eq_inv_val]
    refine inv_eq_of_mul_eq_one_left ?_
    linear_combination -Complex.I * h2 - Complex.I_sq
  have h3 : (eighthRoot : ℂ) ^ 3 = Complex.I * eighthRoot := by
    rw [pow_succ, h2]
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of b =>
    rw [wordUnit, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    cases b <;> simp only [coe_turnMatrix_of_false, coe_turnMatrix_of_true] <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [stepUnit, stepMatrix, mul_apply, Fin.sum_univ_two,
        vecMul, dotProduct, -Units.val_inv_eq_inv_val, hinv] <;> ring_nf <;>
      simp [Complex.I_sq, h3, ← mul_assoc, Complex.I_mul_I]
  | inv_of b hb =>
    simp only [map_inv]
    have e := congrArg (fun X => (((wordUnit eighthRoot (.of b))⁻¹ : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) * X * (((turnMatrix (.of b))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ)) hb
    simp only [Units.inv_mul_cancel_left, mul_smul_comm, smul_mul_assoc, mul_assoc] at e
    rw [← Matrix.map_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel] at e
    simp only [SpecialLinearGroup.coe_one, Matrix.map_one, map_one, map_zero, mul_one] at e
    rw [e, smul_smul, Units.inv_mul, one_smul]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Units.val_mul, SpecialLinearGroup.coe_mul, Matrix.map_mul,
      mul_assoc, hy, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, mul_assoc, smul_smul,
      Units.val_mul, mul_comm]

/-- The matrix of a class that keeps the circle is lower triangular. -/
theorem zero_one_eq_zero_of_keeps {u : FreeGroup Bool}
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hu : MappingClassGroup.mk _ _ g = turnClass u)
    (hg : (g : ℂ ≃ₜ ℂ) '' circleSet = circleSet) :
    (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
  obtain ⟨A, hA, hAr⟩ := exists_tendsto_eighthRoot
  have heq : (wordUnit eighthRoot (u * .of false) : Matrix (Fin 2) (Fin 2) ℂ) =
      wordUnit eighthRoot (.of false * u) := by
    refine tendsto_nhds_unique (((continuous_wordUnit _).tendsto _).comp hA)
      ((((continuous_wordUnit (.of false * u)).tendsto _).comp hA).congr' ?_)
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Function.comp_apply,
      commute_wordUnit_of_keeps (hAr n hn) (by omega) hu hg]
  have e := (wordUnit_eighthRoot_mul (u * .of false)).symm.trans
    ((congrArg (fun X => X * !![1, 0; 0, Complex.I]) heq).trans
      (wordUnit_eighthRoot_mul (.of false * u)))
  rw [map_mul, map_mul (FreeGroup.lift _) (FreeGroup.of false), mul_comm
    (FreeGroup.lift (fun _ : Bool => eighthRoot) (FreeGroup.of false))] at e
  have e00 := congrFun (congrFun e 0) 0
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_right_inj' (Units.ne_zero _)] at e00
  simp [mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_mul, vecMul, dotProduct] at e00
  exact_mod_cast e00

/-- A word with trivial class has scalar matrix. -/
theorem isScalar_of_turnClass_eq_one {u : FreeGroup Bool} (hu : turnClass u = 1) :
    IsScalar (turnMatrix u) := by
  have h1 : (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 :=
    zero_one_eq_zero_of_keeps (g := 1) (by rw [hu, map_one]) (Set.image_id circleSet)
  have h2 : (turnMatrix ((FreeGroup.of true)⁻¹ * u * .of true) :
      Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 :=
    zero_one_eq_zero_of_keeps (g := 1)
      (by rw [map_mul, map_mul, hu, map_inv, map_one]; simp) (Set.image_id circleSet)
  have hdet := (turnMatrix u).det_coe
  rw [det_fin_two, h1, zero_mul, sub_zero] at hdet
  have hd : (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  refine ⟨h1, ?_, hd⟩
  simp [mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    adjugate_fin_two, vecMul, dotProduct, h1] at h2
  linarith

/-- The class of a word is trivial exactly when its matrix is scalar. -/
theorem turnClass_eq_one_iff {u : FreeGroup Bool} :
    turnClass u = 1 ↔ IsScalar (turnMatrix u) := by
  refine ⟨isScalar_of_turnClass_eq_one, fun h => ?_⟩
  have hfix := fun q (hq : q ∈ points) => apply_eq_self_of_scalar h hq
  obtain ⟨w, hw⟩ := exists_mk_eq_twistHom (turnDiffeo u) (hfix 0 (by simp [points]))
    (hfix (-1) (by simp [points])) (hfix 1 (by simp [points]))
  have hw' : turnClass u = turnClass (squareWord w) := ((turnClass_squareWord w).trans hw).symm
  have hs : IsScalar (turnMatrix (u * (squareWord w)⁻¹)) :=
    isScalar_of_turnClass_eq_one (by rw [map_mul, map_inv, hw', mul_inv_cancel])
  have hsw : IsScalar (turnMatrix (squareWord w)) := by
    obtain ⟨ε, hε, he⟩ := h.exists_eq
    obtain ⟨δ, hδ, hd⟩ := hs.exists_eq
    have hu' : (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) =
        δ • (turnMatrix (squareWord w) : Matrix (Fin 2) (Fin 2) ℤ) := by
      conv_lhs => rw [← inv_mul_cancel_right u (squareWord w), map_mul,
        SpecialLinearGroup.coe_mul, hd, smul_mul_assoc, one_mul]
    rw [he] at hu'
    have h01 := congrFun (congrFun hu' 0) 1
    have h10 := congrFun (congrFun hu' 1) 0
    have h00 := congrFun (congrFun hu' 0) 0
    have h11 := congrFun (congrFun hu' 1) 1
    simp at h01 h10 h00 h11
    rcases hδ with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp_all
  rw [hw', eq_one_of_scalar_squareWord hsw, map_one, map_one]

/-- A class that conjugates a non-trivial twist about the circle into a class keeping the circle
is a power of the left half turn. -/
theorem exists_eq_zpow_of_conj_keeps {u : FreeGroup Bool} {k : ℤ} (hk : k ≠ 0)
    {g : markedDiffeomorphismGroup Canon.Manifold.planeOrientation (points : Set ℂ)}
    (hu : MappingClassGroup.mk _ _ g = turnClass (u⁻¹ * .of false ^ k * u))
    (hg : (g : ℂ ≃ₜ ℂ) '' circleSet = circleSet) :
    ∃ j : ℤ, turnClass u = turnClass (.of false) ^ j := by
  have hpow : ∀ n : ℤ, ((turnMatrix (FreeGroup.of false) ^ n : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -n, 1] := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [one_fin_two]
    | succ i hi =>
      rw [_root_.zpow_add, zpow_one, SpecialLinearGroup.coe_mul, hi,
        coe_turnMatrix_of_false]
      simp
      ring
    | pred i hi =>
      rw [_root_.zpow_sub, zpow_one, SpecialLinearGroup.coe_mul, hi,
        SpecialLinearGroup.coe_inv, coe_turnMatrix_of_false]
      simp [adjugate_fin_two]
      ring
  have h := zero_one_eq_zero_of_keeps hu hg
  simp [map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, hpow,
    mul_apply, Fin.sum_univ_two] at h
  set M := (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) with hM
  have hb : M 0 1 = 0 := by
    have : k * (M 0 1 * M 0 1) = 0 := by linear_combination h
    simpa [hk] using this
  have hdet := (turnMatrix u).det_coe
  rw [← hM, det_fin_two, hb, zero_mul, sub_zero] at hdet
  have hd : M 0 0 = M 1 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  refine ⟨-(M 0 0 * M 1 0), ?_⟩
  rw [← map_zpow, ← mul_inv_eq_one, ← map_inv, ← map_mul, turnClass_eq_one_iff, IsScalar]
  have hsq : M 0 0 * M 0 0 = 1 := by rw [hd] at hdet ⊢; exact hdet
  simp [map_mul, SpecialLinearGroup.coe_mul, hpow, mul_apply, Fin.sum_univ_two, ← hM, hb, hd]
  rw [hd] at hsq
  linear_combination -M 1 0 * hsq

end Export.SphereFour

end
