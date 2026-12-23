import Canon.AlgebraicTopology.KTheory.Equivariant.Pin2Sphere
import Canon.AlgebraicTopology.KTheory.Equivariant.RealIdempotent.Sanity
import Canon.RepresentationTheory.Pin2.Sanity

/-!
# Tests of the representation spheres of Pin(2)

The Möbius bundle over the circle `S^{R̃}`, whose fibre at infinity is the trivial representation
and whose fibre over the origin is `R̃`, gives a reduced class that is not zero.
-/

namespace ComplementaryLemmas

noncomputable section

open Bornology Filter Matrix OnePoint Quaternion Topology

/-- The number `±1` by which an element of Pin(2) acts on `R̃`. -/
def pin2Scalar : pin2 →* ℝ where
  toFun g := pin2Sign g 1
  map_one' := LinearMap.congr_fun (map_one pin2Sign) 1
  map_mul' g h := by
    have h1 := (pin2Sign g).map_smul (pin2Sign h 1) 1
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at h1
    exact (LinearMap.congr_fun (map_mul pin2Sign g h) 1).trans h1

theorem pin2Sign_apply (g : pin2) (t : ℝ) : pin2Sign g t = pin2Scalar g * t := by
  have h1 := (pin2Sign g).map_smul t 1
  rw [smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at h1
  exact h1

theorem pin2Scalar_eq (g : pin2) : pin2Scalar g = ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 +
    ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 - ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 -
      ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2 :=
  mul_one _

theorem pin2Scalar_sq (g : pin2) : pin2Scalar g ^ 2 = 1 := by
  have hn := congrArg QuaternionAlgebra.re (Unitary.coe_star_mul_self (g : unitary ℍ[ℝ]))
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_one] at hn
  rw [pin2Scalar_eq]
  rcases mem_pin2.1 g.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hn ⊢
  · have h : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 + ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 = 1 := by
      linear_combination hn
    linear_combination (((g : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 +
      ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 + 1) * h
  · have h : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 + ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2 = 1 := by
      linear_combination hn
    linear_combination (((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 +
      ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2 + 1) * h

theorem continuous_pin2Scalar : Continuous pin2Scalar := by
  have hc : Continuous fun q : pin2 => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h1 := continuous_re.comp hc
  have h2 := continuous_imI.comp hc
  have h3 := continuous_imJ.comp hc
  have h4 := continuous_imK.comp hc
  exact ((((h1.pow 2).add (h2.pow 2)).sub (h3.pow 2)).sub (h4.pow 2)).congr fun g =>
    (pin2Scalar_eq g).symm

/-- The projection of `ℝ²` on the line that the Möbius bundle has over the point `t`. -/
def moebiusMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + t ^ 2)⁻¹ • !![t ^ 2, t; t, 1]

theorem tendsto_moebiusMatrix : Tendsto moebiusMatrix (cocompact ℝ) (𝓝 !![1, 0; 0, 0]) := by
  have h0 : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have hu : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun t => ?_)
      ((tendsto_pow_atTop two_ne_zero).comp h0))
    simp
  have ht : Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹ * t) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (tendsto_inv_atTop_zero.comp h0)
    have h1 : 0 < 1 + t ^ 2 := by positivity
    rw [norm_mul, norm_inv, Real.norm_of_nonneg h1.le]
    rcases eq_or_ne t 0 with rfl | h
    · simp
    · have h2 : 0 < ‖t‖ := norm_pos_iff.2 h
      change (1 + t ^ 2)⁻¹ * ‖t‖ ≤ ‖t‖⁻¹
      rw [inv_mul_le_iff₀ h1, ← div_eq_mul_inv, le_div_iff₀ h2, ← pow_two, Real.norm_eq_abs, sq_abs]
      linarith
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · change Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹ * t ^ 2) _ (𝓝 1)
    refine Tendsto.congr (fun t => ?_) (sub_zero (1 : ℝ) ▸ tendsto_const_nhds.sub hu)
    have h1 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · exact ht
  · exact ht
  · change Tendsto (fun t : ℝ => (1 + t ^ 2)⁻¹ * 1) _ (𝓝 0)
    simpa using hu

theorem continuous_moebiusMatrix : Continuous moebiusMatrix := by
  have hu : Continuous fun t : ℝ => (1 + t ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => by positivity
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  exacts [hu.mul (continuous_pow 2), hu.mul continuous_id, hu.mul continuous_id,
    hu.mul continuous_const]

theorem tendsto_coordinate :
    Tendsto (fun v : Pin2Sum 0 1 => v.2 0) (coclosedCompact _) (cocompact ℝ) := by
  rw [coclosedCompact_eq_cocompact]
  refine (Function.LeftInverse.isClosedEmbedding (X := ℝ) (Y := Pin2Sum 0 1)
    (f := fun t => (fun _ => 0, fun _ => t)) (fun v => ?_) ?_ ?_).tendsto_cocompact
  · refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
  · exact continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  · exact (continuous_apply 0).comp continuous_snd

/-- The Möbius bundle over the circle `S^{R̃}`. -/
def moebius : RealIdempotent pin2 (RepresentationSphere (Pin2Sum 0 1)) where
  index := Fin 2
  rep :=
    { toFun := fun g => diagonal ![1, pin2Scalar g]
      map_one' := by
        rw [map_one]
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      map_mul' := fun g h => by
        rw [map_mul, diagonal_mul_diagonal]
        congr 1
        ext i
        fin_cases i <;> simp }
  continuous_rep := by
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_const, continuous_pin2Scalar]
  matrix := OnePoint.continuousMapMk ⟨fun v : Pin2Sum 0 1 => moebiusMatrix (v.2 0),
    continuous_moebiusMatrix.comp ((continuous_apply 0).comp continuous_snd)⟩
    !![1, 0; 0, 0] (tendsto_moebiusMatrix.comp tendsto_coordinate)
  isIdempotentElem x := by
    induction x using OnePoint.rec with
    | infty =>
      change !![1, 0; 0, 0] * !![1, 0; 0, 0] = !![(1 : ℝ), 0; 0, 0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | coe v =>
      change moebiusMatrix (v.2 0) * moebiusMatrix (v.2 0) = moebiusMatrix (v.2 0)
      generalize v.2 0 = t
      have h1 : 1 + t ^ 2 ≠ 0 := by positivity
      ext i j
      fin_cases i <;> fin_cases j <;> simp [moebiusMatrix, Matrix.mul_apply] <;> field_simp <;> ring
  equivariant g x := by
    induction x using OnePoint.rec with
    | infty =>
      change diagonal ![1, pin2Scalar g] * !![1, 0; 0, 0] =
        !![1, 0; 0, 0] * diagonal ![1, pin2Scalar g]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | coe v =>
      change diagonal ![1, pin2Scalar g] * moebiusMatrix (v.2 0) =
        moebiusMatrix (pin2Sign g (v.2 0)) * diagonal ![1, pin2Scalar g]
      rw [pin2Sign_apply]
      generalize v.2 0 = t
      have hs := pin2Scalar_sq g
      generalize pin2Scalar g = s at hs
      have h1 : (1 + (s * t) ^ 2) = 1 + t ^ 2 := by rw [mul_pow, hs, one_mul]
      rw [moebiusMatrix, moebiusMatrix, h1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · exact .inl (by rw [mul_pow, hs, one_mul])
      · linear_combination -(1 + t ^ 2)⁻¹ * t * hs
      · ring
      · ring

/-- The Möbius bundle less the trivial line bundle is a reduced class: the fibre at infinity is the
trivial representation. -/
def moebiusClass : EquivariantKO.reduced (Pin2Sum.infty 0 1) :=
  ⟨.of moebius - 1, by
    rw [EquivariantKO.reduced, RingHom.mem_ker, map_sub, map_one, EquivariantKO.atPoint,
      EquivariantKO.pullback_of, sub_eq_zero, ← EquivariantKO.of_one]
    let u : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ => ![1, 0]
    let v : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ => ![1, 0] i
    have h1 : v * u = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, v, Matrix.mul_apply]
    have h2 : u * v = 1 := by
      ext i j
      simp [u, v, Matrix.mul_apply]
    have h3 (g : pin2) : (1 : Matrix Unit Unit ℝ) * u = u * diagonal ![1, pin2Scalar g] := by
      ext i j
      fin_cases j <;> simp [u]
    have h4 (g : pin2) : diagonal ![1, pin2Scalar g] * v = v * (1 : Matrix Unit Unit ℝ) := by
      ext i j
      fin_cases i <;> simp [v]
    exact EquivariantKO.of_eq_of_isomorphic
      ⟨.const _ u, .const _ v, fun _ => h1, fun _ => h2, fun g _ => h3 g, fun g _ => h4 g⟩⟩

/-- Its fibre over the origin is `R̃ - 1`, on which `j` has the trace `-2`. -/
theorem character_moebiusClass :
    EquivariantKO.character pin2J (Pin2Sum.origin 0 1 : RepresentationSphere (Pin2Sum 0 1))
      ((Pin2Sum.origin 0 1).2 pin2J) moebiusClass.1 = -2 := by
  have h1 : pin2Scalar pin2J = -1 := by
    rw [pin2Scalar_eq]
    norm_num [pin2J, jUnit, jQuat]
  change EquivariantKO.character pin2J _ _ (.of moebius - 1) = -2
  rw [map_sub, map_one, EquivariantKO.character_of]
  change (diagonal ![1, pin2Scalar pin2J] * moebiusMatrix 0).trace - 1 = -2
  rw [h1, moebiusMatrix, Matrix.trace_fin_two]
  norm_num

end

end ComplementaryLemmas
