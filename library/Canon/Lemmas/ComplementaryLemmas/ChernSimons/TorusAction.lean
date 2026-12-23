import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Lemmas.ComplementaryLemmas.Manifold.RiemannianVolume
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The Chern–Simons action on the flat three-torus

The constant connections `c (T₂ dx + T₃ dy + T₀ dz)` on the torus `ℝ³ / ℤ³`, with `T₀`, `T₂`, `T₃`
in the real `2 × 2` matrices, have the Chern–Simons action `-k c³ v / (2 π)`, `v` the volume of the
torus: every real number is the action of one of them.

## Main results

* `ComplementaryLemmas.TorusAction.exists_chernSimonsAction_eq`
-/

open MeasureTheory Manifold ChernSimons Complex
open scoped ContDiff Real

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.TorusAction

/-- The flat three-torus, oriented by the coordinates of `ℝ³`. -/
def orientation : HQFT.ManifoldOrientation (𝓡 3) (FlatTorus 3) where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x] with y hy
    rw [FlatTorus.tangentCoordChange_eq_id hy (mem_extChartAt_source y)]
    simp

/-- An oriented volume that gives constant forms their value times the volume of the torus. -/
theorem exists_volume : ∃ (V : OrientedVolume (FlatTorus 3) orientation) (v : ℝ), 0 < v ∧
    ∀ (f : ∀ x : FlatTorus 3,
        TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → ℂ) (z : ℂ),
      (∀ x, f x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) = z) → V.integral f = v * z := by
  obtain ⟨V, hμ, hν⟩ := exists_orientedVolume_eq_volumeMeasure orientation (FlatTorus.metric 3)
  have hfin := Riemannian.volumeMeasure_isFiniteMeasure (FlatTorus.metric 3)
  have hpos := Riemannian.volumeMeasure_isOpenPosMeasure (FlatTorus.metric 3)
  rw [← hμ] at hfin hpos
  have h1 (x : FlatTorus 3) : V.ν x (fun i => EuclideanSpace.single i 1) = 1 := by
    have h : (Matrix.of fun i j : Fin 3 => (FlatTorus.metric 3).inner x
        (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3))) = 1 := by
      ext i j
      rw [Matrix.of_apply, FlatTorus.metric_inner, EuclideanSpace.inner_single_left, map_one,
        one_mul, Matrix.one_apply]
      simp
    rw [hν, h, Matrix.det_one, Real.sqrt_one]
    simp [orientation]
  refine ⟨V, V.μ.real Set.univ, ?_, fun f z hf => ?_⟩
  · exact (measureReal_def _ _).trans_gt (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _
      Set.univ_nonempty) (measure_ne_top _ _))
  · simp only [OrientedVolume.integral, OrientedVolumeN.integral, h1, inv_one, one_smul, hf,
      integral_const, Complex.real_smul]

/-- Coordinates of a real `2 × 2` matrix for `T₀ = E₁₁`, `T₁ = E₂₂`, `T₂ = E₁₂ + E₂₁ / 2` and
`T₃ = E₁₂ - E₂₁ / 2`. -/
def coordinates : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X := ![X 0 0, X 1 1, X 0 1 / 2 + X 1 0, X 0 1 / 2 - X 1 0]
  invFun x := !![x 0, x 2 + x 3; (x 2 - x 3) / 2, x 1]
  map_add' X Y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c X := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The generators. -/
theorem coordinates_symm_single (a : Fin 4) : coordinates.symm (Pi.single a 1) =
    ![!![1, 0; 0, 0], !![0, 0; 0, 1], !![0, 1; 1 / 2, 0], !![0, 1; -1 / 2, 0]] a := by
  refine (LinearEquiv.symm_apply_eq _).2 (funext fun i => ?_)
  fin_cases a <;> fin_cases i <;> norm_num [coordinates, Pi.single, Function.update]

/-- The Lie algebra of real `2 × 2` matrices with these generators. -/
def gauge : GaugeTrace (Matrix (Fin 2) (Fin 2) ℝ) (Fin 4) where
  form := (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℝ ℝ)
  basis := .ofEquivFun coordinates
  exists_realisation := by
    refine ⟨2, (Complex.ofRealAm.mapMatrix).toLieHom, ?_, fun X Y => ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg a
      simp only [Module.Basis.coe_ofEquivFun, coordinates_symm_single, Fin.sum_univ_four] at hg
      have h00 := congrFun (congrFun hg 0) 0
      have h01 := congrFun (congrFun hg 0) 1
      have h10 := congrFun (congrFun hg 1) 0
      have h11 := congrFun (congrFun hg 1) 1
      simp at h00 h01 h10 h11
      fin_cases a
      · exact h00
      · exact h11
      · show g 2 = 0
        linear_combination h01 / 2 + h10
      · show g 3 = 0
        linear_combination h01 / 2 - h10
    · simp [Matrix.trace_fin_two, Matrix.mul_apply]
  isOrthonormal := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp only [Module.Basis.coe_ofEquivFun, coordinates_symm_single]
      fin_cases a <;> norm_num [Matrix.trace_fin_two]
    · simp only [Module.Basis.coe_ofEquivFun, coordinates_symm_single]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [Matrix.trace_fin_two]

/-- The linear map `c (T₂ dx + T₃ dy + T₀ dz)`. -/
def fieldMap (c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 4 → ℝ) :=
  (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).smulRight (Pi.single 2 c) +
    (EuclideanSpace.proj (1 : Fin 3) : _ →L[ℝ] ℝ).smulRight (Pi.single 3 c) +
    (EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ).smulRight (Pi.single 0 c)

/-- Its values on the standard frame. -/
theorem fieldMap_single (c : ℝ) (i : Fin 3) :
    fieldMap c (EuclideanSpace.single i 1) = Pi.single (![2, 3, 0] i) c := by
  fin_cases i <;> ext a <;> simp [fieldMap]

/-- The constant connection `c (T₂ dx + T₃ dy + T₀ dz)`. -/
def field (c : ℝ) (x : FlatTorus 3) : TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ) := fieldMap c

/-- A form with constant coefficients is closed. -/
theorem dForm_const (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 4 → ℝ)) (x : FlatTorus 3)
    (v z : TangentSpace (𝓡 3) x) : dForm (M := FlatTorus 3) (fun _ => L) x v z = 0 := by
  have h0 : ((extChartAt (𝓡 3) x).symm : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) =
      FlatTorus.proj := funext (FlatTorus.extChartAt_symm_apply x)
  have h : (fun y : EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 4 → ℝ) (0 : Fin 1)
        (L ∘L mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) = fun _ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 4 → ℝ) (0 : Fin 1)
        L := by
    funext y
    rw [h0, FlatTorus.mfderiv_proj]
    rfl
  change _root_.extDeriv (fun y : EuclideanSpace ℝ (Fin 3) =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 4 → ℝ) (0 : Fin 1)
      (L ∘L mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) _ _ = 0
  rw [h, _root_.extDeriv, fderiv_const_apply,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  rfl

/-- The value of the trace form on the generators. -/
theorem form_lie : gauge.form ⁅gauge.basis 2, gauge.basis 3⁆ (gauge.basis 0) = -1 := by
  have h (a : Fin 4) : gauge.basis a =
      ![!![1, 0; 0, 0], !![0, 0; 0, 1], !![0, 1; 1 / 2, 0], !![0, 1; -1 / 2, 0]] a := by
    rw [gauge, Module.Basis.coe_ofEquivFun]
    exact coordinates_symm_single a
  rw [h, h, h]
  change Matrix.trace ((!![0, 1; 1 / 2, 0] * !![0, 1; -1 / 2, 0] -
    !![0, 1; -1 / 2, 0] * !![0, 1; 1 / 2, 0]) * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = -1
  norm_num [Matrix.trace_fin_two]

/-- Its Chern–Simons form on the standard frame. -/
theorem csForm_field (c : ℝ) (x : FlatTorus 3) :
    csForm gauge ⟨field c, 0⟩ x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) = -2 * c ^ 3 := by
  have hc (i : Fin 3) (a : Fin 4) : GaugeField.coeff ⟨field c, 0⟩ x (EuclideanSpace.single i 1) a =
      (Pi.single (![2, 3, 0] i) c : Fin 4 → ℝ) a := by
    rw [← fieldMap_single]
    exact (congrArg _ (mul_zero I)).trans (add_zero _)
  have hd (i j : Fin 3) (b : Fin 4) :
      (dForm (field c) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) b : ℂ) +
        I * dForm (0 : ∀ x : FlatTorus 3, TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) b = 0 := by
    rw [show dForm (field c) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 from
        dForm_const _ x _ _,
      show dForm (0 : ∀ x : FlatTorus 3, TangentSpace (𝓡 3) x →L[ℝ] (Fin 4 → ℝ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 from dForm_const 0 x _ _]
    simp
  simp only [csForm, hc, hd, mul_zero, sub_zero, add_zero, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_eq_single 2, Fintype.sum_eq_single 3, Fintype.sum_eq_single 0, form_lie]
  · simp
    ring
  · intro b hb
    simp [hb]
  · intro b hb
    simp [hb]
  · intro b hb
    simp [hb]

/-- Every real number is the Chern–Simons action at level one of a connection on the flat torus. -/
theorem exists_chernSimonsAction_eq : ∃ V : OrientedVolume (FlatTorus 3) orientation, ∀ r : ℝ,
    ∃ c : ℝ, chernSimonsAction gauge V 1 0 ⟨field c, 0⟩ = r := by
  obtain ⟨V, v, hv, hV⟩ := exists_volume
  refine ⟨V, fun r => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 3 = -(2 * π * r / v) := by
    rcases le_total 0 (2 * π * r / v) with h | h
    · exact ⟨-(2 * π * r / v) ^ ((3 : ℕ) : ℝ)⁻¹, by
        rw [Odd.neg_pow (by decide), Real.rpow_inv_natCast_pow h (by decide)]⟩
    · exact ⟨(-(2 * π * r / v)) ^ ((3 : ℕ) : ℝ)⁻¹,
        Real.rpow_inv_natCast_pow (neg_nonneg.2 h) (by decide)⟩
  have hint : V.integral (csForm gauge ⟨field c, 0⟩) = v * (-2 * c ^ 3) :=
    hV _ _ (csForm_field c)
  refine ⟨c, ?_⟩
  rw [chernSimonsAction, neg_zero, hint]
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv.ne'
  have hc' : (c : ℂ) ^ 3 = -(2 * π * r / v) := mod_cast congrArg ofReal hc
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hc']
  field_simp
  ring

end ComplementaryLemmas.TorusAction
