import Canon.Geometry.Manifold.LieGroup.DressingAction.Sanity
import Canon.Geometry.Manifold.LieGroup.DressingOrbit
import Canon.Lemmas.Manifold.ComplexUnitsCurve
import Canon.Lemmas.Manifold.GeneralLinearTwoDressing
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Tests for the open dressing orbit

* For a real group the steps of the orbit run along integral curves on intervals `[0, T]`.
* The orbit contains the identity, it is stable under the flows of the dressing vector fields,
  forwards and backwards, and it is the smallest set that contains the identity and is stable
  under these flows.
* In the multiplicative group `GL₁(ℝ) = ℝˣ` with `c = a (1 ⊗ 1)`, `a ≠ 0`, and the twist `t = 0`
  the orbit is the set of the positive numbers: it is open and it is not the whole group, as it
  does not contain `-1`.
* In the multiplicative group `ℂˣ` of the complex numbers as a real Lie group, a connected
  torus, with `c = 1 ⊗ 1 + i ⊗ i` and the twist `t = 0` the orbit is the whole group.
* In the multiplicative group `ℂˣ` of the complex numbers as a complex Lie group, the complex
  torus, with `c = 1 ⊗ 1` and the twist `t = 0` the orbit is the whole group.
* In `GL₂(ℝ)` with `c = ½ Σ E_ij ⊗ E_ji` and the standard twist `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)`,
  the indices being `0` and `1`, the orbit lies in the big cell of the products of an upper and
  a lower triangular matrix: the lower right entry is positive on it, it contains the products
  `(1 + x E₀₁) (1 + y E₁₀)`, whose upper left entry `1 + x y` can vanish, and it does not contain
  `(1 - E₁₀) (1 + E₀₁)`, whose lower right entry is `0`.
-/

namespace LieGroup

open scoped Manifold TensorProduct

section Scalars

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness 𝕜 3) G] {c t : GroupLieAlgebra I G ⊗[𝕜] GroupLieAlgebra I G}

/-- The identity lies in the orbit. -/
theorem one_mem_openDressingOrbit (ht : LieAlgebra.IsClassicalTwist 𝕜 c t) :
    (1 : G) ∈ openDressingOrbit c t ht :=
  Relation.ReflTransGen.refl

/-- The orbit is stable under the flows of the dressing vector fields, also over `ℂ`. -/
theorem mem_openDressingOrbit_of_isCurve (ht : LieAlgebra.IsClassicalTwist 𝕜 c t)
    (ξ : Module.Dual 𝕜 (GroupLieAlgebra I G)) {γ : 𝕜 → G} {T : ℝ} (hT : 0 ≤ T)
    (hγ : openDressingOrbit.IsCurve γ (dressingVectorField c t ht ξ) T)
    (h0 : γ 0 ∈ openDressingOrbit c t ht) : γ (T : 𝕜) ∈ openDressingOrbit c t ht :=
  Relation.ReflTransGen.tail h0 ⟨ξ, γ, T, hT, hγ, rfl, rfl⟩

end Scalars

section General

variable {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {c t : GroupLieAlgebra I G ⊗[ℝ] GroupLieAlgebra I G}

omit [CompleteSpace E] [Group G] [LieGroup I (minSmoothness ℝ 3) G] in
/-- For a real group the steps of the orbit are integral curves on `[0, T]`. -/
theorem isCurve_iff_isMIntegralCurveOn {γ : ℝ → G} {v : (x : G) → TangentSpace I x} {T : ℝ} :
    openDressingOrbit.IsCurve γ v T ↔ IsMIntegralCurveOn γ v (Set.Icc 0 T) := by
  simp only [openDressingOrbit.IsCurve, RCLike.ofReal_real_eq_id, Set.image_id]
  rfl

/-- The orbit is stable under the flows of the dressing vector fields: an integral curve of the
dressing vector field of `ξ` on `[0, T]` that starts in the orbit ends in the orbit. -/
theorem mem_openDressingOrbit_of_isMIntegralCurveOn (ht : LieAlgebra.IsClassicalTwist ℝ c t)
    (ξ : Module.Dual ℝ (GroupLieAlgebra I G)) {γ : ℝ → G} {T : ℝ} (hT : 0 ≤ T)
    (hγ : IsMIntegralCurveOn γ (dressingVectorField c t ht ξ) (Set.Icc 0 T))
    (h0 : γ 0 ∈ openDressingOrbit c t ht) : γ T ∈ openDressingOrbit c t ht :=
  mem_openDressingOrbit_of_isCurve ht ξ hT (isCurve_iff_isMIntegralCurveOn.2 hγ) h0

/-- The orbit is the smallest set that contains the identity and is stable under the flows of
the dressing vector fields. -/
theorem openDressingOrbit_subset (ht : LieAlgebra.IsClassicalTwist ℝ c t) {S : Set G}
    (h1 : (1 : G) ∈ S)
    (hS : ∀ (ξ : Module.Dual ℝ (GroupLieAlgebra I G)) (γ : ℝ → G) (T : ℝ), 0 ≤ T →
      IsMIntegralCurveOn γ (dressingVectorField c t ht ξ) (Set.Icc 0 T) → γ 0 ∈ S → γ T ∈ S) :
    openDressingOrbit c t ht ⊆ S := by
  intro g hg
  induction hg with
  | refl => exact h1
  | tail _ hstep ih =>
    obtain ⟨ξ, γ, T, hT, hγ, rfl, rfl⟩ := hstep
    exact hS ξ γ T hT (isCurve_iff_isMIntegralCurveOn.1 hγ) ih

/-- The orbit is stable under the backward flows as well: an integral curve of a dressing vector
field on `[0, T]` that ends in the orbit starts in the orbit.  The curve run backwards is an
integral curve of the dressing vector field of `-ξ`. -/
theorem mem_openDressingOrbit_of_isMIntegralCurveOn_of_end
    (ht : LieAlgebra.IsClassicalTwist ℝ c t)
    (ξ : Module.Dual ℝ (GroupLieAlgebra I G)) {γ : ℝ → G} {T : ℝ} (hT : 0 ≤ T)
    (hγ : IsMIntegralCurveOn γ (dressingVectorField c t ht ξ) (Set.Icc 0 T))
    (h1 : γ T ∈ openDressingOrbit c t ht) : γ 0 ∈ openDressingOrbit c t ht := by
  have hv : ((-1 : ℝ) • dressingVectorField c t ht ξ : (h : G) → TangentSpace I h) =
      dressingVectorField c t ht ((-1 : ℝ) • ξ) :=
    funext fun h => (dressingVectorField_dual_smul ht (-1) ξ h).symm
  have hδ : IsMIntegralCurveOn ((γ ∘ (· * (-1 : ℝ))) ∘ (· + -T))
      (dressingVectorField c t ht ((-1 : ℝ) • ξ)) (Set.Icc 0 T) := by
    rw [← hv]
    refine ((hγ.comp_mul (-1)).comp_add (-T)).mono ?_
    intro s hs
    exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have h := mem_openDressingOrbit_of_isMIntegralCurveOn ht ((-1 : ℝ) • ξ) hT hδ
    (by simpa using h1)
  simpa using h

end General

section Real

/-- The multiplicative group `GL₁(ℝ) = ℝˣ` with `c = a (1 ⊗ 1)`, `a ≠ 0`, and the twist `t = 0`:
the dressing vector field of `ξ` is `g ↦ 2 a ξ(1) g`, and the orbit of `1` is the set of the
positive numbers. -/
theorem openDressingOrbit_real_units {a : ℝ} (ha : a ≠ 0) :
    openDressingOrbit (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) 0
      (Units.isClassicalTwist_self ha) = {g : ℝˣ | 0 < (g : ℝ)} := by
  have hr : ∀ ξ : Module.Dual ℝ ℝ, dressingVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ)
      (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) 0 (Units.isClassicalTwist_self ha) ξ =
      rMatrixVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) ξ := fun ξ =>
    (dressingVectorField_eq_rMatrixVectorField _ ξ).trans
      (congrArg (fun r => rMatrixVectorField (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) r ξ) (add_zero _))
  refine Set.Subset.antisymm (openDressingOrbit_subset _ (by simp) ?_) ?_
  · intro ξ γ T hT hγ h0
    exact Units.pos_of_continuousOn hT hγ.continuousOn h0
  · intro g hg
    obtain ⟨ξ, γ, hγ, h0, h1⟩ := exists_isMIntegralCurveOn_of_pos ha hg
    refine Relation.ReflTransGen.single
      ⟨ξ, γ, 1, zero_le_one, isCurve_iff_isMIntegralCurveOn.2 ?_, h0, h1⟩
    rw [hr ξ]
    exact hγ

/-- In `GL₁(ℝ) = ℝˣ` with `c = a (1 ⊗ 1)`, `a ≠ 0`, and the twist `t = 0` the orbit is not the
whole group: it does not contain `-1`. -/
theorem neg_one_notMem_openDressingOrbit_real_units {a : ℝ} (ha : a ≠ 0) :
    (-1 : ℝˣ) ∉ openDressingOrbit (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) 0
      (Units.isClassicalTwist_self ha) := by
  rw [openDressingOrbit_real_units ha]
  simp

/-- In `GL₁(ℝ) = ℝˣ` with `c = a (1 ⊗ 1)`, `a ≠ 0`, and the twist `t = 0` the orbit is open. -/
theorem isOpen_openDressingOrbit_real_units {a : ℝ} (ha : a ≠ 0) :
    IsOpen (openDressingOrbit (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) (a • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) 0
      (Units.isClassicalTwist_self ha)) := by
  rw [openDressingOrbit_real_units ha]
  exact isOpen_lt continuous_const Units.continuous_val

end Real

section Complex

/-- A connected group: in the multiplicative group `ℂˣ` of the complex numbers as a real Lie
group, a torus, with `c = 1 ⊗ 1 + i ⊗ i` and the twist `t = 0`, the dressing vector field of `ξ`
is `g ↦ 2 (ξ(1) + ξ(i) i) g`, its flow from `1` is `s ↦ exp (2 (ξ(1) + ξ(i) i) s)`, and the
orbit of `1` is the whole group. -/
theorem openDressingOrbit_complex_units :
    openDressingOrbit (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) 0 Units.isClassicalTwist_complex =
      Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  have hr : ∀ ξ : Module.Dual ℝ ℂ, dressingVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
      ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) 0 Units.isClassicalTwist_complex ξ =
      rMatrixVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ)
        ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + Complex.I ⊗ₜ[ℝ] Complex.I) ξ := fun ξ =>
    (dressingVectorField_eq_rMatrixVectorField _ ξ).trans
      (congrArg (fun r => rMatrixVectorField (I := 𝓘(ℝ, ℂ)) (G := ℂˣ) r ξ) (add_zero _))
  obtain ⟨ξ, γ, hγ, h0, h1⟩ := exists_isMIntegralCurveOn_complex_units g
  refine Relation.ReflTransGen.single
    ⟨ξ, γ, 1, zero_le_one, isCurve_iff_isMIntegralCurveOn.2 ?_, h0, h1⟩
  rw [hr ξ]
  exact hγ

/-- A complex reductive group: in `ℂˣ` as a complex Lie group, with `c = 1 ⊗ 1` and the twist
`t = 0`, the dressing vector field of `ξ` is `g ↦ 2 ξ(1) g`, its flow from `1` is
`s ↦ exp (2 ξ(1) s)`, and the orbit of `1` is the whole group. -/
theorem openDressingOrbit_complex_lieGroup :
    openDressingOrbit (I := 𝓘(ℂ, ℂ)) (G := ℂˣ) ((1 : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) 0
      (isClassicalTwist_units_self one_ne_zero) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  set w := Complex.log g with hw
  let γ : ℂ → ℂˣ := fun u => Units.mk0 (Complex.exp (u * w)) (Complex.exp_ne_zero _)
  refine Relation.ReflTransGen.single ⟨(w / 2) • LinearMap.id, γ, 1, zero_le_one,
    fun s _ => ?_, ?_, ?_⟩
  · have hc : Continuous γ := Units.isOpenEmbedding_val.isInducing.continuous_iff.2
      (Complex.continuous_exp.comp (continuous_id.mul continuous_const))
    have hd : HasDerivAt (fun u : ℂ => Complex.exp (u * w)) (Complex.exp (s * w) * (1 * w)) s :=
      ((hasDerivAt_id s).mul_const w).cexp
    have key : 2 * (1 : ℂ) * ((w / 2) • LinearMap.id : Module.Dual ℂ ℂ) 1 * ((γ s : ℂˣ) : ℂ) =
        Complex.exp (s * w) * (1 * w) := by
      simp [γ]
      ring
    have e := (dressingVectorField_units_self one_ne_zero
      ((w / 2) • LinearMap.id : Module.Dual ℂ ℂ) (γ s)).trans key
    have h : HasFDerivAt (fun u : ℂ => Complex.exp (u * w))
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s * w) * (1 * w))) s :=
      hd.hasFDerivAt
    have h' := (congrArg (fun z : ℂ => HasFDerivAt (fun u : ℂ => Complex.exp (u * w))
      (ContinuousLinearMap.toSpanSingleton ℂ z) s) e.symm).mp h
    simp only [HasMFDerivWithinAt, writtenInExtChartAt, extChartAt, Function.comp_def,
      chartAt_self_eq]
    refine ⟨hc.continuousWithinAt, ?_⟩
    have h2 := h'.hasFDerivWithinAt (s := ((↑) : ℝ → ℂ) '' Set.Icc 0 1)
    simp [γ] at h2 ⊢
    exact h2
  · exact Units.ext (by simp [γ])
  · exact Units.ext (by simp [γ, hw, Complex.exp_log g.ne_zero])

end Complex

section GeneralLinear

open Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 1100] UniformSpace.toTopologicalSpace PseudoMetricSpace.toUniformSpace

/-- The group `GL₂(ℝ)` with `c = ½ Σ E_ij ⊗ E_ji` and the twist `t = ½ (E₁₀ ⊗ E₀₁ - E₀₁ ⊗ E₁₀)`,
the indices being `0` and `1`, for which `r = t + c = ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₁₀ ⊗ E₀₁` is
the standard r-matrix: on the orbit the lower right entry is positive, as the orbit lies in the
big cell of the products of an upper and a lower triangular matrix. -/
theorem apply_one_one_pos_of_mem_openDressingOrbit_gl2 {g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ}
    (hg : g ∈ openDressingOrbit (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      ((1 / 2 : ℝ) • (single 0 0 1 ⊗ₜ[ℝ] single 0 0 1 + single 1 1 1 ⊗ₜ[ℝ] single 1 1 1 +
        single 0 1 1 ⊗ₜ[ℝ] single 1 0 1 + single 1 0 1 ⊗ₜ[ℝ] single 0 1 1) :
          Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / 2 : ℝ) • (single 1 0 1 ⊗ₜ[ℝ] single 0 1 1 - single 0 1 1 ⊗ₜ[ℝ] single 1 0 1) :
          Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ) isClassicalTwist_gl2) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  have h := openDressingOrbit_subset (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) isClassicalTwist_gl2
    (S := {g | 0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1}) (by simp)
    (fun ξ γ T hT hγ h0 => gl2_apply_one_one_pos ξ hT hγ h0)
  exact h hg

/-- In `GL₂(ℝ)` with the standard twist the orbit contains the product
`(1 + x E₀₁) (1 + y E₁₀)` of an upper and a lower unipotent matrix, for all `x` and `y`; its
upper left entry `1 + x y` can vanish or be negative. -/
theorem mem_openDressingOrbit_gl2 (x y : ℝ) {g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1 + x * y, x; y, 1]) :
    g ∈ openDressingOrbit (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      ((1 / 2 : ℝ) • (single 0 0 1 ⊗ₜ[ℝ] single 0 0 1 + single 1 1 1 ⊗ₜ[ℝ] single 1 1 1 +
        single 0 1 1 ⊗ₜ[ℝ] single 1 0 1 + single 1 0 1 ⊗ₜ[ℝ] single 0 1 1) :
          Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / 2 : ℝ) • (single 1 0 1 ⊗ₜ[ℝ] single 0 1 1 - single 0 1 1 ⊗ₜ[ℝ] single 1 0 1) :
          Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ) isClassicalTwist_gl2 := by
  have h1 := mem_openDressingOrbit_of_isMIntegralCurveOn
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (c := gl2Casimir) (t := gl2Twist) isClassicalTwist_gl2
    (x • Matrix.entryLinearMap ℝ ℝ (1 : Fin 2) (0 : Fin 2)) zero_le_one
    (isMIntegralCurveOn_upper_mul_gl2 x 1 (Set.Icc 0 1))
    (by
      rw [Units.unipotent_zero, one_mul]
      exact one_mem_openDressingOrbit (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
        (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ) (c := gl2Casimir) (t := gl2Twist)
        isClassicalTwist_gl2)
  have h2 := mem_openDressingOrbit_of_isMIntegralCurveOn
    (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (c := gl2Casimir) (t := gl2Twist) isClassicalTwist_gl2
    (y • Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (1 : Fin 2)) zero_le_one
    (isMIntegralCurveOn_mul_lower_gl2 y
      (Units.unipotent (single 0 1 x) (single_zero_one_mul_self x) 1 * 1) (Set.Icc 0 1))
    (by
      rw [Units.unipotent_zero, mul_one]
      exact h1)
  rw [mul_one] at h2
  have e : g = Units.unipotent (single 0 1 x) (single_zero_one_mul_self x) 1 *
      Units.unipotent (single 1 0 y) (single_one_zero_mul_self y) 1 :=
    Units.ext (hg.trans (val_unipotent_upper_mul_lower x y).symm)
  rw [e]
  exact h2

/-- In `GL₂(ℝ)` with the standard twist the orbit does not contain the product
`(1 - E₁₀) (1 + E₀₁)` of a lower and an upper unipotent matrix, whose lower right entry is `0`:
the orbit lies in the cell of the products upper times lower, not lower times upper. -/
theorem notMem_openDressingOrbit_gl2 {g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; -1, 0]) :
    g ∉ openDressingOrbit (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
      (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      ((1 / 2 : ℝ) • (single 0 0 1 ⊗ₜ[ℝ] single 0 0 1 + single 1 1 1 ⊗ₜ[ℝ] single 1 1 1 +
        single 0 1 1 ⊗ₜ[ℝ] single 1 0 1 + single 1 0 1 ⊗ₜ[ℝ] single 0 1 1) :
          Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / 2 : ℝ) • (single 1 0 1 ⊗ₜ[ℝ] single 0 1 1 - single 0 1 1 ⊗ₜ[ℝ] single 1 0 1) :
          Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ) isClassicalTwist_gl2 := by
  intro h
  have h1 := apply_one_one_pos_of_mem_openDressingOrbit_gl2 h
  rw [hg] at h1
  simp at h1

end GeneralLinear

end LieGroup
