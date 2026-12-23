import Canon.Geometry.Manifold.ChernSimons.Action

open scoped Manifold ContDiff Real

noncomputable section

namespace ChernSimons.WideningGlTwo

attribute [local instance] LieRing.ofAssociativeRing

/-- The trace form `(X, Y) ↦ tr(XY)` on `gl(2, ℝ)`.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §1, eq. (1.1), pdf p. 2.
Catalogue: qt-def-chern-simons-functional. -/
def traceForm : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).compr₂ (Matrix.traceLinearMap (Fin 2) ℝ ℝ)

/-- `traceForm X Y = tr(XY)`.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §1, eq. (1.1), pdf p. 2.
Catalogue: qt-def-chern-simons-functional. -/
theorem traceForm_apply (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    traceForm X Y = Matrix.trace (X * Y) :=
  rfl

/-- The generators `E₀₀`, `E₁₁`, `(E₀₁ + E₁₀)/√2`, `(E₀₁ - E₁₀)/√2` of `gl(2, ℝ)`, indexed by
`(0,0)`, `(1,1)`, `(0,1)`, `(1,0)`. -/
def glTwoGenerators : Module.Basis (Fin 2 × Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun X a ↦ if a = (0, 0) then X 0 0 else if a = (1, 1) then X 1 1
        else if a = (0, 1) then (X 0 1 + X 1 0) / Real.sqrt 2 else (X 0 1 - X 1 0) / Real.sqrt 2
      invFun := fun c ↦ !![c (0, 0), (c (0, 1) + c (1, 0)) / Real.sqrt 2;
        (c (0, 1) - c (1, 0)) / Real.sqrt 2, c (1, 1)]
      map_add' := fun X Y ↦ by ext a; simp only [Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r X ↦ by
        ext a
        simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      left_inv := fun X ↦ by
        have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring
      right_inv := fun c ↦ by
        have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        funext a
        obtain ⟨i, j⟩ := a
        fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring }

/-- The `a`-th generator of `gl(2, ℝ)` as a matrix. -/
theorem glTwoGenerators_apply (a : Fin 2 × Fin 2) :
    glTwoGenerators a = !![if a = (0, 0) then 1 else 0,
        ((if a = (0, 1) then 1 else 0) + (if a = (1, 0) then 1 else 0)) / Real.sqrt 2;
      ((if a = (0, 1) then 1 else 0) - (if a = (1, 0) then 1 else 0)) / Real.sqrt 2,
        if a = (1, 1) then 1 else 0] := by
  simp [glTwoGenerators, Module.Basis.coe_ofEquivFun, Pi.single_apply, eq_comm]

/-- The inclusion `gl(2, ℝ) → gl(2, ℂ)`. -/
def glTwoRep : Matrix (Fin 2) (Fin 2) ℝ →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  ((Algebra.ofId ℝ ℂ).mapMatrix (m := Fin 2)).toLieHom

/-- The entries of `glTwoRep X`. -/
theorem glTwoRep_apply (X : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    glTwoRep X i j = (X i j : ℂ) := rfl

/-- The gauge trace on `gl(2, ℝ)`: the form `tr(XY)` with the generators `glTwoGenerators`,
orthonormal up to sign.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §1, eq. (1.1), pdf p. 2.
Catalogue: qt-def-chern-simons-functional. -/
def glTwoTrace : GaugeTrace (Matrix (Fin 2) (Fin 2) ℝ) (Fin 2 × Fin 2) where
  form := traceForm
  basis := glTwoGenerators
  exists_realisation := by
    refine ⟨2, glTwoRep, ?_, fun X Y ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have h00 := congrFun (congrFun hg 0) 0
      have h01 := congrFun (congrFun hg 0) 1
      have h10 := congrFun (congrFun hg 1) 0
      have h11 := congrFun (congrFun hg 1) 1
      simp [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glTwoRep_apply,
        glTwoGenerators_apply] at h00 h01 h10 h11
      have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
      field_simp at h01 h10
      intro a
      obtain ⟨i, j⟩ := a
      fin_cases i <;> fin_cases j <;> simp only [Fin.mk_one, Fin.zero_eta]
      · exact h00
      · linear_combination h01 / 2 + h10 / 2
      · linear_combination h01 / 2 - h10 / 2
      · exact h11
    · simp [traceForm_apply, Matrix.trace_fin_two, Matrix.mul_apply, glTwoRep_apply]
  isOrthonormal := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨i, j⟩ := a
      have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp [traceForm_apply, glTwoGenerators_apply, Matrix.trace_fin_two, Matrix.mul_apply] <;>
        field_simp <;> norm_num
    · obtain ⟨i, j⟩ := a
      obtain ⟨k, l⟩ := b
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [traceForm_apply, glTwoGenerators_apply, Matrix.trace_fin_two, Matrix.mul_apply] at hab ⊢ <;>
        ring

/-- Fact (2): no invariant symmetric bilinear form on `gl(2, ℝ)` is positive definite: for
`h = diag(1, -1)` and `e = E₀₁`, `[h, e] = 2e`, and invariance gives `2B(e, e) = -2B(e, e)`.
The Lie algebra of a compact group carries such a form, so `gl(2, ℝ)` is the Lie algebra of no
compact group: the sources' assumption fails at this instance.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §1, eq. (1.1), pdf p. 2.
Catalogue: qt-def-chern-simons-functional. -/
theorem not_exists_posDef_invariant :
    ¬ ∃ B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ),
      B.IsSymm ∧ B.lieInvariant (Matrix (Fin 2) (Fin 2) ℝ) ∧
        ∀ X : Matrix (Fin 2) (Fin 2) ℝ, X ≠ 0 → 0 < B X X := by
  rintro ⟨B, -, hB, hpos⟩
  have hhe : !![(1 : ℝ), 0; 0, -1] * !![(0 : ℝ), 1; 0, 0] -
      !![(0 : ℝ), 1; 0, 0] * !![(1 : ℝ), 0; 0, -1] = (2 : ℝ) • !![(0 : ℝ), 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have he : !![(0 : ℝ), 1; 0, 0] ≠ 0 := fun h0 ↦ by
    simpa using congrFun (congrFun h0 0) 1
  have hinv := hB !![(1 : ℝ), 0; 0, -1] !![(0 : ℝ), 1; 0, 0] !![(0 : ℝ), 1; 0, 0]
  change B (_ * _ - _ * _) _ = -B _ (_ * _ - _ * _) at hinv
  rw [hhe, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] at hinv
  have hp := hpos _ he
  linarith

/-- The gauge trace of `gl(2, ℝ)` is itself not positive definite: the matrix unit `E₀₁` is a
nonzero null vector, `tr(E₀₁ E₀₁) = 0`, while `tr(E₀₁ E₁₀) = 1`.
See more: Dijkgraaf–Witten, Topological gauge theories and group cohomology, §1, eq. (1.1), pdf p. 2.
Catalogue: qt-def-chern-simons-functional. -/
theorem glTwoTrace_form_null :
    glTwoTrace.form !![(0 : ℝ), 1; 0, 0] !![(0 : ℝ), 1; 0, 0] = 0 ∧
      glTwoTrace.form !![(0 : ℝ), 1; 0, 0] !![(0 : ℝ), 0; 1, 0] = 1 := by
  constructor <;>
    simp [glTwoTrace, traceForm_apply, Matrix.trace_fin_two]

end ChernSimons.WideningGlTwo
