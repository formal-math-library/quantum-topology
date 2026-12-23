import Canon.Lemmas.ComplementaryLemmas.GLTwo.InvariantFunctional

/-!
# The spherical element, and elements supported on a ball of the big cell
-/

open MeasureTheory ValuativeRel Matrix IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {μ₁ μ₂ : Fˣ →* ℂˣ}

/-- `max(|c|, |d|)` for the lower row `(c, d)` of a matrix. -/
def rowNorm (g : Matrix (Fin 2) (Fin 2) F) : ℝ≥0 :=
  max (normalizedAbsValue F (g 1 0)) (normalizedAbsValue F (g 1 1))

/-- The matrices with entries in the ring of integers. -/
def integralMatrices : Set (Matrix (Fin 2) (Fin 2) F) := {g | ∀ i j, g i j ∈ 𝒪[F]}

/-- The integral matrices form an open set. -/
theorem isOpen_integralMatrices : IsOpen (integralMatrices (F := F)) := by
  rw [integralMatrices, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => (isOpen_integer F).preimage (continuous_id.matrix_elem i j)

variable (F) in
/-- The group `GL(2, 𝒪)`, as the matrices that have integral entries together with their inverse. -/
def integralGroup : Subgroup (GL (Fin 2) F) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) F) ∈ integralMatrices ∧
    ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈ integralMatrices}
  one_mem' := by
    have h : (1 : Matrix (Fin 2) (Fin 2) F) ∈ integralMatrices := fun i j => by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    exact ⟨h, by rw [inv_one]; exact h⟩
  mul_mem' {g h} hg hh := by
    have key : ∀ {A B : Matrix (Fin 2) (Fin 2) F}, A ∈ integralMatrices → B ∈ integralMatrices →
        A * B ∈ integralMatrices := fun hA hB i j => by
      rw [mul_apply]
      exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)
    exact ⟨by rw [Units.val_mul]; exact key hg.1 hh.1,
      by rw [_root_.mul_inv_rev, Units.val_mul]; exact key hh.2 hg.2⟩
  inv_mem' {g} hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

/-- `GL(2, 𝒪)` is open in `GL(2, F)`. -/
theorem isOpen_integralGroup : IsOpen (integralGroup F : Set (GL (Fin 2) F)) :=
  (isOpen_integralMatrices.preimage Units.continuous_val).inter
    (isOpen_integralMatrices.preimage Units.continuous_coe_inv)

/-- An integral matrix does not increase the norm of the lower row. -/
theorem rowNorm_mul_le (g : Matrix (Fin 2) (Fin 2) F) {k : Matrix (Fin 2) (Fin 2) F}
    (hk : k ∈ integralMatrices) : rowNorm (g * k) ≤ rowNorm g := by
  have key : ∀ j, normalizedAbsValue F ((g * k) 1 j) ≤ rowNorm g := fun j => by
    rw [mul_apply, Fin.sum_univ_two]
    refine ((normalizedAbsValue F).map_add _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]
      exact mul_le_of_le_one_right' ((normalizedAbsValue_le_one_iff' _).2 (hk _ _))
    · rw [map_mul]
      exact mul_le_of_le_one_right' ((normalizedAbsValue_le_one_iff' _).2 (hk _ _))
  exact max_le (key 0) (key 1)

/-- `GL(2, 𝒪)` preserves the norm of the lower row. -/
theorem rowNorm_mul (g k : GL (Fin 2) F) (hk : k ∈ integralGroup F) :
    rowNorm ((g * k : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      rowNorm (g : Matrix (Fin 2) (Fin 2) F) := by
  refine le_antisymm (rowNorm_mul_le _ hk.1) ?_
  conv_lhs => rw [← mul_inv_cancel_right g k]
  exact rowNorm_mul_le _ hk.2

/-- The determinant of an element of `GL(2, 𝒪)` has absolute value `1`. -/
theorem normalizedAbsValue_det (k : GL (Fin 2) F) (hk : k ∈ integralGroup F) :
    normalizedAbsValue F (GeneralLinearGroup.det k : F) = 1 := by
  have key : ∀ k ∈ integralGroup F, normalizedAbsValue F (GeneralLinearGroup.det k : F) ≤ 1 := by
    intro k hk
    rw [normalizedAbsValue_le_one_iff', GeneralLinearGroup.val_det_apply, det_fin_two]
    exact sub_mem (mul_mem (hk.1 _ _) (hk.1 _ _)) (mul_mem (hk.1 _ _) (hk.1 _ _))
  refine le_antisymm (key k hk) ?_
  have h := key _ ((integralGroup F).inv_mem hk)
  rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at h
  exact (inv_le_one₀ (normalizedAbsValue_unit_pos _)).1 h

/-- An upper triangular matrix scales the norm of the lower row by `|a₂|`. -/
theorem rowNorm_borelMk_mul (a₁ a₂ : Fˣ) (x : F) (g : GL (Fin 2) F) :
    rowNorm ((borelMk F a₁ a₂ x * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      normalizedAbsValue F (a₂ : F) * rowNorm (g : Matrix (Fin 2) (Fin 2) F) := by
  have h : ∀ j, ((borelMk F a₁ a₂ x * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 j =
      a₂ * (g : Matrix (Fin 2) (Fin 2) F) 1 j := fun j => by
    rw [Units.val_mul, coe_borelMk, mul_apply, Fin.sum_univ_two]
    simp
  rw [rowNorm, rowNorm, h, h, map_mul, map_mul, mul_max]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant of `(a₁ x; 0 a₂)`. -/
theorem det_borelMk (a₁ a₂ : Fˣ) (x : F) :
    GeneralLinearGroup.det (borelMk F a₁ a₂ x) = a₁ * a₂ := by
  ext
  rw [GeneralLinearGroup.val_det_apply, coe_borelMk, det_fin_two_of, mul_zero, sub_zero,
    Units.val_mul]

/-- The spherical element: `g ↦ |det g| max(|c|, |d|)⁻²`, `(c, d)` the lower row of `g`. -/
def spherical (g : GL (Fin 2) F) : ℂ :=
  ((normalizedAbsValue F (GeneralLinearGroup.det g : F) *
    (rowNorm (g : Matrix (Fin 2) (Fin 2) F))⁻¹ ^ 2 : ℝ≥0) : ℝ)

/-- The spherical element lies in the principal series. -/
theorem spherical_mem (hμ : IsModulusPair μ₁ μ₂) : spherical ∈ principalSeries F μ₁ μ₂ := by
  refine ⟨fun a₁ a₂ x g => ?_, integralGroup F, isOpen_integralGroup, fun g k hk => ?_⟩
  · beta_reduce
    rw [hμ, spherical, spherical, ← Complex.ofReal_mul, ← NNReal.coe_mul]
    congr 2
    have h2 := (normalizedAbsValue_unit_pos a₂).ne'
    rw [rowNorm_borelMk_mul, map_mul, det_borelMk, Units.val_mul, Units.val_mul, map_mul, map_mul,
      Units.val_div_eq_div_val, map_div₀, mul_inv, mul_pow]
    field_simp
  · rw [spherical, spherical, rowNorm_mul g k hk, map_mul, Units.val_mul, map_mul,
      normalizedAbsValue_det k hk, mul_one]

/-- The spherical element on the big cell: `max(1, |x|)⁻²`. -/
theorem cell_spherical (x : F) :
    cell spherical x = (((max 1 (normalizedAbsValue F x))⁻¹ ^ 2 : ℝ≥0) : ℝ) := by
  have h1 : ((weylElement F * mirabolicMk F 1 x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![0, 1; -1, -x] := by
    rw [Units.val_mul, coe_weylElement, coe_mirabolicMk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply]
  rw [cell, spherical, rowNorm, GeneralLinearGroup.val_det_apply, h1, det_fin_two_of]
  congr 2
  simp

/-- For every ball there is an element of the principal series with value `0` at `1` whose
restriction to the big cell is the indicator function of the ball. -/
theorem exists_ballElement (hμ : IsModulusPair μ₁ μ₂) (a : Fˣ) :
    ∃ e ∈ vanishing (F := F) μ₁ μ₂,
      ∀ x, cell (e : GL (Fin 2) F → ℂ) x = (ball a : Set F).indicator 1 x := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  have hq := one_lt_card_residueField F
  have hϖ' := normalizedAbsValue_eq_zpow hϖ
  rw [zpow_neg_one] at hϖ'
  have h0 := (normalizedAbsValue_unit_pos ϖ).ne'
  have hlt : normalizedAbsValue F (ϖ : F) < 1 := hϖ' ▸ inv_lt_one_of_one_lt₀ hq
  set r : ℂ := ((normalizedAbsValue F (ϖ : F) : ℝ) : ℂ) with hr
  have hr0 : r ≠ 0 := by
    rw [hr]; exact_mod_cast h0
  have hc : r⁻¹ - r ≠ 0 := by
    rw [sub_ne_zero, hr]
    exact_mod_cast (hlt.trans ((one_lt_inv₀ (normalizedAbsValue_unit_pos ϖ)).2 hlt)).ne'
  have key : ∀ x, cell ((torusDiff hμ ϖ ⟨spherical, spherical_mem hμ⟩).1 : GL (Fin 2) F → ℂ) x =
      (r⁻¹ - r) * (ball ϖ : Set F).indicator 1 x := by
    intro x
    change cell (principalSeriesRep F μ₁ μ₂ (borelMk F ϖ 1 0) ⟨spherical, spherical_mem hμ⟩ :
      GL (Fin 2) F → ℂ) x - r * cell spherical x = _
    rw [cell_rep_torus, hμ, one_div, Units.val_inv_eq_inv_val, map_inv₀, NNReal.coe_inv,
      Complex.ofReal_inv, ← hr, Units.val_one, mul_one]
    change r⁻¹ * cell spherical _ - _ = _
    rw [cell_spherical, cell_spherical, map_mul, map_inv₀]
    by_cases hx : x ∈ ball ϖ
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, max_eq_left, max_eq_left]
      · simp
      · exact (mem_ball.1 hx).trans hlt.le
      · rw [mul_comm, ← div_eq_mul_inv, div_le_one₀ (normalizedAbsValue_unit_pos ϖ)]
        exact mem_ball.1 hx
    · rw [Set.indicator_of_notMem hx, mul_zero]
      rw [mem_ball, not_le] at hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [map_zero] at hx
        exact not_lt_zero hx
      have hx1 : 1 ≤ normalizedAbsValue F x := by
        by_contra h
        rw [not_le, normalizedAbsValue_lt_one_iff, ← hϖ'] at h
        exact h.not_gt hx
      rw [max_eq_right hx1, max_eq_right]
      · have : ((normalizedAbsValue F x : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (zero_lt_one.trans_le hx1).ne'
        push_cast
        rw [← hr]
        field_simp
        ring
      · rw [mul_comm, ← div_eq_mul_inv, one_le_div₀ (normalizedAbsValue_unit_pos ϖ)]
        exact hx.le
  set b : Fˣ := a * ϖ⁻¹ with hb
  have hb0 : ((normalizedAbsValue F (b : F) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (normalizedAbsValue_unit_pos b).ne'
  refine ⟨((r⁻¹ - r)⁻¹ * ((normalizedAbsValue F (b : F) : ℝ) : ℂ)) • principalSeriesRep F μ₁ μ₂
    (borelMk F b 1 0) (torusDiff hμ ϖ ⟨spherical, spherical_mem hμ⟩).1, Submodule.smul_mem _ _
      (rep_borelMk_mem_vanishing (torusDiff hμ ϖ ⟨spherical, spherical_mem hμ⟩).2 _ _ _),
    fun x => ?_⟩
  change ((r⁻¹ - r)⁻¹ * ((normalizedAbsValue F (b : F) : ℝ) : ℂ)) *
    cell (principalSeriesRep F μ₁ μ₂ (borelMk F b 1 0) _ : GL (Fin 2) F → ℂ) x = _
  have hmem : (b : F)⁻¹ * x ∈ ball ϖ ↔ x ∈ ball a := by
    rw [mem_ball, mem_ball, map_mul, map_inv₀, hb, Units.val_mul, map_mul, Units.val_inv_eq_inv_val,
      map_inv₀, mul_inv, inv_inv, mul_right_comm]
    exact mul_le_iff_le_one_left (normalizedAbsValue_unit_pos ϖ) |>.trans (by
      rw [mul_comm, ← div_eq_mul_inv, div_le_one₀ (normalizedAbsValue_unit_pos a)])
  rw [cell_rep_torus, hμ, key, one_div, Units.val_inv_eq_inv_val, map_inv₀, NNReal.coe_inv,
    Complex.ofReal_inv, Units.val_one, mul_one]
  by_cases hx : x ∈ ball a
  · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply,
      mul_one, mul_assoc, mul_inv_cancel_left₀ hb0, inv_mul_cancel₀ hc]
  · rw [Set.indicator_of_notMem fun h => hx (hmem.1 h), Set.indicator_of_notMem hx, mul_zero,
      mul_zero, mul_zero]

end ComplementaryLemmas.GLTwo
