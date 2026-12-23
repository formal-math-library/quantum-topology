import Canon.Lemmas.ComplementaryLemmas.GLTwo.Whittaker

/-!
# The invariant functional on the principal series with trivial quotient

On the space of smooth `f` on `GL(2, F)` with `f((a₁ x; 0 a₂) g) = |a₁ / a₂| f(g)` there is a
non-zero linear form invariant under `GL(2, F)`, given by `∫ f(w n(x)) dx` on the `f` with
`f(1) = 0`. So the trivial representation is a quotient of this principal series.
-/

open MeasureTheory ValuativeRel Matrix IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {μ₁ μ₂ : Fˣ →* ℂˣ}

variable (μ₁ μ₂) in
/-- The inducing character of the principal series `B(μ₁, μ₂)`, with the square root of the modulus,
is the modulus: `μ₁(a₁) μ₂(a₂) |a₁ / a₂|^{1/2} = |a₁ / a₂|`. -/
def IsModulusPair : Prop := ∀ a₁ a₂ : Fˣ, (μ₁ a₁ : ℂ) * μ₂ a₂ *
  ((NNReal.sqrt (normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F)) : ℝ) : ℂ) =
    ((normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F) : ℝ) : ℂ)

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- `f ↦ ∫ f(w n(x)) dx` on the `f` with `f(1) = 0`. -/
def haarIntegral : vanishing (F := F) μ₁ μ₂ →ₗ[ℂ] ℂ :=
  cellIntegral μ (ψ := 1) (c := 1) fun v _ => AddChar.one_apply v

/-- The value of `haarIntegral`. -/
theorem haarIntegral_apply (f : vanishing (F := F) μ₁ μ₂) :
    haarIntegral μ f = ∫ x, cell (f.1 : GL (Fin 2) F → ℂ) x ∂μ := by
  rw [haarIntegral, cellIntegral_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    beta_reduce; rw [AddChar.one_apply, mul_one])

variable [μ.Regular]

/-- Diagonal matrices preserve the integral. -/
theorem haarIntegral_torus (hμ : IsModulusPair μ₁ μ₂) (f : vanishing (F := F) μ₁ μ₂) (a₁ a₂ : Fˣ) :
    haarIntegral μ ⟨_, rep_borelMk_mem_vanishing f.2 a₁ a₂ 0⟩ = haarIntegral μ f := by
  rw [haarIntegral_apply, haarIntegral_apply]
  have h1 := integral_comp_mul_left μ (a₁⁻¹ * a₂) (cell (f.1 : GL (Fin 2) F → ℂ))
  have h2 : ((normalizedAbsValue F ((a₂ / a₁ : Fˣ) : F) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (normalizedAbsValue_unit_pos (a₂ / a₁)).ne'
  rw [show a₁⁻¹ * a₂ = a₂ / a₁ from inv_mul_eq_div _ _] at h1
  rw [← mul_inv_cancel_left₀ h2 (∫ x, cell (f.1 : GL (Fin 2) F → ℂ) x ∂μ), ← h1,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [cell_rep_torus, hμ, Units.val_div_eq_div_val, inv_mul_eq_div]

omit [μ.Regular] in
/-- `∫ (f(w n(x + y)) - f(w n(x))) dx = 0`, also when `f` does not vanish at `1`. -/
theorem haarIntegral_unipotentDiff (f : principalSeries F μ₁ μ₂) (y : F) :
    haarIntegral μ (unipotentDiff μ₁ μ₂ y f) = 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have : unipotentDiff μ₁ μ₂ (0 : F) f = 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      change (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 0) f - f : GL (Fin 2) F → ℂ) = 0
      rw [unipotent_zero, map_one, Module.End.one_apply, sub_self]
    rw [this, map_zero]
  obtain ⟨a, ha⟩ := exists_ball_invariant f.2
  obtain ⟨b, hb⟩ := exists_ball_support (unipotentDiff μ₁ μ₂ y f).1.2 (unipotentDiff μ₁ μ₂ y f).2
  obtain ⟨m, hbm, hym⟩ : ∃ m : Fˣ, ball b ≤ ball m ∧ y ∈ ball m := by
    rcases le_total (normalizedAbsValue F (b : F)) (normalizedAbsValue F y) with h | h
    · exact ⟨Units.mk0 y hy, ball_le_ball h, mem_ball.2 le_rfl⟩
    · exact ⟨b, le_rfl, h⟩
  obtain ⟨d, hda, hdm⟩ := exists_ball_le a m
  have := finite_quotient (ball m) (isCompact_ball m) (ball d) (isOpen_ball d)
  have := Fintype.ofFinite (ball m ⧸ (ball d).addSubgroupOf (ball m))
  set φ : F → ℂ := (ball m : Set F).indicator (cell (f : GL (Fin 2) F → ℂ)) with hφ
  have hφi : Integrable φ μ := by
    refine integrable_of_invariant (M := ball m) (L := ball d) μ (measurableSet_ball d)
      (measure_ball_ne_top μ d) (fun x v hv => ?_) fun x hx => Set.indicator_of_notMem hx _
    by_cases hx : x ∈ ball m
    · rw [hφ, Set.indicator_of_mem hx, Set.indicator_of_mem ((ball m).add_mem hx (hdm hv)),
        ha x v (hda hv)]
    · rw [hφ, Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx
        (((ball m).add_mem_cancel_right (hdm hv)).1 h)]
  have hcell : ∀ x, cell ((unipotentDiff μ₁ μ₂ y f).1 : GL (Fin 2) F → ℂ) x = φ (x + y) - φ x := by
    intro x
    by_cases hx : x ∈ ball m
    · rw [cell_unipotentDiff, hφ, Set.indicator_of_mem hx,
        Set.indicator_of_mem ((ball m).add_mem hx hym)]
    · rw [hb x fun h => hx (hbm h), hφ, Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h =>
        hx (((ball m).add_mem_cancel_right hym).1 h), sub_zero]
  rw [haarIntegral_apply, integral_congr_ae (Filter.Eventually.of_forall hcell),
    integral_sub (hφi.comp_add_right y) hφi, integral_add_right_eq_self φ y, sub_self]

/-- The Weyl element preserves the integral on the `f` with `f(1) = f(w) = 0`. -/
theorem haarIntegral_weyl (hμ : IsModulusPair μ₁ μ₂) (f : vanishing (F := F) μ₁ μ₂)
    (hf : (f.1 : GL (Fin 2) F → ℂ) (weylElement F) = 0) :
    haarIntegral μ ⟨principalSeriesRep F μ₁ μ₂ (weylElement F) f.1, by
      rw [mem_vanishing, rep_apply_one, hf]⟩ = haarIntegral μ f := by
  obtain ⟨a, ha⟩ := exists_ball_invariant f.1.2
  obtain ⟨b, hb⟩ := exists_ball_support f.1.2 f.2
  have h0 : cell (f.1 : GL (Fin 2) F → ℂ) 0 = 0 := by rw [cell, unipotent_zero, mul_one, hf]
  rw [haarIntegral_apply, haarIntegral_apply, ← integral_inversion μ (isCompact_ball b) ha hb h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (f.1 : GL (Fin 2) F → ℂ) (weylElement F * mirabolicMk F 1 x * weylElement F) =
    ((normalizedAbsValue F x : ℝ) : ℂ)⁻¹ ^ 2 * cell (f.1 : GL (Fin 2) F → ℂ) (-x⁻¹)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [unipotent_zero, mul_one, weyl_mul_weyl, apply_borel, mem_vanishing.1 f.2]
    simp
  · have h1 := cell_mul_weyl (Units.mk0 x hx)
    rw [Units.val_mk0] at h1
    rw [h1, apply_borel_mul f.1.2, hμ, Units.val_div_eq_div_val, Units.val_neg, Units.val_neg,
      Units.val_inv_eq_inv_val, Units.val_mk0, neg_div_neg_eq, map_div₀, map_inv₀, pow_two,
      div_eq_mul_inv, NNReal.coe_mul, NNReal.coe_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    rfl

omit [MeasurableSpace F] [BorelSpace F] in
/-- `f ↦ ρ(diag(a, 1)) f - |a| f` takes values that vanish at `1`. -/
def torusDiff (hμ : IsModulusPair μ₁ μ₂) (a : Fˣ) :
    principalSeries F μ₁ μ₂ →ₗ[ℂ] vanishing (F := F) μ₁ μ₂ :=
  (principalSeriesRep F μ₁ μ₂ (borelMk F a 1 0) -
    ((normalizedAbsValue F (a : F) : ℝ) : ℂ) • LinearMap.id).codRestrict _ fun f => by
      change (principalSeriesRep F μ₁ μ₂ (borelMk F a 1 0) f : GL (Fin 2) F → ℂ) 1 -
        ((normalizedAbsValue F (a : F) : ℝ) : ℂ) * (f : GL (Fin 2) F → ℂ) 1 = 0
      rw [rep_apply_one, apply_borel, hμ, div_one, sub_self]

/-- The linear form `J` on the principal series, `J(f) = ∫ f(w n(x)) dx` if `f(1) = 0`. -/
theorem exists_extension (hμ : IsModulusPair μ₁ μ₂) :
    ∃ J : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ,
      (∀ f : vanishing (F := F) μ₁ μ₂, J f.1 = haarIntegral μ f) ∧
      ∀ a₁ a₂ f, J (principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0) f) = J f := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  set r : ℂ := ((normalizedAbsValue F (ϖ : F) : ℝ) : ℂ) with hr
  have hr1 : 1 - r ≠ 0 := by
    have h : normalizedAbsValue F (ϖ : F) < 1 := by
      rw [normalizedAbsValue_eq_zpow hϖ, zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (one_lt_card_residueField F)
    rw [sub_ne_zero, hr]
    exact_mod_cast h.ne'
  refine ⟨(1 - r)⁻¹ • (haarIntegral μ ∘ₗ torusDiff hμ ϖ), fun f => ?_, fun a₁ a₂ f => ?_⟩
  · have hd : torusDiff hμ ϖ f.1 + r • f =
        ⟨_, rep_borelMk_mem_vanishing f.2 ϖ 1 0⟩ := Subtype.ext (sub_add_cancel _ _)
    have h1 := congrArg (haarIntegral μ) hd
    rw [map_add, map_smul, haarIntegral_torus μ hμ] at h1
    rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hr1]
    rw [smul_eq_mul] at h1
    linear_combination h1
  · have hd : torusDiff hμ ϖ (principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0) f) =
        ⟨_, rep_borelMk_mem_vanishing (torusDiff hμ ϖ f).2 a₁ a₂ 0⟩ := by
      refine Subtype.ext ?_
      change principalSeriesRep F μ₁ μ₂ (borelMk F ϖ 1 0)
        (principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0) f) -
          r • principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0) f =
        principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0)
          (principalSeriesRep F μ₁ μ₂ (borelMk F ϖ 1 0) f - r • f)
      rw [map_sub, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        torus_mul, torus_mul, mul_comm ϖ, mul_comm 1]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hd,
      haarIntegral_torus μ hμ]

/-- The linear form `J` is invariant under `GL(2, F)`. -/
theorem exists_invariantFunctional (hμ : IsModulusPair μ₁ μ₂) :
    ∃ J : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ,
      (∀ f : vanishing (F := F) μ₁ μ₂, J f.1 = haarIntegral μ f) ∧
      ∀ g f, J (principalSeriesRep F μ₁ μ₂ g f) = J f := by
  obtain ⟨J, hJ, hT⟩ := exists_extension μ hμ
  have hN : ∀ y f, J (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 y) f) = J f := fun y f => by
    have h := hJ (unipotentDiff μ₁ μ₂ y f)
    rw [haarIntegral_unipotentDiff] at h
    exact sub_eq_zero.1 ((map_sub J _ _).symm.trans h)
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  have hlt : normalizedAbsValue F (ϖ : F) < 1 := by
    rw [normalizedAbsValue_eq_zpow hϖ, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (one_lt_card_residueField F)
  have hw : ∀ f, J (principalSeriesRep F μ₁ μ₂ (weylElement F) f) = J f := by
    set D : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ :=
      J ∘ₗ principalSeriesRep F μ₁ μ₂ (weylElement F) - J with hD
    have hDT : ∀ a₁ a₂ f, D (principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ 0) f) = D f := by
      intro a₁ a₂ f
      rw [hD, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        hT, ← Module.End.mul_apply, ← map_mul, ← torus_mul_weyl, map_mul, Module.End.mul_apply, hT]
    set r : ℂ := ((normalizedAbsValue F (ϖ : F) : ℝ) : ℂ) with hr
    have hr0 : r ≠ 0 := by
      rw [hr]
      exact_mod_cast (normalizedAbsValue_unit_pos ϖ).ne'
    have hr1 : r ≠ 1 := by
      rw [hr]
      exact_mod_cast hlt.ne
    intro f
    set f₁ := torusDiff hμ ϖ f with hf₁
    have e₁ : D f₁.1 = (1 - r) * D f := by
      change D (principalSeriesRep F μ₁ μ₂ (borelMk F ϖ 1 0) f - r • f) = _
      rw [map_sub, map_smul, hDT, smul_eq_mul, one_sub_mul]
    set f₂ : vanishing (F := F) μ₁ μ₂ :=
      ⟨_, rep_borelMk_mem_vanishing f₁.2 ϖ 1 0⟩ - r⁻¹ • f₁ with hf₂
    have e₂ : D f₂.1 = (1 - r⁻¹) * D f₁.1 := by
      change D (principalSeriesRep F μ₁ μ₂ (borelMk F ϖ 1 0) f₁.1 - r⁻¹ • f₁.1) = _
      rw [map_sub, map_smul, hDT, smul_eq_mul, one_sub_mul]
    have hw₂ : (f₂.1 : GL (Fin 2) F → ℂ) (weylElement F) = 0 := by
      change (f₁.1 : GL (Fin 2) F → ℂ) (weylElement F * borelMk F ϖ 1 0) -
        r⁻¹ * (f₁.1 : GL (Fin 2) F → ℂ) (weylElement F) = 0
      rw [← torus_mul_weyl, apply_borel_mul f₁.1.2, hμ, one_div, Units.val_inv_eq_inv_val, map_inv₀,
        NNReal.coe_inv, Complex.ofReal_inv, sub_self]
    have e₃ : D f₂.1 = 0 := by
      rw [hD, LinearMap.sub_apply, LinearMap.comp_apply, hJ f₂, ← haarIntegral_weyl μ hμ f₂ hw₂,
        ← hJ, sub_self]
    rw [e₂, e₁, mul_eq_zero, mul_eq_zero] at e₃
    have h1 : 1 - r⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hr1 (inv_eq_one.1 h.symm)
    have h2 := (e₃.resolve_left h1).resolve_left (sub_ne_zero.2 hr1.symm)
    exact sub_eq_zero.1 h2
  have hB : ∀ a₁ a₂ x f, J (principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ x) f) = J f := by
    intro a₁ a₂ x f
    rw [borelMk_eq_mul, map_mul, Module.End.mul_apply, hT, hN]
  refine ⟨J, hJ, fun g f => ?_⟩
  rcases exists_eq_borelMk_or g with ⟨a₁, a₂, x, rfl⟩ | ⟨a₁, a₂, y, x, rfl⟩
  · exact hB _ _ _ _
  · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hB, hw, hN]

end ComplementaryLemmas.GLTwo
