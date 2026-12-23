import Canon.Lemmas.ComplementaryLemmas.GLTwo.Cell
import Canon.Lemmas.ComplementaryLemmas.GLTwo.Integral

/-!
# Whittaker functionals on the principal series of `GL(2)`

For a non-trivial smooth additive character `ψ` of a non-archimedean local field `F`, every
principal series `B(μ₁, μ₂)` has a linear form `λ` with `λ(ρ(n(x)) f) = ψ(x) λ(f)` that is
`∫ f(w n(x)) ψ(-x) dx` on the `f` with `f(1) = 0`.
-/

open MeasureTheory ValuativeRel Matrix IsNonarchimedeanLocalField IsNonarchimedeanLocalField.GLTwo
open scoped NNReal

noncomputable section

namespace ComplementaryLemmas.GLTwo

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {μ₁ μ₂ : Fˣ →* ℂˣ}

variable (μ₁ μ₂) in
/-- The elements of the principal series that vanish at `1`. -/
def vanishing : Submodule ℂ (principalSeries F μ₁ μ₂) where
  carrier := {f | (f : GL (Fin 2) F → ℂ) 1 = 0}
  zero_mem' := rfl
  add_mem' {f h} hf hh := by
    change (f : GL (Fin 2) F → ℂ) 1 + (h : GL (Fin 2) F → ℂ) 1 = 0
    rw [show (f : GL (Fin 2) F → ℂ) 1 = 0 from hf, show (h : GL (Fin 2) F → ℂ) 1 = 0 from hh,
      add_zero]
  smul_mem' c f hf := by
    change c * (f : GL (Fin 2) F → ℂ) 1 = 0
    rw [show (f : GL (Fin 2) F → ℂ) 1 = 0 from hf, mul_zero]

/-- Membership in `vanishing`. -/
theorem mem_vanishing {f : principalSeries F μ₁ μ₂} :
    f ∈ vanishing μ₁ μ₂ ↔ (f : GL (Fin 2) F → ℂ) 1 = 0 := Iff.rfl

/-- Upper triangular matrices preserve the `f` with `f(1) = 0`. -/
theorem rep_borelMk_mem_vanishing {f : principalSeries F μ₁ μ₂} (hf : f ∈ vanishing μ₁ μ₂)
    (a₁ a₂ : Fˣ) (x : F) :
    principalSeriesRep F μ₁ μ₂ (borelMk F a₁ a₂ x) f ∈ vanishing μ₁ μ₂ := by
  rw [mem_vanishing, rep_apply_one, apply_borel, mem_vanishing.1 hf, mul_zero]

/-- `n(x)` preserves the `f` with `f(1) = 0`. -/
theorem rep_unipotent_mem_vanishing {f : principalSeries F μ₁ μ₂} (hf : f ∈ vanishing μ₁ μ₂)
    (x : F) : principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f ∈ vanishing μ₁ μ₂ := by
  rw [mem_vanishing, rep_apply_one, apply_unipotent, mem_vanishing.1 hf]

/-- The smaller of two balls. -/
theorem exists_ball_le (a b : Fˣ) : ∃ c : Fˣ, ball c ≤ ball a ∧ ball c ≤ ball b := by
  rcases le_total (normalizedAbsValue F (a : F)) (normalizedAbsValue F (b : F)) with h | h
  · exact ⟨a, le_rfl, ball_le_ball h⟩
  · exact ⟨b, ball_le_ball h, le_rfl⟩

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- For `f(1) = 0` the function `f(w n(x)) ψ(-x)` is integrable, `ψ` trivial on a ball. -/
theorem integrable_cell_mul {ψ : AddChar F ℂ} {c : Fˣ} (hψ : ∀ v ∈ ball c, ψ v = 1)
    {f : principalSeries F μ₁ μ₂} (hf : f ∈ vanishing μ₁ μ₂) :
    Integrable (fun x => cell (f : GL (Fin 2) F → ℂ) x * ψ (-x)) μ := by
  obtain ⟨a, ha⟩ := exists_ball_invariant f.2
  obtain ⟨b, hb⟩ := exists_ball_support f.2 hf
  obtain ⟨d, hda, hdc⟩ := exists_ball_le a c
  have := finite_quotient (ball b) (isCompact_ball b) (ball d) (isOpen_ball d)
  have := Fintype.ofFinite (ball b ⧸ (ball d).addSubgroupOf (ball b))
  refine integrable_of_invariant (M := ball b) (L := ball d) μ (measurableSet_ball d)
    (measure_ball_ne_top μ d) (fun x v hv => ?_) fun x hx => ?_
  · rw [ha x v (hda hv), neg_add, AddChar.map_add_eq_mul, hψ _ ((ball c).neg_mem (hdc hv)), mul_one]
  · rw [hb x hx, zero_mul]

/-- `f ↦ ∫ f(w n(x)) ψ(-x) dx` on the `f` with `f(1) = 0`. -/
def cellIntegral {ψ : AddChar F ℂ} {c : Fˣ} (hψ : ∀ v ∈ ball c, ψ v = 1) :
    vanishing (F := F) μ₁ μ₂ →ₗ[ℂ] ℂ where
  toFun f := ∫ x, cell (f.1 : GL (Fin 2) F → ℂ) x * ψ (-x) ∂μ
  map_add' f h := by
    rw [← integral_add (integrable_cell_mul μ hψ f.2) (integrable_cell_mul μ hψ h.2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => add_mul _ _ _)
  map_smul' z f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_assoc _ _ _)

/-- The value of `cellIntegral`. -/
theorem cellIntegral_apply {ψ : AddChar F ℂ} {c : Fˣ} (hψ : ∀ v ∈ ball c, ψ v = 1)
    (f : vanishing (F := F) μ₁ μ₂) :
    cellIntegral μ hψ f = ∫ x, cell (f.1 : GL (Fin 2) F → ℂ) x * ψ (-x) ∂μ := rfl

omit [MeasurableSpace F] [BorelSpace F] in
variable (μ₁ μ₂) in
/-- `f ↦ ρ(n(y)) f - f` takes values that vanish at `1`. -/
def unipotentDiff (y : F) : principalSeries F μ₁ μ₂ →ₗ[ℂ] vanishing (F := F) μ₁ μ₂ :=
  (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 y) - LinearMap.id).codRestrict _ fun f => by
    change (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 y) f : GL (Fin 2) F → ℂ) 1 -
      (f : GL (Fin 2) F → ℂ) 1 = 0
    rw [rep_apply_one, apply_unipotent, sub_self]

omit [MeasurableSpace F] [BorelSpace F] in
/-- `ρ(n(y)) f - f` on the big cell. -/
theorem cell_unipotentDiff (y : F) (f : principalSeries F μ₁ μ₂) (x : F) :
    cell ((unipotentDiff μ₁ μ₂ y f).1 : GL (Fin 2) F → ℂ) x =
      cell (f : GL (Fin 2) F → ℂ) (x + y) - cell (f : GL (Fin 2) F → ℂ) x := by
  rw [← cell_rep_unipotent]
  rfl

/-- Every principal series of `GL(2, F)` has a `ψ`-Whittaker functional, given by
`∫ f(w n(x)) ψ(-x) dx` on the elements that vanish at `1`. -/
theorem exists_whittakerFunctional {ψ : AddChar F ℂ} {c : Fˣ} (hψ : ∀ v ∈ ball c, ψ v = 1)
    (hψ1 : ψ ≠ 1) : ∃ l : principalSeries F μ₁ μ₂ →ₗ[ℂ] ℂ,
      (∀ x f, l (principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 x) f) = ψ x * l f) ∧
        ∀ f ∈ vanishing μ₁ μ₂, l f = ∫ x, cell (f : GL (Fin 2) F → ℂ) x * ψ (-x) ∂μ := by
  obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 1 := by
    by_contra h
    exact hψ1 (DFunLike.ext _ _ fun y => by
      rw [AddChar.one_apply]
      exact not_not.mp fun hy => h ⟨y, hy⟩)
  have hy' : ψ y - 1 ≠ 0 := sub_ne_zero.2 hy
  have key : ∀ (z : F) (f : vanishing (F := F) μ₁ μ₂) (h : vanishing (F := F) μ₁ μ₂),
      (∀ x, cell (h.1 : GL (Fin 2) F → ℂ) x = cell (f.1 : GL (Fin 2) F → ℂ) (x + z)) →
        cellIntegral μ hψ h = ψ z * cellIntegral μ hψ f := by
    intro z f h hfh
    rw [cellIntegral_apply, cellIntegral_apply, ← integral_const_mul, ← integral_add_right_eq_self
      (fun x => ψ z * (cell (f.1 : GL (Fin 2) F → ℂ) x * ψ (-x))) z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    have h1 : ψ z * ψ (-z) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hfh, neg_add, AddChar.map_add_eq_mul]
    linear_combination (-(cell (f.1 : GL (Fin 2) F → ℂ) (x + z) * ψ (-x))) * h1
  refine ⟨(ψ y - 1)⁻¹ • (cellIntegral μ hψ ∘ₗ unipotentDiff μ₁ μ₂ y), fun z f => ?_, fun f hf => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      key z (unipotentDiff μ₁ μ₂ y f) _ fun x => ?_, smul_eq_mul, smul_eq_mul, mul_left_comm]
    rw [cell_unipotentDiff, cell_unipotentDiff, cell_rep_unipotent, cell_rep_unipotent,
      add_right_comm]
  · have hd : unipotentDiff μ₁ μ₂ y f + ⟨f, hf⟩ =
        ⟨principalSeriesRep F μ₁ μ₂ (mirabolicMk F 1 y) f, rep_unipotent_mem_vanishing hf y⟩ :=
      Subtype.ext (sub_add_cancel _ _)
    have h1 := congrArg (cellIntegral μ hψ) hd
    rw [map_add, key y ⟨f, hf⟩ ⟨_, rep_unipotent_mem_vanishing hf y⟩
      fun x => cell_rep_unipotent f y x] at h1
    rw [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hy',
      ← cellIntegral_apply μ hψ ⟨f, hf⟩]
    linear_combination h1

end ComplementaryLemmas.GLTwo
