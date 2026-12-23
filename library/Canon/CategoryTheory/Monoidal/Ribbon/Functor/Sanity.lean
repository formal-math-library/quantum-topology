import Canon.CategoryTheory.Monoidal.Ribbon.Functor

open CategoryTheory RootPairing

namespace RibbonFunctorSanity

/-- The roots `±α = ±2` of `SL₂` in `X = ℤ`. -/
def rootSL2 : Fin 2 ↪ ℤ := ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The coroots `±α∨ = ±1` of `SL₂` in `Y = Hom(ℤ, ℤ)`. -/
def corootSL2 : Fin 2 ↪ Module.Dual ℤ ℤ :=
  ⟨fun i => ![1, -1] i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

@[simp] lemma rootSL2_apply (i : Fin 2) : rootSL2 i = ![2, -2] i := rfl

@[simp] lemma corootSL2_apply (i : Fin 2) : corootSL2 i = ![1, -1] i • LinearMap.id := rfl

/-- The root datum of `SL₂`. -/
def sl2 : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := rootSL2
  coroot := corootSL2
  root_coroot_two i := by fin_cases i <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> simp
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> (ext; simp)

/-- The base `{α}` of the `SL₂` root datum. -/
def baseSL2 : sl2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [sl2]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    have := LinearMap.congr_fun h 1
    simp [sl2] at this
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [sl2]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [sl2]⟩)

/-- Webster's form on the `sl₂` weight lattice: `⟨m, n⟩ = mn/2`. -/
def formSL2 : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun m n => ((m : ℚ) * n) / 2) (by intros; push_cast; ring)
    (by intros; simp only [zsmul_eq_mul]; push_cast; ring) (by intros; push_cast; ring)
    (by intros; simp only [zsmul_eq_mul]; push_cast; ring)

lemma isPos_zero : baseSL2.IsPos 0 := by
  rw [Base.isPos_iff, Base.height_one_of_mem_support (by simp [baseSL2])]
  norm_num

lemma not_isPos_one : ¬ baseSL2.IsPos 1 := by
  have h : sl2.root 1 = ∑ j ∈ baseSL2.support, (Pi.single 0 (-1) : Fin 2 → ℤ) j • sl2.root j := by
    simp [baseSL2, sl2]
  rw [Base.isPos_iff, Base.height_eq_sum h]
  simp [baseSL2]

/-- Characterisation: for `sl₂` and `λ = nω` the ribbon bidegree is `(2ρ∨(nω), ⟨nω, (n+2)ω⟩) =
(n, n(n+2)/2)`, so the ribbon functor of `V_n` is `[n](n(n+2)/2)`. -/
theorem ribbonShift_sl2 (n : ℤ) :
    baseSL2.ribbonShift formSL2 n = (n, (n : ℚ) * (n + 2) / 2) := by
  simp only [Base.ribbonShift, Finset.sum_filter, Fin.sum_univ_two, isPos_zero, not_isPos_one,
    if_true, if_false, add_zero]
  ext
  · simp [sl2]
  · simp [formSL2, sl2]
    ring

/-- Degenerate case: the ribbon functor of the zero weight (the trivial label) is the identity. -/
theorem ribbonFunctor_zero {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) (C : Type*) [Category C] [HasShift C (ℤ × ℚ)]
    (B : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) : Nonempty (b.ribbonFunctor C B 0 ≅ 𝟭 C) :=
  ⟨shiftFunctorZero' C _ (by simp [Base.ribbonShift])⟩

/-- For `sl₂` and the fundamental weight `ω`, the ribbon functor is `[1](3/2)`. -/
theorem ribbonFunctor_sl2_fundamental (C : Type*) [Category C] [HasShift C (ℤ × ℚ)] :
    baseSL2.ribbonFunctor C formSL2 1 = shiftFunctor C ((1, 3 / 2) : ℤ × ℚ) := by
  simp only [Base.ribbonFunctor, Base.ribbonShift, Finset.sum_filter, Fin.sum_univ_two,
    isPos_zero, not_isPos_one, if_true, if_false, add_zero]
  congr 1
  ext
  · simp [sl2]
  · simp [formSL2, sl2]
    norm_num

/-- Characterisation: for `sl₂` and the adjoint weight `2ω = α`, the ribbon functor is `[2](4)`. -/
theorem ribbonFunctor_sl2_adjoint (C : Type*) [Category C] [HasShift C (ℤ × ℚ)] :
    baseSL2.ribbonFunctor C formSL2 2 = shiftFunctor C ((2, 4) : ℤ × ℚ) := by
  rw [Base.ribbonFunctor, ribbonShift_sl2]
  norm_num

/-- Degenerate case: the ST ribbon element acts on the trivial representation by `1`. -/
theorem stRibbonScalar_zero {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) :
    b.stRibbonScalar B 0 = 1 := by
  simp [Base.stRibbonScalar, Base.ribbonShift, AddMonoidAlgebra.one_def]

/-- The ST ribbon element acts on the defining representation `V_ω` of `U_q(sl₂)` by
`-q^{3/2}` (the sign distinguishes it from the standard ribbon element). -/
theorem stRibbonScalar_sl2_fundamental :
    baseSL2.stRibbonScalar formSL2 1 = AddMonoidAlgebra.single (3 / 2 : ℚ) (-1) := by
  rw [Base.stRibbonScalar, ribbonShift_sl2]
  norm_num [Int.negOnePow_one]

/-- Characterisation: for `sl₂` the scalar is invariant under the dot action `λ ↦ -λ - 2ρ`
(`nω ↦ (-n-2)ω`), as the eigenvalue of a central element must be. -/
theorem stRibbonScalar_sl2_dot (n : ℤ) :
    baseSL2.stRibbonScalar formSL2 (-n - 2) = baseSL2.stRibbonScalar formSL2 n := by
  have h₁ : ((-n - 2 : ℤ) : ℚ) * (((-n - 2 : ℤ) : ℚ) + 2) / 2 = (n : ℚ) * (n + 2) / 2 := by
    push_cast
    ring
  have h₂ : (-n - 2).negOnePow = n.negOnePow := by
    rw [show -n - 2 = -(n + 2 * 1) by ring, Int.negOnePow_neg, Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]
  simp only [Base.stRibbonScalar, ribbonShift_sl2, h₁, h₂]

end RibbonFunctorSanity

namespace RibbonFunctorSanity

/-- Test (closed form): on an `SL₂`-shaped root datum the ribbon bidegree of `ω` is `(1, 3/2)`. -/
theorem ribbonShift_sl2_fundamental_of_data :
    ∀ (P : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ)) (b : P.Base) (B : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℚ),
      (∀ (m : ℤ) (f : Module.Dual ℤ ℤ), P.toLinearMap m f = f m) → P.root 0 = 2 →
      P.root 1 = -2 → P.coroot 0 = LinearMap.id → b.support = {0} →
      (∀ m n : ℤ, B m n = (m : ℚ) * n / 2) → b.ribbonShift B 1 = (1, 3 / 2) := by
  intro P b B hP hr0 hr1 hc0 hb hB
  have h0 : b.IsPos 0 := by
    rw [Base.isPos_iff, Base.height_one_of_mem_support (by simp [hb])]
    norm_num
  have h1 : ¬ b.IsPos 1 := by
    have h : P.root 1 = ∑ j ∈ b.support, (Pi.single 0 (-1) : Fin 2 → ℤ) j • P.root j := by
      simp [hb, hr0, hr1]
    rw [Base.isPos_iff, Base.height_eq_sum h]
    simp [hb]
  simp only [Base.ribbonShift, Finset.sum_filter, Fin.sum_univ_two, h0, h1, if_true, if_false,
    add_zero, hP, hr0, hc0, hB]
  norm_num

/-- Test (closed form): on an `SL₂`-shaped root datum the ribbon functor of `ω` is `[1](3/2)`,
in every bigraded category. -/
theorem ribbonFunctor_sl2_fundamental_of_data :
    ∀ (P : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ)) (b : P.Base) (B : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℚ),
      (∀ (m : ℤ) (f : Module.Dual ℤ ℤ), P.toLinearMap m f = f m) → P.root 0 = 2 →
      P.root 1 = -2 → P.coroot 0 = LinearMap.id → b.support = {0} →
      (∀ m n : ℤ, B m n = (m : ℚ) * n / 2) →
      ∀ (C : Type) [Category.{0} C] [HasShift C (ℤ × ℚ)],
        b.ribbonFunctor C B 1 = shiftFunctor C ((1, 3 / 2) : ℤ × ℚ) := by
  intro P b B hP hr0 hr1 hc0 hb hB C _ _
  rw [Base.ribbonFunctor, ribbonShift_sl2_fundamental_of_data P b B hP hr0 hr1 hc0 hb hB]

/-- Test (closed form): on an `SL₂`-shaped root datum the ST scalar on `V_ω` is `-q^{3/2}`. -/
theorem stRibbonScalar_sl2_fundamental_of_data :
    ∀ (P : RootPairing (Fin 2) ℤ ℤ (Module.Dual ℤ ℤ)) (b : P.Base) (B : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℚ),
      (∀ (m : ℤ) (f : Module.Dual ℤ ℤ), P.toLinearMap m f = f m) → P.root 0 = 2 →
      P.root 1 = -2 → P.coroot 0 = LinearMap.id → b.support = {0} →
      (∀ m n : ℤ, B m n = (m : ℚ) * n / 2) →
        b.stRibbonScalar B 1 = AddMonoidAlgebra.single (3 / 2 : ℚ) (-1) := by
  intro P b B hP hr0 hr1 hc0 hb hB
  rw [Base.stRibbonScalar, ribbonShift_sl2_fundamental_of_data P b B hP hr0 hr1 hc0 hb hB]
  norm_num [Int.negOnePow_one]

/-- Non-vacuity: the fixture datum satisfies the hypotheses of the statements. -/
example : baseSL2.stRibbonScalar formSL2 1 = AddMonoidAlgebra.single (3 / 2 : ℚ) (-1) :=
  stRibbonScalar_sl2_fundamental_of_data sl2 baseSL2 formSL2 (fun _ _ => rfl) rfl rfl
    (by simp [sl2]) rfl (fun _ _ => rfl)

end RibbonFunctorSanity
