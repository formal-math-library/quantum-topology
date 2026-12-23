import Canon.AlgebraicTopology.Spectrum.SModule.Localization
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.RingTheory.Localization.Away.Basic

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated.Sanity

/-- Multiplication by the unit `1 ∈ R₀` (`S⁰_R ≅ R`) is an isomorphism `Σ⁰ M → M`. -/
theorem homotopyAct_one_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : C) :
    IsIso (homotopyAct ((shiftFunctorZero C ℤ).hom.app (𝟙_ C)) M) := by
  unfold homotopyAct
  infer_instance

/-- Multiplication by `0 ∈ R_n` is the zero map `Σⁿ M → M`. -/
theorem homotopyAct_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (n : ℤ) (M : C) :
    homotopyAct (0 : unitSphere C n ⟶ 𝟙_ C) M = 0 := by
  simp only [homotopyAct, MonoidalPreadditive.zero_whiskerRight, zero_comp]

/-- On `M = R`, multiplication by `x` is `x` itself: `Σⁿ R = S^n_R ∧_R R ≅ S^n_R → R`. -/
theorem homotopyAct_unit
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) :
    homotopyAct x (𝟙_ C) = (ρ_ _).hom ≫ x := by
  rw [homotopyAct, unitors_equal, rightUnitor_naturality]

/-- Characterisation: if `- ∧_R M` commutes with the shift, `Σⁿ M = S^n_R ∧_R M ≅ M⟦n⟧`. -/
theorem sphereSuspension_iso_shift
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (n : ℤ) (M : C) [(tensorRight M).CommShift ℤ] :
    Nonempty (sphereSuspension n M ≅ M⟦n⟧) :=
  ⟨((tensorRight M).commShiftIso n).app (𝟙_ C) ≪≫ (shiftFunctor C n).mapIso (λ_ M)⟩

/-- The chosen triangle `X → Y → Cf → X⟦1⟧` on `f` is distinguished. -/
theorem cofiber_distinguished
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y : C} (f : X ⟶ Y) :
    Triangle.mk f (cofiberπ f) (distinguished_cocone_triangle f).choose_spec.choose_spec.choose ∈
      distTriang C :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose_spec

/-- The composite `X → Y → Cf` of `f` with the map to its cofibre is zero. -/
theorem cofiber_comp
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y : C} (f : X ⟶ Y) :
    f ≫ cofiberπ f = 0 :=
  comp_distTriang_mor_zero₁₂ _ (cofiber_distinguished f)

/-- `M/0M ≅ M ∨ Σ(Σⁿ M)` (so `R/0 ≅ R ∨ Σ^{n+1} R`, not `R`). -/
theorem quotientBy_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (n : ℤ) (M : C) :
    Nonempty (quotientBy (0 : unitSphere C n ⟶ 𝟙_ C) M ≅ M ⊞ (sphereSuspension n M)⟦(1 : ℤ)⟧) := by
  have hT := rot_of_distTriang _ (cofiber_distinguished
    (homotopyAct (0 : unitSphere C n ⟶ 𝟙_ C) M))
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT (by
    show -((homotopyAct (0 : unitSphere C n ⟶ 𝟙_ C) M)⟦(1 : ℤ)⟧') = 0
    rw [homotopyAct_zero, Functor.map_zero, neg_zero])
  exact ⟨e⟩

/-- Test, second half: if `End(R) ≅ ℤ` (as in `𝒟_S`), then `R/0` for `0 ∈ R₀` is not `R`.
An iso `R ≅ R ∨ ΣR` makes the projection onto `R` an idempotent of `ℤ`; so `ΣR = 0`, `R = 0`. -/
theorem quotientBy_zero_not_iso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (hR : End (𝟙_ C) ≃+* ℤ) :
    ¬ Nonempty (quotientBy (0 : unitSphere C 0 ⟶ 𝟙_ C) (𝟙_ C) ≅ 𝟙_ C) := by
  rintro ⟨e₀⟩
  obtain ⟨e₁⟩ := quotientBy_zero 0 (𝟙_ C)
  set Y := (sphereSuspension 0 (𝟙_ C))⟦(1 : ℤ)⟧
  let e : 𝟙_ C ≅ 𝟙_ C ⊞ Y := e₀.symm ≪≫ e₁
  let a : End (𝟙_ C) := e.hom ≫ biprod.fst
  let b : End (𝟙_ C) := biprod.inl ≫ e.inv
  have hba : b ≫ a = 𝟙 _ := by
    simp only [a, b, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst]
  have hab : a ≫ b = 𝟙 _ := by
    have h1 : hR (a * b) = 1 := by
      rw [← map_one hR]
      exact congrArg hR hba
    have h2 : hR (b * a) = 1 := by rw [map_mul, mul_comm, ← map_mul, h1]
    have := hR.injective (h2.trans (map_one hR).symm)
    exact this
  have hfi : (biprod.fst ≫ biprod.inl : 𝟙_ C ⊞ Y ⟶ _) = 𝟙 _ := by
    have : e.inv ≫ (a ≫ b) ≫ e.hom = 𝟙 _ := by
      rw [hab, Category.id_comp, Iso.inv_hom_id]
    simpa only [a, b, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using this
  have hY : IsZero Y := by
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 Y = (biprod.inr : Y ⟶ 𝟙_ C ⊞ Y) ≫ biprod.snd := biprod.inr_snd.symm
      _ = biprod.inr ≫ (biprod.fst ≫ biprod.inl) ≫ biprod.snd := by rw [hfi, Category.id_comp]
      _ = 0 := by simp only [Category.assoc, biprod.inl_snd, Limits.comp_zero]
  have hY' : IsZero ((shiftFunctor C (-1 : ℤ)).obj Y) := Functor.map_isZero _ hY
  have e₂ : 𝟙_ C ≅ (shiftFunctor C (-1 : ℤ)).obj Y :=
    (λ_ (𝟙_ C)).symm ≪≫ whiskerRightIso ((shiftFunctorZero C ℤ).app (𝟙_ C)).symm (𝟙_ C) ≪≫
      ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).app _).symm
  have h0 : (𝟙 (𝟙_ C) : End (𝟙_ C)) = 0 := (hY'.of_iso e₂).eq_of_src _ _
  have := congrArg hR h0
  rw [map_zero] at this
  exact one_ne_zero ((map_one hR).symm.trans this)

/-- `x` acts by zero after passing to the quotient: `p ∘ x = 0 : Σⁿ M → M/xM`. -/
theorem homotopyAct_comp_quotientByMap
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (M : C) :
    homotopyAct x M ≫ quotientByMap x M = 0 :=
  cofiber_comp _

/-- `M/(x₁, …, xₖ, x)M = N/xN` with `N = M/(x₁, …, xₖ)M`: the last element is divided out last. -/
theorem quotientByList_append_singleton
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : C)
    (xs : List (Σ n, unitSphere C n ⟶ 𝟙_ C)) (x : Σ n, unitSphere C n ⟶ 𝟙_ C) :
    quotientByList M (xs ++ [x]) = quotientBy x.2 (quotientByList M xs) := by
  simp only [quotientByList, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The stage inclusions of a telescope are compatible with the maps: `ιᵢ₊₁ ∘ fᵢ = ιᵢ`. -/
theorem telescopeι_succ
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]
    (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1)) (i : ℕ) :
    f i ≫ telescopeι X f (i + 1) = telescopeι X f i := by
  have hs : Sigma.ι X i ≫ telescopeShift X f = f i ≫ Sigma.ι X (i + 1) := by
    simp only [telescopeShift, Sigma.ι_desc]
  have h := cofiber_comp (𝟙 (∐ X) - telescopeShift X f)
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at h
  show f i ≫ Sigma.ι X (i + 1) ≫ cofiberπ (𝟙 (∐ X) - telescopeShift X f) =
    Sigma.ι X i ≫ cofiberπ (𝟙 (∐ X) - telescopeShift X f)
  conv_rhs => rw [h]
  simp only [← Category.assoc, hs]

/-- The ideal of `π_*(R)` generated by the empty sequence is zero. -/
theorem homotopyIdealSpan_nil
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℤ} (a : unitSphere C n ⟶ 𝟙_ C) :
    a ∈ ({0} : Set (unitSphere C n ⟶ 𝟙_ C)) ↔ HomotopyIdealSpan [] n a := by
  rw [Set.mem_singleton_iff]
  refine ⟨fun h => by rw [h]; exact HomotopyIdealSpan.zero n, fun h => ?_⟩
  induction h with
  | of x hx => simp only [List.not_mem_nil] at hx
  | zero => rfl
  | add _ _ iha ihb => rw [iha, ihb, add_zero]
  | mul r _ ih => rw [ih, homotopyMul, Functor.map_zero, zero_comp, Limits.comp_zero]

/-- Degenerate case: the zero ideal is generated by the empty regular sequence, and `M/0M = M`. -/
theorem quotientByIdeal_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : C) :
    ∃ h, quotientByIdeal M (fun _ => {0}) [] h = M :=
  ⟨⟨trivial, fun _ a => homotopyIdealSpan_nil a⟩, rfl⟩

/-- Non-instance: `(0)` is regular on `π_*(M)` only if `π_*(Σⁿ M) = 0`. -/
theorem isRegularOn_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℤ} (M : C) (h : IsRegularOn M [⟨n, 0⟩]) (k : ℤ)
    (f : unitSphere C k ⟶ sphereSuspension n M) : f = 0 := by
  have h1 : IsNonZeroDivisorOn (0 : unitSphere C n ⟶ 𝟙_ C) M := h.1
  exact h1 k (show f ≫ homotopyAct 0 M = 0 ≫ homotopyAct 0 M by
    rw [homotopyAct_zero, Limits.comp_zero, Limits.comp_zero])

/-- Characterisation: if `- ∧_R N` commutes with the shift, `x` is a non-zero-divisor on `π_*(N)`
iff `m ↦ x·m : [S^k_R, N⟦n⟧] → [S^k_R, N]` is injective for all `k`. -/
theorem isNonZeroDivisorOn_iff_injective
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n : ℤ} (x : unitSphere C n ⟶ 𝟙_ C) (N : C)
    [(tensorRight N).CommShift ℤ] :
    IsNonZeroDivisorOn x N ↔ ∀ k : ℤ, Function.Injective fun m : unitSphere C k ⟶ N⟦n⟧ =>
      m ≫ (λ_ N).inv⟦n⟧' ≫ ((tensorRight N).commShiftIso n).inv.app (𝟙_ C) ≫
        homotopyAct x N := by
  let e : sphereSuspension n N ≅ N⟦n⟧ :=
    ((tensorRight N).commShiftIso n).app (𝟙_ C) ≪≫ (shiftFunctor C n).mapIso (λ_ N)
  have he : (λ_ N).inv⟦n⟧' ≫ ((tensorRight N).commShiftIso n).inv.app (𝟙_ C) = e.inv := rfl
  constructor
  · intro h k m₁ m₂ hm
    have hm' : (m₁ ≫ e.inv) ≫ homotopyAct x N = (m₂ ≫ e.inv) ≫ homotopyAct x N := by
      simpa only [← he, Category.assoc] using hm
    exact (cancel_mono e.inv).1 (h k hm')
  · intro h k f₁ f₂ hf
    have hf' : (f₁ ≫ e.hom) ≫ (λ_ N).inv⟦n⟧' ≫ ((tensorRight N).commShiftIso n).inv.app (𝟙_ C) ≫
        homotopyAct x N = (f₂ ≫ e.hom) ≫ (λ_ N).inv⟦n⟧' ≫
          ((tensorRight N).commShiftIso n).inv.app (𝟙_ C) ≫ homotopyAct x N := by
      rw [← Category.assoc ((λ_ N).inv⟦n⟧'), he, Category.assoc, Category.assoc,
        e.hom_inv_id_assoc]
      exact hf
    exact (cancel_mono e.hom).1 (h k hf')

/-- A countable regular sequence begins with a non-zero-divisor: `x₁` is one on `π_*(M)`. -/
theorem isRegularSeqOn_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : C) (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C)
    (h : IsRegularSeqOn M X) : IsNonZeroDivisorOn (X 0).2 M :=
  (h 1).1

/-- The `List` quotient by the prefix `(x₁, …, xₖ)` is the `k`-th stage of the telescope `M/XM`:
`M/(x₁, …, xₖ)M = quotientByStage X M k`. -/
theorem quotientByList_range_map
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : C) (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (k : ℕ) :
    quotientByList M ((List.range k).map X) = quotientByStage X M k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, quotientByList, List.foldl_append]
    exact congrArg (quotientBy (X k).2) ih

/-- Characterisation: `X` is regular on `π_*(M)` iff each `xₖ₊₁` is a non-zero-divisor on
`π_*(M/(x₁, …, xₖ)M)`, the `k`-th stage of `M/XM`. -/
theorem isRegularSeqOn_iff
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M : C) (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) :
    IsRegularSeqOn M X ↔ ∀ k, IsNonZeroDivisorOn (X k).2 (quotientByStage X M k) := by
  have happ : ∀ (N : C) (xs : List (Σ n, unitSphere C n ⟶ 𝟙_ C)) (x : Σ n, unitSphere C n ⟶ 𝟙_ C),
      IsRegularOn N (xs ++ [x]) ↔
        IsRegularOn N xs ∧ IsNonZeroDivisorOn x.2 (quotientByList N xs) := by
    intro N xs x
    induction xs generalizing N with
    | nil => simp only [List.nil_append, IsRegularOn, and_true, true_and]; rfl
    | cons y ys ih =>
      simp only [List.cons_append, IsRegularOn, ih, and_assoc]
      rfl
  have hk : ∀ k, IsRegularOn M ((List.range k).map X) ↔
      ∀ j < k, IsNonZeroDivisorOn (X j).2 (quotientByStage X M j) := by
    intro k
    induction k with
    | zero => simp only [List.range_zero, List.map_nil, IsRegularOn, Nat.not_lt_zero,
        false_implies, implies_true]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, happ, ih,
        quotientByList_range_map]
      constructor
      · rintro ⟨h, hk⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h j hj
        · exact hk
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
  refine ⟨fun h k => (hk (k + 1)).1 (h (k + 1)) k (Nat.lt_succ_self k), fun h k => ?_⟩
  exact (hk k).2 fun j _ => h j

/-- The stages of `M[X⁻¹]` are glued along multiplication by the `yᵢ`. -/
theorem telescopeLocalization_stage
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]
    (y : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (M : C) (i : ℕ) :
    localizationStageMap y i ▷ M ≫
        telescopeι (fun i => sphereSuspension (localizationDegree y i) M)
          (fun i => localizationStageMap y i ▷ M) (i + 1) =
      telescopeι (fun i => sphereSuspension (localizationDegree y i) M)
          (fun i => localizationStageMap y i ▷ M) i :=
  telescopeι_succ (fun i => sphereSuspension (localizationDegree y i) M)
    (fun i => localizationStageMap y i ▷ M) i

/-- Inverting the unit `1 ∈ R₀`: every stage map `S^{-qᵢ}_R → S^{-qᵢ₊₁}_R` is an isomorphism. -/
theorem localizationStageMap_one_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (i : ℕ) :
    IsIso (localizationStageMap
      (fun _ => (⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C)⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) i) := by
  unfold localizationStageMap
  infer_instance

/-- Inverting `0` kills everything: if `y₁ = 0` then `λ : M → M[X⁻¹]` is zero. -/
theorem telescopeLocalizationMap_eq_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]
    (y : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (M : C) (h : (y 0).2 = 0) :
    telescopeLocalizationMap y M = 0 := by
  have h0 : localizationStageMap y 0 = 0 := by
    rw [localizationStageMap, h, Functor.map_zero, Limits.comp_zero]
  rw [telescopeLocalizationMap, ← telescopeLocalization_stage y M 0, h0,
    MonoidalPreadditive.zero_whiskerRight, zero_comp]
  show (λ_ M).inv ≫ (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ▷ M ≫
    (0 : sphereSuspension 0 M ⟶ telescopeLocalization y M) = 0
  rw [Limits.comp_zero, Limits.comp_zero]

/-- A telescope of isomorphisms is its initial stage: `ι₀ : X₀ → Tel(X, f)` is an isomorphism. -/
theorem telescopeι_zero_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]
    (X : ℕ → C) (f : ∀ i, X i ⟶ X (i + 1)) [∀ i, IsIso (f i)] :
    IsIso (telescopeι X f 0) := by
  have hs : ∀ i, Sigma.ι X i ≫ telescopeShift X f = f i ≫ Sigma.ι X (i + 1) := fun i => by
    simp only [telescopeShift, Sigma.ι_desc]
  have hT := cofiber_distinguished (𝟙 (∐ X) - telescopeShift X f)
  let P : ∀ i, X i ⟶ ∐ X := fun i =>
    Nat.rec (motive := fun i => X i ⟶ ∐ X) 0 (fun i P => inv (f i) ≫ (P - Sigma.ι X i)) i
  have hL : (𝟙 (∐ X) - telescopeShift X f) ≫ Sigma.desc P = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Sigma.ι_desc,
      ← Category.assoc, hs, Category.assoc, Sigma.ι_desc, Category.comp_id]
    show P i - f i ≫ inv (f i) ≫ (P i - Sigma.ι X i) = Sigma.ι X i
    rw [IsIso.hom_inv_id_assoc, sub_sub_cancel]
  have : Mono (𝟙 (∐ X) - telescopeShift X f) := mono_of_mono_fac hL
  have : Epi (cofiberπ (𝟙 (∐ X) - telescopeShift X f)) :=
    Triangle.epi₂ _ hT (Triangle.mor₃_eq_zero_of_mono₁ _ hT ‹_›)
  let G : ∀ i, X i ⟶ X 0 := fun i =>
    Nat.rec (motive := fun i => X i ⟶ X 0) (𝟙 _) (fun i G => inv (f i) ≫ G) i
  have hG : (𝟙 (∐ X) - telescopeShift X f) ≫ Sigma.desc G = 0 := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Sigma.ι_desc,
      ← Category.assoc, hs, Category.assoc, Sigma.ι_desc, Limits.comp_zero]
    show G i - f i ≫ inv (f i) ≫ G i = 0
    rw [IsIso.hom_inv_id_assoc, sub_self]
  obtain ⟨r, hr⟩ : ∃ r : cofiber (𝟙 (∐ X) - telescopeShift X f) ⟶ X 0,
      Sigma.desc G = cofiberπ (𝟙 (∐ X) - telescopeShift X f) ≫ r :=
    Triangle.yoneda_exact₂ _ hT (Sigma.desc G) hG
  have hGι : ∀ i, G i ≫ telescopeι X f 0 = telescopeι X f i := by
    intro i
    induction i with
    | zero => exact Category.id_comp _
    | succ i ih =>
      show (inv (f i) ≫ G i) ≫ _ = _
      rw [Category.assoc, ih, ← telescopeι_succ X f i, IsIso.inv_hom_id_assoc]
  refine ⟨r, ?_, ?_⟩
  · show (Sigma.ι X 0 ≫ cofiberπ (𝟙 (∐ X) - telescopeShift X f)) ≫ r = 𝟙 _
    rw [Category.assoc]
    exact (congrArg (Sigma.ι X 0 ≫ ·) hr).symm.trans (Sigma.ι_desc G 0)
  · show r ≫ Sigma.ι X 0 ≫ cofiberπ (𝟙 (∐ X) - telescopeShift X f) = 𝟙 _
    rw [← cancel_epi (cofiberπ (𝟙 (∐ X) - telescopeShift X f)), Category.comp_id,
      ← Category.assoc, ← hr]
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc_assoc]
    exact hGι i

/-- Test (abstract shadow of `S[1⁻¹] = S`): inverting isomorphisms changes nothing, i.e. if
every `yᵢ` is an isomorphism then `λ : M → M[X⁻¹]` is an isomorphism. -/
theorem telescopeLocalizationMap_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]
    (y : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (hy : ∀ i, IsIso (y i).2) (M : C) :
    IsIso (telescopeLocalizationMap y M) := by
  have : ∀ i, IsIso (localizationStageMap y i ▷ M) := fun i => by
    have := hy i
    unfold localizationStageMap
    infer_instance
  have := telescopeι_zero_isIso (fun i => sphereSuspension (localizationDegree y i) M)
    (fun i => localizationStageMap y i ▷ M)
  have : IsIso ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ▷ M) := inferInstance
  unfold telescopeLocalizationMap
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance ‹_›)

/-- `Preadditive.rightComp P g` is postcomposition with `g`. -/
theorem rightComp_apply'
    {C : Type u} [Category.{v} C] [Preadditive C] {P Q R : C} (g : Q ⟶ R) (f : P ⟶ Q) :
    Preadditive.rightComp P g f = f ≫ g := rfl

/-- `DFinsupp.evalAddMonoidHom i` is evaluation at `i`. -/
theorem evalAddMonoidHom_apply' {β : ℕ → Type*} [∀ i, AddZeroClass (β i)] (i : ℕ)
    (x : Π₀ i, β i) : DFinsupp.evalAddMonoidHom i x = x i := rfl

open Classical in
/-- If `P` is compact for `ℕ`-coproducts, `1 − shift` is injective on `[P, ∐ Yᵢ]`. -/
theorem telescopeShift_sub_injective
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproductsOfShape ℕ C] (P : C) (Y : ℕ → C)
    (f : ∀ i, Y i ⟶ Y (i + 1))
    (hc : Function.Bijective
      (fun g : Π₀ i, (P ⟶ Y i) => g.sum fun i f => f ≫ Sigma.ι Y i)) :
    Function.Injective fun u : P ⟶ ∐ Y => u ≫ (𝟙 _ - telescopeShift Y f) := by
  let Φ : (Π₀ i, (P ⟶ Y i)) →+ (P ⟶ ∐ Y) :=
    DFinsupp.sumAddHom fun i => Preadditive.rightComp P (Sigma.ι Y i)
  have hΦ : Function.Bijective Φ := by
    convert hc using 1
    funext g
    exact DFinsupp.sumAddHom_apply _ _
  let S : (Π₀ i, (P ⟶ Y i)) →+ (Π₀ i, (P ⟶ Y i)) :=
    DFinsupp.sumAddHom fun i => (DFinsupp.singleAddHom _ (i + 1)).comp
      (Preadditive.rightComp P (f i))
  have hS : Φ.comp S = (Preadditive.rightComp P (telescopeShift Y f)).comp Φ := by
    refine DFinsupp.addHom_ext fun i g => ?_
    simp [Φ, S, telescopeShift, rightComp_apply']
  have hS0 : ∀ x, S x 0 = 0 := fun x => by
    have : (DFinsupp.evalAddMonoidHom 0).comp S = 0 := by
      refine DFinsupp.addHom_ext fun i g => ?_
      simp [S, evalAddMonoidHom_apply']
    exact DFunLike.congr_fun this x
  have hS1 : ∀ x j, S x (j + 1) = x j ≫ f j := fun x j => by
    have : (DFinsupp.evalAddMonoidHom (j + 1)).comp S =
        (Preadditive.rightComp P (f j)).comp (DFinsupp.evalAddMonoidHom j) := by
      refine DFinsupp.addHom_ext fun i g => ?_
      by_cases h : i = j
      · subst h; simp [S, evalAddMonoidHom_apply', rightComp_apply']
      · simp [S, evalAddMonoidHom_apply', rightComp_apply', DFinsupp.single_apply, h]
    exact DFunLike.congr_fun this x
  refine (injective_iff_map_eq_zero (Preadditive.rightComp P (𝟙 _ - telescopeShift Y f))).2
    fun u hu => ?_
  obtain ⟨x, rfl⟩ := hΦ.2 u
  have hu' : Φ x = Φ (S x) := by
    have h1 : Φ x ≫ (𝟙 _ - telescopeShift Y f) = 0 := hu
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h1
    rw [h1]
    exact (DFunLike.congr_fun hS x).symm
  have hx := hΦ.1 hu'
  have : ∀ j, x j = 0 := by
    intro j
    induction j with
    | zero => rw [hx, hS0]
    | succ j ih => rw [hx, hS1, ih, zero_comp]
  have : x = 0 := DFinsupp.ext this
  rw [this, map_zero]

open Classical in
/-- If `P` is compact for `ℕ`-coproducts, `(1 − shift)⟦1⟧` is injective on
`[P, (∐ Xᵢ)⟦1⟧]`. -/
theorem telescopeShift_sub_shift_injective
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproductsOfShape ℕ C] (P : C) (X : ℕ → C)
    (f : ∀ i, X i ⟶ X (i + 1))
    (hc : ∀ Y : ℕ → C, Function.Bijective
      (fun g : Π₀ i, (P ⟶ Y i) => g.sum fun i f => f ≫ Sigma.ι Y i)) :
    Function.Injective fun u : P ⟶ (∐ X)⟦(1 : ℤ)⟧ =>
      u ≫ (𝟙 _ - telescopeShift X f)⟦(1 : ℤ)⟧' := by
  let c := PreservesCoproduct.iso (shiftFunctor C (1 : ℤ)) X
  have hc' : (𝟙 _ - telescopeShift X f)⟦(1 : ℤ)⟧' ≫ c.hom =
      c.hom ≫ (𝟙 _ - telescopeShift (fun i => (X i)⟦(1 : ℤ)⟧) fun i => (f i)⟦(1 : ℤ)⟧') := by
    rw [← cancel_epi c.inv, Iso.inv_hom_id_assoc]
    refine Sigma.hom_ext _ _ fun i => ?_
    simp only [c, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc,
      ← Functor.map_comp_assoc,
      Preadditive.comp_sub, Category.comp_id, telescopeShift, Sigma.ι_desc,
      Functor.map_sub, Preadditive.sub_comp]
    have hι : ∀ j, (shiftFunctor C (1 : ℤ)).map (Sigma.ι X j) ≫ c.hom =
        Sigma.ι (fun j => (shiftFunctor C (1 : ℤ)).obj (X j)) j := fun j => by
      rw [← ι_comp_sigmaComparison, ← PreservesCoproduct.inv_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [Functor.map_comp, Category.assoc, hι, hι]
  intro u₁ u₂ h
  have h' : (u₁ ≫ c.hom) ≫ (𝟙 _ - telescopeShift (fun i => (X i)⟦(1 : ℤ)⟧)
      fun i => (f i)⟦(1 : ℤ)⟧') = (u₂ ≫ c.hom) ≫ (𝟙 _ - telescopeShift
        (fun i => (X i)⟦(1 : ℤ)⟧) fun i => (f i)⟦(1 : ℤ)⟧') := by
    simp only [Category.assoc, ← hc']
    simp only [← Category.assoc]
    exact congrArg (· ≫ c.hom) h
  exact (cancel_mono c.hom).1 (telescopeShift_sub_injective P _ _ (hc _) h')

/-- Coherence: `X ≅ X⟦a⟧ ≅ X⟦0⟧⟦b⟧ ≅ X⟦0⟧ ≅ X` is the identity when `a = b = 0`. -/
theorem shiftFunctorAdd'_zero_coherence
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (X : C) (a b : ℤ) (h : 0 + b = a) (ha : a = 0) (hb : b = 0) :
    (shiftFunctorZero' C a ha).inv.app X ≫ (shiftFunctorAdd' C 0 b a h).hom.app X ≫
      (shiftFunctorZero' C b hb).hom.app (X⟦(0 : ℤ)⟧) ≫ (shiftFunctorZero C ℤ).hom.app X =
        𝟙 X := by
  subst ha hb
  simp [shiftFunctorZero', shiftFunctorAdd'_zero_add_hom_app]

open Classical in
/-- If `P` is compact for `ℕ`-coproducts and `[P, Xᵢ] ≅ ℤ` turns `fᵢ` into multiplication by
`r ^ kᵢ`, `r ≠ 0`, `kᵢ ≥ 1`, then `[P, Tel(X, f)] ≅ colim(ℤ →r^k₀ ℤ →r^k₁ ⋯) = ℤ[1/r]`. -/
theorem nonempty_telescope_hom_addEquiv_away_pow
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproductsOfShape ℕ C] (P : C) (X : ℕ → C)
    (f : ∀ i, X i ⟶ X (i + 1))
    (hc : ∀ Y : ℕ → C, Function.Bijective
      (fun g : Π₀ i, (P ⟶ Y i) => g.sum fun i f => f ≫ Sigma.ι Y i))
    (r : ℤ) (hr : r ≠ 0) (v : ∀ i, (P ⟶ X i) ≃+ ℤ)
    (k : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) (hv : ∀ i g, v (i + 1) (g ≫ f i) = r ^ k i * v i g) :
    Nonempty ((P ⟶ telescope X f) ≃+ Localization.Away r) := by
  let Φ : (Π₀ i, (P ⟶ X i)) →+ (P ⟶ ∐ X) :=
    DFinsupp.sumAddHom fun i => Preadditive.rightComp P (Sigma.ι X i)
  have hΦ : Function.Bijective Φ := by
    convert hc X using 1
    funext g
    exact DFinsupp.sumAddHom_apply _ _
  let D : (Π₀ i, (P ⟶ X i)) →+ (Π₀ i, (P ⟶ X i)) :=
    DFinsupp.sumAddHom fun i => DFinsupp.singleAddHom (fun i => P ⟶ X i) i -
      (DFinsupp.singleAddHom (fun i => P ⟶ X i) (i + 1)).comp (Preadditive.rightComp P (f i))
  have hDs : ∀ i (g : P ⟶ X i), D (DFinsupp.single i g) = DFinsupp.single i g -
      DFinsupp.single (β := fun j => P ⟶ X j) (i + 1) (g ≫ f i) :=
    fun i g => by simp [D, rightComp_apply']
  have hD : Φ.comp D = (Preadditive.rightComp P (𝟙 _ - telescopeShift X f)).comp Φ := by
    refine DFinsupp.addHom_ext fun i g => ?_
    simp [Φ, hDs, telescopeShift, rightComp_apply', Preadditive.comp_sub]
  have hT := cofiber_distinguished (𝟙 (∐ X) - telescopeShift X f)
  let π : (Π₀ i, (P ⟶ X i)) →+ (P ⟶ telescope X f) :=
    (Preadditive.rightComp P (cofiberπ (𝟙 (∐ X) - telescopeShift X f))).comp Φ
  have hπ : Function.Surjective π := by
    intro t
    change P ⟶ cofiber (𝟙 (∐ X) - telescopeShift X f) at t
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₃ _ hT t (by
      apply telescopeShift_sub_shift_injective P X f hc
      show (t ≫ _) ≫ _ = 0 ≫ _
      exact (Category.assoc _ _ _).trans (((congrArg (t ≫ ·)
        (comp_distTriang_mor_zero₃₁ _ hT)).trans Limits.comp_zero).trans zero_comp.symm))
    obtain ⟨x, rfl⟩ := hΦ.2 a
    exact ⟨x, ha.symm⟩
  have hker : π.ker = D.range := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₂ _ hT (Φ x) hx
      obtain ⟨b', rfl⟩ := hΦ.2 b
      refine ⟨b', hΦ.1 ?_⟩
      rw [hb]
      exact DFunLike.congr_fun hD b'
    · rintro ⟨b, rfl⟩
      show Φ (D b) ≫ _ = 0
      rw [show Φ (D b) = Φ b ≫ _ from DFunLike.congr_fun hD b, Category.assoc,
        cofiber_comp, Limits.comp_zero]
  let L := Localization.Away r
  let K : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, k j
  have hK : ∀ n, n ≤ K n := fun n => by
    calc n = ∑ _j ∈ Finset.range n, 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one]
      _ ≤ K n := Finset.sum_le_sum fun j _ => hk j
  let ψ : ∀ i, (P ⟶ X i) →+ L := fun i =>
    (AddMonoidHom.mulRight (IsLocalization.Away.invSelf r ^ K i)).comp
      ((algebraMap ℤ L).toAddMonoidHom.comp (v i).toAddMonoidHom)
  have hψa : ∀ i g, ψ i g = algebraMap ℤ L (v i g) * IsLocalization.Away.invSelf r ^ K i :=
    fun _ _ => rfl
  let φ : (Π₀ i, (P ⟶ X i)) →+ L := DFinsupp.sumAddHom ψ
  have hψ : ∀ i g, ψ (i + 1) (g ≫ f i) = ψ i g := by
    intro i g
    rw [hψa, hψa, hv, map_mul, map_pow, show K (i + 1) = K i + k i from Finset.sum_range_succ _ _,
      pow_add, show algebraMap ℤ L r ^ k i * algebraMap ℤ L (v i g) *
          (IsLocalization.Away.invSelf r ^ K i * IsLocalization.Away.invSelf r ^ k i) =
        algebraMap ℤ L (v i g) * IsLocalization.Away.invSelf r ^ K i *
          (algebraMap ℤ L r * IsLocalization.Away.invSelf r) ^ k i by ring,
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  have hφD : φ.comp D = 0 := by
    refine DFinsupp.addHom_ext fun i g => ?_
    simp [φ, hDs, hψ]
  have hψ0 : ∀ i g, ψ i g = 0 → g = 0 := by
    intro i g h
    have h1 := congrArg (· * algebraMap ℤ L r ^ K i) h
    simp only [zero_mul] at h1
    rw [hψa, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf r),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one] at h1
    have hinj : Function.Injective (algebraMap ℤ L) :=
      IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
    exact (v i).injective (by rw [map_zero]; exact hinj (by rw [h1, map_zero]))
  have hpush : ∀ i (g : P ⟶ X i) M, i ≤ M →
      ∃ h : P ⟶ X M, DFinsupp.single i g - DFinsupp.single M h ∈ D.range := by
    intro i g M hM
    induction M, hM using Nat.le_induction with
    | base => exact ⟨g, by rw [sub_self]; exact zero_mem _⟩
    | succ M hM ih =>
      obtain ⟨h, hh⟩ := ih
      refine ⟨h ≫ f M, ?_⟩
      have : DFinsupp.single i g - DFinsupp.single (β := fun j => P ⟶ X j) (M + 1) (h ≫ f M) =
          (DFinsupp.single i g - DFinsupp.single M h) + D (DFinsupp.single M h) := by
        rw [hDs]; abel
      rw [this]
      exact add_mem hh ⟨_, rfl⟩
  have hrep : ∀ x : Π₀ j, (P ⟶ X j), ∃ M, ∃ h : P ⟶ X M, x - DFinsupp.single M h ∈ D.range := by
    intro x
    induction x using DFinsupp.induction with
    | h0 => exact ⟨0, 0, by simp⟩
    | ha i g x _ _ ih =>
      obtain ⟨M, h, hh⟩ := ih
      obtain ⟨h₁, hh₁⟩ := hpush i g (i + M) (Nat.le_add_right _ _)
      obtain ⟨h₂, hh₂⟩ := hpush M h (i + M) (Nat.le_add_left _ _)
      refine ⟨i + M, h₁ + h₂, ?_⟩
      have : DFinsupp.single i g + x - DFinsupp.single (i + M) (h₁ + h₂) =
          (DFinsupp.single i g - DFinsupp.single (i + M) h₁) + (x - DFinsupp.single M h) +
            (DFinsupp.single M h - DFinsupp.single (i + M) h₂) := by
        rw [DFinsupp.single_add]; abel
      rw [this]
      exact add_mem (add_mem hh₁ hh) hh₂
  have hker' : φ.ker = D.range := by
    ext x
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro hx
      obtain ⟨M, h, hh⟩ := hrep x
      have h1 : φ (x - DFinsupp.single M h) = 0 := by
        obtain ⟨b, hb⟩ := hh
        rw [← hb]
        exact DFunLike.congr_fun hφD b
      rw [map_sub, hx, zero_sub, neg_eq_zero, DFinsupp.sumAddHom_single] at h1
      rw [hψ0 M h h1, DFinsupp.single_zero, sub_zero] at hh
      exact hh
    · rintro ⟨b, rfl⟩
      exact DFunLike.congr_fun hφD b
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r z
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hK n)
    refine ⟨DFinsupp.single n ((v n).symm (a * r ^ m)), ?_⟩
    rw [DFinsupp.sumAddHom_single, hψa, AddEquiv.apply_symm_apply, hm, map_mul, map_pow, ← ha,
      pow_add, show z * algebraMap ℤ L r ^ n * algebraMap ℤ L r ^ m *
          (IsLocalization.Away.invSelf r ^ n * IsLocalization.Away.invSelf r ^ m) =
        z * (algebraMap ℤ L r * IsLocalization.Away.invSelf r) ^ n *
          (algebraMap ℤ L r * IsLocalization.Away.invSelf r) ^ m by ring,
      IsLocalization.Away.mul_invSelf, one_pow, one_pow, mul_one, mul_one]
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (hker.trans hker'.symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ))⟩

open Classical in
/-- If `P` is compact for `ℕ`-coproducts and `[P, Xᵢ] ≅ ℤ` turns `fᵢ` into multiplication by
`r ≠ 0`, then `[P, Tel(X, f)] ≅ colim(ℤ →r ℤ →r ⋯) = ℤ[1/r]`. -/
theorem nonempty_telescope_hom_addEquiv_away
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproductsOfShape ℕ C] (P : C) (X : ℕ → C)
    (f : ∀ i, X i ⟶ X (i + 1))
    (hc : ∀ Y : ℕ → C, Function.Bijective
      (fun g : Π₀ i, (P ⟶ Y i) => g.sum fun i f => f ≫ Sigma.ι Y i))
    (r : ℤ) (hr : r ≠ 0) (v : ∀ i, (P ⟶ X i) ≃+ ℤ)
    (hv : ∀ i g, v (i + 1) (g ≫ f i) = r * v i g) :
    Nonempty ((P ⟶ telescope X f) ≃+ Localization.Away r) :=
  nonempty_telescope_hom_addEquiv_away_pow P X f hc r hr v (fun _ => 1) (fun _ => le_rfl)
    fun i g => by rw [pow_one]; exact hv i g

open Classical in
/-- Test (EKMM V.1.12, `π_0(S[p⁻¹]) = ℤ[1/p]`, abstract form): if `End(R) ≅ ℤ` and `S⁰_R`
is compact for `ℕ`-coproducts, then `π_0(R[p⁻¹]) ≅ ℤ[1/p]` for a prime `p`. -/
theorem telescopeLocalization_unit_piZero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] [MonoidalPreadditive C]
    [HasCoproductsOfShape ℕ C] (hR : End (𝟙_ C) ≃+* ℤ)
    (hc : ∀ Y : ℕ → C, Function.Bijective
      (fun g : Π₀ i, (unitSphere C 0 ⟶ Y i) => g.sum fun i f => f ≫ Sigma.ι Y i))
    (p : ℕ) [Fact p.Prime] :
    Nonempty ((unitSphere C 0 ⟶ telescopeLocalization
      (fun _ => ⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ hR.symm p⟩) (𝟙_ C)) ≃+
      Localization.Away (p : ℤ)) := by
  have hd : ∀ i, localizationDegree (fun _ => (⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫
      hR.symm p⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [localizationDegree, ih, sub_zero]
  let z := (shiftFunctorZero C ℤ).app (𝟙_ C)
  let e : ∀ i, sphereSuspension (localizationDegree (fun _ =>
      (⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ hR.symm p⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) i)
        (𝟙_ C) ≅ 𝟙_ C := fun i => ρ_ _ ≪≫ (shiftFunctorZero' C _ (hd i)).app (𝟙_ C)
  have key : ∀ i, (e i).inv ≫ (localizationStageMap (fun _ =>
      (⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ hR.symm p⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) i ▷
        𝟙_ C) ≫ (e (i + 1)).hom = hR.symm p := by
    intro i
    simp only [e, Iso.trans_inv, Iso.trans_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc, localizationStageMap,
      Functor.map_comp, Category.assoc, Category.assoc]
    have n1 := (shiftFunctorZero' C _ (hd (i + 1))).hom.naturality (hR.symm p)
    have n2 := (shiftFunctorZero' C _ (hd (i + 1))).hom.naturality
      ((shiftFunctorZero C ℤ).hom.app (𝟙_ C))
    simp only [Functor.id_map, Functor.id_obj] at n1 n2
    rw [n1, reassoc_of% n2]
    dsimp only
    rw [reassoc_of% (shiftFunctorAdd'_zero_coherence (𝟙_ C) _ _ _ (hd i) (hd (i + 1)))]
  let v : ∀ i, (unitSphere C 0 ⟶ sphereSuspension (localizationDegree (fun _ =>
      (⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ hR.symm p⟩ : Σ n, unitSphere C n ⟶ 𝟙_ C)) i)
        (𝟙_ C)) ≃+ ℤ := fun i =>
    AddEquiv.trans (N := End (𝟙_ C))
      { toFun := fun g => z.inv ≫ g ≫ (e i).hom
        invFun := fun g => z.hom ≫ g ≫ (e i).inv
        left_inv := fun g => by simp
        right_inv := fun g => by simp
        map_add' := fun a b => by simp } hR.toAddEquiv
  have hvi : ∀ i g, v i g = hR (z.inv ≫ g ≫ (e i).hom) := fun _ _ => rfl
  refine nonempty_telescope_hom_addEquiv_away (unitSphere C 0) _ _ hc (p : ℤ)
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero) v fun i g => ?_
  rw [hvi, hvi]
  rw [Category.assoc, ← (e i).hom_inv_id_assoc (_ ≫ (e (i + 1)).hom), key]
  have hm : z.inv ≫ g ≫ (e i).hom ≫ hR.symm (p : ℤ) =
      @HMul.hMul (End (𝟙_ C)) (End (𝟙_ C)) (End (𝟙_ C)) _ (hR.symm (p : ℤ))
        (z.inv ≫ g ≫ (e i).hom) := by
    rw [End.mul_def]
    simp only [Category.assoc]
  rw [hm, map_mul, RingEquiv.apply_symm_apply]

/-- The product `x·y` of units of `π_*(R)` is a unit. -/
theorem homotopyMul_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {a b : ℤ} (x : unitSphere C a ⟶ 𝟙_ C) (y : unitSphere C b ⟶ 𝟙_ C)
    [IsIso x] [IsIso y] : IsIso (homotopyMul x y) := by
  unfold homotopyMul
  infer_instance

/-- If every `xᵢ` is a unit, so is every term of the cofinal sequence `localizationSeq X`. -/
theorem localizationSeq_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (hX : ∀ i, IsIso (X i).2)
    (i : ℕ) : IsIso (localizationSeq X i).2 := by
  have hP : ∀ k, IsIso (homotopyPrefixProd X k).2 := fun k => by
    induction k with
    | zero => exact (inferInstance : IsIso ((shiftFunctorZero C ℤ).hom.app (𝟙_ C)))
    | succ k ih => have := hX k; exact homotopyMul_isIso _ _
  induction i with
  | zero => exact hX 0
  | succ i ih => have := hP (i + 2); exact homotopyMul_isIso _ _

/-- Degenerate case of `M[X⁻¹]` (`S[1⁻¹] = S`): if every `xᵢ ∈ X` is a unit of `π_*(R)`, then
`λ : M → M[X⁻¹]` is an isomorphism. -/
theorem homotopyLocalizationMap_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]
    (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (hX : ∀ i, IsIso (X i).2) (M : C) :
    IsIso (homotopyLocalizationMap X M) :=
  telescopeLocalizationMap_isIso _ (localizationSeq_isIso X hX) M

/-- Degenerate case of `M[X⁻¹]`: inverting `0` kills everything, so if `x₁ = 0` then
`λ : M → M[X⁻¹]` is zero. -/
theorem homotopyLocalizationMap_eq_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproductsOfShape ℕ C]
    (X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C) (M : C) (h : (X 0).2 = 0) :
    homotopyLocalizationMap X M = 0 :=
  telescopeLocalizationMap_eq_zero _ M h

/-- Coherence: for `a = b = 0`, `homotopyMul` reads in `End(R)` as the composite `y ≫ x`. -/
theorem homotopyMul_zero_coherence
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {a b : ℤ} (ha : a = 0) (hb : b = 0)
    (hab : a + b = 0) (x : unitSphere C a ⟶ 𝟙_ C) (y : unitSphere C b ⟶ 𝟙_ C) :
    (shiftFunctorZero' C (a + b) hab).inv.app (𝟙_ C) ≫ homotopyMul x y =
      ((shiftFunctorZero' C b hb).inv.app (𝟙_ C) ≫ y) ≫
        (shiftFunctorZero' C a ha).inv.app (𝟙_ C) ≫ x := by
  subst ha hb
  have := (shiftFunctorZero C ℤ).inv.naturality ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ y)
  simp only [Functor.id_map, Functor.id_obj, Functor.map_comp] at this
  simp only [Functor.id_obj, Int.reduceAdd, shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
    homotopyMul, Functor.comp_obj, shiftFunctorAdd'_zero_add_hom_app, Category.assoc,
    reassoc_of% this]

/-- Coherence: in degrees `0`, the stage map `1⟦d⟧ ≅ 1⟦n⟧⟦d'⟧ → 1⟦d'⟧` of `x` reads in
`End(R)` as `x`. -/
theorem stageMap_zero_coherence
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] {n d d' : ℤ} (h : n + d' = d) (hn : n = 0)
    (hd : d = 0) (hd' : d' = 0) (x : unitSphere C n ⟶ 𝟙_ C) :
    (ρ_ _ ≪≫ (shiftFunctorZero' C d hd).app (𝟙_ C)).inv ≫
      (((shiftFunctorAdd' C n d' d h).hom.app (𝟙_ C) ≫ x⟦d'⟧') ▷ 𝟙_ C) ≫
        (ρ_ _ ≪≫ (shiftFunctorZero' C d' hd').app (𝟙_ C)).hom =
      (shiftFunctorZero' C n hn).inv.app (𝟙_ C) ≫ x := by
  subst hn hd'
  subst hd
  simp only [Functor.id_obj, shiftFunctorZero', eqToIso_refl, Iso.refl_trans, Iso.trans_inv,
    Iso.app_inv, Functor.comp_obj, shiftFunctorAdd'_zero_add_hom_app, whiskerRight_id,
    Category.assoc, Iso.trans_hom, Iso.app_hom, Iso.inv_hom_id_assoc, NatTrans.naturality,
    Functor.id_map, NatTrans.naturality_assoc, Iso.hom_inv_id_app_assoc]

open Classical in
/-- Test (EKMM V.1.12, `π_0(S[p⁻¹]) = ℤ[1/p]`, abstract form) for `M[X⁻¹]` itself: if
`End(R) ≅ ℤ` and `S⁰_R` is compact for `ℕ`-coproducts, then `π_0(R[X⁻¹]) ≅ ℤ[1/p]` for
`X = (p, p, …)`, `p` prime. The stage maps of `localizationSeq X` act on `π_0` by `p ^ kᵢ`. -/
theorem homotopyLocalization_unit_piZero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] [MonoidalPreadditive C]
    [HasCoproductsOfShape ℕ C] (hR : End (𝟙_ C) ≃+* ℤ)
    (hc : ∀ Y : ℕ → C, Function.Bijective
      (fun g : Π₀ i, (unitSphere C 0 ⟶ Y i) => g.sum fun i f => f ≫ Sigma.ι Y i))
    (p : ℕ) [Fact p.Prime] :
    Nonempty ((unitSphere C 0 ⟶ homotopyLocalization
      (fun _ => ⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ hR.symm p⟩) (𝟙_ C)) ≃+
      Localization.Away (p : ℤ)) := by
  set X : ℕ → Σ n, unitSphere C n ⟶ 𝟙_ C :=
    fun _ => ⟨0, (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ hR.symm p⟩ with hXdef
  let ε : ∀ s : Σ n, unitSphere C n ⟶ 𝟙_ C, s.1 = 0 → End (𝟙_ C) :=
    fun s hs => (shiftFunctorZero' C s.1 hs).inv.app (𝟙_ C) ≫ s.2
  have hεX : ∀ k, hR (ε (X k) rfl) = p := fun k => by
    simp only [Functor.id_obj, map_natCast, shiftFunctorZero', Iso.trans_inv, eqToIso.inv,
      NatTrans.comp_app, eqToHom_app, Category.assoc, eqToHom_naturality_assoc, eqToHom_refl,
      Iso.inv_hom_id_app_assoc, Category.id_comp, X, ε]
  have hεmul : ∀ (s t : Σ n, unitSphere C n ⟶ 𝟙_ C) (hs : s.1 = 0) (ht : t.1 = 0)
      (hst : s.1 + t.1 = 0),
      hR (ε ⟨_, homotopyMul s.2 t.2⟩ hst) = hR (ε s hs) * hR (ε t ht) := fun s t hs ht hst => by
    rw [← map_mul, End.mul_def]
    exact congrArg hR (homotopyMul_zero_coherence hs ht hst s.2 t.2)
  have hP : ∀ k, ∃ h : (homotopyPrefixProd X k).1 = 0,
      hR (ε (homotopyPrefixProd X k) h) = (p : ℤ) ^ k := fun k => by
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp only [ε, homotopyPrefixProd, shiftFunctorZero', eqToIso_refl, Iso.refl_trans,
        Iso.inv_hom_id_app, ← End.one_def, map_one, pow_zero]
    | succ k ih =>
      obtain ⟨h, hk⟩ := ih
      have h' : (homotopyPrefixProd X k).1 + (X k).1 = 0 := by rw [h]; rfl
      refine ⟨h', ?_⟩
      show hR (ε ⟨_, homotopyMul (homotopyPrefixProd X k).2 (X k).2⟩ h') = _
      rw [hεmul _ _ h rfl, hk, hεX k, pow_succ]
  have hY : ∀ i, ∃ h : (localizationSeq X i).1 = 0, ∃ k, 1 ≤ k ∧
      hR (ε (localizationSeq X i) h) = (p : ℤ) ^ k := fun i => by
    induction i with
    | zero => exact ⟨rfl, 1, le_rfl, by rw [pow_one]; exact hεX 0⟩
    | succ i ih =>
      obtain ⟨h, k, hk, hkv⟩ := ih
      obtain ⟨hp, hpv⟩ := hP (i + 2)
      have h' : (homotopyPrefixProd X (i + 2)).1 + (localizationSeq X i).1 = 0 := by
        rw [hp, h, add_zero]
      refine ⟨h', i + 2 + k, by omega, ?_⟩
      show hR (ε ⟨_, homotopyMul (homotopyPrefixProd X (i + 2)).2 (localizationSeq X i).2⟩ h') = _
      rw [hεmul _ _ hp h, hpv, hkv, ← pow_add]
  choose hy0 k hk hkv using hY
  have hd : ∀ i, localizationDegree (localizationSeq X) i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [localizationDegree, ih, hy0 i, sub_zero]
  let z := (shiftFunctorZero C ℤ).app (𝟙_ C)
  let e : ∀ i, sphereSuspension (localizationDegree (localizationSeq X) i) (𝟙_ C) ≅ 𝟙_ C :=
    fun i => ρ_ _ ≪≫ (shiftFunctorZero' C _ (hd i)).app (𝟙_ C)
  have key : ∀ i, (e i).inv ≫ (localizationStageMap (localizationSeq X) i ▷ 𝟙_ C) ≫
      (e (i + 1)).hom = ε (localizationSeq X i) (hy0 i) := fun i =>
    stageMap_zero_coherence _ (hy0 i) (hd i) (hd (i + 1)) _
  let v : ∀ i, (unitSphere C 0 ⟶ sphereSuspension (localizationDegree (localizationSeq X) i)
      (𝟙_ C)) ≃+ ℤ := fun i =>
    AddEquiv.trans (N := End (𝟙_ C))
      { toFun := fun g => z.inv ≫ g ≫ (e i).hom
        invFun := fun g => z.hom ≫ g ≫ (e i).inv
        left_inv := fun g => by simp
        right_inv := fun g => by simp
        map_add' := fun a b => by simp } hR.toAddEquiv
  have hvi : ∀ i g, v i g = hR (z.inv ≫ g ≫ (e i).hom) := fun _ _ => rfl
  refine nonempty_telescope_hom_addEquiv_away_pow (unitSphere C 0) _ _ hc (p : ℤ)
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero) v k hk fun i g => ?_
  rw [hvi, hvi]
  rw [Category.assoc, ← (e i).hom_inv_id_assoc (_ ≫ (e (i + 1)).hom), key]
  have hm : z.inv ≫ g ≫ (e i).hom ≫ ε (localizationSeq X i) (hy0 i) =
      @HMul.hMul (End (𝟙_ C)) (End (𝟙_ C)) (End (𝟙_ C)) _ (ε (localizationSeq X i) (hy0 i))
        (z.inv ≫ g ≫ (e i).hom) := by
    rw [End.mul_def]
    simp only [Category.assoc]
  rw [hm, map_mul, hkv]

/-- A canonical product on `A/xA` built from the zero product on `A` is zero. -/
theorem isCanonicalProduct_zero
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] {n : ℤ}
    (x : unitSphere C n ⟶ 𝟙_ C) (A : C) (m : quotientBy x A ⊗ quotientBy x A ⟶ quotientBy x A)
    (h : IsCanonicalProduct x A 0 m) : m = 0 := by
  obtain ⟨φ, e, -, -, -, rfl⟩ := h
  rw [MonoidalPreadditive.tensor_zero, zero_comp, Limits.comp_zero, Limits.comp_zero]

/-- Non-instance: `A/xA` has no canonical product unless `R/x` has a product with unit `p`. -/
theorem isCanonicalProduct_unital
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] {n : ℤ}
    (x : unitSphere C n ⟶ 𝟙_ C) (A : C) (μ : A ⊗ A ⟶ A)
    (m : quotientBy x A ⊗ quotientBy x A ⟶ quotientBy x A) (h : IsCanonicalProduct x A μ m) :
    ∃ φ : quotientBy x (𝟙_ C) ⊗ quotientBy x (𝟙_ C) ⟶ quotientBy x (𝟙_ C),
      quotientByMap x (𝟙_ C) ▷ _ ≫ φ = (λ_ _).hom ∧
        _ ◁ quotientByMap x (𝟙_ C) ≫ φ = (ρ_ _).hom := by
  obtain ⟨φ, -, h1, h2, -⟩ := h
  exact ⟨φ, h1, h2⟩

/-- Characterisation (EKMM V.3): for a canonical product, `p : A → A/xA` is multiplicative,
`(p ∧ p) ≫ m = μ ≫ p`. -/
theorem isCanonicalProduct_mul
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] {n : ℤ}
    (x : unitSphere C n ⟶ 𝟙_ C) (A : C) (μ : A ⊗ A ⟶ A)
    (m : quotientBy x A ⊗ quotientBy x A ⟶ quotientBy x A) (h : IsCanonicalProduct x A μ m) :
    (quotientByMap x A ⊗ₘ quotientByMap x A) ≫ m = μ ≫ quotientByMap x A := by
  obtain ⟨φ, e, hl, -, he, rfl⟩ := h
  set p := quotientByMap x (𝟙_ C)
  have key1 : (quotientByMap x A ⊗ₘ quotientByMap x A) ≫ (e.hom ⊗ₘ e.hom) =
      ((λ_ A).inv ⊗ₘ (λ_ A).inv) ≫ ((p ▷ A) ⊗ₘ (p ▷ A)) := by
    rw [tensorHom_comp_tensorHom, he, tensorHom_comp_tensorHom]
  have key2 : ((p ▷ A) ⊗ₘ (p ▷ A)) ≫ tensorμ _ _ _ _ =
      tensorμ _ _ _ _ ≫ ((p ⊗ₘ p) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 A)) := by
    rw [← tensorHom_id, tensorμ_natural]
  have key3 : (p ⊗ₘ p) ≫ φ = (λ_ (𝟙_ C)).hom ≫ p := by
    rw [tensorHom_def', Category.assoc, hl, leftUnitor_naturality]
  have key4 : ((λ_ (𝟙_ C)).hom ≫ p) ⊗ₘ μ =
      ((λ_ (𝟙_ C)).hom ▷ (A ⊗ A)) ≫ (λ_ _).hom ≫ μ ≫ (λ_ A).inv ≫ (p ▷ A) := by
    rw [← Category.comp_id μ, ← tensorHom_comp_tensorHom, tensorHom_id, tensorHom_def,
      id_whiskerLeft]
    simp only [whiskerRight_tensor, leftUnitor_whiskerRight, comp_whiskerRight, Category.assoc,
      pentagon_inv_hom_hom_hom_inv_assoc, id_whiskerLeft, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have he' : (λ_ A).inv ≫ (p ▷ A) ≫ e.inv = quotientByMap x A := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% key1, reassoc_of% key2, tensorHom_comp_tensorHom_assoc, key3, id_tensorHom_id,
    Category.id_comp, key4]
  simp only [Category.assoc, he']
  rw [← leftUnitor_monoidal_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp]

end CategoryTheory.Pretriangulated.Sanity
