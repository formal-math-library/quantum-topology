import Canon.FieldTheory.BVBFV.RegularFunctional
import Canon.Lemmas.FieldTheory.BVBFV.DiscFunctional
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.SingleField
import Canon.Lemmas.FieldTheory.BVBFV.State.Regular
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate

/-!
# Tests for regular functionals

On the interval the integral over the powers of the boundary is the signed sum over all tuples of
ends, equal ones included, and the fields go to their own entries.  A complex multiple of the value
of a field at an end is regular, as are sums and products of regular functionals; the product of
the values at the two ends is not zero.  A function that is not linear is not regular.  On the
disc the value of a field at a point of the circle is not regular, nor is the integral against a
kernel that is continuous and not smooth.
-/

noncomputable section

namespace BVBFV.RegularFunctionalSanity

open scoped Manifold ContDiff Topology
open Module Manifold IntervalModel DiscModel

set_option maxSynthPendingDepth 3

local instance : Unique (EuclideanSpace ℝ (Fin 0)) :=
  ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩

local instance : Fintype Ends :=
  inferInstanceAs (Fintype (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))

/-- The interval with both ends in the `B`-representation. -/
abbrev ends : PolarisedManifold 0 :=
  interval (∅ : Set Ends)

local instance : Fintype ends.N :=
  inferInstanceAs (Fintype Ends)

/-- No residual fields. -/
abbrev noFields : ℤ → Type := fun _ => Fin 0 → ℝ

/-- The kind of the functions on the part in the `A`-representation. -/
abbrev aKind {n : ℕ} (P : PolarisedManifold n) (q : ℕ) : (boundaryFields P).Index := Sum.inl q

/-- The kind of the functions on the part in the `B`-representation. -/
abbrev bKind {n : ℕ} (P : PolarisedManifold n) (q : ℕ) : (boundaryFields P).Index := Sum.inr q

/-- The left end. -/
def left : ends.N := (Sum.inl 0 : Ends)

/-- The right end. -/
def right : ends.N := (Sum.inr 0 : Ends)

theorem left_ne_right : left ≠ right := Sum.inl_ne_inr

theorem right_ne_left : right ≠ left := Sum.inr_ne_inl

theorem sum_ends {A : Type*} [AddCommMonoid A] (g : ends.N → A) : ∑ y, g y = g left + g right := by
  exact (Fintype.sum_sum_type
    (α₁ := EuclideanSpace ℝ (Fin 0)) (α₂ := EuclideanSpace ℝ (Fin 0)) g).trans
    (congrArg₂ (· + ·) (Fintype.sum_unique _) (Fintype.sum_unique _))

theorem sign_right : pointSign ends.boundaryOrientation right = 1 :=
  pointSign_right _ 0

theorem sign_left : pointSign ends.boundaryOrientation left = -1 :=
  pointSign_left _ 0

/-! ### The integral over the powers of the boundary -/

/-- One entry: the value at the positive end less that at the negative one. -/
theorem boundaryPowerIntegral_interval_one
    (F : (Fin 0 → ends.M) → (Fin 1 → ends.N) →
      (Fin (0 * (0 + 1) + 1 * 0) → ConfigurationVector 0 0 1) → ℂ) :
    boundaryPowerIntegral ends F =
      F Fin.elim0 (fun _ => right) 0 - F Fin.elim0 (fun _ => left) 0 := by
  refine (finsum_setIntegral_powers_of_dim_zero _ _ F).trans ?_
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) ends.N).symm, sum_ends]
  have hu : ∀ y, (Equiv.funUnique (Fin 1) ends.N).symm y = fun _ => y := fun y =>
    (Equiv.symm_apply_eq _).2 rfl
  simp only [hu, Finset.univ_unique,
    Finset.prod_singleton, sign_right, sign_left]
  push_cast
  ring

/-- The indicator of one tuple of ends. -/
def atTuple {m : ℕ} (y₀ y : Fin m → ends.N) : ℝ :=
  open Classical in if y = y₀ then 1 else 0

theorem atTuple_self {m : ℕ} (y₀ : Fin m → ends.N) : atTuple y₀ y₀ = 1 := by simp [atTuple]

theorem atTuple_of_ne {m : ℕ} {y₀ y : Fin m → ends.N} (h : y ≠ y₀) : atTuple y₀ y = 0 := by
  simp [atTuple, h]

/-- Tuples with equal entries are counted. -/
theorem boundaryPowerIntegral_equal_entries :
    (boundaryPowerIntegral ends fun _ y _ => ((atTuple ![right, right] y : ℝ) : ℂ)) = 1 := by
  refine (finsum_setIntegral_powers_of_dim_zero _ _ _).trans ?_
  rw [Finset.sum_eq_single (![right, right] : Fin 2 → ends.N)]
  · simp [atTuple_self, Fin.prod_univ_two, sign_right]
  · intro e _ he
    simp [atTuple_of_ne he]
  · simp

/-- A constant as a form of degree zero on the vectors of a power of the boundary. -/
def constKernel {n : ℕ} {m : ℕ} (c : ℝ) : PowerVector n m [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n m) (Fin 0) c

/-- Every kernel on the powers of a boundary of dimension zero is smooth. -/
theorem isSmoothKernel_of_dim_zero {P : PolarisedManifold 0} {m q : ℕ}
    (γ : (Fin m → P.N) → PowerVector 0 m [⋀^Fin q]→L[ℝ] ℝ) : IsSmoothKernel γ :=
  fun _ => contDiffOn_const.congr fun u _ => by rw [Subsingleton.elim u 0]

/-- A field that is one at one end and zero at the other. -/
def endUnit (y₀ : ends.N) : (boundaryFields ends).space (bKind ends 0) :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
      (open Classical in if y = y₀ then 1 else 0),
    fun _ => contDiffOn_const.congr fun u _ => congrArg _ (Subsingleton.elim u 0),
    fun y hy => absurd (Set.notMem_empty y) hy⟩

theorem endUnit_self (y₀ : ends.N) : (endUnit y₀).1 y₀ ![] = 1 := by simp [endUnit]

theorem endUnit_of_ne {y₀ y : ends.N} (h : y ≠ y₀) : (endUnit y₀).1 y ![] = 0 := by
  simp [endUnit, h]

/-- A form of degree zero pulled back keeps its value. -/
theorem compScalar {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b : E [⋀^Fin 0]→L[ℝ] ℝ) (L : F →L[ℝ] E) :
    b.compContinuousLinearMap L ![] = b ![] :=
  congrArg b (Subsingleton.elim _ _)

/-- The kernel at the ends `(right, left)` pairs the first field at the right end with the second
at the left one, which is negative. -/
theorem boundaryPowerIntegral_two_fields :
    (boundaryPowerIntegral ends fun _ y w =>
      ((wedgeValue (⟨0, constKernel (atTuple ![right, left] y)⟩ ::
          List.ofFn (fieldAt (fun _ : Fin 2 => bKind ends 0)
            ![endUnit right, endUnit left] y)) fun a => (w a).2 : ℝ) : ℂ)) = -1 := by
  refine (finsum_setIntegral_powers_of_dim_zero _ _ _).trans ?_
  rw [Finset.sum_eq_single (![right, left] : Fin 2 → ends.N)]
  · simp only [List.ofFn_succ, List.ofFn_zero, fieldAt]
    rw [wedgeValue_cons_scalar, wedgeValue_cons_scalar, wedgeValue_cons_scalar]
    simp [constKernel, atTuple_self, Fin.prod_univ_two, sign_right, sign_left, wedgeValue_nil]
    erw [compScalar, compScalar, endUnit_self, endUnit_self]
    norm_num
  · intro e _ he
    simp [wedgeValue_cons_scalar, constKernel, atTuple_of_ne he]
  · simp

/-! ### Regular functionals -/

variable {n : ℕ} {P : PolarisedManifold n}
  {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- A functional of one field with a smooth kernel is regular. -/
theorem isRegular_singleField (j : (boundaryFields P).Index)
    (φ : (boundaryFields P).space j →ₗ[ℝ] ℂ)
    (h : ∃ (q : ℕ) (γ γ' : (Fin 1 → P.N) → PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ),
      IsSmoothKernel γ ∧ IsSmoothKernel γ' ∧ ∀ β : Fin 1 → (boundaryFields P).space j,
        φ (β 0) = boundaryPowerIntegral P fun _ y w =>
          (wedgeValue (⟨q, γ y⟩ :: List.ofFn (fieldAt (fun _ => j) β y)) fun a => (w a).2 : ℂ) +
            Complex.I * (wedgeValue (⟨q, γ' y⟩ :: List.ofFn (fieldAt (fun _ => j) β y))
              fun a => (w a).2 : ℂ)) :
    IsRegular (singleField V j φ) := by
  refine ⟨singleField_mem φ, fun r m i => ?_⟩
  by_cases hc : r ≠ [] ∨ m ≠ 1 ∨ ∃ k, i k ≠ j
  · refine ⟨0, 0, 0, isSmoothKernel_zero, isSmoothKernel_zero, fun β => ?_⟩
    rw [singleField_fields φ r m i β hc, boundaryPowerIntegral_eq_kernelValue i isSmoothKernel_zero
      isSmoothKernel_zero, kernelValue_zero]
    simp
  · push Not at hc
    obtain ⟨rfl, rfl, hi⟩ := hc
    obtain rfl : i = fun _ => j := funext hi
    obtain ⟨q, γ, γ', hγ, hγ', hv⟩ := h
    exact ⟨q, γ, γ', hγ, hγ', fun β => (singleField_self (V := V) φ (β 0)).trans (hv β)⟩

/-- The value of a boundary field at a point. -/
def valueAt (P : PolarisedManifold n) (y : P.N) :
    (boundaryFields P).space (bKind P 0) →ₗ[ℝ] ℂ where
  toFun β := ((β.1 y ![] : ℝ) : ℂ)
  map_add' _ _ := Complex.ofReal_add _ _
  map_smul' _ _ := Complex.ofReal_mul _ _

/-- A complex multiple of the value of a field at an end of the interval is regular. -/
theorem isRegular_endValue (c : ℂ) (y₀ : ends.N) :
    IsRegular (singleField noFields (bKind ends 0) (c • valueAt ends y₀)) := by
  refine isRegular_singleField _ _ ⟨0,
    fun y => constKernel (pointSign ends.boundaryOrientation y₀ * c.re * atTuple (fun _ => y₀) y),
    fun y => constKernel (pointSign ends.boundaryOrientation y₀ * c.im * atTuple (fun _ => y₀) y),
    isSmoothKernel_of_dim_zero _, isSmoothKernel_of_dim_zero _, fun β => ?_⟩
  refine Eq.trans ?_ (finsum_setIntegral_powers_of_dim_zero _ _ _).symm
  rw [Finset.sum_eq_single (fun _ => y₀ : Fin 1 → ends.N)]
  · simp only [List.ofFn_succ, List.ofFn_zero, fieldAt]
    simp only [wedgeValue_cons_scalar]
    simp [constKernel, atTuple_self, wedgeValue_nil]
    erw [compScalar]
    show c * ((β 0).1 y₀ ![] : ℂ) = _
    rcases eq_or_ne y₀ right with rfl | h
    · rw [sign_right]
      push_cast
      conv_lhs => rw [← Complex.re_add_im c]
      ring_nf
      rfl
    · obtain rfl : y₀ = left := by
        rcases y₀ with z | z
        · exact congrArg Sum.inl (Subsingleton.elim z 0)
        · exact absurd (congrArg Sum.inr (Subsingleton.elim z 0)) h
      rw [sign_left]
      push_cast
      conv_lhs => rw [← Complex.re_add_im c]
      ring_nf
      rfl
  · intro e _ he
    simp [wedgeValue_cons_scalar, constKernel, atTuple_of_ne he]
  · simp

/-- A sum of regular functionals is regular. -/
theorem isRegular_add {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsRegular f) (hg : IsRegular g) : IsRegular (f + g) :=
  (isRegular_iff _).2 ⟨Submodule.add_mem _ hf.1 hg.1,
    ((isRegular_iff _).1 hf).2.add ((isRegular_iff _).1 hg).2⟩

/-- The product of the values of the fields at the two ends is regular and does not vanish. -/
theorem isRegular_endProduct :
    IsRegular (mul (singleField noFields (bKind ends 0) (valueAt ends right))
      (singleField noFields (bKind ends 0) (valueAt ends left))) ∧
    mul (singleField noFields (bKind ends 0) (valueAt ends right))
      (singleField noFields (bKind ends 0) (valueAt ends left))
      [⟨Sum.inr (Sum.inr 0), endUnit right⟩, ⟨Sum.inr (Sum.inr 0), endUnit left⟩] ≠ 0 := by
  refine ⟨IsRegular.mul (V := noFields) ?_ ?_, ?_⟩
  · simpa using isRegular_endValue 1 right
  · simpa using isRegular_endValue 1 left
  · have e : ∀ y z : ends.N, singleField noFields (bKind ends 0) (valueAt ends y)
        [⟨Sum.inr (bKind ends 0), endUnit z⟩] = (((endUnit z).1 y ![] : ℝ) : ℂ) :=
      fun _ _ => singleField_self _ _
    simp [mul, splits, singleField_of_length, e, endUnit_self, endUnit_of_ne, left_ne_right,
      right_ne_left, GradedSpace.listDegree]

/-- The indicator of the lists without boundary field, which is not linear. -/
def residualOnly : List ((GradedSpace.ofDegrees noFields).prod (boundaryFields ends)).Point → ℂ :=
  fun l => if ∀ x ∈ l, x.1.isLeft then 1 else 0

/-- A function that is not linear in its entries is not regular. -/
theorem not_isRegular_residualOnly : ¬ IsRegular residualOnly := by
  intro h
  have h1 := h.1.1 [] [] (Sum.inl ⟨0⟩) (0 : noFields 0) (0 : noFields 0)
  simp [residualOnly] at h1
  exact Bool.false_ne_true h1

/-! ### The disc -/

/-- The absolute value of the imaginary part as a kernel on one entry. -/
def absKernel (y : Fin 1 → disc.N) : PowerVector 1 1 [⋀^Fin 0]→L[ℝ] ℝ :=
  constKernel (absHeight (y 0))

/-- A kernel on one entry as a form on the boundary. -/
def kernelForm {q : ℕ} (γ : (Fin 1 → P.N) → PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ) (x : P.N) :
    TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ :=
  (γ fun _ => x).compContinuousLinearMap (oneEntry n)

/-- The form of a smooth kernel on one entry is smooth. -/
theorem isSmoothForm_kernelForm {q : ℕ}
    {γ : (Fin 1 → P.N) → PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    IsSmoothForm (𝓡 n) (kernelForm γ) := by
  intro c
  have hin : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin n) => oneEntry n z :=
    (oneEntry n).contDiff
  refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (oneEntry n)).contDiff.comp_contDiffOn
    ((hγ fun _ => c).comp hin.contDiffOn fun z hz v => hz)).congr fun z _ => ?_
  ext v
  simp only [Manifold.formInChartB, kernelForm]
  refine congrArg (γ _) (funext fun i => funext fun j => ?_)
  rfl

/-- The kernel of degree zero that is the absolute value of the imaginary part is not smooth. -/
theorem not_isSmoothKernel_absKernel : ¬ IsSmoothKernel (P := disc) absKernel := by
  intro h
  refine not_contMDiff_absHeight
    ((isSmoothForm_constOfIsEmpty_iff (I := 𝓡 1) (M := disc.N) absHeight).1 ?_)
  convert isSmoothForm_kernelForm h using 1
  funext x
  ext v
  simp [kernelForm, absKernel, constKernel]
  rfl

/-- A form of degree zero multiplies from the right. -/
theorem wedgeAt_scalar_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
    (a : E [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin 0]→L[ℝ] ℝ) : wedgeAt a b = b ![] • a := by
  ext v
  rw [WedgeAlgebra.wedgeAt_apply]
  have h1 : (fun u : Fin (p + 0) → E => a (u ∘ Fin.castAdd 0) * b (u ∘ Fin.natAdd p)) =
      ⇑(b ![] • a) := by
    funext u
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm,
      show u ∘ Fin.natAdd p = ![] from Subsingleton.elim _ _]
    rfl
  rw [h1, WedgeAlgebra.altSum_map]
  simp [Nat.factorial_ne_zero]

/-- A form of degree zero multiplies from the left. -/
theorem wedgeAt_scalar_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E [⋀^Fin 0]→L[ℝ] ℝ) (b : E [⋀^Fin 1]→L[ℝ] ℝ) : wedgeAt a b = a ![] • b := by
  ext v
  exact LocalCohomology.wedgeAt_degree_zero a b v

/-- A regular functional gives on one field the integrals against two smooth forms. -/
theorem exists_forms_of_isRegular {p d : ℕ} {Q : PolarisedManifold (p + d)}
    {f : List ((GradedSpace.ofDegrees noFields).prod (boundaryFields Q)).Point → ℂ}
    (hf : IsRegular f) :
    ∃ θ θ' : (x : Q.N) → TangentSpace (𝓡 (p + d)) x [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (p + d)) θ ∧ IsSmoothForm (𝓡 (p + d)) θ' ∧
      ∀ a : formsOn Q Q.aPart d, f [⟨Sum.inr (Sum.inl d), a⟩] =
        ((integral (𝓡 (p + d)) Q.boundaryOrientation (wedgeForms θ a.1) : ℝ) : ℂ) +
          Complex.I *
            ((integral (𝓡 (p + d)) Q.boundaryOrientation (wedgeForms θ' a.1) : ℝ) : ℂ) := by
  obtain ⟨q, γ, γ', hγ, hγ', hv⟩ := hf.2 [] 1 fun _ => Sum.inl d
  have hlist : ∀ (a : formsOn Q Q.aPart d) (y : Fin 1 → Q.N),
      List.ofFn (fieldAt (fun _ => (Sum.inl d : (boundaryFields Q).Index)) (fun _ => a) y) =
        [⟨d, (show EuclideanSpace ℝ (Fin (p + d)) [⋀^Fin d]→L[ℝ] ℝ from
          a.1 (y 0)).compContinuousLinearMap (ContinuousLinearMap.proj 0)⟩] := fun a y => by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  have hval : ∀ a : formsOn Q Q.aPart d, f [⟨Sum.inr (Sum.inl d), a⟩] = _ := fun a =>
    hv fun _ => a
  by_cases hq : q = p
  · subst hq
    refine ⟨kernelForm γ, kernelForm γ', isSmoothForm_kernelForm hγ,
      isSmoothForm_kernelForm hγ', fun a => (hval a).trans ?_⟩
    refine finsum_setIntegral_oneBoundaryPoint_complex _ _
      (IsSmoothForm.continuousInCharts _
        (WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_kernelForm hγ) a.2.1))
      (IsSmoothForm.continuousInCharts _
        (WedgeAlgebra.isSmoothForm_wedgeForms (isSmoothForm_kernelForm hγ') a.2.1))
      _ fun x y w => ?_
    rw [hlist, wedgeValue_oneEntry _ _ (by simp), wedgeValue_oneEntry _ _ (by simp)]
    have hy : y = fun _ => y 0 := funext fun k => congrArg y (Subsingleton.elim k 0)
    rw [hy]
    rfl
  · refine ⟨0, 0, isSmoothForm_zero, isSmoothForm_zero, fun a => (hval a).trans ?_⟩
    have hne : q + degreeSum ([⟨d, 0⟩] : List (HomForm (PowerVector (p + d) 1))) ≠
        0 * (p + d + 1) + 1 * (p + d) := by
      simp only [degreeSum]
      omega
    have hz : ∀ (γ₀ : (Fin 1 → Q.N) → PowerVector (p + d) 1 [⋀^Fin q]→L[ℝ] ℝ) (y : Fin 1 → Q.N)
        (w : Fin (0 * (p + d + 1) + 1 * (p + d)) → PowerVector (p + d) 1),
        wedgeValue (⟨q, γ₀ y⟩ :: List.ofFn
          (fieldAt (fun _ => (Sum.inl d : (boundaryFields Q).Index)) (fun _ => a) y)) w = 0 :=
      fun γ₀ y w => by
        rw [hlist]
        exact wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hne) w
    have hw : wedgeForms (0 : (x : Q.N) → TangentSpace (𝓡 (p + d)) x [⋀^Fin p]→L[ℝ] ℝ) a.1 = 0 :=
      funext fun x => by
        show wedgeAt (0 : EuclideanSpace ℝ (Fin (p + d)) [⋀^Fin p]→L[ℝ] ℝ) _ = 0
        rw [← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin (p + d)) [⋀^Fin p]→L[ℝ] ℝ),
          WedgeAlgebra.wedgeAt_smul_left, zero_smul]
    rw [hw, CechDeRham.integral_zero]
    simp only [boundaryPowerIntegral, hz, configurationIntegrand]
    simp

/-- A smooth function times a smooth form is smooth. -/
theorem isSmoothForm_smul {k : ℕ} {s : P.N → ℝ} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    {κ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hκ : IsSmoothForm (𝓡 n) κ) :
    IsSmoothForm (𝓡 n) fun x => s x • κ x := by
  intro c
  have hc : ContDiffOn ℝ ∞ (fun z => s ((extChartAt (𝓡 n) c).symm z))
      (extChartAt (𝓡 n) c).target :=
    contMDiffOn_iff_contDiffOn.1 (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
  refine (hc.smul (hκ c)).congr fun z _ => ?_
  ext u
  rfl

/-- A field on the circle of the disc. -/
def circleField {k : ℕ} (η : (x : disc.N) → TangentSpace (𝓡 1) x [⋀^Fin k]→L[ℝ] ℝ)
    (h : IsSmoothForm (𝓡 1) η) : formsOn disc disc.aPart k :=
  ⟨η, h, fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The integral against the absolute value of the imaginary part is not regular. -/
theorem not_isRegular_absIntegral :
    ¬ IsRegular (singleField noFields (aKind disc 1) absIntegral) := by
  intro hf
  obtain ⟨θ, θ', hθ, -, hv⟩ := exists_forms_of_isRegular (p := 0) (d := 1) (Q := disc) hf
  set g : disc.N → ℝ := fun x => θ x ![]
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g :=
    (isSmoothForm_constOfIsEmpty_iff g).1 (by rwa [← eq_constOfIsEmpty θ])
  have hre : ∀ a : formsOn disc disc.aPart 1,
      integral (𝓡 1) disc.boundaryOrientation (absTimes a) =
        integral (𝓡 1) disc.boundaryOrientation (wedgeForms θ a.1) := fun a => by
    have h : ((integral (𝓡 1) disc.boundaryOrientation (absTimes a) : ℝ) : ℂ) = _ :=
      (singleField_self (V := noFields) (j := aKind disc 1) absIntegral a).symm.trans (hv a)
    simpa using congrArg Complex.re h
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ x : disc.N, 0 < ε * height x → g x = ε * height x := by
    intro ε hε x hx
    set ψ : disc.N → ℝ := fun y : disc.N => expNegInvGlue (ε * height y)
    have hψ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ :=
      expNegInvGlue.contDiff.contMDiff.comp (contMDiff_const.mul contMDiff_height)
    have habs : ∀ y, absHeight y * ψ y = ε * height y * ψ y := fun y : disc.N => by
      rcases le_or_gt (ε * height y) 0 with h | h
      · simp [ψ, expNegInvGlue.zero_of_nonpos h]
      · congr 1
        show |height y| = _
        rcases hε with rfl | rfl
        · rw [one_mul] at h ⊢; exact abs_of_pos h
        · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.1 h)
    set S : disc.N → ℝ := fun y : disc.N => ψ y * (g y - ε * height y)
    have hS : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ S :=
      hψ.mul (hg.sub (contMDiff_const.mul contMDiff_height))
    set Θ : (y : disc.N) → TangentSpace (𝓡 1) y [⋀^Fin 0]→L[ℝ] ℝ := fun y : disc.N =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0) (S y)
    have hzero : Θ = 0 := by
      refine eq_zero_of_forall_integral_wedge_eq_zero disc.boundaryOrientation (p := 1) (q := 0)
        rfl ((isSmoothForm_constOfIsEmpty_iff S).2 hS) fun κ hκ => ?_
      set a := circleField (fun y : disc.N => ψ y • κ y) (isSmoothForm_smul hψ hκ)
      have h1 : absTimes a = fun y : disc.N => (ε * height y * ψ y) • κ y :=
          funext fun y : disc.N => by
        show absHeight y • ψ y • κ y = _
        rw [smul_smul]
        exact congrArg (· • κ y) (habs y)
      have h2 : wedgeForms θ a.1 = fun y : disc.N => (g y * ψ y) • κ y :=
          funext fun y : disc.N => by
        refine (wedgeAt_scalar_left _ _).trans ?_
        show g y • ψ y • κ y = _
        rw [smul_smul]
      have h3 : wedgeForms κ Θ =
          (fun y : disc.N => (g y * ψ y) • κ y) +
            (-1 : ℝ) • fun y : disc.N => (ε * height y * ψ y) • κ y :=
        funext fun y : disc.N => by
          refine (wedgeAt_scalar_right _ _).trans ?_
          show S y • κ y = (g y * ψ y) • κ y + (-1 : ℝ) • (ε * height y * ψ y) • κ y
          rw [smul_smul, ← add_smul]
          congr 1
          simp only [S]
          ring
      have hs1 : IsSmoothForm (𝓡 1) fun y : disc.N => (g y * ψ y) • κ y :=
        isSmoothForm_smul (hg.mul hψ) hκ
      have hs2 : IsSmoothForm (𝓡 1) fun y : disc.N => (ε * height y * ψ y) • κ y :=
        isSmoothForm_smul ((contMDiff_const.mul contMDiff_height).mul hψ) hκ
      rw [h3, CechDeRham.integral_add_smul _ hs1 hs2]
      have h := hre a
      rw [h1, h2] at h
      rw [← h]
      ring
    have hx0 : S x = 0 := congrArg (fun T : TangentSpace (𝓡 1) x [⋀^Fin 0]→L[ℝ] ℝ => T ![])
      (congrFun hzero x)
    rcases mul_eq_zero.1 hx0 with h | h
    · exact absurd h (expNegInvGlue.pos_of_pos hx).ne'
    · exact sub_eq_zero.1 h
  have hoff : ∀ x, height x ≠ 0 → g x = absHeight x := fun x hx => by
    show _ = |height x|
    rcases hx.lt_or_gt with h | h
    · rw [key (-1) (Or.inr rfl) x (by linarith), abs_of_neg h]; ring
    · rw [key 1 (Or.inl rfl) x (by linarith), abs_of_pos h]; ring
  refine not_contMDiff_absHeight ?_
  have hall : g = absHeight := by
    funext x
    by_cases hx : height x = 0
    · have hcurve : Circle.exp 0 = x ∨ Circle.exp Real.pi = x := by
        have him : ((show Circle from x) : ℂ).im = 0 := hx
        have h1 : ((show Circle from x) : ℂ).re * ((show Circle from x) : ℂ).re = 1 := by
          simpa [Complex.normSq_apply, him] using Circle.normSq_coe (show Circle from x)
        rcases mul_self_eq_one_iff.1 h1 with h | h
        · refine Or.inl (Circle.ext (Complex.ext ?_ ?_))
          · simpa using h.symm
          · simpa using him.symm
        · refine Or.inr (Circle.ext (Complex.ext ?_ ?_))
          · simpa using h.symm
          · simpa using him.symm
      obtain ⟨t, ht, rfl⟩ : ∃ t, (t = 0 ∨ t = Real.pi) ∧ Circle.exp t = x :=
        hcurve.elim (fun h => ⟨0, Or.inl rfl, h⟩) fun h => ⟨Real.pi, Or.inr rfl, h⟩
      refine tendsto_nhds_unique (f := fun s => g (Circle.exp s)) (l := 𝓝[>] t) ?_ ?_
      · exact (hg.continuous.comp (contMDiff_circleExp (m := ∞)).continuous).continuousAt
          |>.continuousWithinAt
      · refine ((continuous_absHeight.comp (contMDiff_circleExp (m := ∞)).continuous).continuousAt
          |>.continuousWithinAt
          (s := Set.Ioi t) (x := t)).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show t < t + Real.pi by linarith [Real.pi_pos])] with s hs
        refine (hoff _ fun h0 => ?_).symm
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 ((height_exp s).symm.trans h0)
        rcases ht with rfl | rfl
        · have h1 : (0 : ℝ) < k := by nlinarith [hs.1, Real.pi_pos]
          have h2 : (k : ℝ) < 1 := by nlinarith [hs.2, Real.pi_pos]
          norm_cast at h1 h2
          omega
        · have h1 : (1 : ℝ) < k := by nlinarith [hs.1, Real.pi_pos]
          have h2 : (k : ℝ) < 2 := by nlinarith [hs.2, Real.pi_pos]
          norm_cast at h1 h2
          omega
    · exact hoff x hx
  exact hall ▸ hg

/-- A point of the circle. -/
def basePoint : disc.N := Circle.exp 0

/-- The value of a field at a point of the circle. -/
def circleValue : (boundaryFields disc).space (aKind disc 0) →ₗ[ℝ] ℂ where
  toFun β := ((β.1 basePoint ![] : ℝ) : ℂ)
  map_add' _ _ := Complex.ofReal_add _ _
  map_smul' _ _ := Complex.ofReal_mul _ _

/-- The value of a field at a point of the circle, a distributional kernel, is not regular. -/
theorem not_isRegular_pointValue :
    ¬ IsRegular (singleField noFields (aKind disc 0) circleValue) := by
  intro hf
  obtain ⟨θ, θ', hθ, -, hv⟩ := exists_forms_of_isRegular (p := 1) (d := 0) (Q := disc) hf
  have hre : ∀ a : formsOn disc disc.aPart 0, a.1 basePoint ![] =
      integral (𝓡 1) disc.boundaryOrientation (wedgeForms θ a.1) := fun a => by
    have h : ((a.1 basePoint ![] : ℝ) : ℂ) = _ :=
      (singleField_self (V := noFields) (j := aKind disc 0) circleValue a).symm.trans (hv a)
    simpa using congrArg Complex.re h
  set ψ : disc.N → ℝ := fun y : disc.N =>
    ‖((show Circle from y) : ℂ) - ((show Circle from basePoint) : ℂ)‖ ^ 2
  have hψ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ :=
    (((contDiff_id (E := ℂ)).sub contDiff_const).norm_sq ℝ).contMDiff.comp contMDiff_coe_circle
  have hoff : ∀ y, y ≠ basePoint → θ y = 0 := by
    intro y hy
    have hzero : (fun y : disc.N => ψ y • θ y) = 0 := by
      refine eq_zero_of_forall_integral_wedge_eq_zero disc.boundaryOrientation (p := 0) (q := 1)
        rfl (isSmoothForm_smul hψ hθ) fun κ hκ => ?_
      have h := hre (circleField (fun y : disc.N => ψ y • κ y) (isSmoothForm_smul hψ hκ))
      have h0 : (circleField (fun y : disc.N => ψ y • κ y) (isSmoothForm_smul hψ hκ)).1 basePoint
          ![] = 0 :=
        by simp [circleField, ψ]
      rw [h0] at h
      refine Eq.trans (congrArg _ (funext fun z => ?_)) h.symm
      refine (wedgeAt_scalar_left _ _).trans (Eq.trans ?_ (wedgeAt_scalar_right _ _).symm)
      show κ z ![] • ψ z • θ z = (ψ z • κ z) ![] • θ z
      rw [smul_smul, mul_comm]
      rfl
    have hne : ψ y ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2
      (sub_ne_zero.2 fun h => hy (Circle.ext h)))
    exact (smul_eq_zero.1 (congrFun hzero y)).resolve_left hne
  have hθ0 : θ = 0 := by
    funext y
    by_cases hy : y = basePoint
    · subst hy
      set e := extChartAt (𝓡 1) basePoint
      have hc : ContinuousAt (formInChartB (𝓡 1) basePoint θ) (e basePoint) :=
        ((hθ basePoint).continuousOn).continuousAt
          ((isOpen_extChartAt_target basePoint).mem_nhds (mem_extChartAt_target basePoint))
      have h0 : formInChartB (𝓡 1) basePoint θ (e basePoint) = 0 := by
        refine tendsto_nhds_unique (hc.continuousWithinAt (s := {e basePoint}ᶜ)) ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_extChartAt_target basePoint).mem_nhds (mem_extChartAt_target basePoint))]
          with z hz hzt
        ext v
        rw [formInChart_apply, hoff _ fun h => hz ?_]
        · rfl
        · exact ((congrArg e h).symm.trans (e.right_inv hzt)).symm
      exact (formInChart_extChartAt_self θ basePoint).symm.trans h0
    · exact hoff y hy
  have h1 := hre (circleField (fun y : disc.N => ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace (𝓡 1) y) (Fin 0) 1) ((isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const))
  have hw : ∀ η : (y : disc.N) → TangentSpace (𝓡 1) y [⋀^Fin 0]→L[ℝ] ℝ,
      wedgeForms θ η = 0 := fun η => funext fun z => by
    refine (wedgeAt_scalar_right _ _).trans ?_
    show η z ![] • θ z = 0
    rw [congrFun hθ0 z]
    exact smul_zero _
  rw [hw, CechDeRham.integral_zero] at h1
  exact one_ne_zero h1

end BVBFV.RegularFunctionalSanity

end
