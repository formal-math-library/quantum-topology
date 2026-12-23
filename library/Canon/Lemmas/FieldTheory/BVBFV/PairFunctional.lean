/-
Functionals that depend bilinearly on two fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional

/-!
# Functionals of two fields

A bilinear form on the parts of two kinds of a graded space gives a formal function that is zero on
every list but those of one vector of each kind, in either order.  The integral of a smooth form on
`N ^ 2` against two boundary fields is such a form, and the functional it gives is regular.

## Main definitions

* `BVBFV.pairFunctional B`: the functional of the bilinear form `B`.
* `BVBFV.kernelFunctional V i j hγ`: the functional `∫ γ ∧ π₁*a ∧ π₂*b` of two boundary fields.

## Main results

* `BVBFV.pairFunctional_mem`: the functional of a bilinear form is a formal functional.
* `BVBFV.isRegular_kernelFunctional`: for a smooth form `γ` the functional is regular.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

universe u w

section GradedSpace

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]

open scoped Classical in
/-- The component of kind `i` of a homogeneous vector. -/
def GradedSpace.component (i : W.Index) (x : W.Point) : W.space i :=
  if h : x.1 = i then h ▸ x.2 else 0

/-- The component of a vector of kind `i`. -/
@[simp]
theorem GradedSpace.component_self (i : W.Index) (v : W.space i) :
    W.component i ⟨i, v⟩ = v := by
  simp [component]

/-- A vector of another kind has no component of kind `i`. -/
theorem GradedSpace.component_of_ne {i : W.Index} {x : W.Point} (h : x.1 ≠ i) :
    W.component i x = 0 := by
  simp [component, h]

/-- Components are additive. -/
theorem GradedSpace.component_add (i k : W.Index) (v v' : W.space k) :
    W.component i ⟨k, v + v'⟩ = W.component i ⟨k, v⟩ + W.component i ⟨k, v'⟩ := by
  by_cases h : k = i
  · subst h
    simp
  · simp [component, h]

/-- Components are homogeneous. -/
theorem GradedSpace.component_smul (i k : W.Index) (c : ℝ) (v : W.space k) :
    W.component i ⟨k, c • v⟩ = c • W.component i ⟨k, v⟩ := by
  by_cases h : k = i
  · subst h
    simp
  · simp [component, h]

/-- The functional of one vector of kind `i` and one of kind `j` with values `B`. -/
def pairFunctional {i j : W.Index} (B : W.space i →ₗ[ℝ] W.space j →ₗ[ℝ] R) : List W.Point → R
  | [x, y] => B (W.component i x) (W.component j y) +
      koszulSign R (W.degree i) (W.degree j) * B (W.component i y) (W.component j x)
  | _ => 0

variable {i j : W.Index} (B : W.space i →ₗ[ℝ] W.space j →ₗ[ℝ] R)

/-- The value on two vectors. -/
theorem pairFunctional_pair (x y : W.Point) :
    pairFunctional B [x, y] = B (W.component i x) (W.component j y) +
      koszulSign R (W.degree i) (W.degree j) * B (W.component i y) (W.component j x) :=
  rfl

/-- It vanishes on lists of other lengths. -/
theorem pairFunctional_of_length {l : List W.Point} (h : l.length ≠ 2) :
    pairFunctional B l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · rfl
  · rfl
  · exact absurd rfl h
  · rfl

/-- It vanishes when the first vector is of neither kind. -/
theorem pairFunctional_cons_of_ne {x : W.Point} (hi : x.1 ≠ i) (hj : x.1 ≠ j) (l : List W.Point) :
    pairFunctional B (x :: l) = 0 := by
  rcases l with _ | ⟨y, _ | ⟨z, l⟩⟩
  · rfl
  · simp [pairFunctional_pair, GradedSpace.component_of_ne hi, GradedSpace.component_of_ne hj]
  · rfl

/-- **It is a formal functional.** -/
theorem pairFunctional_mem : pairFunctional B ∈ formalFunctionals W R := by
  refine ⟨fun pre post k v v' => ?_, fun pre post k c v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩
    · rcases post with _ | ⟨y, _ | ⟨z, post⟩⟩
      · simp [pairFunctional_of_length]
      · simp only [List.nil_append, pairFunctional_pair, W.component_add, map_add,
          LinearMap.add_apply]
        ring
      · simp [pairFunctional_of_length]
    · rcases post with _ | ⟨y, post⟩
      · simp only [List.cons_append, List.nil_append, pairFunctional_pair, W.component_add, map_add,
          LinearMap.add_apply]
        ring
      · simp [pairFunctional_of_length]
    · simp (disch := (simp <;> omega)) [pairFunctional_of_length]
  · rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩
    · rcases post with _ | ⟨y, _ | ⟨z, post⟩⟩
      · simp [pairFunctional_of_length]
      · simp only [List.nil_append, pairFunctional_pair, W.component_smul, map_smul,
          LinearMap.smul_apply, smul_add, Algebra.mul_smul_comm]
      · simp [pairFunctional_of_length]
    · rcases post with _ | ⟨y, post⟩
      · simp only [List.cons_append, List.nil_append, pairFunctional_pair, W.component_smul,
          map_smul, LinearMap.smul_apply, smul_add, Algebra.mul_smul_comm]
      · simp [pairFunctional_of_length]
    · simp (disch := (simp <;> omega)) [pairFunctional_of_length]
  · by_cases hl : (pre ++ x :: y :: post).length = 2
    · obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] := by
        simp only [List.length_append, List.length_cons] at hl
        exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
      have hs : ∀ z z' : W.Point, B (W.component i z) (W.component j z') =
          koszulSign R (W.degree z.1) (W.degree z'.1) *
            (koszulSign R (W.degree i) (W.degree j) * B (W.component i z) (W.component j z')) := by
        intro z z'
        by_cases hz : z.1 = i
        · by_cases hz' : z'.1 = j
          · rw [hz, hz', ← mul_assoc, koszulSign_mul_self, one_mul]
          · simp [GradedSpace.component_of_ne hz']
        · simp [GradedSpace.component_of_ne hz]
      have h := hs y x
      rw [koszulSign_comm] at h
      simp only [List.nil_append, pairFunctional_pair]
      linear_combination hs x y - koszulSign R (W.degree x.1) (W.degree y.1) * h -
        koszulSign R (W.degree i) (W.degree j) * B (W.component i y) (W.component j x) *
          koszulSign_mul_self (R := R) (W.degree x.1) (W.degree y.1)
    · rw [pairFunctional_of_length B hl, pairFunctional_of_length B (by simpa using hl), mul_zero]

end GradedSpace

/-! ### Smooth kernels -/

variable {n : ℕ} {P : PolarisedManifold n}

/-- Two boundary fields as a family. -/
def twoFields {i j : (boundaryFields P).Index} (a : (boundaryFields P).space i)
    (b : (boundaryFields P).space j) : ∀ k, (boundaryFields P).space (![i, j] k) :=
  Fin.cons (α := fun k => (boundaryFields P).space (![i, j] k)) a
    (Fin.cons (α := fun k : Fin 1 => (boundaryFields P).space (![i, j] k.succ)) b fun k => k.elim0)

/-- The fields at the entries of a point, with one field left free. -/
theorem exists_ofFn_fieldAt_update {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) (y : Fin m → P.N) (p : Fin m) :
    ∃ l l' : List (HomForm (PowerVector n m)), ∀ a : (boundaryFields P).space (i p),
      List.ofFn (fieldAt i (Function.update β p a) y) =
        l ++ ⟨boundaryDegree (i p), (fieldValue (i p) a (y p)).compContinuousLinearMap
          (ContinuousLinearMap.proj p)⟩ :: l' := by
  obtain ⟨l, l', hl⟩ := List.append_of_mem (List.mem_finRange p)
  have hn : (l ++ p :: l').Nodup := hl ▸ List.nodup_finRange m
  have hp : p ∉ l ∧ p ∉ l' := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hn
    exact ⟨fun h => hn.2.2 p h p (Or.inl rfl) rfl, hn.2.1.1⟩
  refine ⟨l.map (fieldAt i β y), l'.map (fieldAt i β y), fun a => ?_⟩
  have h : ∀ k ≠ p, fieldAt i (Function.update β p a) y k = fieldAt i β y k := fun k hk => by
    rw [fieldAt_eq, fieldAt_eq, Function.update_of_ne hk]
  rw [List.ofFn_eq_map, hl, List.map_append, List.map_cons, fieldAt_eq i _ y p,
    Function.update_self]
  exact congrArg₂ _ (List.map_congr_left fun k hk => h k fun e => hp.1 (e ▸ hk))
    (congrArg _ (List.map_congr_left fun k hk => h k fun e => hp.2 (e ▸ hk)))

/-- The integral of a smooth kernel is additive in each field. -/
theorem powerKernelValue_update_add {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (β : ∀ k, (boundaryFields P).space (i k)) (p : Fin m) (a a' : (boundaryFields P).space (i p)) :
    powerKernelValue i γ (Function.update β p (a + a')) =
      powerKernelValue i γ (Function.update β p a) +
        powerKernelValue i γ (Function.update β p a') := by
  simp only [powerKernelValue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold kernelTerm
  rw [← integral_add (integrableOn_weightedKernelCoeff i hγ _ e)
    (integrableOn_weightedKernelCoeff i hγ _ e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨l, l', hl⟩ := exists_ofFn_fieldAt_update i β (powerPoint e u) p
  have ha : fieldValue (i p) (a + a') = fieldValue (i p) a + fieldValue (i p) a' := by
    generalize i p = j at a a'
    rcases j with q | q <;> rfl
  simp only [kernelCoeff, ← mul_add, hl, ha]
  exact congrArg _ (wedgeValue_add (⟨q, γ (powerPoint e u)⟩ :: l) l'
    ((fieldValue (i p) a (powerPoint e u p)).compContinuousLinearMap (.proj p))
    ((fieldValue (i p) a' (powerPoint e u p)).compContinuousLinearMap (.proj p)) _)

/-- The integral of a smooth kernel is homogeneous in each field. -/
theorem powerKernelValue_update_smul {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (β : ∀ k, (boundaryFields P).space (i k)) (p : Fin m) (c : ℝ)
    (a : (boundaryFields P).space (i p)) :
    powerKernelValue i γ (Function.update β p (c • a)) =
      c * powerKernelValue i γ (Function.update β p a) := by
  simp only [powerKernelValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold kernelTerm
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  obtain ⟨l, l', hl⟩ := exists_ofFn_fieldAt_update i β (powerPoint e u) p
  have ha : fieldValue (i p) (c • a) = c • fieldValue (i p) a := by
    generalize i p = j at a
    rcases j with q | q <;> rfl
  simp only [kernelCoeff, hl, ha, mul_left_comm c]
  exact congrArg _ (wedgeValue_smul (⟨q, γ (powerPoint e u)⟩ :: l) l' c
    ((fieldValue (i p) a (powerPoint e u p)).compContinuousLinearMap (.proj p)) _)

/-- The first field of a pair replaced. -/
theorem twoFields_update_zero {i j : (boundaryFields P).Index} (a a' : (boundaryFields P).space i)
    (b : (boundaryFields P).space j) :
    Function.update (twoFields a b) 0 a' = twoFields a' b :=
  Fin.update_cons_zero _ _ _

/-- The second field of a pair replaced. -/
theorem twoFields_update_one {i j : (boundaryFields P).Index} (a : (boundaryFields P).space i)
    (b b' : (boundaryFields P).space j) :
    Function.update (twoFields a b) 1 b' = twoFields a b' := by
  funext k
  fin_cases k
  · rfl
  · rfl

/-- The integral of a smooth kernel against two boundary fields. -/
def smoothPairing {q : ℕ} (i j : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    (boundaryFields P).space i →ₗ[ℝ] (boundaryFields P).space j →ₗ[ℝ] ℂ :=
  have h₀ (a a' : (boundaryFields P).space i) (b : (boundaryFields P).space j) :
      powerKernelValue ![i, j] γ (Function.update (twoFields a b) 0 a') =
        powerKernelValue ![i, j] γ (twoFields a' b) := by
    rw [twoFields_update_zero]
  have h₁ (a : (boundaryFields P).space i) (b b' : (boundaryFields P).space j) :
      powerKernelValue ![i, j] γ (Function.update (twoFields a b) 1 b') =
        powerKernelValue ![i, j] γ (twoFields a b') := by
    rw [twoFields_update_one]
  LinearMap.mk₂ ℝ (fun a b => (powerKernelValue ![i, j] γ (twoFields a b) : ℂ))
    (fun a a' b => by
      rw [← Complex.ofReal_add, ← h₀ a (a + a'), ← h₀ a a, ← h₀ a a']
      exact congrArg _ (powerKernelValue_update_add ![i, j] hγ (twoFields a b) 0 a a'))
    (fun c a b => by
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← h₀ a (c • a), ← h₀ a a]
      exact congrArg _ (powerKernelValue_update_smul ![i, j] γ (twoFields a b) 0 c a))
    (fun a b b' => by
      rw [← Complex.ofReal_add, ← h₁ a b (b + b'), ← h₁ a b b, ← h₁ a b b']
      exact congrArg _ (powerKernelValue_update_add ![i, j] hγ (twoFields a b) 1 b b'))
    fun c a b => by
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← h₁ a b (c • b), ← h₁ a b b]
      exact congrArg _ (powerKernelValue_update_smul ![i, j] γ (twoFields a b) 1 c b)

/-- The pairing of the components of two boundary fields is a kernel function. -/
theorem smoothPairing_component_mem {q : ℕ} (i j : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (κ : Fin 2 → (boundaryFields P).Index) :
    (fun β : ∀ k, (boundaryFields P).space (κ k) =>
      smoothPairing i j hγ ((boundaryFields P).component i ⟨κ 0, β 0⟩)
        ((boundaryFields P).component j ⟨κ 1, β 1⟩)) ∈ kernelFunctions κ := by
  by_cases h : κ = ![i, j]
  · subst h
    convert kernelValue_mem_kernelFunctions ![i, j] hγ using 1
    funext β
    refine (congrArg₂ (fun a b => smoothPairing i j hγ a b)
      (GradedSpace.component_self i (β 0)) (GradedSpace.component_self j (β 1))).trans
      (congrArg (fun b => (powerKernelValue ![i, j] γ b : ℂ)) (funext fun k => ?_))
    fin_cases k <;> rfl
  · convert (kernelFunctions κ).zero_mem using 1
    funext β
    by_cases h0 : κ 0 = i
    · have h1 : κ 1 ≠ j := fun h1 => h (funext fun k => by fin_cases k <;> assumption)
      rw [GradedSpace.component_of_ne (x := ⟨κ 1, β 1⟩) h1, map_zero, Pi.zero_apply]
    · rw [GradedSpace.component_of_ne (x := ⟨κ 0, β 0⟩) h0, map_zero, LinearMap.zero_apply,
        Pi.zero_apply]

variable (V : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The functional `∫ γ ∧ π₁*a ∧ π₂*b` of two boundary fields, for a smooth form `γ` on `N ^ 2`. -/
def kernelFunctional {q : ℕ} (i j : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
  pairFunctional (W := (GradedSpace.ofDegrees V).prod (boundaryFields P)) (i := Sum.inr i)
    (j := Sum.inr j) (smoothPairing i j hγ)

variable {V}

/-- The components of a boundary field among all arguments. -/
theorem component_boundaryPoint (i : (boundaryFields P).Index) {k : (boundaryFields P).Index}
    (a : (boundaryFields P).space k) :
    ((GradedSpace.ofDegrees V).prod (boundaryFields P)).component (Sum.inr i) (boundaryPoint V a) =
      (boundaryFields P).component i ⟨k, a⟩ := by
  by_cases h : k = i
  · subst h
    exact (GradedSpace.component_self _ _).trans (GradedSpace.component_self k a).symm
  · rw [GradedSpace.component_of_ne (x := ⟨k, a⟩) h]
    exact GradedSpace.component_of_ne fun e => h (Sum.inr.inj e)

/-- The pairing is the integral of `γ ∧ π₁*a ∧ π₂*b` over `N ^ 2`. -/
theorem smoothPairing_eq_integral {q : ℕ} (i j : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (a : (boundaryFields P).space i) (b : (boundaryFields P).space j) :
    smoothPairing i j hγ a b = boundaryPowerIntegral P fun _ y w =>
      (wedgeValue (⟨q, γ y⟩ :: List.ofFn (fieldAt ![i, j] (twoFields a b) y))
        fun k => (w k).2 : ℂ) := by
  have h := boundaryPowerIntegral_eq_kernelValue ![i, j] hγ (isSmoothKernel_zero (q := q))
    (twoFields a b)
  have h0 (y : Fin 2 → P.N) (w : Fin (0 * (n + 1) + 2 * n) → ConfigurationVector n 0 2) :
      wedgeValue (⟨q, (0 : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ) y⟩ ::
        List.ofFn (fieldAt ![i, j] (twoFields a b) y)) (fun k => (w k).2) = 0 :=
    wedgeValue_eq_zero_of_mem (q := q) List.mem_cons_self _
  simp only [h0, kernelValue_zero, Complex.ofReal_zero, mul_zero, add_zero] at h
  exact h.symm

/-- On a field of each of two kinds the functional is the integral of the form against them. -/
theorem kernelFunctional_pair {q : ℕ} {i j : (boundaryFields P).Index} (hij : i ≠ j)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (a : (boundaryFields P).space i) (b : (boundaryFields P).space j) :
    kernelFunctional V i j hγ [boundaryPoint V a, boundaryPoint V b] =
      smoothPairing i j hγ a b := by
  refine (pairFunctional_pair (W := (GradedSpace.ofDegrees V).prod (boundaryFields P))
    (i := Sum.inr i) (j := Sum.inr j) (smoothPairing i j hγ) _ _).trans ?_
  simp only [component_boundaryPoint, GradedSpace.component_self]
  have h0 : smoothPairing i j hγ ((boundaryFields P).component i ⟨j, b⟩)
      ((boundaryFields P).component j ⟨i, a⟩) = 0 := by
    rw [GradedSpace.component_of_ne (x := ⟨j, b⟩) hij.symm, map_zero, LinearMap.zero_apply]
  exact (congrArg (fun z => smoothPairing i j hγ a b + koszulSign ℂ ((boundaryFields P).degree i)
    ((boundaryFields P).degree j) * z) h0).trans (by rw [mul_zero, add_zero])

/-- On two fields of one kind the integral is made graded symmetric. -/
theorem kernelFunctional_self {q : ℕ} (i : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (a b : (boundaryFields P).space i) :
    kernelFunctional V i i hγ [boundaryPoint V a, boundaryPoint V b] =
      smoothPairing i i hγ a b + koszulSign ℂ ((boundaryFields P).degree i)
        ((boundaryFields P).degree i) * smoothPairing i i hγ b a := by
  refine (pairFunctional_pair (W := (GradedSpace.ofDegrees V).prod (boundaryFields P))
    (i := Sum.inr i) (j := Sum.inr i) (smoothPairing i i hγ) _ _).trans ?_
  simp only [component_boundaryPoint, GradedSpace.component_self]
  rfl

/-- **A smooth form on `N ^ 2` gives a regular functional of two fields.** -/
theorem isRegular_kernelFunctional {q : ℕ} (i j : (boundaryFields P).Index)
    {γ : (Fin 2 → P.N) → PowerVector n 2 [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    IsRegular (kernelFunctional V i j hγ) := by
  let W := (GradedSpace.ofDegrees V).prod (boundaryFields P)
  refine (isRegular_iff _).2 ⟨pairFunctional_mem _, fun r m κ => ?_⟩
  rcases r with _ | ⟨x, r⟩
  · by_cases hm : m = 2
    · subst hm
      have hswap := comp_perm_mem_kernelFunctions (i := κ) (Equiv.swap (0 : Fin 2) 1)
        (smoothPairing_component_mem i j hγ fun k => κ (Equiv.swap (0 : Fin 2) 1 k))
      convert (kernelFunctions κ).add_mem (smoothPairing_component_mem i j hγ κ)
        ((kernelFunctions κ).smul_mem (koszulSign ℂ ((boundaryFields P).degree i)
          ((boundaryFields P).degree j)) hswap) using 1
      funext β
      refine (pairFunctional_pair (W := W) (i := Sum.inr i) (j := Sum.inr j) (smoothPairing i j hγ)
        (boundaryPoint V (β 0)) (boundaryPoint V (β 1))).trans ?_
      simp only [W, component_boundaryPoint]
      rfl
    · convert (kernelFunctions κ).zero_mem using 1
      funext β
      exact pairFunctional_of_length (W := W) (i := Sum.inr i) (j := Sum.inr j)
        (smoothPairing i j hγ) (l := residualList [] ++ List.ofFn fun k => boundaryPoint V (β k))
        (by simpa [residualList] using hm)
  · convert (kernelFunctions κ).zero_mem using 1
    funext β
    exact pairFunctional_cons_of_ne (W := W) (i := Sum.inr i) (j := Sum.inr j)
      (smoothPairing i j hγ) (x := ⟨Sum.inl x.1, x.2⟩) Sum.inl_ne_inr Sum.inl_ne_inr _

end BVBFV

end
