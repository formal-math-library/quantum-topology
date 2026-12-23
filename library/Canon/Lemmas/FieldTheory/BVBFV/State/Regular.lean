/-
Regular functionals are closed under products and exponentials.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.State.KernelProduct

/-!
# The algebra of regular functionals

Values `β ↦ f (r, β)` given by smooth kernels form a complex vector space for given kinds of
fields, closed under products of values on complementary blocks of fields.  Hence regular
functionals are closed under sums, products and exponentials.

## Main results

* `BVBFV.isRegular_iff`: regularity through these spaces of values.
* `BVBFV.IsRegular.mul`, `BVBFV.IsRegular.exp`.
-/

open scoped Manifold ContDiff
open MeasureTheory Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)]

/-- The complex span of the integrals of smooth kernels against fields of given kinds. -/
def kernelFunctions {m : ℕ} (i : Fin m → (boundaryFields P).Index) :
    Submodule ℂ ((∀ k, (boundaryFields P).space (i k)) → ℂ) :=
  Submodule.span ℂ {F | ∃ (q : ℕ) (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ),
    IsSmoothKernel γ ∧ F = fun β => (powerKernelValue i γ β : ℂ)}

/-- The integral of a smooth kernel is a kernel function. -/
theorem kernelValue_mem_kernelFunctions {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) :
    (fun β => (powerKernelValue i γ β : ℂ)) ∈ kernelFunctions i :=
  Submodule.subset_span ⟨q, γ, hγ, rfl⟩

/-- The integral of the zero kernel is zero. -/
theorem kernelValue_zero {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) :
    powerKernelValue i (0 : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) β = 0 := by
  rw [← zero_smul ℝ (0 : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ), kernelValue_smul,
    zero_mul]

/-- **A kernel function is the integral of one complex smooth kernel**, of the degree that
fills `N ^ m`. -/
theorem exists_kernel_of_mem {m : ℕ} {i : Fin m → (boundaryFields P).Index}
    {F : (∀ k, (boundaryFields P).space (i k)) → ℂ} (hF : F ∈ kernelFunctions i) :
    ∃ γ γ' : (Fin m → P.N) → PowerVector n m
        [⋀^Fin (0 * (n + 1) + m * n - ∑ k, boundaryDegree (i k))]→L[ℝ] ℝ,
      IsSmoothKernel γ ∧ IsSmoothKernel γ' ∧
        ∀ β, F β = (powerKernelValue i γ β : ℂ) + Complex.I * (powerKernelValue i γ' β : ℂ) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨q, γ, hγ, rfl⟩ := hF
    by_cases hq : q + ∑ k, boundaryDegree (i k) = 0 * (n + 1) + m * n
    · obtain rfl : q = 0 * (n + 1) + m * n - ∑ k, boundaryDegree (i k) := by omega
      refine ⟨γ, 0, hγ, isSmoothKernel_zero, fun β => ?_⟩
      simp [kernelValue_zero]
    · refine ⟨0, 0, isSmoothKernel_zero, isSmoothKernel_zero, fun β => ?_⟩
      simp [kernelValue_eq_zero i γ hq β, kernelValue_zero]
  | zero =>
    exact ⟨0, 0, isSmoothKernel_zero, isSmoothKernel_zero, fun β => by simp [kernelValue_zero]⟩
  | add F F' _ _ ih ih' =>
    obtain ⟨γ, γ', hγ, hγ', h⟩ := ih
    obtain ⟨δ, δ', hδ, hδ', h'⟩ := ih'
    refine ⟨γ + δ, γ' + δ', hγ.add hδ, hγ'.add hδ', fun β => ?_⟩
    rw [powerKernelValue_add i hγ hδ, powerKernelValue_add i hγ' hδ', Pi.add_apply, h, h']
    push_cast
    ring
  | smul c F _ ih =>
    obtain ⟨γ, γ', hγ, hγ', h⟩ := ih
    refine ⟨c.re • γ + (-c.im) • γ', c.im • γ + c.re • γ', (hγ.const_smul _).add (hγ'.const_smul _),
      (hγ.const_smul _).add (hγ'.const_smul _), fun β => ?_⟩
    rw [powerKernelValue_add i (hγ.const_smul _) (hγ'.const_smul _),
      powerKernelValue_add i (hγ.const_smul _) (hγ'.const_smul _), kernelValue_smul, kernelValue_smul,
      kernelValue_smul, kernelValue_smul, Pi.smul_apply, smul_eq_mul, h]
    apply Complex.ext <;> simp <;> ring

/-- A product of kernel functions of two blocks is a kernel function. -/
theorem mul_mem_kernelFunctions {a b m : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m)
    {i : Fin m → (boundaryFields P).Index}
    {F : (∀ k, (boundaryFields P).space (i (e (Sum.inl k)))) → ℂ}
    (hF : F ∈ kernelFunctions fun k => i (e (Sum.inl k)))
    {G : (∀ k, (boundaryFields P).space (i (e (Sum.inr k)))) → ℂ}
    (hG : G ∈ kernelFunctions fun k => i (e (Sum.inr k))) :
    (fun β : ∀ k, (boundaryFields P).space (i k) =>
      F (fun k => β (e (Sum.inl k))) * G fun k => β (e (Sum.inr k))) ∈ kernelFunctions i := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨p, γ, hγ, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨q, δ, hδ, rfl⟩ := hG
      by_cases h : p + ∑ k, boundaryDegree (i (e (Sum.inl k))) = 0 * (n + 1) + a * n ∧
          q + ∑ k, boundaryDegree (i (e (Sum.inr k))) = 0 * (n + 1) + b * n
      · obtain ⟨c, hc⟩ := exists_productKernel_value e i p q h.1 h.2
        convert kernelValue_mem_kernelFunctions i (isSmoothKernel_productKernel e c hγ hδ) using 1
        funext β
        rw [hc]
        push_cast
        rfl
      · convert (kernelFunctions i).zero_mem using 1
        funext β
        rcases not_and_or.1 h with h | h
        · simp [kernelValue_eq_zero _ γ h]
        · simp [kernelValue_eq_zero _ δ h]
    | zero =>
      convert (kernelFunctions i).zero_mem using 1
      funext β
      simp
    | add G G' _ _ ih ih' =>
      convert (kernelFunctions i).add_mem ih ih' using 1
      funext β
      simp [mul_add]
    | smul c G _ ih =>
      convert (kernelFunctions i).smul_mem c ih using 1
      funext β
      simp [mul_left_comm]
  | zero =>
    convert (kernelFunctions i).zero_mem using 1
    funext β
    simp
  | add F F' _ _ ih ih' =>
    convert (kernelFunctions i).add_mem ih ih' using 1
    funext β
    simp [add_mul]
  | smul c F _ ih =>
    convert (kernelFunctions i).smul_mem c ih using 1
    funext β
    simp [mul_assoc]

/-- Without entries every function is a kernel function. -/
theorem mem_kernelFunctions_zero (i : Fin 0 → (boundaryFields P).Index)
    (F : (∀ k, (boundaryFields P).space (i k)) → ℂ) : F ∈ kernelFunctions i := by
  let γ : (Fin 0 → P.N) → PowerVector n 0 [⋀^Fin (0 * (n + 1) + 0 * n)]→L[ℝ] ℝ := fun _ =>
    haveI : IsEmpty (Fin (0 * (n + 1) + 0 * n)) := ⟨fun x => absurd x.isLt (by simp)⟩
    ContinuousAlternatingMap.constOfIsEmpty ℝ _ _ 1
  have hγ : IsSmoothKernel γ := fun c =>
    (contDiffOn_const (c := γ fun v => v.elim0)).congr fun u _ => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      rfl
  have hone : ∀ β, powerKernelValue i γ β = 1 := fun β => by
    have hs : Fintype.piFinset (fun _ : Fin 0 => chartCentres P) = {fun v => v.elim0} := by
      ext x
      exact iff_of_true (Fintype.mem_piFinset.2 fun v => v.elim0)
        (Finset.mem_singleton.2 (Subsingleton.elim _ _))
    have ht : powerTarget (P := P) (m := 0) (fun v => v.elim0) = Set.univ := by
      ext u
      simp [powerTarget]
    have hw : ∀ u, powerWeight (P := P) (m := 0) (fun v => v.elim0) u *
        kernelCoeff i γ β (fun v => v.elim0) u = 1 := fun u => by
      simp only [powerWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul, kernelCoeff,
        List.ofFn_zero]
      rw [wedgeValue_cons_wedgeForm _ _ rfl (by simp [degreeSum]), Manifold.WedgeAlgebra.wedgeAt_apply]
      have : IsEmpty (Fin (0 * (n + 1) + 0 * n + degreeSum ([] : List (HomForm (PowerVector n 0))))) :=
        ⟨fun x => absurd x.isLt (by simp [degreeSum])⟩
      simp [Manifold.WedgeAlgebra.altSum, γ, degreeSum]
      refine (Finset.sum_eq_single 1 (fun σ _ hσ => absurd ?_ hσ)
        fun h => absurd (Finset.mem_univ _) h).trans ?_
      · exact Equiv.ext fun v => absurd v.isLt (by simp)
      · show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (0 * (n + 1) + 0 * n))) : ℤ) : ℝ) * (1 : ℝ) = 1
        simp
    rw [powerKernelValue, hs, Finset.sum_singleton, kernelTerm, ht]
    simp [hw, MeasureTheory.volume_pi, Measure.real]
  convert (kernelFunctions i).smul_mem (F fun k => k.elim0)
    (kernelValue_mem_kernelFunctions i hγ) using 1
  funext β
  rw [Pi.smul_apply, hone, show β = fun k => k.elim0 from funext fun k => k.elim0]
  simp

/-- Kernel functions of rearranged entries are kernel functions. -/
theorem comp_perm_mem_kernelFunctions {m : ℕ} (σ : Fin m ≃ Fin m)
    {i : Fin m → (boundaryFields P).Index} {F : (∀ k, (boundaryFields P).space (i (σ k))) → ℂ}
    (hF : F ∈ kernelFunctions fun k => i (σ k)) :
    (fun β : ∀ k, (boundaryFields P).space (i k) => F fun k => β (σ k)) ∈ kernelFunctions i := by
  have h := mul_mem_kernelFunctions ((Equiv.sumEmpty (Fin m) (Fin 0)).trans σ) (i := i)
    (F := F) hF (G := fun _ => 1) (mem_kernelFunctions_zero _ _)
  convert h using 1
  funext β
  exact (mul_one _).symm

/-! ### Regular functionals -/

/-- A list of residual arguments among the arguments of a state. -/
def residualList (r : List (GradedSpace.ofDegrees V).Point) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point :=
  r.map fun x => ⟨Sum.inl x.1, x.2⟩

variable (V) in
/-- A boundary field among the arguments of a state. -/
def boundaryPoint {j : (boundaryFields P).Index} (a : (boundaryFields P).space j) :
    ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point :=
  ⟨Sum.inr j, a⟩

/-- The value of a functional on given residual arguments and boundary fields. -/
def boundaryValue (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ)
    (r : List (GradedSpace.ofDegrees V).Point) {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) : ℂ :=
  f (residualList r ++ List.ofFn fun k => boundaryPoint V (β k))

/-- All values of a functional are kernel functions. -/
def HasKernels (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) : Prop :=
  ∀ (r : List (GradedSpace.ofDegrees V).Point) (m : ℕ) (i : Fin m → (boundaryFields P).Index),
    boundaryValue f r i ∈ kernelFunctions i

/-- **Regularity through kernel functions.** -/
theorem isRegular_iff (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    IsRegular f ↔
      f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ ∧
        HasKernels f := by
  refine and_congr_right fun _ => ⟨fun h r m i => ?_, fun h r m i => ?_⟩
  · obtain ⟨q, γ, γ', hγ, hγ', hv⟩ := h r m i
    convert (kernelFunctions i).add_mem (kernelValue_mem_kernelFunctions i hγ)
      ((kernelFunctions i).smul_mem Complex.I (kernelValue_mem_kernelFunctions i hγ')) using 1
    funext β
    exact (hv β).trans (boundaryPowerIntegral_eq_kernelValue i hγ hγ' β)
  · obtain ⟨γ, γ', hγ, hγ', hv⟩ := exists_kernel_of_mem (h r m i)
    exact ⟨_, γ, γ', hγ, hγ', fun β =>
      (hv β).trans (boundaryPowerIntegral_eq_kernelValue i hγ hγ' β).symm⟩

section

variable {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

theorem HasKernels.add (hf : HasKernels f) (hg : HasKernels g) : HasKernels (f + g) :=
  fun r m i => (kernelFunctions i).add_mem (hf r m i) (hg r m i)

theorem HasKernels.smul (hf : HasKernels f) (c : ℂ) : HasKernels (c • f) :=
  fun r m i => (kernelFunctions i).smul_mem c (hf r m i)

/-- Derivatives in residual directions keep the kernels. -/
theorem HasKernels.insertion (hf : HasKernels f) (x : (GradedSpace.ofDegrees V).Point) :
    HasKernels (insertion (⟨Sum.inl x.1, x.2⟩ :
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) f) :=
  fun r => hf (x :: r)

/-- A twist keeps the kernels. -/
theorem HasKernels.twist (hf : HasKernels f) (a : ℤ) : HasKernels (twist a f) := fun r m i => by
  convert (kernelFunctions i).smul_mem
    (koszulSign ℂ a (((GradedSpace.ofDegrees V).prod (boundaryFields P)).listDegree (residualList r) +
      ∑ k, (boundaryFields P).degree (i k))) (hf r m i) using 1
  funext β
  show koszulSign ℂ a _ * _ = _
  rw [listDegree_append, show ((GradedSpace.ofDegrees V).prod (boundaryFields P)).listDegree
    (List.ofFn fun k => boundaryPoint V (β k)) = ∑ k, (boundaryFields P).degree (i k) by
      rw [GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn]
      rfl]
  rfl

/-- The divisions of a list of boundary fields, through the divisions of their positions. -/
theorem exists_splits_map {m : ℕ} (i : Fin m → (boundaryFields P).Index) (l : List (Fin m)) :
    ∃ L : List (List (Fin m) × List (Fin m) × ℂ), (∀ t ∈ L, (t.1 ++ t.2.1).Perm l) ∧
      ∀ β : ∀ k, (boundaryFields P).space (i k),
        splits ℂ (l.map fun k => boundaryPoint V (β k)) =
          L.map fun t => (t.1.map (fun k => boundaryPoint V (β k)),
            t.2.1.map (fun k => boundaryPoint V (β k)), t.2.2) := by
  induction l with
  | nil => exact ⟨[([], [], 1)], by simp, fun β => by simp [splits]⟩
  | cons x l ih =>
    obtain ⟨L, hL, hs⟩ := ih
    refine ⟨L.flatMap fun t => [(x :: t.1, t.2.1, t.2.2), (t.1, x :: t.2.1,
      koszulSign ℂ ((boundaryFields P).degree (i x))
        ((t.1.map fun k => (boundaryFields P).degree (i k)).sum) * t.2.2)], ?_, fun β => ?_⟩
    · intro t ht
      obtain ⟨s, hs', ht⟩ := List.mem_flatMap.1 ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact (hL s hs').cons x
      · exact List.perm_middle.trans ((hL s hs').cons x)
    · rw [List.map_cons, splits, hs β, List.flatMap_map, List.map_flatMap]
      refine congrArg (fun h => List.flatMap h L) (funext fun t => ?_)
      simp only [List.map_cons, List.map_nil, GradedSpace.listDegree, List.map_map]
      rfl

/-- A permutation of all positions divides them into two blocks. -/
theorem exists_blocks {m : ℕ} {s t : List (Fin m)} (h : (s ++ t).Perm (List.finRange m)) :
    ∃ e : Fin s.length ⊕ Fin t.length ≃ Fin m,
      (∀ k, e (Sum.inl k) = s.get k) ∧ ∀ k, e (Sum.inr k) = t.get k := by
  have hn : (s ++ t).Nodup := (List.Perm.nodup_iff h).2 (List.nodup_finRange m)
  obtain ⟨hs, ht, hd⟩ := List.nodup_append.1 hn
  refine ⟨Equiv.ofBijective (Sum.elim s.get t.get) ⟨?_, fun v => ?_⟩, fun k => rfl, fun k => rfl⟩
  · rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (List.nodup_iff_injective_get.1 hs hxy)
    · exact absurd hxy (hd _ (List.get_mem ..) _ (List.get_mem ..))
    · exact absurd hxy.symm (hd _ (List.get_mem ..) _ (List.get_mem ..))
    · exact congrArg Sum.inr (List.nodup_iff_injective_get.1 ht hxy)
  · rcases List.mem_append.1 (h.mem_iff.2 (List.mem_finRange v)) with hv | hv
    · obtain ⟨k, hk⟩ := List.mem_iff_get.1 hv
      exact ⟨Sum.inl k, hk⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_get.1 hv
      exact ⟨Sum.inr k, hk⟩

/-- The product on boundary fields alone has kernels. -/
theorem mul_boundaryValue_nil_mem (hf : HasKernels f) (hg : HasKernels g) (m : ℕ)
    (i : Fin m → (boundaryFields P).Index) :
    boundaryValue (mul f g) [] i ∈ kernelFunctions i := by
  obtain ⟨L, hL, hs⟩ := exists_splits_map (V := V) i (List.finRange m)
  have hval : boundaryValue (mul f g) [] i = (L.map fun t =>
      t.2.2 • fun β : ∀ k, (boundaryFields P).space (i k) =>
        f (t.1.map fun k => boundaryPoint V (β k)) *
          g (t.2.1.map fun k => boundaryPoint V (β k))).sum := by
    funext β
    have hev := map_list_sum (Pi.evalAddMonoidHom (fun _ : ∀ k, (boundaryFields P).space (i k) => ℂ) β)
      (L.map fun t => t.2.2 • fun β : ∀ k, (boundaryFields P).space (i k) =>
        f (t.1.map fun k => boundaryPoint V (β k)) *
          g (t.2.1.map fun k => boundaryPoint V (β k)))
    rw [Pi.evalAddMonoidHom_apply] at hev
    rw [hev, List.map_map]
    show mul f g (residualList [] ++ List.ofFn fun k => boundaryPoint V (β k)) = _
    rw [List.ofFn_eq_map]
    show ((splits ℂ ((List.finRange m).map fun k => boundaryPoint V (β k))).map _).sum = _
    rw [hs β, List.map_map]
    rfl
  rw [hval]
  refine list_sum_mem fun F hF => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hF
  refine (kernelFunctions i).smul_mem _ ?_
  obtain ⟨e, hl, hr⟩ := exists_blocks (hL t ht)
  have h := mul_mem_kernelFunctions e (i := i) (hf [] _ fun k => i (e (Sum.inl k)))
    (hg [] _ fun k => i (e (Sum.inr k)))
  convert h using 1
  funext β
  have hmap : ∀ (s : List (Fin m)), s.map (fun k => boundaryPoint V (β k)) =
      List.ofFn fun j => boundaryPoint V (β (s.get j)) := fun s => by
    conv_lhs => rw [← List.ofFn_get s]
    rw [List.map_ofFn]
    rfl
  rw [hmap, hmap]
  simp only [boundaryValue, residualList, List.map_nil, List.nil_append]
  refine congrArg₂ (fun a b => f (List.ofFn a) * g (List.ofFn b)) (funext fun j => ?_)
    (funext fun j => ?_)
  · rw [hl]
  · rw [hr]

/-- **Products keep the kernels.** -/
theorem HasKernels.mul (hf : HasKernels f) (hg : HasKernels g) : HasKernels (mul f g) := by
  intro r
  induction r generalizing f g with
  | nil => exact mul_boundaryValue_nil_mem hf hg
  | cons x r ih =>
    intro m i
    set x' : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point := ⟨Sum.inl x.1, x.2⟩
      with hx'
    have h₁ := ih (hf.insertion x) hg m i
    have h₂ := ih (hf.twist (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x'.1))
      (hg.insertion x) m i
    have h : boundaryValue (BVBFV.mul f g) (x :: r) i =
        boundaryValue (BVBFV.mul (BVBFV.insertion x' f) g) r i +
          boundaryValue (BVBFV.mul
            (BVBFV.twist (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x'.1) f)
            (BVBFV.insertion x' g)) r i := by
      funext β
      simp only [boundaryValue, residualList, List.map_cons, List.cons_append, Pi.add_apply]
      exact mul_cons f g x' _
    rw [h]
    exact (kernelFunctions i).add_mem h₁ h₂

/-- The constant one has kernels. -/
theorem hasKernels_one :
    HasKernels (one : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) := by
  intro r m i
  rcases m with _ | m
  · exact mem_kernelFunctions_zero i _
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    simp [boundaryValue, one]

/-- The powers keep the kernels. -/
theorem HasKernels.pow (hf : HasKernels f) (k : ℕ) : HasKernels (pow f k) := by
  induction k with
  | zero => exact hasKernels_one
  | succ k ih => exact hf.mul ih

/-- The exponential keeps the kernels. -/
theorem HasKernels.exp (hf : HasKernels f) : HasKernels (exp f) := by
  set f₀ : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
    fun k => if k.length = 0 then 0 else f k with hf₀
  have h₀ : HasKernels f₀ := fun r m i => by
    by_cases h : r.length + m = 0
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      simp [boundaryValue, hf₀, residualList, show m = 0 by omega,
        List.length_eq_zero_iff.1 (show r.length = 0 by omega)]
    · convert hf r m i using 1
      funext β
      simp only [boundaryValue, hf₀]
      rw [if_neg]
      simpa [residualList] using h
  intro r m i
  have hsum : HasKernels (∑ k ∈ Finset.range (r.length + m + 1),
      algebraMap ℝ ℂ (k.factorial : ℝ)⁻¹ • BVBFV.pow f₀ k) := by
    refine Finset.sum_induction _ HasKernels (fun a b => HasKernels.add) ?_
      fun k _ => (h₀.pow k).smul _
    exact fun r m i => (kernelFunctions i).zero_mem
  convert hsum r m i using 1
  funext β
  simp [boundaryValue, BVBFV.exp, Finset.sum_apply, residualList, hf₀]

/-- **Products of regular functionals are regular.** -/
theorem IsRegular.mul (hf : IsRegular f) (hg : IsRegular g) : IsRegular (mul f g) :=
  (isRegular_iff _).2 ⟨mul_mem hf.1 hg.1,
    ((isRegular_iff f).1 hf).2.mul ((isRegular_iff g).1 hg).2⟩

/-- **The exponential of a regular functional is regular.** -/
theorem IsRegular.exp (hf : IsRegular f) : IsRegular (exp f) :=
  (isRegular_iff _).2 ⟨exp_mem hf.1, ((isRegular_iff f).1 hf).2.exp⟩

/-- A multiple of a regular functional is regular. -/
theorem IsRegular.smul (hf : IsRegular f) (c : ℂ) : IsRegular (c • f) :=
  (isRegular_iff _).2 ⟨Submodule.smul_mem _ c hf.1, ((isRegular_iff f).1 hf).2.smul c⟩

end

end BVBFV
