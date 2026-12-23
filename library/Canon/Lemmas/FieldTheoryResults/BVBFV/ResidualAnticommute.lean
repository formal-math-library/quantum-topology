/-
The boundary operator and odd operators in the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareKernel

/-!
# Operators in the residual fields anticommute with the boundary operator

The Laplacian and the derivation by an odd linear field on the residual coordinates anticommute
with the two parts of the boundary operator: the differential of the composite fields and the
collapsing field, neither of which sees a residual coordinate.  The Laplacian squares to zero.

## Main definitions

* `FieldTheoryResults.BVBFV.IsResidualField`: a linear field between residual coordinates.
* `FieldTheoryResults.BVBFV.truncatedOperator`: `Ω` up to an order.

## Main results

* `FieldTheoryResults.BVBFV.truncatedOperator_residualLaplacian`
* `FieldTheoryResults.BVBFV.truncatedOperator_derivation`
* `FieldTheoryResults.BVBFV.residualLaplacian_residualLaplacian`
* `FieldTheoryResults.BVBFV.residualLaplacian_derivation`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {s : ℤ}

/-- Two linear fields of one degree together. -/
def fieldSum (L L' : GradedMap W W s) : GradedMap W W s where
  components i := L.components i ++ L'.components i
  degree_eq i c hc := (List.mem_append.1 hc).elim (L.degree_eq i c) (L'.degree_eq i c)

/-- The derivation of two fields together is the sum of the derivations. -/
theorem derivation_fieldSum (L L' : GradedMap W W s) (f : List W.Point → R) (l : List W.Point) :
    derivation (fieldSum L L') f l = derivation L f l + derivation L' f l := by
  induction l generalizing f with
  | nil => exact (add_zero (0 : R)).symm
  | cons x l ih =>
    rw [derivation_cons, derivation_cons, derivation_cons, ih,
      show (fieldSum L L').apply x = L.apply x ++ L'.apply x from List.map_append,
      List.map_append, List.sum_append]
    ring

/-- The derivation of zero is zero. -/
theorem derivation_zero_functional (L : GradedMap W W s) :
    derivation L (0 : List W.Point → R) = 0 := by
  simpa using derivation_smul L (0 : R) (0 : List W.Point → R)

/-- A derivation commutes with finite sums. -/
theorem derivation_finset_sum {α : Type*} (L : GradedMap W W s) (A : Finset α)
    (f : α → List W.Point → R) (l : List W.Point) :
    derivation L (fun k => ∑ a ∈ A, f a k) l = ∑ a ∈ A, derivation L (f a) l := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun (derivation_zero_functional L) l
  | insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun k => f a k + ∑ b ∈ A, f b k) = f a + fun k => ∑ b ∈ A, f b k from rfl,
      derivation_add, Pi.add_apply, ih]

/-- The operator of a collapsing field commutes with finite sums. -/
theorem collapseField_finset_sum {α : Type*} (κ : List W.Point → List (R × List W.Point))
    (A : Finset α) (f : α → List W.Point → R) (l : List W.Point) :
    collapseField κ (fun k => ∑ a ∈ A, f a k) l = ∑ a ∈ A, collapseField κ (f a) l := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := congrFun (collapseField_smul κ (0 : R) (0 : List W.Point → R)) l
    simp only [zero_smul, Pi.zero_apply] at h
    exact h
  | insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun k => f a k + ∑ b ∈ A, f b k) = f a + fun k => ∑ b ∈ A, f b k from rfl,
      collapseField_add, Pi.add_apply, ih]

/-- A derivation that maps marked entries to marked entries and kills the others kills the
functions that vanish at marked entries. -/
theorem derivation_eq_zero_of_marked {p : W.Point → Prop} (L : GradedMap W W s)
    (hpos : ∀ x, p x → ∀ y ∈ L.apply x, p y) (hneg : ∀ x, ¬p x → L.apply x = [])
    {f : List W.Point → R} (hf : ∀ m, (∃ x ∈ m, p x) → f m = 0) (l : List W.Point) :
    derivation L f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [derivation_cons,
      ih (f := insertion x f) fun m ⟨y, hy, hp⟩ => hf _ ⟨y, List.mem_cons_of_mem _ hy, hp⟩,
      mul_zero, add_zero]
    by_cases hx : p x
    · exact List.sum_eq_zero fun t ht => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        exact hf _ ⟨y, List.mem_cons_self, hpos x hx y hy⟩
    · simp [hneg x hx]

variable [Algebra ℝ R]

/-- A number that is its own negative is zero. -/
theorem eq_zero_of_eq_neg_self {x : R} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    linear_combination h
  have h3 := congrArg ((2 : ℝ)⁻¹ • ·) h2
  simpa using h3

/-- Two pairs of entries change places with the sign of their degrees. -/
theorem apply_swap_pairs {f : List W.Point → R} (hf : f ∈ formalFunctionals W R)
    (a b a' b' : W.Point) (l : List W.Point) :
    f (a :: b :: a' :: b' :: l) =
      koszulSign R (W.degree a.1 + W.degree b.1) (W.degree a'.1 + W.degree b'.1) *
        f (a' :: b' :: a :: b :: l) := by
  have h₁ := hf.2.2 [a] (b' :: l) b a'
  have h₂ := hf.2.2 [] (b :: b' :: l) a a'
  have h₃ := hf.2.2 [a', a] l b b'
  have h₄ := hf.2.2 [a'] (b :: l) a b'
  simp only [List.nil_append, List.cons_append] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  simp only [koszulSign_add_left, koszulSign_add_right]
  ring

end General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

/-- A linear field that takes residual coordinates to residual coordinates and kills the composite
fields. -/
def IsResidualField (L : GradedMap (G.variables ι) (G.variables ι) (-1)) : Prop :=
  ∀ i, ∀ e ∈ L.components i, CompositeIndex.block? i = none ∧ CompositeIndex.block? e.1 = none

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Such a field keeps residual variables and kills composite fields. -/
theorem IsResidualField.apply {L : GradedMap (G.variables ι) (G.variables ι) (-1)}
    (hL : IsResidualField L) :
    (∀ x : (G.variables ι).Point, ∀ y ∈ L.apply x, CompositeIndex.block? y.1 = none) ∧
      ∀ x : (G.variables ι).Point, CompositeIndex.block? x.1 ≠ none → L.apply x = [] := by
  refine ⟨fun x y hy => ?_, fun x hx => List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_⟩ <;>
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  · exact (hL _ e he).2
  · exact hx (hL _ e he).1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two coordinates of a pair have degrees with odd sum. -/
theorem degree_residualPoint_add (i : ι) (r : G.Res) :
    (G.variables ι).degree (residualPoint G false i r).1 +
      (G.variables ι).degree (residualPoint G true i r).1 = -1 := by
  show ((G.deg r : ℤ) - 2) + (1 - (G.deg r : ℤ)) = -1
  ring

variable [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The Laplacian is additive. -/
theorem residualLaplacian_add (f g : List (G.variables ι).Point → StateRing) :
    residualLaplacian G (f + g) = residualLaplacian G f + residualLaplacian G g := by
  funext l
  simp only [residualLaplacian, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The Laplacian commutes with scalars. -/
theorem residualLaplacian_smul (a : StateRing) (f : List (G.variables ι).Point → StateRing) :
    residualLaplacian G (a • f) = a • residualLaplacian G f := by
  funext l
  simp only [residualLaplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Agreement to an order is kept by the Laplacian. -/
theorem agreeUpTo_residualLaplacian {K : ℕ} {f g : List (G.variables ι).Point → StateRing}
    (h : ∀ l, AgreeUpTo K (f l) (g l)) (l : List (G.variables ι).Point) :
    AgreeUpTo K (residualLaplacian G f l) (residualLaplacian G g l) := fun j hj => by
  simp only [residualLaplacian, map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => (h _).mul_left _ j hj

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The Laplacian squares to zero.** -/
theorem residualLaplacian_residualLaplacian {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) :
    residualLaplacian G (residualLaplacian G f) = 0 := by
  funext l
  refine eq_zero_of_eq_neg_self ?_
  simp only [residualLaplacian, Finset.mul_sum, ← Fintype.sum_prod_type']
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1),
    fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk]
  rw [apply_swap_pairs hf, degree_residualPoint_add, degree_residualPoint_add,
    show koszulSign StateRing (-1) (-1) = -1 by simp [koszulSign]]
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The Laplacian anticommutes with a derivation** on a function that vanishes when one of a
pair is differentiated next to the other. -/
theorem residualLaplacian_derivation (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    {f : List (G.variables ι).Point → StateRing}
    (hpair : ∀ i r l, (∀ y ∈ L.apply (residualPoint G false i r),
        f (y :: residualPoint G true i r :: l) = 0) ∧
      ∀ y ∈ L.apply (residualPoint G true i r), f (residualPoint G false i r :: y :: l) = 0)
    (l : List (G.variables ι).Point) :
    residualLaplacian G (derivation L f) l + derivation L (residualLaplacian G f) l = 0 := by
  have hlin : derivation L (residualLaplacian G f) l = ∑ i : ι, ∑ r : G.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) *
        derivation L
          (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l := by
    refine (derivation_finset_sum L _ _ l).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (derivation_finset_sum L _ _ l).trans (Finset.sum_congr rfl fun r _ => ?_)
    exact congrFun (derivation_smul L _
      fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l
  rw [hlin, residualLaplacian, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [derivation_cons, derivation_cons, ← mul_add]
  refine mul_eq_zero_of_right _ ?_
  rw [List.sum_eq_zero fun t ht => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      exact (hpair i r l).1 y hy,
    List.sum_eq_zero fun t ht => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      exact (hpair i r l).2 y hy, zero_add, zero_add, ← mul_assoc, ← koszulSign_add_right,
    degree_residualPoint_add, show koszulSign StateRing (-1) (-1) = -1 by simp [koszulSign]]
  show -1 * derivation L (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l
    + _ = 0
  ring

variable (V : Interaction n M ι) (G) (hA : IsClopen G.aPart)
  [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)

/-- `Ω` to the order `K`: the derivation of the differential and the operator of the collapses. -/
def truncatedOperator (f : List (G.variables ι).Point → StateRing) :
    List (G.variables ι).Point → StateRing :=
  constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 • derivation (boundaryMap G hA) f +
    collapseField (operatorKernel V G oN K) f

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The truncated operator is linear. -/
theorem truncatedOperator_smul_add (a b : StateRing)
    (f g : List (G.variables ι).Point → StateRing) :
    truncatedOperator G V hA oN K (a • f + b • g) =
      a • truncatedOperator G V hA oN K f + b • truncatedOperator G V hA oN K g := by
  funext l
  simp only [truncatedOperator, derivation_add, derivation_smul, collapseField_add,
    collapseField_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- Agreement to the order is kept by the truncated operator. -/
theorem agreeUpTo_truncatedOperator {f g : List (G.variables ι).Point → StateRing}
    (h : ∀ l, AgreeUpTo K (f l) (g l)) (l : List (G.variables ι).Point) :
    AgreeUpTo K (truncatedOperator G V hA oN K f l) (truncatedOperator G V hA oN K g l) :=
  fun j hj => by
    simp only [truncatedOperator, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
    exact congrArg₂ (· + ·) ((AgreeUpTo.derivation _ h l).mul_left _ j hj)
      (AgreeUpTo.collapseField _ h l j hj)

variable {G} (hn : n ≠ 0) {f : List (G.variables ι).Point → StateRing}
  (hf : f ∈ formalFunctionals (G.variables ι) StateRing)

include hn hf

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The Laplacian anticommutes with `Ω`.** -/
theorem truncatedOperator_residualLaplacian (l : List (G.variables ι).Point) :
    truncatedOperator G V hA oN K (residualLaplacian G f) l +
      residualLaplacian G (truncatedOperator G V hA oN K f) l = 0 := by
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := boundaryMap (ι := ι) G hA
  set κ := operatorKernel V G oN K
  have h₁ : residualLaplacian G (derivation D f) l + derivation D (residualLaplacian G f) l = 0 :=
    residualLaplacian_derivation D (fun i r m => ⟨fun y hy => absurd hy List.not_mem_nil,
      fun y hy => absurd hy List.not_mem_nil⟩) l
  have h₂ : residualLaplacian G (collapseField κ f) l +
      collapseField κ (residualLaplacian G f) l = 0 := by
    have hlin : collapseField κ (residualLaplacian G f) l = ∑ i : ι, ∑ r : G.Res,
        koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) * collapseField κ
          (fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l := by
      refine (collapseField_finset_sum κ _ _ l).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine (collapseField_finset_sum κ _ _ l).trans (Finset.sum_congr rfl fun r _ => ?_)
      exact congrFun (collapseField_smul κ _
        fun k => f (residualPoint G false i r :: residualPoint G true i r :: k)) l
    rw [hlin, residualLaplacian, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← mul_add, collapseField_insertion_insertion hf
      (isOddKernel_operatorKernel V G hn oN K hf) (by
        rw [degree_residualPoint_add]; exact odd_neg_one)
      (fun S => operatorKernel_eq_nil_of_mem V G oN K ⟨_, List.mem_cons_self, rfl⟩)
      (fun S => operatorKernel_eq_nil_of_mem V G oN K ⟨_, List.mem_cons_self, rfl⟩), mul_zero]
  simp only [truncatedOperator, residualLaplacian_add, residualLaplacian_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination c * h₁ + h₂

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **A derivation in the residual fields anticommutes with `Ω`.** -/
theorem truncatedOperator_derivation (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hL : IsResidualField L)
    (hLL : ∀ i, ∀ e ∈ L.components i, ∀ e' ∈ L.components e.1, e'.2 ∘ₗ e.2 = 0)
    (l : List (G.variables ι).Point) :
    truncatedOperator G V hA oN K (derivation L f) l +
      derivation L (truncatedOperator G V hA oN K f) l = 0 := by
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := boundaryMap (ι := ι) G hA
  set κ := operatorKernel V G oN K
  have hsq : ∀ i, ∀ e ∈ D.components i, ∀ e' ∈ D.components e.1, e'.2 ∘ₗ e.2 = 0 := by
    intro i e he e' he'
    rcases i with i | ⟨inA, I, q⟩
    · exact absurd he List.not_mem_nil
    obtain rfl := List.mem_singleton.1 he
    obtain rfl := List.mem_singleton.1 he'
    exact signedDerivativeLinear_comp (isClosed_part G hA inA) _ _ q
  have hD : ∀ i, ∀ e ∈ D.components i,
      CompositeIndex.block? i ≠ none ∧ CompositeIndex.block? e.1 ≠ none := by
    intro i e he
    rcases i with i | ⟨inA, I, q⟩
    · exact absurd he List.not_mem_nil
    obtain rfl := List.mem_singleton.1 he
    exact ⟨Option.some_ne_none _, Option.some_ne_none _⟩
  have h₁ : derivation D (derivation L f) l + derivation L (derivation D f) l = 0 := by
    have h := congrFun (derivation_derivation odd_neg_one (fieldSum L D)
      (fun i e he e' he' => ?_) hf) l
    · have e : derivation (fieldSum L D) f = derivation L f + derivation D f :=
        funext (derivation_fieldSum L D f)
      rw [e, derivation_add, Pi.add_apply, derivation_fieldSum, derivation_fieldSum,
        congrFun (derivation_derivation odd_neg_one L hLL hf) l,
        congrFun (derivation_derivation odd_neg_one D hsq hf) l] at h
      simpa [add_comm] using h
    · rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 he' with he' | he'
      · exact hLL i e he e' he'
      · exact absurd (hL i e he).2 (hD _ e' he').1
      · exact absurd (hL _ e' he').1 (hD i e he).2
      · exact hsq i e he e' he'
  have h₂ : derivation L (collapseField κ f) l + collapseField κ (derivation L f) l = 0 := by
    rw [derivation_add_collapseField odd_neg_one L (isOddKernel_operatorKernel V G hn oN K hf) l]
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    rw [derivation_eq_zero_of_marked (p := fun x => CompositeIndex.block? x.1 = none) L
      (fun x _ y hy => hL.apply.1 x y hy) (fun x hx => hL.apply.2 x hx)
      (fun m hm => by rw [operatorKernel_eq_nil_of_mem V G oN K hm, listKernelValue_nil]), zero_add]
    refine listKernelValue_eq_zero _ fun e he => ?_
    rcases shape_of_mem_operatorKernel V G oN K he with h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    simp [hL.apply.2 (wordPoint inA J q α) (Option.some_ne_none _)]
  simp only [truncatedOperator, derivation_add, derivation_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination c * h₁ + h₂

end FieldTheoryResults.BVBFV
