/-
Functionals of two lists restricted along the divisions of one list.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Splitting

/-!
# Functionals of two lists on one list

A function of two lists that is formal in each, composed with linear maps of degree zero into the
two spaces and summed over the divisions of a list with the Koszul signs, is formal.

## Main definitions

* `FieldTheoryResults.BVBFV.IsBiformal`: formal in each of two lists.
* `FieldTheoryResults.BVBFV.pairSum`: the sum over the divisions.

## Main results

* `FieldTheoryResults.BVBFV.pairSum_mem`

This file contains lemmas and auxiliary definitions only.
-/

universe u v w

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {W : GradedSpace.{u}} {W₁ W₂ : GradedSpace.{v}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- The function of two lists is a formal functional in each. -/
def IsBiformal (w : List W₁.Point → List W₂.Point → R) : Prop :=
  (∀ c, (fun a => w a c) ∈ formalFunctionals W₁ R) ∧ ∀ a, w a ∈ formalFunctionals W₂ R

variable (L₁ : GradedMap W W₁ 0) (L₂ : GradedMap W W₂ 0)

/-- The sum over the divisions of a list of the Koszul sign times the function at the images. -/
def pairSum (w : List W₁.Point → List W₂.Point → R) (l : List W.Point) : R :=
  ((splits R l).map fun s => s.2.2 * comap L₁ (fun a => comap L₂ (w a) s.2.1) s.1).sum

omit [Algebra ℝ R] in
/-- A substitution of a sum over a list of functionals. -/
theorem comap_list_sum {α : Type*} {V : GradedSpace.{v}} (L : GradedMap W V 0) (as : List α)
    (F : α → List V.Point → R) (l : List W.Point) :
    comap L (fun m => (as.map fun a => F a m).sum) l = (as.map fun a => comap L (F a) l).sum := by
  induction as with
  | nil =>
    simp only [List.map_nil, List.sum_nil, comap]
    simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    exact congrFun (comap_add L (F a) _) l

omit [Algebra ℝ R] in
/-- The sum is additive in the function. -/
theorem pairSum_add (w w' : List W₁.Point → List W₂.Point → R) (l : List W.Point) :
    pairSum L₁ L₂ (fun a c => w a c + w' a c) l = pairSum L₁ L₂ w l + pairSum L₁ L₂ w' l := by
  simp only [pairSum, ← List.sum_map_add, ← mul_add]
  refine congrArg List.sum (List.map_congr_left fun s _ => congrArg (s.2.2 * ·) ?_)
  refine Eq.trans ?_ (congrFun (comap_add L₁ _ _) s.1)
  exact congrArg (comap L₁ · s.1) (funext fun a => congrFun (comap_add L₂ (w a) (w' a)) s.2.1)

omit [Algebra ℝ R] in
/-- The sum commutes with multiples of the function. -/
theorem pairSum_mul_left (z : R) (w : List W₁.Point → List W₂.Point → R) (l : List W.Point) :
    pairSum L₁ L₂ (fun a c => z * w a c) l = z * pairSum L₁ L₂ w l := by
  simp only [pairSum, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [mul_left_comm]
  refine congrArg (s.2.2 * ·) (Eq.trans ?_ (congrFun (comap_smul L₁ z _) s.1))
  exact congrArg (comap L₁ · s.1) (funext fun a => congrFun (comap_smul L₂ z (w a)) s.2.1)

omit [Algebra ℝ R] in
/-- **The sum on a longer list**: the entry goes to one side or to the other. -/
theorem pairSum_cons (w : List W₁.Point → List W₂.Point → R) (x : W.Point) (l : List W.Point) :
    pairSum L₁ L₂ w (x :: l) =
      ((L₁.apply x).map fun y => pairSum L₁ L₂ (fun a => w (y :: a)) l).sum +
        ((L₂.apply x).map fun y => pairSum L₁ L₂
          (fun a c => koszulSign R (W.degree x.1) (W₁.listDegree a) * w a (y :: c)) l).sum := by
  rw [pairSum, splits, sum_map_flatMap_pair]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [comap_cons]
    induction L₁.apply x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, List.sum_map_add] at ih ⊢
      rw [ih]
      rfl
  · have h : ∀ s : List W.Point × List W.Point × R,
        koszulSign R (W.degree x.1) (W.listDegree s.1) * s.2.2 *
            comap L₁ (fun a => comap L₂ (w a) (x :: s.2.1)) s.1 =
          ((L₂.apply x).map fun y => s.2.2 * comap L₁ (fun a => comap L₂
            (fun c => koszulSign R (W.degree x.1) (W₁.listDegree a) * w a (y :: c)) s.2.1)
              s.1).sum := by
      intro s
      rw [List.sum_map_mul_left, ← comap_list_sum]
      rw [mul_comm (koszulSign R _ _) s.2.2, mul_assoc]
      refine congrArg (s.2.2 * ·) ?_
      refine ((congrFun (comap_twist L₁ (W.degree x.1)
        (fun a => comap L₂ (w a) (x :: s.2.1))) s.1).symm).trans ?_
      refine congrArg (comap L₁ · s.1) (funext fun a => ?_)
      simp only [twist, comap_cons, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun y _ =>
        (congrFun (comap_smul L₂ _ (insertion y (w a))) s.2.1).symm)
    simp only [h]
    induction L₂.apply x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.sum_map_add] at ih ⊢
      rw [ih]
      rfl

variable {L₁ L₂}

/-- An entry in front on the first side. -/
theorem IsBiformal.insertLeft {w : List W₁.Point → List W₂.Point → R} (hw : IsBiformal w)
    (y : W₁.Point) : IsBiformal fun a => w (y :: a) :=
  ⟨fun c => insertion_mem (hw.1 c) y, fun a => hw.2 (y :: a)⟩

/-- An entry in front on the second side, with the sign of passing the first list. -/
theorem IsBiformal.insertRight {w : List W₁.Point → List W₂.Point → R} (hw : IsBiformal w)
    (d : ℤ) (y : W₂.Point) :
    IsBiformal fun a c => koszulSign R d (W₁.listDegree a) * w a (y :: c) := by
  refine ⟨fun c => twist_mem (hw.1 (y :: c)) d, fun a => ?_⟩
  exact (formalFunctionals W₂ R).smul_mem _ (insertion_mem (hw.2 a) y)

/-- **The sum over the divisions is a formal functional.** -/
theorem pairSum_mem {w : List W₁.Point → List W₂.Point → R} (hw : IsBiformal w) :
    pairSum L₁ L₂ w ∈ formalFunctionals W R := by
  refine ⟨fun pre => ?_, fun pre => ?_, fun pre => ?_⟩
  · induction pre generalizing w with
    | nil =>
      intro post i v v'
      simp only [List.nil_append, pairSum_cons]
      simp only [GradedMap.apply, List.map_map]
      rw [add_add_add_comm, ← List.sum_map_add, ← List.sum_map_add]
      refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun d _ => ?_))
        (congrArg List.sum (List.map_congr_left fun d _ => ?_))
      all_goals
        simp only [Function.comp_apply, map_add]
        rw [← pairSum_add]
        refine congrArg (pairSum L₁ L₂ · post) (funext fun a => funext fun b => ?_)
      · exact (hw.1 b).1 [] a d.1 (d.2 v) (d.2 v')
      · rw [show w a (⟨d.1, d.2 v + d.2 v'⟩ :: b) =
          w a (⟨d.1, d.2 v⟩ :: b) + w a (⟨d.1, d.2 v'⟩ :: b) from (hw.2 a).1 [] b d.1 _ _, mul_add]
    | cons x pre ih =>
      intro post i v v'
      simp only [List.cons_append, pairSum_cons, ih (hw.insertLeft _), ih (hw.insertRight _ _),
        List.sum_map_add]
      abel
  · induction pre generalizing w with
    | nil =>
      intro post i c v
      simp only [List.nil_append, pairSum_cons, GradedMap.apply, List.map_map, Algebra.smul_def,
        mul_add, ← List.sum_map_mul_left]
      refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun d _ => ?_))
        (congrArg List.sum (List.map_congr_left fun d _ => ?_))
      all_goals
        simp only [Function.comp_apply, ← pairSum_mul_left, map_smul]
        refine congrArg (pairSum L₁ L₂ · post) (funext fun a => funext fun b => ?_)
      · exact ((hw.1 b).2.1 [] a d.1 c (d.2 v)).trans (Algebra.smul_def c _)
      · rw [show w a (⟨d.1, c • d.2 v⟩ :: b) = algebraMap ℝ R c * w a (⟨d.1, d.2 v⟩ :: b) from
          ((hw.2 a).2.1 [] b d.1 c (d.2 v)).trans (Algebra.smul_def c _)]
        ring
    | cons x pre ih =>
      intro post i c v
      simp only [List.cons_append, pairSum_cons, ih (hw.insertLeft _), ih (hw.insertRight _ _),
        Algebra.smul_def, List.sum_map_mul_left, mul_add]
  · induction pre generalizing w with
    | nil =>
      intro post x y
      simp only [List.nil_append, pairSum_cons, List.sum_map_add, mul_add]
      have hswap : ∀ {α β : Type v} (A : List α) (B : List β) (F : α → β → R),
          (A.map fun a => (B.map fun b => F a b).sum).sum =
            (B.map fun b => (A.map fun a => F a b).sum).sum := by
        intro α β A B F
        induction A with
        | nil => simp
        | cons a A ih => simp [ih, List.sum_map_add]
      set k := koszulSign R (W.degree x.1) (W.degree y.1)
      have e₁ : ((L₁.apply x).map fun p => ((L₁.apply y).map fun q => pairSum L₁ L₂
            (fun a => w (p :: q :: a)) post).sum).sum =
          k * ((L₁.apply y).map fun q => ((L₁.apply x).map fun p => pairSum L₁ L₂
            (fun a => w (q :: p :: a)) post).sum).sum := by
        rw [hswap, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        rw [← pairSum_mul_left]
        refine congrArg (pairSum L₁ L₂ · post) (funext fun a => funext fun c => ?_)
        have h := (hw.1 c).2.2 [] a p q
        rwa [L₁.degree_of_mem_apply hp, L₁.degree_of_mem_apply hq, add_zero, add_zero] at h
      have e₄ : ((L₂.apply x).map fun p => ((L₂.apply y).map fun q => pairSum L₁ L₂
            (fun a c => koszulSign R (W.degree y.1) (W₁.listDegree a) *
              (koszulSign R (W.degree x.1) (W₁.listDegree a) * w a (p :: q :: c))) post).sum).sum =
          k * ((L₂.apply y).map fun q => ((L₂.apply x).map fun p => pairSum L₁ L₂
            (fun a c => koszulSign R (W.degree x.1) (W₁.listDegree a) *
              (koszulSign R (W.degree y.1) (W₁.listDegree a) * w a (q :: p :: c)))
                post).sum).sum := by
        rw [hswap, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        rw [← pairSum_mul_left]
        refine congrArg (pairSum L₁ L₂ · post) (funext fun a => funext fun c => ?_)
        have h := (hw.2 a).2.2 [] c p q
        rw [L₂.degree_of_mem_apply hp, L₂.degree_of_mem_apply hq, add_zero, add_zero,
          List.nil_append, List.nil_append] at h
        linear_combination (koszulSign R (W.degree y.1) (W₁.listDegree a) *
          koszulSign R (W.degree x.1) (W₁.listDegree a)) * h
      have e₂ : ∀ u v : W.Point, ((L₂.apply v).map fun q => ((L₁.apply u).map fun p => pairSum L₁ L₂
            (fun a c => koszulSign R (W.degree v.1) (W₁.listDegree (p :: a)) *
              w (p :: a) (q :: c)) post).sum).sum =
          koszulSign R (W.degree u.1) (W.degree v.1) *
            ((L₁.apply u).map fun p => ((L₂.apply v).map fun q => pairSum L₁ L₂
              (fun a c => koszulSign R (W.degree v.1) (W₁.listDegree a) * w (p :: a) (q :: c))
                post).sum).sum := by
        intro u v
        rw [hswap, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
        rw [← pairSum_mul_left]
        refine congrArg (pairSum L₁ L₂ · post) (funext fun a => funext fun c => ?_)
        rw [listDegree_cons, L₁.degree_of_mem_apply hp, add_zero, koszulSign_add_right,
          koszulSign_comm (W.degree v.1) (W.degree u.1)]
        ring
      rw [e₁, e₄, e₂ x y, e₂ y x, koszulSign_comm (W.degree y.1) (W.degree x.1)]
      linear_combination
        (-((L₁.apply x).map fun p => ((L₂.apply y).map fun q => pairSum L₁ L₂
          (fun a c => koszulSign R (W.degree y.1) (W₁.listDegree a) * w (p :: a) (q :: c))
            post).sum).sum) * koszulSign_mul_self (R := R) (W.degree x.1) (W.degree y.1)
    | cons z pre ih =>
      intro post x y
      simp only [List.cons_append, pairSum_cons]
      rw [List.map_congr_left fun v _ => ih (hw.insertLeft v) post x y,
        List.map_congr_left fun v _ => ih (hw.insertRight _ v) post x y,
        List.sum_map_mul_left, List.sum_map_mul_left, mul_add]

end FieldTheoryResults.BVBFV
