/-
Formal functionals of fields on finitely many points.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.FieldTheory.BVBFV.GluedState
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Lemmas.FieldTheoryResults.BVBFV.FinitePoints

/-!
# Formal functionals on finitely many points

On a finite manifold of dimension zero a formal functional of one-letter fields is determined by
its values on the fields that are one at one point.

## Main definitions

* `FieldTheoryResults.BVBFV.PointFunctional.pointFields`: the fields at the points of a tuple.
* `FieldTheoryResults.BVBFV.PointFunctional.endValue`: the value of a field at a point.

## Main results

* `FieldTheoryResults.BVBFV.PointFunctional.map_fields`: the expansion of a functional.
* `FieldTheoryResults.BVBFV.PointFunctional.endValue_pointFields`: the values on point fields.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.PointFunctional

open _root_.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {N : Type} [TopologicalSpace N] [DiscreteTopology N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} {aPart : Set N} {k : ℕ}

/-- A product of two forms without vectors is the product of their values. -/
theorem wedgeValue_pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} (hm : m = 0)
    (x y : HomForm V) (w : Fin m → V) :
    wedgeValue [x, y] w = wedgeValue [x] w * wedgeValue [y] w := by
  subst hm
  obtain ⟨p, g⟩ := x
  rw [wedgeValue_cons_no_vectors, wedgeValue_cons_no_vectors g [], wedgeValue_nil_no_vectors,
    mul_one]

/-- A function on a point is smooth. -/
theorem contDiffOn_point {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E → E') (s : Set E) : ContDiffOn ℝ ∞ f s :=
  (contDiffOn_const (c := f 0)).congr fun u _ => congrArg f (Subsingleton.elim u 0)

theorem wedgeValue_ofFn_append {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (q : Fin m → ℕ) (f : ∀ a, V [⋀^Fin (q a)]→L[ℝ] ℝ) (r : List (HomForm V)) (w : Fin 0 → V) :
    wedgeValue (List.ofFn (fun a => (⟨q a, f a⟩ : HomForm V)) ++ r) w =
      (∏ a, f a fun _ => 0) * wedgeValue r w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.cons_append, wedgeValue_cons_no_vectors,
      ih (fun a => q a.succ) fun a => f a.succ, Fin.prod_univ_succ, mul_assoc]

theorem algebraMap_eq_single (r : ℝ) :
    algebraMap ℝ (LaurentSeries ℂ) r = HahnSeries.single 0 (r : ℂ) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  rfl

theorem coeff_algebraMap_mul (r : ℝ) (x : LaurentSeries ℂ) (e : ℤ) :
    (algebraMap ℝ (LaurentSeries ℂ) r * x).coeff e = (r : ℂ) * x.coeff e := by
  rw [algebraMap_eq_single, HahnSeries.coeff_single_zero_mul]

/-- The coefficient of a product of two series is the sum over all orders of the first. -/
theorem coeff_mul_finsum (x y : LaurentSeries ℂ) (e : ℤ) :
    (x * y).coeff e = ∑ᶠ e₁ : ℤ, x.coeff e₁ * y.coeff (e - e₁) := by
  rw [coeff_mul_eq_sum_Icc (fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi)
    (fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi) e]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  simp only [Function.mem_support, mul_ne_zero_iff] at hi
  have h1 : x.order ≤ i := HahnSeries.order_le_of_coeff_ne_zero hi.1
  have h2 : y.order ≤ e - i := HahnSeries.order_le_of_coeff_ne_zero hi.2
  exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, by linarith⟩)

/-- The finitely many orders of a product. -/
theorem finite_support_mul (x y : LaurentSeries ℂ) (e : ℤ) (c : ℂ) :
    (Function.support fun e₁ => c * (x.coeff e₁ * y.coeff (e - e₁))).Finite := by
  refine (Finset.Icc x.order (e - y.order)).finite_toSet.subset fun i hi => ?_
  simp only [Function.mem_support, mul_ne_zero_iff] at hi
  have h1 : x.order ≤ i := HahnSeries.order_le_of_coeff_ne_zero hi.2.1
  have h2 : y.order ≤ e - i := HahnSeries.order_le_of_coeff_ne_zero hi.2.2
  exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, by linarith⟩)

/-- The kinds of one-letter fields of degree zero. -/
abbrev letterKind (b : Bool) (i : ι) : FieldKind ι :=
  (b, ⟨[i], List.cons_ne_nil _ _⟩, 0)

/-- The fields that are one at the points of a tuple, as variables. -/
def pointFields (aPart : Set N) (b : Fin k → Bool) (i : Fin k → ι) (y : Fin k → N) :
    List (boundarySpace 0 N ι aPart).Point :=
  List.ofFn fun a => ⟨Sum.inr (letterKind (b a) (i a)),
    pointField (bif b a then aPart else aPartᶜ) (y a)⟩

variable {F : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ}

/-- The dependence of a formal functional on one variable. -/
def slot (hF : F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (pre post : List (boundarySpace 0 N ι aPart).Point) (j : FieldKind ι) :
    KindForms 0 N aPart j →+ LaurentSeries ℂ :=
  AddMonoidHom.mk' (fun v => F (pre ++ ⟨Sum.inr j, v⟩ :: post)) fun v v' =>
    hF.1 pre post (Sum.inr j) v v'

omit [T2Space N] [CompactSpace N] in
/-- A formal functional on fields is the combination of its values on point fields. -/
theorem map_fields [Fintype N]
    (hF : F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (pre : List (boundarySpace 0 N ι aPart).Point) (b : Fin k → Bool) (i : Fin k → ι)
    (β : ∀ a, KindForms 0 N aPart (letterKind (b a) (i a))) :
    F (pre ++ List.ofFn fun a => ⟨Sum.inr (letterKind (b a) (i a)), β a⟩) =
      ∑ y : Fin k → N, algebraMap ℝ (LaurentSeries ℂ) (∏ a, pointValue (y a) (β a)) *
        F (pre ++ pointFields aPart b i y) := by
  induction k generalizing pre with
  | zero => simp [pointFields]
  | succ m ih =>
    rw [List.ofFn_succ]
    calc F (pre ++ ⟨Sum.inr (letterKind (b 0) (i 0)), β 0⟩ ::
          List.ofFn fun a => ⟨Sum.inr (letterKind (b a.succ) (i a.succ)), β a.succ⟩)
        = ∑ z, algebraMap ℝ (LaurentSeries ℂ) (pointValue z (β 0)) * slot hF pre
            (List.ofFn fun a => ⟨Sum.inr (letterKind (b a.succ) (i a.succ)), β a.succ⟩)
            (letterKind (b 0) (i 0)) (pointField (bif b 0 then aPart else aPartᶜ) z) := by
          conv_lhs => rw [sum_pointField (β 0)]
          refine (map_sum (slot hF pre _ (letterKind (b 0) (i 0))) _ _).trans ?_
          exact Finset.sum_congr rfl fun z _ =>
            (hF.2.1 pre _ (Sum.inr _) _ _).trans (Algebra.smul_def _ _)
      _ = ∑ z, ∑ y : Fin m → N, algebraMap ℝ (LaurentSeries ℂ)
            (∏ a, pointValue ((Fin.cons z y : Fin (m + 1) → N) a) (β a)) *
            F (pre ++ pointFields aPart b i (Fin.cons z y)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have h := ih (pre ++ [⟨Sum.inr (letterKind (b 0) (i 0)),
            pointField (bif b 0 then aPart else aPartᶜ) z⟩]) (fun a => b a.succ)
            (fun a => i a.succ) fun a => β a.succ
          rw [List.append_assoc, List.singleton_append] at h
          refine (congrArg (algebraMap ℝ (LaurentSeries ℂ) (pointValue z (β 0)) * ·) h).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← mul_assoc, ← map_mul, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, pointFields, List.ofFn_succ,
            List.append_assoc, List.singleton_append]
      _ = _ := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ => N) _ _ fun p => rfl

omit [T2Space N] [CompactSpace N] in
/-- A formal functional vanishes on point fields of which one is off its part. -/
theorem map_pointFields_eq_zero
    (hF : F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (b : Fin k → Bool) (i : Fin k → ι) {y : Fin k → N} {a : Fin k}
    (ha : y a ∉ bif b a then aPart else aPartᶜ) : F (pointFields aPart b i y) = 0 := by
  have h0 : pointField (bif b a then aPart else aPartᶜ) (y a) = 0 := by
    refine Subtype.ext (funext fun z => ContinuousAlternatingMap.ext fun v => ?_)
    simp [pointField, ha]
  have hm : (⟨Sum.inr (letterKind (b a) (i a)),
      pointField (bif b a then aPart else aPartᶜ) (y a)⟩ : (boundarySpace 0 N ι aPart).Point) ∈
      pointFields aPart b i y := (List.mem_ofFn' ..).2 ⟨a, rfl⟩
  obtain ⟨pre, post, hl⟩ := List.append_of_mem hm
  rw [hl, h0]
  exact (slot hF pre post (letterKind (b a) (i a))).map_zero

open scoped Classical in
/-- The value at `z` of a field of the letter `j`, times `c`, in the order `p` of `ħ`. -/
def endValue (aPart : Set N) (j : ι) (z : N) (p : ℤ) (c : ℂ) :
    List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ
  | [⟨Sum.inr (b, I, q), α⟩] => if I.1 = [j] then HahnSeries.single p
      (c * (((show sideForms 0 N (bif b then aPart else aPartᶜ) q from α).1 z fun _ => 0 : ℝ) : ℂ))
      else 0
  | _ => 0

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
theorem endValue_of_length (j : ι) (z : N) (p : ℤ) (c : ℂ)
    {l : List (boundarySpace 0 N ι aPart).Point} (h : l.length ≠ 1) :
    endValue aPart j z p c l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · exact absurd rfl h
  · obtain ⟨_ | _, a⟩ := x <;> rfl

omit [DiscreteTopology N] [T2Space N] [CompactSpace N] in
/-- The value at a point is a formal functional. -/
theorem endValue_mem (j : ι) (z : N) (p : ℤ) (c : ℂ) :
    endValue aPart j z p c ∈
      formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · by_cases h : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := h
      rcases i with i | ⟨b, I, q⟩
      · exact (add_zero _).symm
      simp only [List.nil_append, endValue]
      split_ifs
      · rw [← HahnSeries.single_add, ← mul_add, ← Complex.ofReal_add]
        rfl
      · simp
    · rw [endValue_of_length, endValue_of_length, endValue_of_length, add_zero] <;>
        (simp only [List.length_append, List.length_cons]; intro hl
         exact h ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩)
  · by_cases h : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := h
      rcases i with i | ⟨b, I, q⟩
      · exact ((Algebra.smul_def _ _).trans (mul_zero _)).symm
      simp only [List.nil_append, endValue]
      split_ifs
      · rw [Algebra.smul_def, algebraMap_eq_single]
        erw [HahnSeries.single_mul_single]
        rw [zero_add, mul_left_comm (r : ℂ), ← Complex.ofReal_mul]
        rfl
      · exact ((Algebra.smul_def _ _).trans (mul_zero _)).symm
    · rw [endValue_of_length, endValue_of_length, Algebra.smul_def, mul_zero] <;>
        (simp only [List.length_append, List.length_cons]; intro hl
         exact h ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩)
  · rw [endValue_of_length, endValue_of_length, mul_zero] <;> simp <;> omega

omit [T2Space N] [CompactSpace N] in
open scoped Classical in
theorem endValue_pointFields (j : ι) (z : N) (p : ℤ) (c : ℂ) (b : Fin 1 → Bool) (i : Fin 1 → ι)
    (y : Fin 1 → N) :
    endValue aPart j z p c (pointFields aPart b i y) =
      if i 0 = j ∧ z = y 0 ∧ (bif b 0 then z ∈ aPart else z ∉ aPart) then HahnSeries.single p c
      else 0 := by
  simp only [pointFields, List.ofFn_succ, List.ofFn_zero, endValue, letterKind]
  by_cases hi : i 0 = j
  · by_cases hz : z = y 0
    · cases hb : b 0 <;> simp [hi, hz, pointField] <;> split_ifs <;> simp
    · simp [hi, hz, pointField]
  · simp [hi]

open IntervalModel

/-- The orientation of the two ends. -/
abbrev oEnds : Manifold.Orientation (𝓡 0) Ends :=
  (interval ∅).boundaryOrientation

/-- The left end. -/
abbrev leftEnd : Ends :=
  Sum.inl 0

/-- The right end. -/
abbrev rightEnd : Ends :=
  Sum.inr 0

open scoped Classical in
/-- The product of the values at the two ends. -/
theorem mul_endValue_pointFields (aPart : Set Ends) (b : Fin 2 → Bool) (y : Fin 2 → Ends) :
    mul (endValue aPart () leftEnd 0 1) (endValue aPart () rightEnd 0 1)
        (pointFields aPart b (fun _ => ()) y) =
      endValue aPart () leftEnd 0 1 (pointFields aPart ![b 0] (fun _ => ()) ![y 0]) *
          endValue aPart () rightEnd 0 1 (pointFields aPart ![b 1] (fun _ => ()) ![y 1]) -
        endValue aPart () leftEnd 0 1 (pointFields aPart ![b 1] (fun _ => ()) ![y 1]) *
          endValue aPart () rightEnd 0 1 (pointFields aPart ![b 0] (fun _ => ()) ![y 0]) := by
  have hk : ∀ d d' : Bool, koszulSign (LaurentSeries ℂ)
      (compositeDegree 0 d 1 - (0 : ℕ)) (compositeDegree 0 d' 1 - (0 : ℕ)) = -1 := by
    intro d d'
    cases d <;> cases d' <;> simp [koszulSign, compositeDegree]
  simp only [pointFields, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero]
  simp only [mul, splits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
    endValue_of_length (l := []) _ _ _ _ (by simp), mul_zero, zero_mul,
    GradedSpace.listDegree, mul_one, zero_add]
  have hk0 : ∀ a, koszulSign (LaurentSeries ℂ) a 0 = 1 := fun a => by simp [koszulSign]
  rw [hk0, one_mul]
  refine (add_comm _ _).trans ((congrArg₂ (· + ·) rfl ?_).trans (sub_eq_add_neg _ _).symm)
  refine (congrArg (· * _) ((hk (b 0) (b 1)))).trans (neg_one_mul _)

end FieldTheoryResults.BVBFV.PointFunctional

end
