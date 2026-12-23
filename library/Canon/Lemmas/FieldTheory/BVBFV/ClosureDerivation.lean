/-
Derivations of formal functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Mathlib.Tactic.LinearCombination

/-!
# Derivations of formal functionals

Derivations keep the formal functionals and shift degrees; derivatives of formal functionals are
linear in their direction and commute up to the Koszul sign.

## Main results

* `BVBFV.derivation_mem`
* `BVBFV.insertion_insertion_comm`
* `BVBFV.hasDegree_derivation`
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R] {f g : List W.Point → R}

/-- The sum of two vectors of one part, in the first entry. -/
theorem insertion_add_of_mem (hf : f ∈ formalFunctionals W R) (i : W.Index) (v v' : W.space i) :
    insertion ⟨i, v + v'⟩ f = insertion ⟨i, v⟩ f + insertion ⟨i, v'⟩ f :=
  funext fun l => hf.1 [] l i v v'

/-- A multiple of a vector, in the first entry. -/
theorem insertion_smul_of_mem (hf : f ∈ formalFunctionals W R) (i : W.Index) (c : ℝ)
    (v : W.space i) : insertion ⟨i, c • v⟩ f = algebraMap ℝ R c • insertion ⟨i, v⟩ f := by
  funext l
  rw [algebraMap_smul]
  exact hf.2.1 [] l i c v

/-- Derivatives commute up to the sign of their degrees. -/
theorem insertion_insertion_comm (hf : f ∈ formalFunctionals W R) (x y : W.Point) :
    insertion y (insertion x f) =
      koszulSign R (W.degree x.1) (W.degree y.1) • insertion x (insertion y f) :=
  funext fun l => hf.2.2 [] l x y

/-- A derivation of a formal functional is linear in every entry and graded symmetric. -/
theorem derivation_mem {s : ℤ} (L : GradedMap W W s) (hf : f ∈ formalFunctionals W R) :
    derivation L f ∈ formalFunctionals W R := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · induction pre generalizing f with
    | nil =>
      have e : ((L.apply ⟨i, v + v'⟩).map fun z => f (z :: post)).sum =
          ((L.apply ⟨i, v⟩).map fun z => f (z :: post)).sum +
            ((L.apply ⟨i, v'⟩).map fun z => f (z :: post)).sum := by
        simp only [GradedMap.apply, List.map_map, ← List.sum_map_add]
        exact congrArg List.sum (List.map_congr_left fun k _ => by
          simp only [Function.comp, map_add]
          exact hf.1 [] post k.1 _ _)
      simp only [List.nil_append, derivation_cons, insertion_add_of_mem hf, derivation_add,
        Pi.add_apply, e]
      ring
    | cons z pre ih =>
      have e : ((L.apply z).map fun y => f (y :: (pre ++ ⟨i, v + v'⟩ :: post))).sum =
          ((L.apply z).map fun y => f (y :: (pre ++ ⟨i, v⟩ :: post))).sum +
            ((L.apply z).map fun y => f (y :: (pre ++ ⟨i, v'⟩ :: post))).sum := by
        rw [← List.sum_map_add]
        exact congrArg List.sum (List.map_congr_left fun y _ => hf.1 (y :: pre) post i v v')
      simp only [List.cons_append, derivation_cons, ih (insertion_mem hf z), e]
      ring
  · induction pre generalizing f with
    | nil =>
      have e : ((L.apply ⟨i, c • v⟩).map fun z => f (z :: post)).sum =
          algebraMap ℝ R c * ((L.apply ⟨i, v⟩).map fun z => f (z :: post)).sum := by
        simp only [GradedMap.apply, List.map_map, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun k _ => by
          simp only [Function.comp, map_smul]
          exact (hf.2.1 [] post k.1 c _).trans (Algebra.smul_def _ _))
      simp only [List.nil_append, derivation_cons, insertion_smul_of_mem hf, derivation_smul,
        Pi.smul_apply, smul_eq_mul, e, Algebra.smul_def]
      ring
    | cons z pre ih =>
      have e : ((L.apply z).map fun y => f (y :: (pre ++ ⟨i, c • v⟩ :: post))).sum =
          algebraMap ℝ R c * ((L.apply z).map fun y => f (y :: (pre ++ ⟨i, v⟩ :: post))).sum := by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun y _ =>
          (hf.2.1 (y :: pre) post i c v).trans (Algebra.smul_def _ _))
      simp only [List.cons_append, derivation_cons, ih (insertion_mem hf z), e, Algebra.smul_def]
      ring
  · induction pre generalizing f with
    | nil =>
      have e : ∀ x y : W.Point, ((L.apply x).map fun z => f (z :: y :: post)).sum =
          koszulSign R (W.degree x.1) (W.degree y.1) * koszulSign R s (W.degree y.1) *
            ((L.apply x).map fun z => insertion y f (z :: post)).sum := fun x y => by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun z hz => by
          refine (hf.2.2 [] post z y).trans ?_
          rw [L.degree_of_mem_apply hz, koszulSign_add_left]
          rfl)
      simp only [List.nil_append, derivation_cons, insertion_insertion_comm hf x y,
        derivation_smul, Pi.smul_apply, smul_eq_mul, e x y, e y x,
        koszulSign_comm (W.degree y.1) (W.degree x.1)]
      linear_combination (-(koszulSign R s (W.degree x.1) *
        ((L.apply y).map fun z => insertion x f (z :: post)).sum)) *
          koszulSign_mul_self (R := R) (W.degree x.1) (W.degree y.1)
    | cons z pre ih =>
      have e : ((L.apply z).map fun k => f (k :: (pre ++ x :: y :: post))).sum =
          koszulSign R (W.degree x.1) (W.degree y.1) *
            ((L.apply z).map fun k => f (k :: (pre ++ y :: x :: post))).sum := by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun k _ => hf.2.2 (k :: pre) post x y)
      simp only [List.cons_append, derivation_cons, ih (insertion_mem hf z), e]
      ring

omit [Algebra ℝ R] in
/-- A derivation passes a sum of insertions. -/
theorem derivation_sum_map_insertion {s : ℤ} (L : GradedMap W W s) (f : List W.Point → R)
    (ys : List W.Point) (l : List W.Point) :
    derivation L (fun m => (ys.map fun y => f (y :: m)).sum) l =
      (ys.map fun y => derivation L (insertion y f) l).sum := by
  induction ys with
  | nil =>
    have h : (fun m : List W.Point => ((([] : List W.Point).map fun y => f (y :: m)).sum)) =
        (0 : R) • f := by funext m; simp
    rw [h, derivation_smul]
    simp
  | cons y ys ih =>
    have h : (fun m => ((y :: ys).map fun z => f (z :: m)).sum) =
        insertion y f + fun m => (ys.map fun z => f (z :: m)).sum := rfl
    rw [h, derivation_add, Pi.add_apply, ih]
    rfl

omit [Algebra ℝ R] in
/-- A derivation by a field that raises the degree of coordinates by `s` lowers that of
functionals by `s`. -/
theorem hasDegree_derivation {s m : ℤ} (L : GradedMap W W s) (hf : HasDegree m f) :
    HasDegree (m - s) (derivation L f) := by
  intro l
  induction l generalizing f m with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro hl
    rw [listDegree_cons] at hl
    have hx : HasDegree (m - W.degree x.1) (insertion x f) := fun k hk =>
      hf (x :: k) (by rw [listDegree_cons]; omega)
    rw [derivation_cons, ih hx (by omega), mul_zero, add_zero]
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    exact hf _ (by rw [listDegree_cons, L.degree_of_mem_apply hy]; omega)

end BVBFV
