/-
Linear vector fields and substitutions of formal functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Mathlib.Tactic.LinearCombination

/-!
# Derivations and substitutions

The derivation of a linear vector field obeys the signed Leibniz rule and sends the exponential
of an even functional `f` to `D f · eᶠ`; the substitution of a linear map of degree zero respects
products and exponentials.

## Main results

* `BVBFV.derivation_cons`, `BVBFV.derivation_mul`, `BVBFV.derivation_exp`.
* `BVBFV.comap_mul`, `BVBFV.comap_exp`.
-/

universe u w u'

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {W' : GradedSpace.{u'}} {R : Type w} [CommRing R] {s : ℤ}

/-- The images of a vector have the shifted degree. -/
theorem GradedMap.degree_of_mem_apply (L : GradedMap W' W s) {x : W'.Point} {y : W.Point}
    (hy : y ∈ L.apply x) : W.degree y.1 = W'.degree x.1 + s := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  exact L.degree_eq x.1 c hc

/-! ### Derivations -/

/-- One more entry in front of the part already passed gives one sign. -/
theorem derivationAux_cons (L : GradedMap W W s) (f : List W.Point → R) (x : W.Point)
    (pre l : List W.Point) :
    derivationAux L f (x :: pre) l =
      koszulSign R s (W.degree x.1) * derivationAux L (insertion x f) pre l := by
  induction l generalizing pre with
  | nil => simp [derivationAux]
  | cons y l ih =>
    simp only [derivationAux, List.cons_append, ih, listDegree_cons, koszulSign_add_right,
      insertion, mul_add, mul_assoc]

/-- A derivation at zero. -/
@[simp]
theorem derivation_nil (L : GradedMap W W s) (f : List W.Point → R) : derivation L f [] = 0 := rfl

/-- **A derivation on a longer list.** -/
theorem derivation_cons (L : GradedMap W W s) (f : List W.Point → R) (x : W.Point)
    (l : List W.Point) :
    derivation L f (x :: l) = ((L.apply x).map fun y => f (y :: l)).sum +
      koszulSign R s (W.degree x.1) * derivation L (insertion x f) l := by
  simp [derivation, derivationAux, derivationAux_cons, GradedSpace.listDegree]

/-- A derivation is additive. -/
theorem derivation_add (L : GradedMap W W s) (f g : List W.Point → R) :
    derivation L (f + g) = derivation L f + derivation L g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    have e : insertion x (f + g) = insertion x f + insertion x g := rfl
    simp only [derivation_cons, e, ih, Pi.add_apply, List.sum_map_add, mul_add]
    ring

/-- A derivation commutes with scalars. -/
theorem derivation_smul (L : GradedMap W W s) (c : R) (f : List W.Point → R) :
    derivation L (c • f) = c • derivation L f := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    have e : insertion x (c • f) = c • insertion x f := rfl
    simp only [derivation_cons, e, ih, Pi.smul_apply, smul_eq_mul, List.sum_map_mul_left]
    ring

/-- A derivation passes a twist at the cost of a sign. -/
theorem derivation_twist (L : GradedMap W W s) (a : ℤ) (f : List W.Point → R) :
    derivation L (twist a f) = koszulSign R a s • twist a (derivation L f) := by
  funext l
  induction l generalizing f with
  | nil => simp [twist]
  | cons x l ih =>
    have hmap : ((L.apply x).map fun y => twist a f (y :: l)) =
        (L.apply x).map fun y => koszulSign R a (W.degree x.1) * koszulSign R a s *
          koszulSign R a (W.listDegree l) * f (y :: l) :=
      List.map_congr_left fun y hy => by
        simp only [twist, listDegree_cons, L.degree_of_mem_apply hy, koszulSign_add_right]
    rw [derivation_cons, hmap, List.sum_map_mul_left, insertion_twist, derivation_smul,
      Pi.smul_apply, ih]
    simp only [Pi.smul_apply, smul_eq_mul, twist, derivation_cons, listDegree_cons,
      koszulSign_add_right]
    ring

/-- The product of a list of functionals summed in the first factor. -/
theorem sum_map_mul_left' {α : Type*} (L : List α) (p : α → List W.Point → R)
    (g : List W.Point → R) (l : List W.Point) :
    (L.map fun a => mul (p a) g l).sum = mul (fun m => (L.map fun a => p a m).sum) g l := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (congrFun (zero_mul' g) l).symm
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (congrFun (add_mul' (p a) _ g) l).symm

/-- The product of a list of functionals summed in the second factor. -/
theorem sum_map_mul_right' {α : Type*} (L : List α) (f : List W.Point → R)
    (p : α → List W.Point → R) (l : List W.Point) :
    (L.map fun a => mul f (p a) l).sum = mul f (fun m => (L.map fun a => p a m).sum) l := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (congrFun (mul_zero' f) l).symm
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (congrFun (mul_add' f (p a) _) l).symm

/-- **The Leibniz rule.** -/
theorem derivation_mul (L : GradedMap W W s) (f g : List W.Point → R) :
    derivation L (mul f g) = mul (derivation L f) g + mul (twist s f) (derivation L g) := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    set a := W.degree x.1
    have hD : ∀ p : List W.Point → R, insertion x (derivation L p) =
        (fun m => ((L.apply x).map fun y => insertion y p m).sum) +
          koszulSign R s a • derivation L (insertion x p) :=
      fun p => funext fun m => derivation_cons L p x m
    have hins : insertion x (mul f g) = mul (insertion x f) g + mul (twist a f) (insertion x g) :=
      funext fun m => mul_cons f g x m
    have hmap : ((L.apply x).map fun y => mul f g (y :: l)) =
        (L.apply x).map fun y => mul (insertion y f) g l + mul (twist (a + s) f) (insertion y g) l :=
      List.map_congr_left fun y hy => by rw [mul_cons, L.degree_of_mem_apply hy]
    rw [derivation_cons, hmap, List.sum_map_add, sum_map_mul_left', sum_map_mul_right', hins,
      derivation_add, Pi.add_apply, ih, ih, derivation_twist, twist_twist]
    simp only [Pi.add_apply]
    rw [mul_cons, mul_cons, hD, hD, insertion_twist, add_mul', mul_add', twist_twist]
    simp only [smul_mul', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [show W.degree x.1 = a from rfl, show s + a = a + s from add_comm s a,
      koszulSign_comm a s]
    linear_combination mul (twist a (derivation L f)) (insertion x g) l *
      koszulSign_mul_self (R := R) s a

variable [Algebra ℝ R]

/-- **A derivation of an exponential**: `D eᶠ = D f · eᶠ` for an even functional. -/
theorem derivation_exp (L : GradedMap W W s) {f : List W.Point → R} (hf : ∀ b, twist b f = f) :
    derivation L (exp f) = mul (derivation L f) (exp f) := by
  funext l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    subst hn
    rcases l with _ | ⟨x, l⟩
    · simp
    · set a := W.degree x.1
      have hpar := twist_insertion_of_twist (m := 0)
        (fun c => by rw [hf c, koszulSign_zero_right, one_smul]) x
      simp only [add_zero] at hpar
      have hmap : ((L.apply x).map fun y => exp f (y :: l)) =
          (L.apply x).map fun y => mul (insertion y f) (exp f) l :=
        List.map_congr_left fun y _ => exp_cons hf y l
      have hx : insertion x (exp f) = mul (insertion x f) (exp f) :=
        funext fun m => exp_cons hf x m
      have hD : insertion x (derivation L f) =
          (fun m => ((L.apply x).map fun y => insertion y f m).sum) +
            koszulSign R s a • derivation L (insertion x f) :=
        funext fun m => derivation_cons L f x m
      have hIH : mul (twist s (insertion x f)) (derivation L (exp f)) l =
          mul (twist s (insertion x f)) (mul (derivation L f) (exp f)) l :=
        mul_congr_right _ l fun m hm => ih m.length (by simp; omega) m rfl
      rw [derivation_cons, hmap, sum_map_mul_left', hx, derivation_mul, Pi.add_apply, hIH,
        mul_cons, hD, add_mul', smul_mul', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx,
        ← mul_assoc' _ (derivation L f), ← mul_assoc' (twist a (derivation L f)), hpar, smul_mul',
        smul_mul', Pi.smul_apply, smul_eq_mul,
        mul_comm_of_twist (m := a) hpar (derivation L f), mul_add, ← mul_assoc (koszulSign R s a),
        koszulSign_mul_self, one_mul, add_assoc]

/-! ### Substitutions -/

omit [Algebra ℝ R] in
/-- A substitution at zero. -/
@[simp]
theorem comap_nil (L : GradedMap W' W 0) (f : List W.Point → R) : comap L f [] = f [] := by
  simp [comap, GradedMap.choices]

omit [Algebra ℝ R] in
/-- A substitution on a longer list. -/
theorem comap_cons (L : GradedMap W' W 0) (f : List W.Point → R) (x : W'.Point)
    (l : List W'.Point) :
    comap L f (x :: l) = ((L.apply x).map fun y => comap L (insertion y f) l).sum := by
  simp only [comap, GradedMap.choices, List.flatMap_def, List.map_flatten, List.map_map,
    List.sum_flatten, Function.comp_def]
  rfl

omit [Algebra ℝ R] in
/-- A substitution is additive. -/
theorem comap_add (L : GradedMap W' W 0) (f g : List W.Point → R) :
    comap L (f + g) = comap L f + comap L g := by
  funext l
  show ((L.choices l).map fun m => f m + g m).sum = _
  rw [List.sum_map_add]
  rfl

omit [Algebra ℝ R] in
/-- A substitution commutes with scalars. -/
theorem comap_smul (L : GradedMap W' W 0) (c : R) (f : List W.Point → R) :
    comap L (c • f) = c • comap L f := by
  funext l
  show ((L.choices l).map fun m => c * f m).sum = _
  rw [List.sum_map_mul_left]
  rfl

omit [Algebra ℝ R] in
/-- A substitution commutes with twists. -/
theorem comap_twist (L : GradedMap W' W 0) (a : ℤ) (f : List W.Point → R) :
    comap L (twist a f) = twist a (comap L f) := by
  funext l
  induction l generalizing f with
  | nil => simp [twist, GradedSpace.listDegree]
  | cons x l ih =>
    simp only [comap_cons, twist, listDegree_cons, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [insertion_twist, comap_smul, Pi.smul_apply, ih, L.degree_of_mem_apply hy, add_zero,
      smul_eq_mul, twist, koszulSign_add_right]
    ring

omit [Algebra ℝ R] in
/-- **A substitution respects products.** -/
theorem comap_mul (L : GradedMap W' W 0) (f g : List W.Point → R) :
    comap L (mul f g) = mul (comap L f) (comap L g) := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    have hins : ∀ p : List W.Point → R, insertion x (comap L p) =
        fun m => ((L.apply x).map fun y => comap L (insertion y p) m).sum :=
      fun p => funext fun m => comap_cons L p x m
    rw [comap_cons, mul_cons, hins, hins, ← sum_map_mul_left', ← sum_map_mul_right',
      ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    rw [show insertion y (mul f g) = mul (insertion y f) g +
        mul (twist (W'.degree x.1) f) (insertion y g) from funext fun m => by
          show mul f g (y :: m) = _
          rw [mul_cons, L.degree_of_mem_apply hy, add_zero]
          rfl,
      comap_add, Pi.add_apply, ih, ih, comap_twist]

/-- **A substitution respects exponentials** of even functionals. -/
theorem comap_exp (L : GradedMap W' W 0) {f : List W.Point → R} (hf : ∀ b, twist b f = f) :
    comap L (exp f) = exp (comap L f) := by
  refine eq_exp (fun b => by rw [← comap_twist, hf]) (by simp) fun x l => ?_
  rw [comap_cons, show insertion x (comap L f) =
      fun m => ((L.apply x).map fun y => comap L (insertion y f) m).sum from
    funext fun m => comap_cons L f x m, ← sum_map_mul_left']
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rw [← comap_mul, show insertion y (exp f) = mul (insertion y f) (exp f) from
    funext fun m => exp_cons hf y m]

end BVBFV
