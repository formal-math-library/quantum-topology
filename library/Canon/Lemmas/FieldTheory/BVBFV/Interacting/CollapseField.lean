/-
Operators that replace a sublist of the variables by one variable.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation

/-!
# Collapsing fields

An odd collapsing field sends each sublist of the variables to a combination of single variables
and constants.  As an operator it is the sum over the sublists, with the Koszul sign of moving them
to the front.  Two such operations on disjoint sublists anticommute, so the square of the operator
only has the terms where the second sublist contains the image of the first; the same holds for
its anticommutator with a derivation, and it anticommutes with a second derivative in variables
that it does not see.

## Main definitions

* `BVBFV.splitSum`: the signed sum over the divisions of a list.
* `BVBFV.collapseField`: the operator of a collapsing field.
* `BVBFV.nestedValue`: one collapse inside another.

## Main results

* `BVBFV.splitSum_assoc`, `BVBFV.splitSum_swap`: divisions into three parts.
* `BVBFV.collapseField_collapseField`: only nested collapses remain in the square.
* `BVBFV.derivation_add_collapseField`: the anticommutator with a derivation.
* `BVBFV.collapseField_insertion_insertion`: the anticommutation with a second derivative.

This file contains lemmas and auxiliary definitions only.
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- The sum over the divisions of a list into two sublists, with their Koszul signs. -/
def splitSum (Φ : List W.Point → List W.Point → R) (l : List W.Point) : R :=
  ((splits R l).map fun s => s.2.2 * Φ s.1 s.2.1).sum

@[simp]
theorem splitSum_nil (Φ : List W.Point → List W.Point → R) : splitSum Φ [] = Φ [] [] := by
  simp [splitSum, splits]

/-- The first entry is in the first sublist or, with a sign, in the second. -/
theorem splitSum_cons (Φ : List W.Point → List W.Point → R) (x : W.Point) (l : List W.Point) :
    splitSum Φ (x :: l) = splitSum (fun S T => Φ (x :: S) T) l +
      splitSum (fun S T => koszulSign R (W.degree x.1) (W.listDegree S) * Φ S (x :: T)) l := by
  simp only [splitSum, splits, sum_map_flatMap_pair]
  exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun s _ => by ring))

/-- Only the divisions of the list count. -/
theorem splitSum_congr {Φ Ψ : List W.Point → List W.Point → R} {l : List W.Point}
    (h : ∀ S T, W.listDegree S + W.listDegree T = W.listDegree l → Φ S T = Ψ S T) :
    splitSum Φ l = splitSum Ψ l :=
  congrArg List.sum (List.map_congr_left fun s hs => by
    rw [h _ _ (length_and_degree_of_mem_splits hs).2])

/-- The sum over divisions is additive. -/
theorem splitSum_add (Φ Ψ : List W.Point → List W.Point → R) (l : List W.Point) :
    splitSum (fun S T => Φ S T + Ψ S T) l = splitSum Φ l + splitSum Ψ l := by
  simp only [splitSum, mul_add, List.sum_map_add]

/-- Scalars come out of the sum over divisions. -/
theorem splitSum_const_mul (c : R) (Φ : List W.Point → List W.Point → R) (l : List W.Point) :
    splitSum (fun S T => c * Φ S T) l = c * splitSum Φ l := by
  rw [splitSum, splitSum, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun s _ => by ring)

/-- A sum of sums over divisions is the sum over divisions of the sums. -/
theorem splitSum_list_sum {α : Type*} (L : List α) (Φ : α → List W.Point → List W.Point → R)
    (l : List W.Point) :
    (L.map fun a => splitSum (Φ a) l).sum =
      splitSum (fun S T => (L.map fun a => Φ a S T).sum) l := by
  induction L with
  | nil => simp [splitSum]
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, splitSum_add]

/-- The sum over the divisions into three parts, the first one taken out first. -/
def tripleSum (Ψ : List W.Point → List W.Point → List W.Point → R) (l : List W.Point) : R :=
  splitSum (fun S T => splitSum (fun S' T' => Ψ S S' T') T) l

/-- The first entry is in one of the three parts. -/
theorem tripleSum_cons (Ψ : List W.Point → List W.Point → List W.Point → R) (x : W.Point)
    (l : List W.Point) :
    tripleSum Ψ (x :: l) = tripleSum (fun S S' T => Ψ (x :: S) S' T) l +
      tripleSum (fun S S' T =>
        koszulSign R (W.degree x.1) (W.listDegree S) * Ψ S (x :: S') T) l +
      tripleSum (fun S S' T => koszulSign R (W.degree x.1) (W.listDegree S) *
        (koszulSign R (W.degree x.1) (W.listDegree S') * Ψ S S' (x :: T))) l := by
  simp only [tripleSum, splitSum_cons, mul_add, splitSum_const_mul, splitSum_add]
  ring

/-- **Dividing twice is dividing in two ways.** -/
theorem splitSum_assoc (Ψ : List W.Point → List W.Point → List W.Point → R) (l : List W.Point) :
    tripleSum Ψ l = splitSum (fun U T => splitSum (fun S S' => Ψ S S' T) U) l := by
  induction l generalizing Ψ with
  | nil => simp [tripleSum]
  | cons x l ih =>
    have e : ∀ U T, koszulSign R (W.degree x.1) (W.listDegree U) *
        splitSum (fun S S' => Ψ S S' (x :: T)) U =
        splitSum (fun S S' => koszulSign R (W.degree x.1) (W.listDegree S) *
          (koszulSign R (W.degree x.1) (W.listDegree S') * Ψ S S' (x :: T))) U := fun U T => by
      rw [← splitSum_const_mul]
      exact splitSum_congr fun S S' h => by rw [← h, koszulSign_add_right, mul_assoc]
    rw [tripleSum_cons, ih, ih, ih, splitSum_cons]
    simp only [splitSum_cons, splitSum_add, e]

/-- **The first two parts may change places**, with the sign of their degrees. -/
theorem splitSum_swap (Ψ : List W.Point → List W.Point → List W.Point → R) (l : List W.Point) :
    tripleSum Ψ l = tripleSum (fun S S' T =>
      koszulSign R (W.listDegree S) (W.listDegree S') * Ψ S' S T) l := by
  induction l generalizing Ψ with
  | nil => simp [tripleSum, GradedSpace.listDegree]
  | cons x l ih =>
    rw [tripleSum_cons, tripleSum_cons, ih (fun S S' T => Ψ (x :: S) S' T),
      ih (fun S S' T => koszulSign R (W.degree x.1) (W.listDegree S) * Ψ S (x :: S') T),
      ih (fun S S' T => koszulSign R (W.degree x.1) (W.listDegree S) *
        (koszulSign R (W.degree x.1) (W.listDegree S') * Ψ S S' (x :: T)))]
    have h := fun a : ℤ => koszulSign_mul_self (R := R) (W.degree x.1) a
    have e₁ : ∀ S S' T, koszulSign R (W.listDegree S) (W.listDegree S') * Ψ (x :: S') S T =
        koszulSign R (W.degree x.1) (W.listDegree S) *
          (koszulSign R (W.listDegree S) (W.listDegree (x :: S')) * Ψ (x :: S') S T) :=
      fun S S' T => by
        rw [listDegree_cons, koszulSign_add_right, koszulSign_comm _ (W.degree x.1)]
        linear_combination (-(koszulSign R (W.listDegree S) (W.listDegree S') *
          Ψ (x :: S') S T)) * h (W.listDegree S)
    have e₂ : ∀ S S' T, koszulSign R (W.listDegree S) (W.listDegree S') *
        (koszulSign R (W.degree x.1) (W.listDegree S') * Ψ S' (x :: S) T) =
        koszulSign R (W.listDegree (x :: S)) (W.listDegree S') * Ψ S' (x :: S) T :=
      fun S S' T => by
        rw [listDegree_cons, koszulSign_add_left]
        ring
    have e₃ : ∀ S S' T, koszulSign R (W.listDegree S) (W.listDegree S') *
        (koszulSign R (W.degree x.1) (W.listDegree S') *
          (koszulSign R (W.degree x.1) (W.listDegree S) * Ψ S' S (x :: T))) =
        koszulSign R (W.degree x.1) (W.listDegree S) *
          (koszulSign R (W.degree x.1) (W.listDegree S') *
            (koszulSign R (W.listDegree S) (W.listDegree S') * Ψ S' S (x :: T))) :=
      fun S S' T => by ring
    simp only [e₁, e₂, e₃]
    ring

/-- The value of a combination of lists of variables on a functional. -/
def listKernelValue (p : List (R × List W.Point)) (f : List W.Point → R) : R :=
  (p.map fun c => c.1 * f c.2).sum

@[simp]
theorem listKernelValue_nil (f : List W.Point → R) : listKernelValue [] f = 0 := rfl

/-- Values which agree on the lists of the combination agree. -/
theorem listKernelValue_congr {p : List (R × List W.Point)} {f g : List W.Point → R}
    (h : ∀ c ∈ p, f c.2 = g c.2) : listKernelValue p f = listKernelValue p g :=
  congrArg List.sum (List.map_congr_left fun c hc => by rw [h c hc])

/-- The value is additive in the functional. -/
theorem listKernelValue_add (p : List (R × List W.Point)) (f g : List W.Point → R) :
    listKernelValue p (fun m => f m + g m) = listKernelValue p f + listKernelValue p g := by
  simp only [listKernelValue, mul_add, List.sum_map_add]

/-- Scalars come out of the value. -/
theorem listKernelValue_const_mul (p : List (R × List W.Point)) (a : R) (f : List W.Point → R) :
    listKernelValue p (fun m => a * f m) = a * listKernelValue p f := by
  rw [listKernelValue, listKernelValue, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun c _ => by ring)

/-- The values on two lists commute. -/
theorem listKernelValue_comm (p q : List (R × List W.Point))
    (g : List W.Point → List W.Point → R) :
    listKernelValue p (fun m => listKernelValue q (g m)) =
      listKernelValue q (fun m' => listKernelValue p fun m => g m m') := by
  induction p with
  | nil => simp [listKernelValue]
  | cons c p ih =>
    calc listKernelValue (c :: p) (fun m => listKernelValue q (g m))
        = c.1 * listKernelValue q (g c.2) +
          listKernelValue p (fun m => listKernelValue q (g m)) := by
          simp [listKernelValue]
      _ = listKernelValue q (fun m' => c.1 * g c.2 m') +
            listKernelValue q (fun m' => listKernelValue p fun m => g m m') := by
          rw [ih, listKernelValue_const_mul]
      _ = _ := by
          rw [← listKernelValue_add]
          exact listKernelValue_congr fun d _ => by simp [listKernelValue]

/-- A sum over divisions moves inside a value. -/
theorem listKernelValue_splitSum (p : List (R × List W.Point))
    (Φ : List W.Point → List W.Point → List W.Point → R) (l : List W.Point) :
    listKernelValue p (fun m => splitSum (Φ m) l) =
      splitSum (fun S T => listKernelValue p fun m => Φ m S T) l := by
  simp only [listKernelValue, ← splitSum_const_mul, splitSum_list_sum]

/-- **The operator of a collapsing field**: on a list, the sum over the sublists of the values on
the list with the image of the sublist in its place at the front. -/
def collapseField (κ : List W.Point → List (R × List W.Point)) (f : List W.Point → R) :
    List W.Point → R :=
  splitSum fun S T => listKernelValue (κ S) fun m => f (m ++ T)

/-- The images have at most one entry and one degree less, or do not count for `f`. -/
def IsOddKernel (κ : List W.Point → List (R × List W.Point)) (f : List W.Point → R) : Prop :=
  ∀ S, ∀ c ∈ κ S, c.2.length ≤ 1 ∧
    (W.listDegree c.2 = W.listDegree S - 1 ∨ ∀ pre post, f (pre ++ (c.2 ++ post)) = 0)

/-- The image of a first collapse inside a second one. -/
def nestedValue (κ : List W.Point → List (R × List W.Point)) (U : List W.Point)
    (g : List W.Point → R) : R :=
  splitSum (fun S S' => listKernelValue (κ S) fun m =>
    match m with
    | [y] => listKernelValue (κ (y :: S')) g
    | _ => 0) U

/-- A sign with an odd difference of exponents. -/
theorem negOnePow_eq_neg_of_sub_odd {a b : ℤ} (h : Odd (a - b)) :
    (((a.negOnePow : ℤˣ) : ℤ) : R) = -(((b.negOnePow : ℤˣ) : ℤ) : R) := by
  rw [show a = (a - b) + b by ring, Int.negOnePow_add, Int.negOnePow_odd _ h]
  push_cast
  ring

/-- Exchanging two lists of one entry at most. -/
theorem apply_append_comm [Algebra ℝ R] {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) {m m' : List W.Point} (hm : m.length ≤ 1)
    (hm' : m'.length ≤ 1) (pre post : List W.Point) :
    f (pre ++ (m ++ (m' ++ post))) =
      koszulSign R (W.listDegree m) (W.listDegree m') * f (pre ++ (m' ++ (m ++ post))) := by
  rcases m with _ | ⟨y, _ | ⟨y', m⟩⟩
  · simp [GradedSpace.listDegree]
  · rcases m' with _ | ⟨z, _ | ⟨z', m'⟩⟩
    · simp [GradedSpace.listDegree]
    · simpa [GradedSpace.listDegree] using hf.2.2 pre post y z
    · simp at hm'
  · simp at hm

/-- **Disjoint collapses of an odd field cancel**: its square is the field of nested collapses. -/
theorem collapseField_collapseField [Algebra ℝ R]
    {κ : List W.Point → List (R × List W.Point)} {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) (hκ : IsOddKernel κ f) (l : List W.Point) :
    collapseField κ (collapseField κ f) l =
      splitSum (fun U T => nestedValue κ U fun m => f (m ++ T)) l := by
  set Ψ : List W.Point → List W.Point → List W.Point → R := fun S S' T =>
    listKernelValue (κ S) fun m => koszulSign R (W.listDegree m) (W.listDegree S') *
      listKernelValue (κ S') fun m' => f (m' ++ (m ++ T))
  have hstep : ∀ S T, (listKernelValue (κ S) fun m => collapseField κ f (m ++ T)) =
      splitSum (fun S' T' => Ψ S S' T') T + splitSum (fun S' T' => listKernelValue (κ S) fun m =>
        match m with
        | [y] => listKernelValue (κ (y :: S')) fun m' => f (m' ++ T')
        | _ => 0) T := by
    intro S T
    simp only [Ψ]
    rw [← listKernelValue_splitSum, ← listKernelValue_splitSum, ← listKernelValue_add]
    refine listKernelValue_congr fun c hc => ?_
    have hlen := (hκ S c hc).1
    rcases c with ⟨a, _ | ⟨y, _ | ⟨y', m⟩⟩⟩
    · simp [collapseField, GradedSpace.listDegree, splitSum]
    · simp only [collapseField, List.singleton_append, splitSum_cons]
      rw [add_comm]
      exact congrArg (· + _) (splitSum_congr fun _ _ _ => by simp [GradedSpace.listDegree])
    · simp at hlen
  have hneg : ∀ S S' T, koszulSign R (W.listDegree S) (W.listDegree S') * Ψ S' S T =
      -1 * Ψ S S' T := by
    intro S S' T
    simp only [Ψ, ← listKernelValue_const_mul]
    rw [listKernelValue_comm]
    refine listKernelValue_congr fun c hc => listKernelValue_congr fun c' hc' => ?_
    obtain ⟨hlen, hdeg⟩ := hκ S c hc
    obtain ⟨hlen', hdeg'⟩ := hκ S' c' hc'
    have hswap : f (c.2 ++ (c'.2 ++ T)) =
        koszulSign R (W.listDegree c.2) (W.listDegree c'.2) * f (c'.2 ++ (c.2 ++ T)) :=
      apply_append_comm hf hlen hlen' [] T
    rcases hdeg with hd | hd
    · rcases hdeg' with hd' | hd'
      · rw [hswap, hd, hd']
        simp only [koszulSign, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
          ← Int.negOnePow_add]
        rw [negOnePow_eq_neg_of_sub_odd (R := R)
          (b := (W.listDegree S - 1) * W.listDegree S') ⟨W.listDegree S * W.listDegree S' -
            W.listDegree S, by ring⟩]
        ring
      · have h1 : f (c'.2 ++ (c.2 ++ T)) = 0 := by simpa using hd' [] (c.2 ++ T)
        have h2 : f (c.2 ++ (c'.2 ++ T)) = 0 := by simpa using hd' c.2 T
        simp [h1, h2]
    · have h1 : f (c'.2 ++ (c.2 ++ T)) = 0 := by simpa using hd c'.2 T
      have h2 : f (c.2 ++ (c'.2 ++ T)) = 0 := by simpa using hd [] (c'.2 ++ T)
      simp [h1, h2]
  have hzero : tripleSum Ψ l = 0 := by
    have h : tripleSum Ψ l = -1 * tripleSum Ψ l := by
      conv_lhs => rw [splitSum_swap]
      simp only [tripleSum, hneg, splitSum_const_mul]
    have h2 : (2 : ℝ) • tripleSum Ψ l = 0 := by
      rw [two_smul]
      linear_combination h
    have h3 := congrArg ((2 : ℝ)⁻¹ • ·) h2
    simpa using h3
  calc collapseField κ (collapseField κ f) l
      = splitSum (fun S T => listKernelValue (κ S) fun m => collapseField κ f (m ++ T)) l := rfl
    _ = tripleSum Ψ l + tripleSum (fun S S' T => listKernelValue (κ S) fun m =>
          match m with
          | [y] => listKernelValue (κ (y :: S')) fun m' => f (m' ++ T)
          | _ => 0) l := by
        simp only [hstep, splitSum_add]
        rfl
    _ = _ := by
        rw [hzero, zero_add, splitSum_assoc]
        rfl

/-- A derivation of a sum over divisions differentiates either part. -/
theorem derivation_splitSum {s : ℤ} (L : GradedMap W W s)
    (Φ : List W.Point → List W.Point → R) (l : List W.Point) :
    derivation L (splitSum Φ) l =
      splitSum (fun S T => derivation L (fun S' => Φ S' T) S +
        koszulSign R s (W.listDegree S) * derivation L (fun T' => Φ S T') T) l := by
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih =>
    set a := W.degree x.1
    have hins : insertion x (splitSum Φ) = splitSum (fun S T => Φ (x :: S) T) +
        splitSum fun S T => koszulSign R a (W.listDegree S) * Φ S (x :: T) :=
      funext fun m => splitSum_cons Φ x m
    have htw : ∀ S T, derivation L (fun S' => koszulSign R a (W.listDegree S') * Φ S' (x :: T)) S =
        koszulSign R a s * (koszulSign R a (W.listDegree S) *
          derivation L (fun S' => Φ S' (x :: T)) S) := fun S T => by
      have h := congrFun (derivation_twist L a fun S' => Φ S' (x :: T)) S
      simp only [Pi.smul_apply, smul_eq_mul, twist] at h
      exact h
    have hsm : ∀ S T, derivation L (fun T' => koszulSign R a (W.listDegree S) * Φ S (x :: T')) T =
        koszulSign R a (W.listDegree S) * derivation L (fun T' => Φ S (x :: T')) T :=
      fun S T => congrFun (derivation_smul L (koszulSign R a (W.listDegree S))
        fun T' => Φ S (x :: T')) T
    have hhead : ((L.apply x).map fun y => splitSum Φ (y :: l)).sum =
        splitSum (fun S T => ((L.apply x).map fun y => Φ (y :: S) T).sum) l +
          splitSum (fun S T => koszulSign R (a + s) (W.listDegree S) *
            ((L.apply x).map fun y => Φ S (y :: T)).sum) l := by
      simp only [splitSum_cons, List.sum_map_add, splitSum_list_sum]
      refine congrArg (_ + ·) (splitSum_congr fun S T _ => ?_)
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun y hy => by
        rw [L.degree_of_mem_apply hy])
    rw [derivation_cons, hhead, hins, derivation_add, Pi.add_apply, ih, ih, splitSum_cons]
    simp only [derivation_cons, htw, hsm, listDegree_cons, mul_add, ← splitSum_const_mul,
      ← splitSum_add]
    refine splitSum_congr fun S T _ => ?_
    have hi : ∀ F : List W.Point → R, insertion x F = fun k => F (x :: k) := fun F => rfl
    simp only [hi, koszulSign_add_left, koszulSign_add_right, koszulSign_comm a s]
    linear_combination (koszulSign R a (W.listDegree S) *
      derivation L (fun S' => Φ S' (x :: T)) S) * koszulSign_mul_self (R := R) s a

/-- A derivation commutes with the values of a combination. -/
theorem derivation_listKernelValue {s : ℤ} (L : GradedMap W W s) (p : List (R × List W.Point))
    (F : List W.Point → List W.Point → R) (T : List W.Point) :
    derivation L (fun T' => listKernelValue p fun m => F m T') T =
      listKernelValue p fun m => derivation L (F m) T := by
  induction p with
  | nil =>
    have h : (fun T' => listKernelValue (W := W) (R := R) [] fun m => F m T') =
        (0 : R) • fun _ : List W.Point => (0 : R) := by
      funext T'
      simp [listKernelValue]
    rw [h, derivation_smul]
    simp [listKernelValue]
  | cons c p ih =>
    have h : (fun T' => listKernelValue (c :: p) fun m => F m T') =
        c.1 • F c.2 + fun T' => listKernelValue p fun m => F m T' := by
      funext T'
      simp [listKernelValue]
    rw [h, derivation_add, derivation_smul, Pi.add_apply, ih]
    simp [listKernelValue]

/-- **The anticommutator with an odd derivation**: either the collapse takes in a differentiated
entry or its image is differentiated. -/
theorem derivation_add_collapseField {s : ℤ} (hs : Odd s) (L : GradedMap W W s)
    {κ : List W.Point → List (R × List W.Point)} {f : List W.Point → R}
    (hκ : IsOddKernel κ f) (l : List W.Point) :
    derivation L (collapseField κ f) l + collapseField κ (derivation L f) l =
      splitSum (fun S T => derivation L (fun S' => listKernelValue (κ S') fun m => f (m ++ T)) S +
        listKernelValue (κ S) fun m =>
          match m with
          | [y] => ((L.apply y).map fun z => f (z :: T)).sum
          | _ => 0) l := by
  rw [collapseField, derivation_splitSum, collapseField, ← splitSum_add]
  refine splitSum_congr fun S T _ => ?_
  rw [derivation_listKernelValue, ← listKernelValue_const_mul, add_assoc, ← listKernelValue_add]
  refine congrArg (_ + ·) (listKernelValue_congr fun c hc => ?_)
  obtain ⟨hlen, hdeg⟩ := hκ S c hc
  have hins : ∀ m : List W.Point, W.listDegree m = W.listDegree S - 1 →
      koszulSign R s (W.listDegree m) = -koszulSign R s (W.listDegree S) := by
    intro m hm
    simp only [koszulSign, hm]
    exact negOnePow_eq_neg_of_sub_odd (by rw [← mul_sub]; simpa using hs.neg)
  rcases c with ⟨a, _ | ⟨y, _ | ⟨y', m⟩⟩⟩
  · rcases hdeg with hd | hd
    · have h := hins [] hd
      simp [GradedSpace.listDegree] at h hd ⊢
      linear_combination (derivation L f T) * h
    · have h0 : f = (0 : R) • f := funext fun k => by simpa using hd [] k
      simp only [List.nil_append]
      rw [h0, derivation_smul]
      simp
  · simp only [List.singleton_append, derivation_cons]
    rcases hdeg with hd | hd
    · have h := hins [y] hd
      simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at h ⊢
      show _ * derivation L (insertion y f) T + _ = _
      linear_combination (derivation L (insertion y f) T) * h
    · have h0 : insertion y f = (0 : R) • insertion y f :=
        funext fun k => by simpa [insertion] using hd [] k
      have hz : derivation L (insertion y f) = 0 := by rw [h0, derivation_smul]; simp
      show _ * derivation L (insertion y f) T + _ = _
      simp [hz]
  · simp at hlen

/-- **A second derivative in unseen variables anticommutes with an odd collapsing field.** -/
theorem collapseField_insertion_insertion [Algebra ℝ R]
    {κ : List W.Point → List (R × List W.Point)} {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) (hκ : IsOddKernel κ f) {a b : W.Point}
    (hab : Odd (W.degree a.1 + W.degree b.1)) (ha : ∀ S, κ (a :: S) = [])
    (hb : ∀ S, κ (b :: S) = []) (l : List W.Point) :
    collapseField κ f (a :: b :: l) + collapseField κ (fun k => f (a :: b :: k)) l = 0 := by
  simp only [collapseField, splitSum_cons, ha, hb, listDegree_cons]
  simp only [listKernelValue_nil, mul_zero, ← splitSum_add, zero_add]
  refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
  simp only [← listKernelValue_const_mul, ← listKernelValue_add]
  rw [show (0 : R) = listKernelValue (κ S) fun _ => 0 by simp [listKernelValue]]
  refine listKernelValue_congr fun c hc => ?_
  obtain ⟨hlen, hdeg⟩ := hκ S c hc
  have h1 : f (c.2 ++ ([a] ++ b :: T)) =
      koszulSign R (W.listDegree c.2) (W.degree a.1) * f ([a] ++ (c.2 ++ b :: T)) := by
    simpa [GradedSpace.listDegree] using apply_append_comm hf hlen (m' := [a]) le_rfl [] (b :: T)
  have h2 : f ([a] ++ (c.2 ++ ([b] ++ T))) =
      koszulSign R (W.listDegree c.2) (W.degree b.1) * f ([a] ++ ([b] ++ (c.2 ++ T))) := by
    simpa [GradedSpace.listDegree] using apply_append_comm hf hlen (m' := [b]) le_rfl [a] T
  simp only [List.singleton_append] at h1 h2
  rw [h1, h2]
  rcases hdeg with hd | hd
  · rw [hd]
    simp only [koszulSign, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [negOnePow_eq_neg_of_sub_odd (R := R) (b := 0)]
    · simp
    · have h := hab.mul (show Odd (2 * W.listDegree S - 1) from ⟨W.listDegree S - 1, by ring⟩)
      convert h using 1
      ring
  · have h0 : f (a :: b :: (c.2 ++ T)) = 0 := by simpa using hd [a, b] T
    simp [h0]

end BVBFV
