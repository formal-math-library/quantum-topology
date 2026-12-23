/-
The sums over the splittings of a list of inputs, and the terms of the algebra.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.PathSum
import Mathlib.Tactic.Abel

/-!
# The calculus of families indexed by lists of inputs

The sum over splittings is an associative product of families of maps, and the terms of the
algebra are a derivation for it.  Multilinearity over the ground ring and vanishing on the unit
pass to sums and products.

## Main results

* `BorderedFloer.splitSum_assoc`: associativity.
* `BorderedFloer.algebraTerms_splitSum`: the Leibniz rule.
* `BorderedFloer.IsBalanced.splitSum`: products of balanced families are balanced.
-/

open FurtherNotions

namespace BorderedFloer

variable {A : Type*} {G G' G'' G''' : Type*}

section Product

variable (f f₁ f₂ : List A → G → G' →₀ ZMod 2) (g g₁ g₂ : List A → G' → G'' →₀ ZMod 2)

/-- The product on the empty list. -/
theorem splitSum_nil : splitSum f g [] = rowMul (f []) (g []) := by
  simp [splitSum_eq_sum]

/-- The product is additive in the first factor. -/
theorem splitSum_add_left (as : List A) :
    splitSum (f₁ + f₂) g as = splitSum f₁ g as + splitSum f₂ g as := by
  simp [splitSum_eq_sum, add_rowMul, Finset.sum_add_distrib]

/-- The product is additive in the second factor. -/
theorem splitSum_add_right (as : List A) :
    splitSum f (g₁ + g₂) as = splitSum f g₁ as + splitSum f g₂ as := by
  simp [splitSum_eq_sum, rowMul_add, Finset.sum_add_distrib]

/-- The product with a vanishing first factor. -/
theorem splitSum_zero_left (as : List A) :
    splitSum (0 : List A → G → G' →₀ ZMod 2) g as = 0 := by
  simp [splitSum_eq_sum]

/-- The product with a vanishing second factor. -/
theorem splitSum_zero_right (as : List A) :
    splitSum f (0 : List A → G' → G'' →₀ ZMod 2) as = 0 := by
  simp [splitSum_eq_sum]

/-- A constant map in front of the first factor comes out of the product. -/
theorem splitSum_mul_left {H : Type*} (f : List A → G → G' →₀ ZMod 2)
    (g : List A → G' → G'' →₀ ZMod 2) (m : H → G →₀ ZMod 2) (as : List A) :
    splitSum (fun l => rowMul m (f l)) g as = rowMul m (splitSum f g as) := by
  simp [splitSum_eq_sum, rowMul_sum, rowMul_assoc]

/-- A first factor without inputs multiplies the second from the left. -/
theorem splitSum_eq_nil_mul (hf : ∀ as ≠ [], f as = 0) (as : List A) :
    splitSum f g as = rowMul (f []) (g as) := by
  rw [splitSum_eq_sum, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    rw [hf _ fun e => ?_, zero_rowMul]
    have := congrArg List.length e
    simp only [List.length_take, List.length_nil] at this
    omega
  · simp

/-- A second factor without inputs multiplies the first from the right. -/
theorem splitSum_eq_mul_nil (hg : ∀ as ≠ [], g as = 0) (as : List A) :
    splitSum f g as = rowMul (f as) (g []) := by
  rw [splitSum_eq_sum, Finset.sum_eq_single as.length]
  · simp
  · intro j hj hj'
    rw [Finset.mem_range] at hj
    rw [hg _ fun e => ?_, rowMul_zero]
    rw [List.drop_eq_nil_iff] at e
    omega
  · simp

/-- The product of families is associative. -/
theorem splitSum_assoc (h : List A → G'' → G''' →₀ ZMod 2) (as : List A) :
    splitSum (splitSum f g) h as = splitSum f (splitSum g h) as := by
  induction as generalizing f g with
  | nil => simp [splitSum_nil, rowMul_assoc]
  | cons a as ih =>
    have e : (fun l => splitSum f g (a :: l)) =
        (fun l => rowMul (f []) (g (a :: l))) + splitSum (fun l => f (a :: l)) g :=
      funext fun l => splitSum_cons f g a l
    rw [splitSum_cons, e, splitSum_add_left, ih, splitSum_cons f]
    rw [splitSum_mul_left, splitSum_nil, splitSum_cons g, rowMul_add, rowMul_assoc, add_assoc]

end Product

section Algebra

variable [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  (D : GroundedDGA A I)

/-- Without inputs there are no terms of the algebra. -/
theorem algebraTerms_nil (f : List A → G → G' →₀ ZMod 2) : algebraTerms D f [] = 0 := by
  simp [algebraTerms]

/-- The terms of the algebra at a single input. -/
theorem algebraTerms_singleton (f : List A → G → G' →₀ ZMod 2) (a : A) :
    algebraTerms D f [a] = f [D.d a] := by
  simp [algebraTerms]

/-- The terms of the algebra with at least two inputs. -/
theorem algebraTerms_cons (f : List A → G → G' →₀ ZMod 2) (a b : A) (t : List A) :
    algebraTerms D f (a :: b :: t) =
      f (D.d a :: b :: t) + f (a * b :: t) + algebraTerms D (fun l => f (a :: l)) (b :: t) := by
  simp [algebraTerms, Fin.sum_univ_succ]
  abel

/-- The terms of the algebra are additive. -/
theorem algebraTerms_add (f g : List A → G → G' →₀ ZMod 2) (as : List A) :
    algebraTerms D (f + g) as = algebraTerms D f as + algebraTerms D g as := by
  simp [algebraTerms, Finset.sum_add_distrib]
  abel

/-- The terms of the algebra commute with a constant map in front. -/
theorem algebraTerms_mul_left {H : Type*} (m : H → G →₀ ZMod 2)
    (f : List A → G → G' →₀ ZMod 2) (as : List A) :
    algebraTerms D (fun l => rowMul m (f l)) as = rowMul m (algebraTerms D f as) := by
  simp [algebraTerms, rowMul_sum, rowMul_add]

/-- The terms of the algebra are a derivation for the product over splittings. -/
theorem algebraTerms_splitSum (f : List A → G → G' →₀ ZMod 2)
    (g : List A → G' → G'' →₀ ZMod 2) (as : List A) :
    algebraTerms D (splitSum f g) as =
      splitSum (algebraTerms D f) g as + splitSum f (algebraTerms D g) as := by
  induction as generalizing f with
  | nil => simp [splitSum_nil, algebraTerms_nil]
  | cons a as ih =>
    cases as with
    | nil =>
      simp [algebraTerms_singleton, algebraTerms_nil, splitSum_cons, splitSum_nil, add_comm]
    | cons b t =>
      have e : (fun l => splitSum f g (a :: l)) =
            (fun l => rowMul (f []) (g (a :: l))) + splitSum (fun l => f (a :: l)) g :=
        funext fun l => splitSum_cons f g a l
      have eg := algebraTerms_mul_left D (f []) (fun l => g (a :: l)) (b :: t)
      have ef : (fun l => algebraTerms D f (a :: b :: l)) =
          (fun l => f (D.d a :: b :: l)) + (fun l => f (a * b :: l)) +
            fun l => algebraTerms D (fun l => f (a :: l)) (b :: l) :=
        funext fun l => algebraTerms_cons D f a b l
      rw [algebraTerms_cons D (splitSum f g), e, algebraTerms_add, ih, eg]
      simp only [splitSum_cons, algebraTerms_nil, algebraTerms_singleton,
        algebraTerms_cons D g, ef, splitSum_add_left, zero_rowMul, zero_add,
        rowMul_add]
      abel

/-- A sum of balanced families is balanced. -/
theorem IsBalanced.add_family {p : G → I} {q : G' → I} {f g : List A → G → G' →₀ ZMod 2}
    (hf : IsBalanced D p q f) (hg : IsBalanced D p q g) : IsBalanced D p q (f + g) where
  add pre a b post := by
    simp only [Pi.add_apply, hf.add, hg.add]
    abel
  middle pre a i b post := by simp only [Pi.add_apply, hf.middle, hg.middle]
  head i a post x y := by
    simp only [Pi.add_apply, Finsupp.add_apply, hf.head, hg.head]
    split_ifs <;> simp
  tail pre a i x y := by
    simp only [Pi.add_apply, Finsupp.add_apply, hf.tail, hg.tail]
    split_ifs <;> simp
  nil x y h := by
    by_cases h' : f [] x y = 0
    · exact hg.nil x y (by simpa [h'] using h)
    · exact hf.nil x y h'

/-- The zero family is balanced. -/
theorem isBalanced_zero (p : G → I) (q : G' → I) :
    IsBalanced D p q (0 : List A → G → G' →₀ ZMod 2) where
  add _ _ _ _ := by simp
  middle _ _ _ _ _ := by simp
  head _ _ _ _ _ := by simp
  tail _ _ _ _ _ := by simp
  nil _ _ h := absurd rfl h

/-- A family without inputs has no terms of the algebra. -/
theorem algebraTerms_eq_zero {f : List A → G → G' →₀ ZMod 2} (hf : ∀ as ≠ [], f as = 0)
    (as : List A) : algebraTerms D f as = 0 := by
  rw [algebraTerms, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · exact fun l _ => hf _ (by simp)
  · intro l _
    refine hf _ fun e => ?_
    have := congrArg List.length e
    simp only [List.length_set, List.length_nil] at this
    exact absurd l.2 (by omega)

/-- A family without inputs is balanced as soon as its matrix respects the idempotents. -/
theorem isBalanced_of_nil {p : G → I} {q : G' → I} {f : List A → G → G' →₀ ZMod 2}
    (hf : ∀ as ≠ [], f as = 0) (hn : ∀ x y, f [] x y ≠ 0 → p x = q y) : IsBalanced D p q f where
  add _ _ _ _ := by rw [hf _ (by simp), hf _ (by simp), hf _ (by simp), add_zero]
  middle _ _ _ _ _ := by rw [hf _ (by simp), hf _ (by simp)]
  head _ _ _ _ _ := by rw [hf _ (by simp), hf _ (by simp)]; simp
  tail _ _ _ _ _ := by rw [hf _ (by simp), hf _ (by simp)]; simp
  nil := hn

variable {D}

omit [Algebra (ZMod 2) A] in
/-- A product of families additive in each input is additive in each input. -/
theorem splitSum_add_input {f : List A → G → G' →₀ ZMod 2}
    {g : List A → G' → G'' →₀ ZMod 2}
    (hf : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    (hg : ∀ pre a b post, g (pre ++ (a + b) :: post) = g (pre ++ a :: post) + g (pre ++ b :: post))
    (pre : List A) (a b : A) (post : List A) :
    splitSum f g (pre ++ (a + b) :: post) =
      splitSum f g (pre ++ a :: post) + splitSum f g (pre ++ b :: post) := by
  induction pre generalizing f with
  | nil =>
    have e : (fun l => f ((a + b) :: l)) = (fun l => f (a :: l)) + fun l => f (b :: l) :=
      funext fun l => hf [] a b l
    have hg' : g ((a + b) :: post) = g (a :: post) + g (b :: post) := hg [] a b post
    simp only [List.nil_append, splitSum_cons, e, splitSum_add_left, hg', rowMul_add]
    exact add_add_add_comm _ _ _ _
  | cons c pre ih =>
    simp only [List.cons_append, splitSum_cons]
    have hg' : g (c :: (pre ++ (a + b) :: post)) =
        g (c :: (pre ++ a :: post)) + g (c :: (pre ++ b :: post)) := hg (c :: pre) a b post
    rw [ih fun pre a b post => hf (c :: pre) a b post, hg', rowMul_add]
    exact add_add_add_comm _ _ _ _

/-- An idempotent before the first input of a balanced family is a projection in front. -/
theorem IsBalanced.head_eq {p : G → I} {q : G' → I} {f : List A → G → G' →₀ ZMod 2}
    (hf : IsBalanced D p q f) (i : I) (a : A) (post : List A) :
    f (D.ι i * a :: post) = rowMul (rowIdem p i) (f (a :: post)) := by
  ext x y
  rw [hf.head, rowIdem_rowMul_apply]

/-- An idempotent after the last input of a balanced family is a projection behind. -/
theorem IsBalanced.tail_eq {p : G → I} {q : G' → I} {f : List A → G → G' →₀ ZMod 2}
    (hf : IsBalanced D p q f) (pre : List A) (a : A) (i : I) :
    f (pre ++ [a * D.ι i]) = rowMul (f (pre ++ [a])) (rowIdem q i) := by
  ext x y
  rw [hf.tail, rowMul_rowIdem_apply]

/-- An idempotent moves between neighbouring inputs of a product of balanced families. -/
theorem splitSum_middle {p' : G' → I} {f : List A → G → G' →₀ ZMod 2}
    {g : List A → G' → G'' →₀ ZMod 2}
    (hfm : ∀ pre a i b post,
      f (pre ++ a * D.ι i :: b :: post) = f (pre ++ a :: D.ι i * b :: post))
    (hft : ∀ pre a i, f (pre ++ [a * D.ι i]) = rowMul (f (pre ++ [a])) (rowIdem p' i))
    (hgm : ∀ pre a i b post,
      g (pre ++ a * D.ι i :: b :: post) = g (pre ++ a :: D.ι i * b :: post))
    (hgh : ∀ i a post, g (D.ι i * a :: post) = rowMul (rowIdem p' i) (g (a :: post)))
    (pre : List A) (a : A) (i : I) (b : A) (post : List A) :
    splitSum f g (pre ++ a * D.ι i :: b :: post) =
      splitSum f g (pre ++ a :: D.ι i * b :: post) := by
  induction pre generalizing f with
  | nil =>
    have e : (fun l => f (a * D.ι i :: b :: l)) = fun l => f (a :: D.ι i * b :: l) :=
      funext fun l => hfm [] a i b l
    have e' : rowMul (f [a * D.ι i]) (g (b :: post)) = rowMul (f [a]) (g (D.ι i * b :: post)) := by
      rw [hgh, ← rowMul_assoc]
      exact congrArg (rowMul · _) (hft [] a i)
    simp only [List.nil_append, splitSum_cons, e, e']
    rw [show g (a * D.ι i :: b :: post) = _ from hgm [] a i b post]
    simp
  | cons c pre ih =>
    simp only [List.cons_append, splitSum_cons]
    rw [ih (fun pre a i b post => hfm (c :: pre) a i b post) fun pre a i => hft (c :: pre) a i,
      show g (c :: (pre ++ a * D.ι i :: b :: post)) = _ from hgm (c :: pre) a i b post]
    simp

/-- An idempotent after the last input of a product is a projection behind. -/
theorem splitSum_tail {p' : G' → I} {q : G'' → I} {f : List A → G → G' →₀ ZMod 2}
    {g : List A → G' → G'' →₀ ZMod 2}
    (hft : ∀ pre a i, f (pre ++ [a * D.ι i]) = rowMul (f (pre ++ [a])) (rowIdem p' i))
    (hgt : ∀ pre a i, g (pre ++ [a * D.ι i]) = rowMul (g (pre ++ [a])) (rowIdem q i))
    (hgn : ∀ x y, g [] x y ≠ 0 → p' x = q y) (pre : List A) (a : A) (i : I) :
    splitSum f g (pre ++ [a * D.ι i]) = rowMul (splitSum f g (pre ++ [a])) (rowIdem q i) := by
  induction pre generalizing f with
  | nil =>
    have h₁ : g [a * D.ι i] = rowMul (g [a]) (rowIdem q i) := hgt [] a i
    have h₂ : f [a * D.ι i] = rowMul (f [a]) (rowIdem p' i) := hft [] a i
    simp only [List.nil_append, splitSum_cons, splitSum_nil, h₁, h₂, add_rowMul, rowMul_assoc,
      rowIdem_rowMul_comm p' q i hgn]
  | cons c pre ih =>
    simp only [List.cons_append, splitSum_cons]
    rw [ih fun pre a i => hft (c :: pre) a i,
      show g (c :: (pre ++ [a * D.ι i])) = _ from hgt (c :: pre) a i, add_rowMul, rowMul_assoc]
    rfl

/-- A product of balanced families is balanced. -/
theorem IsBalanced.splitSum {p : G → I} {p' : G' → I} {q : G'' → I}
    {f : List A → G → G' →₀ ZMod 2} {g : List A → G' → G'' →₀ ZMod 2}
    (hf : IsBalanced D p p' f) (hg : IsBalanced D p' q g) :
    IsBalanced D p q (BorderedFloer.splitSum f g) where
  add := splitSum_add_input hf.add hg.add
  middle := splitSum_middle hf.middle hf.tail_eq hg.middle hg.head_eq
  tail pre a i x y := by
    rw [splitSum_tail hf.tail_eq hg.tail_eq hg.nil, rowMul_rowIdem_apply]
  nil x y h := by
    rw [splitSum_nil] at h
    obtain ⟨z, hz, hz'⟩ := exists_of_rowMul_ne_zero h
    exact (hf.nil x z hz).trans (hg.nil z y hz')
  head i a post x y := by
    rw [← rowIdem_rowMul_apply p i, splitSum_cons, splitSum_cons, rowMul_add, ← splitSum_mul_left,
      hg.head_eq, ← rowMul_assoc, ← rowMul_assoc, rowIdem_rowMul_comm p p' i hf.nil]
    simp only [hf.head_eq]

omit [Algebra (ZMod 2) A] in
/-- A product vanishes on the unit when both factors do. -/
theorem VanishesOnOne.splitSum {f : List A → G → G' →₀ ZMod 2}
    {g : List A → G' → G'' →₀ ZMod 2} (hf : VanishesOnOne f) (hg : VanishesOnOne g) :
    VanishesOnOne (BorderedFloer.splitSum f g) := by
  intro as h
  rw [splitSum_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← List.take_append_drop j as, List.mem_append] at h
  rcases h with h | h
  · rw [hf _ h, zero_rowMul]
  · rw [hg _ h, rowMul_zero]

end Algebra

end BorderedFloer
