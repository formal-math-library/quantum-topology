import Canon.Lemmas.Braid.Basic

/-!
# Values of braid words in a monoid

A family of invertible elements of a monoid that satisfies far commutation and the braid relation
assigns to every word in the Artin generators and their inverses a product, and words that
represent the same braid have the same product. The same holds for a multiplication that is
associative and unital only up to an equivalence relation compatible with it, which is the form
in which the statement is used for complexes of bimodules up to homotopy equivalence.

## Main results

* `Braid.BraidGroup.prod_units_eq_of_mk_eq`: the statement for a family of units of a monoid.
* `Braid.BraidGroup.prod_eq_of_mk_eq`: the statement for two families `f`, `g` of elements of a
  monoid with `f i * g i = 1 = g i * f i`.
* `Braid.BraidGroup.foldr_rel_of_mk_eq`, `Braid.BraidGroup.foldl_rel_of_mk_eq`: the statement for
  a multiplication that is a monoid up to an equivalence relation, with the value of a word
  computed by a right or a left fold.
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

section Monoid

variable {M : Type*} [Monoid M]

/-- Units of a monoid that satisfy far commutation and the braid relation give the same product
on any two words that represent the same braid; the letter `(i, true)` is sent to `u i` and the
letter `(i, false)` to its inverse. -/
theorem prod_units_eq_of_mk_eq (u : Fin (n - 1) → Mˣ)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → u i * u j = u j * u i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → u i * u j * u i = u j * u i * u j)
    {w w' : List (Fin (n - 1) × Bool)} (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) :
    (w.map fun x => if x.2 then u x.1 else (u x.1)⁻¹).prod =
      (w'.map fun x => if x.2 then u x.1 else (u x.1)⁻¹).prod := by
  have key : ∀ v : List (Fin (n - 1) × Bool),
      lift u hcomm hbraid (mk n (FreeGroup.mk v)) =
        (v.map fun x => if x.2 then u x.1 else (u x.1)⁻¹).prod := by
    intro v
    rw [lift_mk, FreeGroup.lift_mk]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    cases x.2 <;> rfl
  rw [← key w, ← key w', h]

/-- Two families `f`, `g` of elements of a monoid with `f i * g i = 1 = g i * f i`, such that `f`
satisfies far commutation and the braid relation, give the same product on any two words that
represent the same braid; the letter `(i, true)` is sent to `f i` and `(i, false)` to `g i`. -/
theorem prod_eq_of_mk_eq (f g : Fin (n - 1) → M)
    (hfg : ∀ i, f i * g i = 1) (hgf : ∀ i, g i * f i = 1)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    {w w' : List (Fin (n - 1) × Bool)} (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) :
    (w.map fun x => if x.2 then f x.1 else g x.1).prod =
      (w'.map fun x => if x.2 then f x.1 else g x.1).prod := by
  let u : Fin (n - 1) → Mˣ := fun i => ⟨f i, g i, hfg i, hgf i⟩
  have hu := prod_units_eq_of_mk_eq u
    (fun i j hij => Units.ext (hcomm i j hij)) (fun i j hij => Units.ext (hbraid i j hij)) h
  have key : ∀ v : List (Fin (n - 1) × Bool),
      (((v.map fun x => if x.2 then u x.1 else (u x.1)⁻¹).prod : Mˣ) : M) =
        (v.map fun x => if x.2 then f x.1 else g x.1).prod := by
    intro v
    induction v with
    | nil => simp
    | cons x v ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      cases x.2 <;> rfl
  rw [← key w, ← key w', hu]

end Monoid

section Rel

variable {X : Type*} (r : X → X → Prop) (mul : X → X → X) (one : X)

/-- A multiplication that is a monoid up to an equivalence relation: if `f i` and `g i` are
inverse to each other up to the relation and the `f i` satisfy far commutation and the braid
relation up to it, then the values of two words that represent the same braid are related. The
value of a word is computed from the right: `x₁ * (x₂ * (⋯ * (x_l * 1)))`, where the letter
`(i, true)` stands for `f i` and `(i, false)` for `g i`. -/
theorem foldr_rel_of_mk_eq (hr : Equivalence r)
    (hcongr : ∀ a a' b b', r a a' → r b b' → r (mul a b) (mul a' b'))
    (hassoc : ∀ a b c, r (mul (mul a b) c) (mul a (mul b c)))
    (hone_mul : ∀ a, r (mul one a) a) (hmul_one : ∀ a, r (mul a one) a)
    (f g : Fin (n - 1) → X)
    (hfg : ∀ i, r (mul (f i) (g i)) one) (hgf : ∀ i, r (mul (g i) (f i)) one)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → r (mul (f i) (f j)) (mul (f j) (f i)))
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      r (mul (mul (f i) (f j)) (f i)) (mul (mul (f j) (f i)) (f j)))
    {w w' : List (Fin (n - 1) × Bool)} (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) :
    r (w.foldr (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one)
      (w'.foldr (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one) := by
  let s : Setoid X := ⟨r, hr⟩
  let q : X → Quotient s := Quotient.mk s
  have hq : ∀ {a b : X}, r a b → q a = q b := fun hab => Quotient.sound hab
  let m : Monoid (Quotient s) :=
    { mul := Quotient.map₂ mul (fun a a' haa' b b' hbb' => hcongr a a' b b' haa' hbb')
      one := q one
      mul_assoc := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact hq (hassoc a b c)
      one_mul := by
        rintro ⟨a⟩
        exact hq (hone_mul a)
      mul_one := by
        rintro ⟨a⟩
        exact hq (hmul_one a) }
  have hmul : ∀ a b : X, q (mul a b) = q a * q b := fun a b => rfl
  have key : ∀ v : List (Fin (n - 1) × Bool),
      q (v.foldr (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one) =
        (v.map fun x => if x.2 then q (f x.1) else q (g x.1)).prod := by
    intro v
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [List.foldr_cons, hmul, ih, List.map_cons, List.prod_cons]
      congr 1
      cases x.2 <;> rfl
  have hprod := prod_eq_of_mk_eq (fun i => q (f i)) (fun i => q (g i))
    (fun i => hq (hfg i)) (fun i => hq (hgf i))
    (fun i j hij => hq (hcomm i j hij)) (fun i j hij => hq (hbraid i j hij)) h
  exact Quotient.exact ((key w).trans (hprod.trans (key w').symm))

/-- The same statement with the value of a word computed from the left:
`(((1 * x₁) * x₂) * ⋯) * x_l`. -/
theorem foldl_rel_of_mk_eq (hr : Equivalence r)
    (hcongr : ∀ a a' b b', r a a' → r b b' → r (mul a b) (mul a' b'))
    (hassoc : ∀ a b c, r (mul (mul a b) c) (mul a (mul b c)))
    (hone_mul : ∀ a, r (mul one a) a) (hmul_one : ∀ a, r (mul a one) a)
    (f g : Fin (n - 1) → X)
    (hfg : ∀ i, r (mul (f i) (g i)) one) (hgf : ∀ i, r (mul (g i) (f i)) one)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → r (mul (f i) (f j)) (mul (f j) (f i)))
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      r (mul (mul (f i) (f j)) (f i)) (mul (mul (f j) (f i)) (f j)))
    {w w' : List (Fin (n - 1) × Bool)} (h : mk n (FreeGroup.mk w) = mk n (FreeGroup.mk w')) :
    r (w.foldl (fun acc x => mul acc (if x.2 then f x.1 else g x.1)) one)
      (w'.foldl (fun acc x => mul acc (if x.2 then f x.1 else g x.1)) one) := by
  have key : ∀ (v : List (Fin (n - 1) × Bool)) (a : X),
      r (v.foldl (fun acc x => mul acc (if x.2 then f x.1 else g x.1)) a)
        (mul a (v.foldr (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one)) := by
    intro v
    induction v with
    | nil => exact fun a => hr.symm (hmul_one a)
    | cons x v ih =>
      intro a
      rw [List.foldl_cons, List.foldr_cons]
      exact hr.trans (ih _) (hassoc _ _ _)
  have key' : ∀ v : List (Fin (n - 1) × Bool),
      r (v.foldl (fun acc x => mul acc (if x.2 then f x.1 else g x.1)) one)
        (v.foldr (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one) :=
    fun v => hr.trans (key v one) (hone_mul _)
  exact hr.trans (key' w) (hr.trans
    (foldr_rel_of_mk_eq r mul one hr hcongr hassoc hone_mul hmul_one f g hfg hgf hcomm hbraid h)
    (hr.symm (key' w')))

end Rel

end BraidGroup

end Braid
