import Canon.Lemmas.RootSystem.Matsumoto

/-!
# Values of words in a multiplication that is a monoid up to an equivalence relation

Two families `f`, `g` of elements, inverse to each other up to an equivalence relation compatible
with an associative unital multiplication, give related values on any two words of the same
element of the Artin group of a Coxeter matrix, as soon as the alternating products of the `f i`
satisfy the braid relations up to the relation.  This is the form in which the statement is used
for complexes of bimodules up to homotopy equivalence.

* `CoxeterMatrix.BraidGroup.foldr_rel_of_mk_eq`.
-/

namespace CoxeterMatrix.BraidGroup

variable {B X : Type*} (M : CoxeterMatrix B) (r : X → X → Prop) (mul : X → X → X) (one : X)
  (f g : B → X)

/-- If the multiplication is a monoid up to the equivalence relation `r`, the elements `f i` and
`g i` are inverse to each other up to `r` and the alternating products of the `f i` satisfy the
braid relations of `M` up to `r`, then two words of the same element of the Artin group of `M`
have related values.  The value of a word is computed from the right, the letter `(i, true)`
standing for `f i` and `(i, false)` for `g i`. -/
theorem foldr_rel_of_mk_eq (hr : Equivalence r)
    (hcongr : ∀ a a' b b', r a a' → r b b' → r (mul a b) (mul a' b'))
    (hassoc : ∀ a b c, r (mul (mul a b) c) (mul a (mul b c)))
    (hone_mul : ∀ a, r (mul one a) a) (hmul_one : ∀ a, r (mul a one) a)
    (hfg : ∀ i, r (mul (f i) (g i)) one) (hgf : ∀ i, r (mul (g i) (f i)) one)
    (hbraid : ∀ i i', i ≠ i' →
      r (((alternatingWordFrom i i' (M i i')).map fun b => (b, true)).foldr
          (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one)
        (((alternatingWordFrom i' i (M i i')).map fun b => (b, true)).foldr
          (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one))
    {w w' : List (B × Bool)}
    (h : PresentedGroup.mk M.braidRelationsSet (FreeGroup.mk w) =
      PresentedGroup.mk M.braidRelationsSet (FreeGroup.mk w')) :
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
  let u : B → (Quotient s)ˣ := fun i => ⟨q (f i), q (g i), hq (hfg i), hq (hgf i)⟩
  have key : ∀ v : List (B × Bool),
      q (v.foldr (fun x acc => mul (if x.2 then f x.1 else g x.1) acc) one) =
        ((v.map fun x => cond x.2 (u x.1) (u x.1)⁻¹).prod : (Quotient s)ˣ) := by
    intro v
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ← ih]
      obtain ⟨b, _ | _⟩ := x <;> rfl
  have hpos : ∀ i i', i ≠ i' → ((alternatingWordFrom i i' (M i i')).map u).prod =
      ((alternatingWordFrom i' i (M i i')).map u).prod := by
    intro i i' hii'
    refine Units.ext ?_
    have e := hq (hbraid i i' hii')
    rw [key, key, List.map_map, List.map_map] at e
    exact e
  have hhold : M.BraidRelationsHold u := by
    intro i i'
    rcases eq_or_ne i i' with rfl | hii'
    · rfl
    simp only [CoxeterSystem.braidWord, M.symmetric i' i, alternatingWord_eq_alternatingWordFrom]
    split_ifs
    · exact hpos i i' hii'
    · exact (hpos i i' hii').symm
  have hrel : ∀ x ∈ M.braidRelationsSet, FreeGroup.lift u x = 1 := by
    rintro _ ⟨⟨i, i'⟩, rfl⟩
    simp only [Function.uncurry, braidRelation, map_mul, map_inv, map_list_prod, List.map_map,
      mul_inv_eq_one, Function.comp_def, FreeGroup.lift_apply_of]
    exact hhold i i'
  have hw := congrArg (fun x => (PresentedGroup.toGroup hrel x : (Quotient s)ˣ)) h
  have hv : ∀ v : List (B × Bool),
      PresentedGroup.toGroup hrel (PresentedGroup.mk M.braidRelationsSet (FreeGroup.mk v)) =
        (v.map fun x => cond x.2 (u x.1) (u x.1)⁻¹).prod := fun v => by
    rw [← FreeGroup.lift_mk]
    rfl
  simp only [hv] at hw
  exact Quotient.exact ((key w).trans ((congrArg Units.val hw).trans (key w').symm))

end CoxeterMatrix.BraidGroup
