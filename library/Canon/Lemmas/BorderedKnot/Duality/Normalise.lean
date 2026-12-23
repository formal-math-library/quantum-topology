/-
From words to all lists of inputs.
-/
import Canon.Lemmas.BorderedKnot.Duality.Terms

/-!
# Idempotent inputs

For a strictly unital carrier `X`, a family `F` that vanishes off the words and respects the
outgoing states, and a family `c` that vanishes off the words, the defect `c + ∂F + TF + FT`
vanishes on all lists as soon as it does on words: at a single idempotent the two ways of
removing it cancel, and two idempotents leave nothing.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.defect_eq_zero_of_words`: the defect vanishes on all lists.
-/

namespace BorderedKnot.Duality

open Coefficients SliceAlgebra Finsupp DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- A list of entries without one of size zero or with one. -/
theorem exists_idem_or_forall (as : List (PureElement m₁ k₁ S₁)) :
    (∀ a ∈ as, a.size ≠ 0) ∨ ∃ p e r, as = p ++ e :: r ∧ e.size = 0 ∧ ∀ a ∈ p, a.size ≠ 0 := by
  induction as with
  | nil => exact Or.inl fun a ha => absurd ha (List.not_mem_nil)
  | cons a r ih =>
    by_cases ha : a.size = 0
    · exact Or.inr ⟨[], a, r, rfl, ha, fun b hb => absurd hb (List.not_mem_nil)⟩
    rcases ih with h | ⟨p, e, r', rfl, he, hp⟩
    · exact Or.inl (List.forall_mem_cons.2 ⟨ha, h⟩)
    · exact Or.inr ⟨a :: p, e, r', rfl, he, List.forall_mem_cons.2 ⟨ha, hp⟩⟩

/-- The states of a product are composable. -/
theorem composable_of_mem_barD {e e' : IdemState m₁ k₁} {w w' : List (PureElement m₁ k₁ S₁)}
    (h : w' ∈ (barD mulCoef diffCoef w).support) (hc : Composable e w' e') :
    Composable e w e' := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
  · obtain ⟨p, a, r, j, b, rfl, rfl, hj⟩ := exists_of_mem_dList h
    obtain ⟨hl, hr, -⟩ := PureElement.of_deriv_eq_some hj
    exact composable_replace hc fun z z' hz => by simpa [Composable, hl, hr] using hz
  · obtain ⟨p, a, b, r, c, rfl, rfl, hc'⟩ := exists_of_mem_pList h
    obtain ⟨hab, -, hl, hr, -⟩ := PureElement.of_mul_eq_some hc'
    refine composable_replace hc fun z z' hz => ?_
    simp only [Composable] at hz ⊢
    exact ⟨hl ▸ hz.1, hab.symm, hr ▸ hz.2⟩

/-- The product of an idempotent with an element that starts there. -/
theorem mulCoef_idem (a : PureElement m₁ k₁ S₁) :
    mulCoef (PureElement.idem a.left) a = single a 1 ∧
      mulCoef a (PureElement.idem a.right) = single a 1 := by
  constructor
  · rw [mulCoef, SliceAlgebra.idem_mul, if_pos rfl, ofOption, toFinsupp_basisElem]
  · rw [mulCoef, SliceAlgebra.mul_idem, if_pos rfl, ofOption, toFinsupp_basisElem]

/-- The bar differential at a single idempotent, evaluated on a function of words. -/
theorem eval_barD_idem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (p : List (PureElement m₁ k₁ S₁)) :
    ∀ (f : List (PureElement m₁ k₁ S₁) → V), (∀ l, ∀ a ∈ l, a.size = 0 → f l = 0) →
      ∀ (z : IdemState m₁ k₁) (r : List (PureElement m₁ k₁ S₁)) (e e' : IdemState m₁ k₁),
      Composable e (p ++ PureElement.idem z :: r) e' →
      Finsupp.linearCombination (ZMod 2) f
          (barD mulCoef diffCoef (p ++ PureElement.idem z :: r)) =
        (if p = [] then 0 else f (p ++ r)) + if r = [] then 0 else f (p ++ r) := by
  classical
  have hid : ∀ z : IdemState m₁ k₁, (PureElement.idem z : PureElement m₁ k₁ S₁).size = 0 :=
    fun z => PureElement.size_eq_zero_iff.2 rfl
  have hD : ∀ (f : List (PureElement m₁ k₁ S₁) → V), (∀ l, ∀ a ∈ l, a.size = 0 → f l = 0) →
      ∀ as : List (PureElement m₁ k₁ S₁), (∃ a ∈ as, a.size = 0) →
      Finsupp.linearCombination (ZMod 2) f (dList diffCoef as) = 0 := by
    intro f hf as ⟨a, ha, ha0⟩
    refine (linearCombination_congr (f' := fun _ => 0) fun l hl => ?_).trans
      (by simp [Finsupp.linearCombination_apply])
    obtain ⟨p, c, r, j, d, rfl, rfl, hd⟩ := exists_of_mem_dList hl
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | ha
    · exact hf _ a (by simp [ha]) ha0
    · exact hf _ d (by simp) ((Finset.sum_congr rfl fun t _ =>
        (PureElement.of_deriv_eq_some hd).2.2 t).trans ha0)
    · exact hf _ a (by simp [ha]) ha0
  induction p with
  | nil =>
    intro f hf z r e e' hc
    rw [barD, map_add, hD f hf _ ⟨_, by simp, hid z⟩, zero_add, if_pos rfl, zero_add]
    cases r with
    | nil => simp [pList]
    | cons c r =>
      obtain ⟨-, hcl, -⟩ := hc
      have hcl : z = c.left := hcl.symm
      subst hcl
      have hrest : ∀ v : List (PureElement m₁ k₁ S₁) →₀ ZMod 2, Finsupp.linearCombination (ZMod 2) f
          (mapDomain (PureElement.idem c.left :: ·) v) = 0 := fun v => by
        rw [Finsupp.linearCombination_mapDomain]
        exact (linearCombination_congr (f' := fun _ => 0) fun l _ =>
          hf _ _ List.mem_cons_self (hid _)).trans (by simp [Finsupp.linearCombination_apply])
      simp [pList, map_add, hrest, (mulCoef_idem c).1]
  | cons a p ih =>
    intro f hf z r e e' hc
    rw [if_neg (List.cons_ne_nil a p)]
    have hfa : ∀ l, ∀ b ∈ l, b.size = 0 → f (a :: l) = 0 := fun l b hb =>
      hf _ b (List.mem_cons_of_mem a hb)
    have key := ih (fun l => f (a :: l)) hfa z r a.right e' hc.2
    rw [barD, map_add, hD f hf _ ⟨_, by simp, hid z⟩, zero_add]
    rw [barD, map_add, hD (fun l => f (a :: l)) hfa _ ⟨_, by simp, hid z⟩, zero_add] at key
    cases p with
    | nil =>
      obtain ⟨-, haz, -⟩ := hc
      have haz : a.right = z := haz.symm
      subst haz
      simp only [List.nil_append, if_true, zero_add] at key
      simp only [List.nil_append, List.cons_append, pList, map_add,
        Finsupp.linearCombination_mapDomain, Function.comp_def, key, (mulCoef_idem a).2,
        Finsupp.linearCombination_single, one_smul]
    | cons b p =>
      rw [if_neg (List.cons_ne_nil b p)] at key
      simp only [List.cons_append, pList, map_add, Finsupp.linearCombination_mapDomain,
        Function.comp_def] at key ⊢
      rw [key]
      refine (congrArg (· + _) ?_).trans (zero_add _)
      exact (linearCombination_congr (f' := fun _ => (0 : V)) fun l _ => hf _ _
        (List.mem_cons_of_mem l (List.mem_append_right p List.mem_cons_self)) (hid z)).trans
        (by simp [Finsupp.linearCombination_apply])

variable {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {F c : Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁}

/-- The defect vanishes on all lists when it does on words. -/
theorem defect_eq_zero_of_words (hin : ∀ x as y, X.op x as y ≠ 0 →
      Composable (X.right x) as (X.right y))
    (hself : ∀ x, X.op x [PureElement.idem (X.right x)] x =
      basisElem (PureElement.idem (X.left x)))
    (hother : ∀ x y, x ≠ y → X.op x [PureElement.idem (X.right x)] y = 0)
    (hamong : ∀ x as y, 2 ≤ as.length → (∃ s, PureElement.idem s ∈ as) → X.op x as y = 0)
    (hF : ∀ x as y, F x as y ≠ 0 → IsWord (X.right x) as (X.right y))
    (hFout : ∀ x as y b, coeff (F x as y) b ≠ 0 → b.left = X.left x ∧ b.right = X.left y)
    (hc : ∀ x as y, c x as y ≠ 0 → IsWord (X.right x) as (X.right y))
    (h : ∀ x as y, IsWord (X.right x) as (X.right y) →
      (c + boundary F + twist X.op F) x as y = 0) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : X.Gen) :
    (c + boundary F + twist X.op F) x as y = 0 := by
  classical
  by_cases hw : IsWord (X.right x) as (X.right y)
  · exact h x as y hw
  have hF0 : ∀ x as y, ¬ IsWord (X.right x) as (X.right y) → F x as y = 0 := fun x as y h =>
    by_contra fun e => h (hF x as y e)
  have hsize : ∀ x y l, ∀ a ∈ l, PureElement.size a = 0 → F x l y = 0 := fun x y l a ha h0 =>
    hF0 x l y fun h => h.2 a ha h0
  simp only [Pi.add_apply, twist, boundary, hF0 x as y hw, map_zero,
    show c x as y = 0 from by_contra fun e => hw (hc x as y e), zero_add]
  by_cases hcomp : Composable (X.right x) as (X.right y)
  swap
  · have h1 : evalAt F x y (barD mulCoef diffCoef as) = 0 :=
      (linearCombination_congr (f' := fun _ => 0) fun l hl => hF0 x l y fun hl' =>
        hcomp (composable_of_mem_barD hl hl'.1)).trans (by simp [Finsupp.linearCombination_apply])
    have h2 : ∀ φ ψ : Family X.Gen m₂ k₂ S₂ m₁ k₁ S₁,
        (∀ a l b, φ a l b ≠ 0 → Composable (X.right a) l (X.right b)) →
        (∀ a l b, ψ a l b ≠ 0 → Composable (X.right a) l (X.right b)) →
        compose φ ψ x as y = 0 := fun φ ψ hφ hψ =>
      (splitSum_congr_of_append (f' := fun _ _ => 0) as fun u v huv => Finset.sum_eq_zero
        fun z _ => by_contra fun e => hcomp (huv ▸ composable_append_iff.2
          ⟨X.right z, hφ x u z (left_ne_zero_of_mul e), hψ z v y (right_ne_zero_of_mul e)⟩)).trans
        (splitSum_zero as)
    rw [h1, h2 _ _ hin fun a l b e => (hF a l b e).1,
      h2 _ _ (fun a l b e => (hF a l b e).1) hin, add_zero, add_zero]
  rcases exists_idem_or_forall as with hall | ⟨p, e, r, rfl, he, hp⟩
  · exact absurd ⟨hcomp, hall⟩ hw
  obtain ⟨s, rfl⟩ : ∃ s, e = PureElement.idem s :=
    ⟨e.left, PureElement.size_eq_zero_iff.1 he⟩
  rw [show evalAt F x y (barD mulCoef diffCoef (p ++ PureElement.idem s :: r)) = _ from
    eval_barD_idem p (fun l => F x l y) (fun l a ha h0 => hsize x y l a ha h0) s r _ _ hcomp]
  have hTF : compose X.op F x (p ++ PureElement.idem s :: r) y =
      if p = [] then F x (p ++ r) y else 0 := by
    rw [compose, splitSum_eq_sum]
    split_ifs with hp0
    · subst hp0
      have hs : X.right x = s := hcomp.1.symm
      subst hs
      rw [Finset.sum_eq_single 1]
      · simp only [List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [hother x z hz.symm, zero_mul])
          (by simp), hself, idem_mul_of_left fun q hq => (hFout x r y q hq).1]
      · intro j hj hj1
        refine Finset.sum_eq_zero fun z _ => ?_
        rcases j with - | j
        · rw [show F z (List.drop 0 ([] ++ PureElement.idem (X.right x) :: r)) y = 0 from
            hsize z y _ _ List.mem_cons_self he, mul_zero]
        · simp only [List.nil_append, List.take_succ_cons]
          rw [hamong x _ z ?_ ⟨_, List.mem_cons_self⟩, zero_mul]
          rw [Finset.mem_range] at hj
          simp only [List.nil_append, List.length_take, List.length_cons] at hj ⊢
          omega
      · simp
    · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hmem : PureElement.idem s ∈ List.drop j (p ++ PureElement.idem s :: r)
      · rw [hsize z y _ _ hmem he, mul_zero]
      · rw [hamong x _ z ?_ ⟨s, ?_⟩, zero_mul]
        · by_contra hlen
          refine hmem ?_
          rw [List.drop_append_of_le_length (by
            have := List.length_pos_iff.2 hp0
            simp only [List.length_take, List.length_append, List.length_cons] at hlen
            omega)]
          exact List.mem_append_right _ List.mem_cons_self
        · have := List.take_append_drop j (p ++ PureElement.idem s :: r)
          have hm : PureElement.idem s ∈ p ++ PureElement.idem s :: r :=
            List.mem_append_right p List.mem_cons_self
          rw [← this, List.mem_append] at hm
          exact hm.resolve_right hmem
  have hFT : compose F X.op x (p ++ PureElement.idem s :: r) y =
      if r = [] then F x (p ++ r) y else 0 := by
    rw [compose, splitSum_eq_sum]
    split_ifs with hr0
    · subst hr0
      obtain ⟨t, -, ht⟩ := composable_append_iff.1 hcomp
      have hs : X.right y = s := ht.2.symm
      subst hs
      rw [Finset.sum_eq_single p.length]
      · simp only [List.take_left, List.drop_left, List.append_nil]
        rw [Finset.sum_eq_single y, hself, mul_idem_of_right fun q hq => (hFout x p y q hq).2]
        · intro z _ hz
          by_cases hF' : F x p z = 0
          · rw [hF', zero_mul]
          · by_contra hne
            have h1 := hin z _ y (right_ne_zero_of_mul hne)
            exact hne (by rw [← show X.right z = X.right y from h1.1.symm, hother z y hz,
              mul_zero])
        · simp
      · intro j hj hj1
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [Finset.mem_range] at hj
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        rcases lt_or_gt_of_ne hj1 with hlt | hgt
        · rw [hamong z _ y ?_ ⟨X.right y, ?_⟩, mul_zero]
          · simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil]
            omega
          · rw [List.drop_append_of_le_length hlt.le]
            exact List.mem_append_right _ List.mem_cons_self
        · rw [hsize x z _ _ (List.mem_take_iff_getElem.2 ⟨p.length, by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega, by simp⟩) he, zero_mul]
      · intro hn
        exact absurd (Finset.mem_range.2 (by simp)) hn
    · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases hmem : PureElement.idem s ∈ List.take j (p ++ PureElement.idem s :: r)
      · rw [hsize x z _ _ hmem he, zero_mul]
      · have hm : PureElement.idem s ∈ p ++ PureElement.idem s :: r :=
          List.mem_append_right p List.mem_cons_self
        rw [← List.take_append_drop j (p ++ PureElement.idem s :: r), List.mem_append] at hm
        rw [hamong z _ y ?_ ⟨s, hm.resolve_left hmem⟩, mul_zero]
        by_contra hlen
        refine hmem (List.mem_take_iff_getElem.2 ⟨p.length, ?_, by simp⟩)
        have := List.length_pos_iff.2 hr0
        simp only [List.length_drop, List.length_append, List.length_cons] at hlen ⊢
        omega
  rw [hTF, hFT]
  split_ifs <;> simp [ZModModule.add_self]

end BorderedKnot.Duality
