/-
Generators of the algebra of a slice.
-/
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Generators of the algebra of a slice

The exterior generators square to zero and have the variables as differentials, the variables
are central, and the algebra is generated as a ring by the idempotents, the variables, the
shifts and the exterior generators.  The algebra without points has one pure element.

## Main results

* `BorderedKnot.SliceAlgebra.genC_mul_self`, `BorderedKnot.SliceAlgebra.differential_genC`: the
  exterior generators.
* `BorderedKnot.SliceAlgebra.varU_mul_comm`: the variables are central.
* `BorderedKnot.SliceAlgebra.closure_generators_eq_top`: generation.
* `BorderedKnot.natCard_pureElement_zero`: the algebra without points.
-/

namespace BorderedKnot

open SliceState

variable {m k : ℕ} {S : Finset ℕ}

namespace SliceState

/-- The count as a sum of indicators of thresholds. -/
theorem countFrom_eq_sum (x : Finset ℕ) (u : ℕ) :
    countFrom x u = ∑ e ∈ x, if u ≤ e then (1 : ℤ) else 0 := by
  rw [countFrom, Finset.card_filter]
  push_cast
  rfl

/-- The counts after moving one element. -/
theorem countFrom_move {x : Finset ℕ} {a b : ℕ} (hb : b ∈ x) (ha : a ∉ x) (u : ℕ) :
    countFrom (insert a (x.erase b)) u =
      countFrom x u + (if u ≤ a then 1 else 0) - (if u ≤ b then 1 else 0) := by
  rw [countFrom_eq_sum, countFrom_eq_sum, Finset.sum_insert (by simp [ha]),
    ← Finset.add_sum_erase x _ hb]
  ring

/-- Moving an element back gives the set back. -/
theorem move_move {x : Finset ℕ} {a b : ℕ} (hb : b ∈ x) (ha : a ∉ x) :
    insert b ((insert a (x.erase b)).erase a) = x := by
  rw [Finset.erase_insert (by simp [ha]), Finset.insert_erase hb]

/-- Sets with the same counts are equal. -/
theorem eq_of_countFrom_eq {x y : Finset ℕ} (h : ∀ t, countFrom x t = countFrom y t) : x = y := by
  ext a
  have hx := countFrom_eq_succ_add_ind x a
  have hy := countFrom_eq_succ_add_ind y a
  have := h a
  have := h (a + 1)
  have hi : ind x a = ind y a := by omega
  unfold ind at hi
  by_cases h1 : a ∈ x <;> by_cases h2 : a ∈ y <;> simp_all

/-- A positive gap of close states sits at an element of the first. -/
theorem gap_pos_imp {x y : Finset ℕ} (hc : Close x y) {t : ℕ}
    (h : countFrom y t < countFrom x t) : t ∈ x ∧ countFrom x t = countFrom y t + 1 := by
  have h1 := (hc t).1
  have hs := countFrom_eq_succ_add_ind x t
  by_cases hx : t ∈ x
  · simp only [ind, hx, if_true] at hs
    exact ⟨hx, by omega⟩
  · simp only [ind, hx, if_false] at hs
    omega

/-- A negative gap of close states sits next to an element of the first. -/
theorem gap_neg_imp {x y : Finset ℕ} (hc : Close x y) {t : ℕ}
    (h : countFrom x (t + 1) < countFrom y (t + 1)) :
    t ∈ x ∧ countFrom y (t + 1) = countFrom x (t + 1) + 1 := by
  have h1 := (hc t).2
  have hs := countFrom_eq_succ_add_ind x t
  by_cases hx : t ∈ x
  · simp only [ind, hx, if_true] at hs
    exact ⟨hx, by omega⟩
  · simp only [ind, hx, if_false] at hs
    omega

end SliceState

namespace PureElement

/-- A monomial at the left state times a pure element. -/
theorem ofData_bind_mul (q : PureElement m k S) (W : ℕ → ℕ) (J : Finset ℕ)
    (hW : ∀ t, Even (W t)) (hs : ∀ t, t = 0 ∨ m < t → W t = 0) (hJ : J ⊆ S ∩ Finset.Icc 1 m) :
    ((ofData (S := S) q.left q.left W J).bind fun u => mul u q) =
      if Disjoint J q.gens then ofData q.left q.right (fun t => W t + q.weight t) (J ∪ q.gens)
      else none := by
  classical
  have hmin : ∀ t, |countFrom q.left.1 t - countFrom q.left.1 t| ≤ W t := fun t => by simp
  have hpar : ∀ t, Even ((W t : ℤ) - (countFrom q.left.1 t - countFrom q.left.1 t)) := fun t => by
    simpa using hW t
  have hp : SlicePure.IsPure m ⟨q.left.1, q.left.1, W, J⟩ := ⟨q.left.le, q.left.le, rfl, hmin⟩
  refine option_ext ?_
  have hb : ((ofData (S := S) q.left q.left W J).bind fun u => mul u q).map toPure =
      ((ofData (S := S) q.left q.left W J).map toPure).bind fun u =>
        SlicePure.mul m u q.toPure := by
    cases ofData (S := S) q.left q.left W J <;> simp [map_mul]
  rw [hb, map_ofData _ _ _ _ hmin hpar hs hJ]
  have hr : ∀ (h : Disjoint J q.gens),
      (ofData (S := S) q.left q.right (fun t => W t + q.weight t) (J ∪ q.gens)).map toPure =
        SlicePure.keep m ⟨q.left.1, q.right.1, fun t => W t + q.weight t, J ∪ q.gens⟩ := fun _ => by
    refine map_ofData _ _ _ _ (fun t => (q.min_le t).trans (by simp)) (fun t => ?_)
      (fun t ht => by simp [hs t ht, q.support t ht]) (Finset.union_subset hJ q.gens_subset)
    have e := q.parity t
    have e' := hW t
    rw [Int.even_iff] at e ⊢
    rw [Nat.even_iff] at e'
    push_cast
    omega
  by_cases v : Vanishes m q.left.1 q.left.1 W
  · have v' := SlicePure.vanishes_comp_left hp q.isPure rfl v
    have hk : SlicePure.keep m ⟨q.left.1, q.left.1, W, J⟩ = none := if_pos v
    rw [hk, Option.bind_none]
    by_cases d : Disjoint J q.gens
    · rw [if_pos d, hr d]
      exact (if_pos v').symm
    · rw [if_neg d]; rfl
  · have hk : SlicePure.keep m ⟨q.left.1, q.left.1, W, J⟩ = some ⟨q.left.1, q.left.1, W, J⟩ :=
      if_neg v
    rw [hk, Option.bind_some]
    unfold SlicePure.mul
    by_cases d : Disjoint J q.gens
    · rw [if_pos d, hr d, if_pos ⟨rfl, d⟩]
      rfl
    · rw [if_neg d, if_neg fun h => d h.2]; rfl

/-- A pure element times a monomial at its right state. -/
theorem bind_ofData_mul (q : PureElement m k S) (W : ℕ → ℕ)
    (hW : ∀ t, Even (W t)) (hs : ∀ t, t = 0 ∨ m < t → W t = 0) :
    ((ofData (S := S) q.right q.right W ∅).bind fun u => mul q u) =
      ofData q.left q.right (fun t => q.weight t + W t) q.gens := by
  classical
  have hmin : ∀ t, |countFrom q.right.1 t - countFrom q.right.1 t| ≤ W t := fun t => by simp
  have hpar : ∀ t, Even ((W t : ℤ) - (countFrom q.right.1 t - countFrom q.right.1 t)) :=
    fun t => by simpa using hW t
  have hp : SlicePure.IsPure m ⟨q.right.1, q.right.1, W, ∅⟩ := ⟨q.right.le, q.right.le, rfl, hmin⟩
  refine option_ext ?_
  have hb : ((ofData (S := S) q.right q.right W ∅).bind fun u => mul q u).map toPure =
      ((ofData (S := S) q.right q.right W ∅).map toPure).bind fun u =>
        SlicePure.mul m q.toPure u := by
    cases ofData (S := S) q.right q.right W ∅ <;> simp [map_mul]
  rw [hb, map_ofData _ _ _ _ hmin hpar hs (Finset.empty_subset _)]
  have hr : (ofData (S := S) q.left q.right (fun t => q.weight t + W t) q.gens).map toPure =
      SlicePure.keep m ⟨q.left.1, q.right.1, fun t => q.weight t + W t, q.gens⟩ := by
    refine map_ofData _ _ _ _ (fun t => (q.min_le t).trans (by simp)) (fun t => ?_)
      (fun t ht => by simp [hs t ht, q.support t ht]) q.gens_subset
    have e := q.parity t
    have e' := hW t
    rw [Int.even_iff] at e ⊢
    rw [Nat.even_iff] at e'
    push_cast
    omega
  rw [hr]
  by_cases v : Vanishes m q.right.1 q.right.1 W
  · have v' := SlicePure.vanishes_comp_right q.isPure hp rfl v
    have hk : SlicePure.keep m ⟨q.right.1, q.right.1, W, ∅⟩ = none := if_pos v
    rw [hk, Option.bind_none]
    exact (if_pos v').symm
  · have hk : SlicePure.keep m ⟨q.right.1, q.right.1, W, ∅⟩ =
        some ⟨q.right.1, q.right.1, W, ∅⟩ := if_neg v
    rw [hk, Option.bind_some]
    unfold SlicePure.mul
    rw [if_pos ⟨rfl, Finset.disjoint_empty_right _⟩]
    simp [toPure]

/-- The states of admissible data. -/
theorem states_of_ofData {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    {u : PureElement m k S} (h : ofData x y W J = some u) :
    u.left = x ∧ u.right = y ∧ u.gens = J := by
  unfold ofData at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl⟩

end PureElement

namespace SliceAlgebra

/-- An element given by admissible data times a pure element with another source. -/
theorem ofData_mul_of_ne {x y : IdemState m k} (W : ℕ → ℕ) (J : Finset ℕ)
    (q : PureElement m k S) (h : y ≠ q.left) :
    ofOption (PureElement.ofData x y W J) * basisElem q = 0 := by
  cases hu : PureElement.ofData (S := S) x y W J with
  | none => simp [ofOption]
  | some u =>
    have hr : u.right ≠ q.left := (PureElement.states_of_ofData hu).2.1 ▸ h
    rw [ofOption, mul_def, mulHom_basisElem, PureElement.mul, if_neg fun e => hr e.1]
    rfl

/-- A pure element times an element given by admissible data with another source. -/
theorem mul_ofData_of_ne {x y : IdemState m k} (W : ℕ → ℕ) (J : Finset ℕ)
    (q : PureElement m k S) (h : q.right ≠ x) :
    basisElem q * ofOption (PureElement.ofData x y W J) = 0 := by
  cases hu : PureElement.ofData (S := S) x y W J with
  | none => simp [ofOption]
  | some u =>
    have hr : q.right ≠ u.left := (PureElement.states_of_ofData hu).1 ▸ h
    rw [ofOption, mul_def, mulHom_basisElem, PureElement.mul, if_neg fun e => hr e.1]
    rfl

/-- A monomial at all states times a pure element. -/
theorem sum_ofData_mul (q : PureElement m k S) (W : ℕ → ℕ) (J : Finset ℕ)
    (hW : ∀ t, Even (W t)) (hs : ∀ t, t = 0 ∨ m < t → W t = 0) (hJ : J ⊆ S ∩ Finset.Icc 1 m)
    (hd : Disjoint J q.gens) :
    (∑ x : IdemState m k, ofOption (PureElement.ofData x x W J)) * basisElem q =
      ofOption (PureElement.ofData q.left q.right (fun t => W t + q.weight t) (J ∪ q.gens)) := by
  rw [Finset.sum_mul, Finset.sum_eq_single q.left (fun x _ hx => ofData_mul_of_ne W J q hx)
    (by simp), show basisElem q = ofOption (some q) from rfl, ofOption_mul_ofOption]
  have := q.ofData_bind_mul W J hW hs hJ
  rw [if_pos hd] at this
  exact congrArg ofOption this

/-- A pure element times a monomial at all states. -/
theorem mul_sum_ofData (q : PureElement m k S) (W : ℕ → ℕ)
    (hW : ∀ t, Even (W t)) (hs : ∀ t, t = 0 ∨ m < t → W t = 0) :
    basisElem q * (∑ x : IdemState m k, ofOption (PureElement.ofData x x W ∅)) =
      ofOption (PureElement.ofData q.left q.right (fun t => q.weight t + W t) q.gens) := by
  rw [Finset.mul_sum, Finset.sum_eq_single q.right
      (fun x _ hx => mul_ofData_of_ne W ∅ q (Ne.symm hx)) (by simp),
    show basisElem q = ofOption (some q) from rfl, ofOption_mul_ofOption]
  exact congrArg ofOption ((Option.bind_some _ _).trans (q.bind_ofData_mul W hW hs))

/-- The variable as a sum of monomials. -/
theorem varU_eq_sum (i : ℕ) : (varU i : SliceAlgebra m k S) =
    ∑ x : IdemState m k,
      ofOption (PureElement.ofData x x (fun t => if t = i then 2 else 0) ∅) := by
  refine Finset.sum_congr rfl fun x _ => pureOf_eq _ _ _ _ _ fun t => ?_
  by_cases h : t = i <;> simp [h]

/-- The exterior generator as a sum of monomials. -/
theorem genC_eq_sum (i : ℕ) : (genC i : SliceAlgebra m k S) =
    ∑ x : IdemState m k, ofOption (PureElement.ofData x x (fun _ => 0) {i}) := by
  refine Finset.sum_congr rfl fun x _ => pureOf_eq _ _ _ _ _ fun t => ?_
  by_cases h : t = i <;> simp [h]

/-- A point with a variable lies on the slice. -/
theorem support_point {i : ℕ} (hi : i ∈ Finset.Icc 1 m) :
    ∀ t, t = 0 ∨ m < t → (if t = i then 2 else 0) = 0 := by
  intro t ht
  simp only [Finset.mem_Icc] at hi
  rw [if_neg (by omega)]

/-- The exterior generators square to zero. -/
theorem genC_mul_self (j : ℕ) :
    (genC j : SliceAlgebra m k S) * genC j = 0 := by
  rw [genC_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [ofOption_mul_ofOption]
  cases hu : PureElement.ofData (S := S) x x (fun _ => 0) {j} with
  | none => rfl
  | some u =>
    cases hv : PureElement.ofData (S := S) y y (fun _ => 0) {j} with
    | none => rfl
    | some v =>
      have hg : ¬ Disjoint u.gens v.gens := by
        simp [(PureElement.states_of_ofData hu).2.2, (PureElement.states_of_ofData hv).2.2]
      simp [PureElement.mul, hg, ofOption]

/-- The differential takes an exterior generator to its variable. -/
theorem differential_genC (j : ℕ) (hj : j ∈ S) (hj' : j ∈ Finset.Icc 1 m) :
    differential (genC j : SliceAlgebra m k S) = varU j := by
  rw [genC_eq_sum, varU_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have ha : PureElement.IsAllowed m S x.1 x.1 (fun _ => 0) {j} :=
    ⟨fun t => by simp, fun t => by simp, fun _ _ => rfl,
      Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨hj, hj'⟩), not_vanishes_zero m x.1⟩
  have he : PureElement.ofData (S := S) x x (fun _ => 0) {j} =
      some ⟨x, x, fun _ => 0, {j}, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩ := dif_pos ha
  rw [he, ofOption, differential_basisElem, Finset.sum_singleton, PureElement.deriv,
    if_pos (Finset.mem_singleton_self j)]
  rw [Finset.erase_singleton]
  exact congrArg (fun W => ofOption (PureElement.ofData x x W ∅))
    (funext fun t => by simp [SlicePure.raise])

/-- The variables are central. -/
theorem varU_mul_comm (i : ℕ) (hi : i ∈ Finset.Icc 1 m) (a : SliceAlgebra m k S) :
    varU i * a = a * varU i := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [mul_add, add_mul, ha, ha']
  | single q r =>
    have h : varU i * basisElem q = basisElem q * varU i := by
      have he : ∀ t, Even (if t = i then 2 else 0 : ℕ) := fun t => by split <;> simp
      rw [varU_eq_sum, sum_ofData_mul q _ ∅ he (support_point hi) (Finset.empty_subset _)
        (Finset.disjoint_empty_left _), mul_sum_ofData q _ he (support_point hi)]
      simp only [Finset.empty_union, add_comm]
    simp only [mul_def, map_smul, LinearMap.smul_apply] at h ⊢
    rw [h]

/-- A pure element is the product of two composable pure elements whose data add up to it. -/
theorem basisElem_eq_mul {p u v : PureElement m k S} (hu : u.left = p.left)
    (huv : u.right = v.left) (hv : v.right = p.right) (hd : Disjoint u.gens v.gens)
    (hw : ∀ t, u.weight t + v.weight t = p.weight t) (hg : u.gens ∪ v.gens = p.gens) :
    basisElem u * basisElem v = basisElem p := by
  rw [mul_def, mulHom_basisElem, PureElement.mul, if_pos ⟨huv, hd⟩, hu, hv, funext hw, hg,
    PureElement.ofData_self]
  rfl

open Classical in
/-- A right shift times a pure element that starts at its target is one product. -/
theorem rightShift_mul {t : ℕ} (ht : 1 ≤ t) {x : IdemState m k} {u v : PureElement m k S}
    (hu : u.left = x) (huv : u.right = v.left) (hg : u.gens = ∅)
    (hw : ∀ s, u.weight s = if s = t then 1 else 0) (h1 : t - 1 ∈ x.1) (h2 : t ∉ x.1)
    (h3 : u.right.1 = insert t (x.1.erase (t - 1))) :
    rightShift t * basisElem v = basisElem u * basisElem v := by
  have hone : ∀ a b : IdemState m k,
      (if 1 ≤ t ∧ t - 1 ∈ a.1 ∧ t ∉ a.1 ∧ b.1 = insert t (a.1.erase (t - 1)) then
        pureOf a b (Pi.single t 1) ∅ else 0 : SliceAlgebra m k S) * basisElem v =
      if a = x ∧ b = u.right then basisElem u * basisElem v else 0 := by
    intro a b
    have hpo : (pureOf a b (Pi.single t 1) ∅ : SliceAlgebra m k S) =
        ofOption (PureElement.ofData a b (fun s => if s = t then 1 else 0) ∅) :=
      pureOf_eq _ _ _ _ _ fun s => by by_cases h : s = t <;> simp [h]
    by_cases hc : 1 ≤ t ∧ t - 1 ∈ a.1 ∧ t ∉ a.1 ∧ b.1 = insert t (a.1.erase (t - 1))
    · rw [if_pos hc, hpo]
      by_cases hb : b = u.right
      · have hab : a = x := Subtype.ext <| by
          rw [← move_move hc.2.1 hc.2.2.1, ← hc.2.2.2, hb, h3, move_move h1 h2]
        rw [if_pos ⟨hab, hb⟩]
        have : PureElement.ofData (S := S) a b (fun s => if s = t then 1 else 0) ∅ = some u := by
          rw [hab, hb, ← hu, ← hg, ← funext hw]
          exact PureElement.ofData_self u
        rw [this]
        rfl
      · rw [if_neg fun h => hb h.2, ofData_mul_of_ne _ _ v (huv ▸ hb)]
    · rw [if_neg hc, zero_mul, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hc ⟨ht, h1, h2, h3⟩
  simp only [rightShift, Finset.sum_mul]
  rw [Finset.sum_eq_single x ?_ (by simp), Finset.sum_eq_single u.right ?_ (by simp),
    hone, if_pos ⟨rfl, rfl⟩]
  · intro b _ hb
    rw [hone, if_neg fun h => hb h.2]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hone, if_neg fun h => ha h.1]

open Classical in
/-- A left shift times a pure element that starts at its target is one product. -/
theorem leftShift_mul {t : ℕ} (ht : 1 ≤ t) {x : IdemState m k} {u v : PureElement m k S}
    (hu : u.left = x) (huv : u.right = v.left) (hg : u.gens = ∅)
    (hw : ∀ s, u.weight s = if s = t then 1 else 0) (h1 : t - 1 ∈ u.right.1) (h2 : t ∉ u.right.1)
    (h3 : x.1 = insert t (u.right.1.erase (t - 1))) :
    leftShift t * basisElem v = basisElem u * basisElem v := by
  have hone : ∀ a b : IdemState m k,
      (if 1 ≤ t ∧ t - 1 ∈ b.1 ∧ t ∉ b.1 ∧ a.1 = insert t (b.1.erase (t - 1)) then
        pureOf a b (Pi.single t 1) ∅ else 0 : SliceAlgebra m k S) * basisElem v =
      if a = x ∧ b = u.right then basisElem u * basisElem v else 0 := by
    intro a b
    have hpo : (pureOf a b (Pi.single t 1) ∅ : SliceAlgebra m k S) =
        ofOption (PureElement.ofData a b (fun s => if s = t then 1 else 0) ∅) :=
      pureOf_eq _ _ _ _ _ fun s => by by_cases h : s = t <;> simp [h]
    by_cases hc : 1 ≤ t ∧ t - 1 ∈ b.1 ∧ t ∉ b.1 ∧ a.1 = insert t (b.1.erase (t - 1))
    · rw [if_pos hc, hpo]
      by_cases hb : b = u.right
      · have hab : a = x := Subtype.ext <| by rw [hc.2.2.2, hb, h3]
        rw [if_pos ⟨hab, hb⟩]
        have : PureElement.ofData (S := S) a b (fun s => if s = t then 1 else 0) ∅ = some u := by
          rw [hab, hb, ← hu, ← hg, ← funext hw]
          exact PureElement.ofData_self u
        rw [this]
        rfl
      · rw [if_neg fun h => hb h.2, ofData_mul_of_ne _ _ v (huv ▸ hb)]
    · rw [if_neg hc, zero_mul, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hc ⟨ht, h1, h2, h3⟩
  simp only [leftShift, Finset.sum_mul]
  rw [Finset.sum_eq_single x ?_ (by simp), Finset.sum_eq_single u.right ?_ (by simp),
    hone, if_pos ⟨rfl, rfl⟩]
  · intro b _ hb
    rw [hone, if_neg fun h => hb h.2]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hone, if_neg fun h => ha h.1]

/-- A pure element without exterior generators and with room for a shift at `t` factors through
the state on the other side of the shift, both factors being pure elements. -/
theorem exists_shift_factor (p : PureElement m k S) (z : IdemState m k) (t : ℕ) (e : ℤ)
    (he : e = 1 ∨ e = -1)
    (hz : ∀ s, countFrom p.left.1 s - countFrom z.1 s = if s = t then e else 0)
    (hgap : countFrom p.left.1 t - countFrom p.right.1 t = e) :
    ∃ u v : PureElement m k S, u.left = p.left ∧ u.right = z ∧ v.left = z ∧ v.right = p.right ∧
      u.gens = ∅ ∧ (∀ s, u.weight s = if s = t then 1 else 0) ∧ v.gens = p.gens ∧
      ∀ s, u.weight s + v.weight s = p.weight s := by
  classical
  have hwt : 1 ≤ p.weight t := by
    have := p.min_le t
    rw [hgap] at this
    rcases he with rfl | rfl <;> simp at this <;> omega
  have hsupp : ∀ s, s = 0 ∨ m < s → (if s = t then 1 else 0 : ℕ) = 0 := fun s hs => by
    split
    · subst s
      have := p.support t hs
      omega
    · rfl
  have hmin1 : ∀ s, |countFrom p.left.1 s - countFrom z.1 s| ≤ ((if s = t then 1 else 0 : ℕ) : ℤ) :=
    fun s => by
      rw [hz s]
      split <;> rcases he with rfl | rfl <;> simp
  have hpar1 : ∀ s, Even (((if s = t then 1 else 0 : ℕ) : ℤ) -
      (countFrom p.left.1 s - countFrom z.1 s)) := fun s => by
    rw [hz s]
    split <;> rcases he with rfl | rfl <;> simp
  have hmin2 : ∀ s, |countFrom z.1 s - countFrom p.right.1 s| ≤
      ((p.weight s - if s = t then 1 else 0 : ℕ) : ℤ) := fun s => by
    have h0 := hz s
    have h1 := p.min_le s
    rw [abs_le] at h1 ⊢
    by_cases hs : s = t
    · subst s
      simp only [if_true] at h0 ⊢
      rcases he with rfl | rfl <;> omega
    · simp only [hs, if_false] at h0 ⊢
      omega
  have hpar2 : ∀ s, Even (((p.weight s - if s = t then 1 else 0 : ℕ) : ℤ) -
      (countFrom z.1 s - countFrom p.right.1 s)) := fun s => by
    have h0 := hz s
    have h1 := p.parity s
    rw [Int.even_iff] at h1 ⊢
    by_cases hs : s = t
    · subst s
      simp only [if_true] at h0 ⊢
      rcases he with rfl | rfl <;> omega
    · simp only [hs, if_false] at h0 ⊢
      omega
  have hsum : (fun s => (if s = t then 1 else 0) + (p.weight s - if s = t then 1 else 0)) =
      p.weight := funext fun s => by
    by_cases hs : s = t
    · subst s; simp only [if_true]; omega
    · simp [hs]
  have hnv1 : ¬ Vanishes m p.left.1 z.1 fun s => if s = t then 1 else 0 := fun h => by
    have := h.add_right p.left.le z.le (p.left.card.trans z.card.symm) hmin1 hmin2
    rw [hsum] at this
    exact p.not_vanishes this
  have hnv2 : ¬ Vanishes m z.1 p.right.1 fun s => p.weight s - if s = t then 1 else 0 := fun h => by
    have := h.add_left z.le p.right.le (z.card.trans p.right.card.symm) hmin1 hmin2
    rw [hsum] at this
    exact p.not_vanishes this
  exact ⟨⟨p.left, z, fun s => if s = t then 1 else 0, ∅, hmin1, hpar1, hsupp,
      Finset.empty_subset _, hnv1⟩,
    ⟨z, p.right, fun s => p.weight s - if s = t then 1 else 0, p.gens, hmin2, hpar2,
      fun s hs => by simp [p.support s hs], p.gens_subset, hnv2⟩,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun s => congrFun hsum s⟩

open Classical in
/-- One step of the factorisation of a pure element without exterior generators: it is an
idempotent, or a variable or a shift times a pure element of smaller weight. -/
theorem basisElem_eq_idem_or_mul (p : PureElement m k S) (hp : p.gens = ∅) :
    basisElem p = idempotent p.left ∨
      ∃ t ∈ Finset.Icc 1 m, ∃ v : PureElement m k S, v.gens = ∅ ∧
        ∑ s ∈ Finset.Icc 1 m, v.weight s < ∑ s ∈ Finset.Icc 1 m, p.weight s ∧
        (basisElem p = varU t * basisElem v ∨ basisElem p = rightShift t * basisElem v ∨
          basisElem p = leftShift t * basisElem v) := by
  have hc : Close p.left.1 p.right.1 := by
    by_contra h
    exact p.not_vanishes (Or.inl h)
  have hsupp : ∀ t, p.weight t ≠ 0 → t ∈ Finset.Icc 1 m := fun t ht => by
    rw [Finset.mem_Icc]
    by_contra h
    exact ht (p.support t (by omega))
  have hlt : ∀ (v : PureElement m k S) (t : ℕ), t ∈ Finset.Icc 1 m →
      (∀ s, v.weight s ≤ p.weight s) → v.weight t < p.weight t →
      ∑ s ∈ Finset.Icc 1 m, v.weight s < ∑ s ∈ Finset.Icc 1 m, p.weight s :=
    fun v t ht hle h => Finset.sum_lt_sum (fun s _ => hle s) ⟨t, ht, h⟩
  have hgapw : ∀ t, countFrom p.left.1 t - countFrom p.right.1 t ≠ 0 → p.weight t ≠ 0 :=
    fun t h h' => by
      have := p.min_le t
      rw [h'] at this
      simp only [Nat.cast_zero, abs_nonpos_iff] at this
      exact h this
  by_cases hbig : ∃ t, |countFrom p.left.1 t - countFrom p.right.1 t| + 2 ≤ p.weight t
  · obtain ⟨t, ht⟩ := hbig
    have habs := abs_nonneg (countFrom p.left.1 t - countFrom p.right.1 t)
    have htm : t ∈ Finset.Icc 1 m := hsupp t (by omega)
    let W : ℕ → ℕ := fun s => p.weight s - if s = t then 2 else 0
    have hadd : ∀ s, (if s = t then 2 else 0) + W s = p.weight s := fun s => by
      simp only [W]
      by_cases hs : s = t
      · subst s; simp only [if_true]; omega
      · simp [hs]
    let v : PureElement m k S :=
      { left := p.left
        right := p.right
        weight := W
        gens := ∅
        min_le := fun s => by
          have h0 := p.min_le s
          simp only [W]
          by_cases hs : s = t
          · subst s; simp only [if_true]; omega
          · simpa [hs] using h0
        parity := fun s => by
          have h0 := p.parity s
          rw [Int.even_iff] at h0 ⊢
          simp only [W]
          by_cases hs : s = t
          · subst s; simp only [if_true]; omega
          · simpa [hs] using h0
        support := fun s hs => by simp [W, p.support s hs]
        gens_subset := Finset.empty_subset _
        not_vanishes := fun h => by
          refine p.not_vanishes (h.imp_right ?_)
          rintro ⟨i, j, hij, hjm, hi, hj, h'⟩
          refine ⟨i, j, hij, hjm, hi, hj, fun s hs hs' => ⟨(h' s hs hs').1, ?_⟩⟩
          exact (h' s hs hs').2.trans (Nat.sub_le _ _) }
    refine Or.inr ⟨t, htm, v, rfl, hlt v t htm (fun s => Nat.sub_le _ _) ?_, Or.inl ?_⟩
    · change p.weight t - (if t = t then 2 else 0) < p.weight t
      simp only [if_true]
      omega
    · rw [varU_eq_sum, sum_ofData_mul v _ ∅ (fun s => by split <;> simp) (support_point htm)
        (Finset.empty_subset _) (Finset.disjoint_empty_left _)]
      have : (fun s => (if s = t then 2 else 0) + v.weight s) = p.weight := funext hadd
      rw [this, show (∅ : Finset ℕ) ∪ v.gens = p.gens by simp [v, hp],
        show v.left = p.left from rfl, show v.right = p.right from rfl, PureElement.ofData_self]
      rfl
  · simp only [not_exists, not_le] at hbig
    have hmin : ∀ t, (p.weight t : ℤ) = |countFrom p.left.1 t - countFrom p.right.1 t| := fun t => by
      have h1 := hbig t
      have h2 := p.min_le t
      have h3 := p.parity t
      rw [Int.even_iff] at h3
      rcases abs_cases (countFrom p.left.1 t - countFrom p.right.1 t) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rw [e] at h1 h2 ⊢ <;> omega
    by_cases hall : ∀ t, countFrom p.left.1 t = countFrom p.right.1 t
    · left
      have hxy : p.left = p.right := Subtype.ext (eq_of_countFrom_eq hall)
      refine congrArg basisElem (PureElement.ext rfl hxy.symm (funext fun t => ?_) hp)
      change p.weight t = 0
      have := hmin t
      rw [hall t, sub_self, abs_zero] at this
      omega
    right
    by_cases hpos : ∃ t, countFrom p.right.1 t < countFrom p.left.1 t
    · have hspec := Nat.find_spec hpos
      have hmini := fun s (hs : s < Nat.find hpos) => Nat.find_min hpos hs
      obtain ⟨t, hts⟩ : ∃ t, Nat.find hpos = t := ⟨_, rfl⟩
      rw [hts] at hspec hmini
      obtain ⟨htx, hgap⟩ := gap_pos_imp hc hspec
      have htm : t ∈ Finset.Icc 1 m := hsupp t (hgapw t (by omega))
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 htm).1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hsx : s ∉ p.left.1 := fun h => by
        have hx := countFrom_eq_succ_add_ind p.left.1 s
        have hy := countFrom_eq_succ_add_ind p.right.1 s
        have hb : ind p.right.1 s ≤ 1 := by unfold ind; split <;> simp
        have := hmini s (by omega)
        simp only [ind, h, if_true] at hx
        omega
      let z : IdemState m k := ⟨insert s (p.left.1.erase (s + 1)), Finset.mem_powersetCard.2
        ⟨Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 (by
            have := (Finset.mem_Icc.1 htm).2; omega),
          (Finset.erase_subset _ _).trans (Finset.mem_powersetCard.1 p.left.2).1⟩, by
          rw [Finset.card_insert_of_notMem (by simp [hsx]), Finset.card_erase_of_mem htx,
            p.left.card]
          have : 0 < p.left.1.card := Finset.card_pos.2 ⟨_, htx⟩
          rw [p.left.card] at this
          omega⟩⟩
      obtain ⟨u, v, hu, hur, hvl, hvr, hug, huw, hvg, hsum⟩ :=
        exists_shift_factor p z (s + 1) 1 (Or.inl rfl) (fun a => by
          rw [show z.1 = insert s (p.left.1.erase (s + 1)) from rfl, countFrom_move htx hsx a]
          split_ifs <;> omega) (by omega)
      refine ⟨s + 1, htm, v, hvg.trans hp,
        hlt v (s + 1) htm (fun a => by have := hsum a; omega) ?_, Or.inr (Or.inr ?_)⟩
      · have := hsum (s + 1)
        rw [huw, if_pos rfl] at this
        omega
      · have hz1 : s + 1 - 1 ∈ u.right.1 := by simp [hur, z]
        have hz2 : s + 1 ∉ u.right.1 := by simp [hur, z]
        rw [leftShift_mul ht1 hu (hur.trans hvl.symm) hug huw hz1 hz2 ?_]
        · exact (basisElem_eq_mul hu (hur.trans hvl.symm) hvr
            (by simp [hug]) hsum (by simp [hug, hvg])).symm
        · simp only [hur, z, Nat.add_sub_cancel]
          rw [move_move htx hsx]
    · simp only [not_exists, not_lt] at hpos
      obtain ⟨t₀, ht₀⟩ := not_forall.1 hall
      have hlt₀ : countFrom p.left.1 t₀ < countFrom p.right.1 t₀ :=
        lt_of_le_of_ne (hpos t₀) ht₀
      let P : ℕ → Prop := fun t => countFrom p.left.1 t < countFrom p.right.1 t
      have hle : t₀ ≤ m := (Finset.mem_Icc.1 (hsupp t₀ (hgapw t₀ (by omega)))).2
      have hspec : P (Nat.findGreatest P m) := Nat.findGreatest_spec hle hlt₀
      obtain ⟨t, hts⟩ : ∃ t, Nat.findGreatest P m = t := ⟨_, rfl⟩
      rw [hts] at hspec
      have htm : t ∈ Finset.Icc 1 m := hsupp t (hgapw t (by simp only [P] at hspec; omega))
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 htm).1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      obtain ⟨hsx, hgap⟩ := gap_neg_imp hc hspec
      have htx : s + 1 ∉ p.left.1 := fun h => by
        have hx := countFrom_eq_succ_add_ind p.left.1 (s + 1)
        have hy := countFrom_eq_succ_add_ind p.right.1 (s + 1)
        simp only [ind, h, if_true] at hx
        have hb : ind p.right.1 (s + 1) ≤ 1 := by unfold ind; split <;> simp
        have hneg : P (s + 1 + 1) := by simp only [P]; omega
        have hm : s + 1 + 1 ≤ m :=
          (Finset.mem_Icc.1 (hsupp _ (hgapw _ (by simp only [P] at hneg; omega)))).2
        have := Nat.le_findGreatest (P := P) hm hneg
        omega
      let z : IdemState m k := ⟨insert (s + 1) (p.left.1.erase s), Finset.mem_powersetCard.2
        ⟨Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 (by
            have := (Finset.mem_Icc.1 htm).2; omega),
          (Finset.erase_subset _ _).trans (Finset.mem_powersetCard.1 p.left.2).1⟩, by
          rw [Finset.card_insert_of_notMem (by simp [htx]), Finset.card_erase_of_mem hsx,
            p.left.card]
          have : 0 < p.left.1.card := Finset.card_pos.2 ⟨_, hsx⟩
          rw [p.left.card] at this
          omega⟩⟩
      obtain ⟨u, v, hu, hur, hvl, hvr, hug, huw, hvg, hsum⟩ :=
        exists_shift_factor p z (s + 1) (-1) (Or.inr rfl) (fun a => by
          rw [show z.1 = insert (s + 1) (p.left.1.erase s) from rfl, countFrom_move hsx htx a]
          split_ifs <;> omega) (by omega)
      refine ⟨s + 1, htm, v, hvg.trans hp,
        hlt v (s + 1) htm (fun a => by have := hsum a; omega) ?_, Or.inr (Or.inl ?_)⟩
      · have := hsum (s + 1)
        rw [huw, if_pos rfl] at this
        omega
      · rw [rightShift_mul ht1 hu (hur.trans hvl.symm) hug huw (by simpa using hsx) htx ?_]
        · exact (basisElem_eq_mul hu (hur.trans hvl.symm) hvr
            (by simp [hug]) hsum (by simp [hug, hvg])).symm
        · simp only [hur, z, Nat.add_sub_cancel]

/-- The algebra is generated by the idempotents, the variables, the shifts and the exterior
generators. -/
theorem closure_generators_eq_top :
    Subring.closure
      (Set.range (fun x : IdemState m k => (idempotent x : SliceAlgebra m k S))
        ∪ varU '' (Finset.Icc 1 m : Set ℕ) ∪ rightShift '' (Finset.Icc 1 m : Set ℕ)
        ∪ leftShift '' (Finset.Icc 1 m : Set ℕ) ∪ genC '' (S : Set ℕ)) = ⊤ := by
  set R := Subring.closure
      (Set.range (fun x : IdemState m k => (idempotent x : SliceAlgebra m k S))
        ∪ varU '' (Finset.Icc 1 m : Set ℕ) ∪ rightShift '' (Finset.Icc 1 m : Set ℕ)
        ∪ leftShift '' (Finset.Icc 1 m : Set ℕ) ∪ genC '' (S : Set ℕ)) with hR
  have hI : ∀ x : IdemState m k, (idempotent x : SliceAlgebra m k S) ∈ R := fun x =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩))))
  have hU : ∀ t ∈ Finset.Icc 1 m, (varU t : SliceAlgebra m k S) ∈ R := fun t ht =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, Finset.mem_coe.2 ht, rfl⟩))))
  have hRt : ∀ t ∈ Finset.Icc 1 m, (rightShift t : SliceAlgebra m k S) ∈ R := fun t ht =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨t, Finset.mem_coe.2 ht, rfl⟩)))
  have hLt : ∀ t ∈ Finset.Icc 1 m, (leftShift t : SliceAlgebra m k S) ∈ R := fun t ht =>
    Subring.subset_closure (Or.inl (Or.inr ⟨t, Finset.mem_coe.2 ht, rfl⟩))
  have hC : ∀ j ∈ S, (genC j : SliceAlgebra m k S) ∈ R := fun j hj =>
    Subring.subset_closure (Or.inr ⟨j, Finset.mem_coe.2 hj, rfl⟩)
  have hplain : ∀ n, ∀ p : PureElement m k S, p.gens = ∅ →
      ∑ s ∈ Finset.Icc 1 m, p.weight s = n → basisElem p ∈ R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp hn
      rcases basisElem_eq_idem_or_mul p hp with h | ⟨t, ht, v, hv, hlt, h | h | h⟩
      · exact h ▸ hI _
      · exact h ▸ R.mul_mem (hU t ht) (ih _ (hn ▸ hlt) v hv rfl)
      · exact h ▸ R.mul_mem (hRt t ht) (ih _ (hn ▸ hlt) v hv rfl)
      · exact h ▸ R.mul_mem (hLt t ht) (ih _ (hn ▸ hlt) v hv rfl)
  have hgens : ∀ n, ∀ p : PureElement m k S, p.gens.card = n → basisElem p ∈ R := by
    intro n
    induction n with
    | zero => exact fun p hp => hplain _ p (Finset.card_eq_zero.1 hp) rfl
    | succ n ih =>
      intro p hp
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < p.gens.card by omega)
      let q : PureElement m k S :=
        { left := p.left, right := p.right, weight := p.weight, gens := p.gens.erase j
          min_le := p.min_le, parity := p.parity, support := p.support
          gens_subset := (Finset.erase_subset _ _).trans p.gens_subset
          not_vanishes := p.not_vanishes }
      have hq : q.gens.card = n := by
        change (p.gens.erase j).card = n
        rw [Finset.card_erase_of_mem hj]
        omega
      have hjS := Finset.mem_inter.1 (p.gens_subset hj)
      have h : genC j * basisElem q = basisElem p := by
        rw [genC_eq_sum, sum_ofData_mul q _ {j} (fun _ => Even.zero) (fun _ _ => rfl)
          (Finset.singleton_subset_iff.2 (p.gens_subset hj)) (by simp [q])]
        simp only [zero_add, q, ← Finset.insert_eq, Finset.insert_erase hj,
          PureElement.ofData_self]
        rfl
      exact h ▸ R.mul_mem (hC j hjS.1) (ih q hq)
  have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rw [eq_top_iff]
  rintro a -
  induction a using induction_linear with
  | zero => exact R.zero_mem
  | add a b ha hb => exact R.add_mem ha hb
  | single p r =>
    rcases h01 r with rfl | rfl
    · rw [zero_smul]; exact R.zero_mem
    · rw [one_smul]; exact hgens _ p rfl

end SliceAlgebra

/-- The algebra without points has one pure element. -/
theorem natCard_pureElement_zero : Nat.card (PureElement 0 0 ∅) = 1 := by
  have hs : Subsingleton (PureElement 0 0 ∅) := ⟨fun p q => by
    have hst : ∀ x y : IdemState 0 0, x = y := fun x y => Subtype.ext
      ((Finset.card_eq_zero.1 x.card).trans (Finset.card_eq_zero.1 y.card).symm)
    refine PureElement.ext (hst _ _) (hst _ _) (funext fun t => ?_) ?_
    · rw [p.support t (by omega), q.support t (by omega)]
    · rw [Finset.subset_empty.1 (p.gens_subset.trans Finset.inter_subset_left),
        Finset.subset_empty.1 (q.gens_subset.trans Finset.inter_subset_left)]⟩
  have : Nonempty (PureElement 0 0 ∅) := ⟨PureElement.idem ⟨∅, by simp⟩⟩
  exact Nat.card_unique

end BorderedKnot
