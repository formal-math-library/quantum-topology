/-
Sums over the paths of a square matrix of algebra elements.
-/
import Canon.BorderedFloer.BoxTensor
import Canon.Lemmas.FurtherNotions.BorderedRows.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Matrix.Basic

/-!
# Path sums

A function on lists of algebra elements and a square matrix of such elements give, for every
length, a matrix: sum the values at the entries along the paths of that length.  These sums are
the terms of the box tensor product.  This file computes the path sums of the two kinds of terms
in the A∞ relations: splittings give products, and the terms coming from the algebra cancel when
the matrix satisfies the structure equation of a type D structure.

## Main results

* `BorderedFloer.pathTotal_splitSum`: the total of a splitting sum is a product of totals.
* `BorderedFloer.pathTotal_algebraTerms`: the total of the algebra terms vanishes.
* `BorderedFloer.isPathFinite_of_isBounded`: over a bounded type D structure the sums are finite.
-/

open Finset FurtherNotions
open scoped TensorProduct

namespace BorderedFloer

section Recursion

variable {A H R : Type*} [Fintype H] [DecidableEq H] [AddCommMonoid R]

/-- The sum, over the paths of a given length between two indices, of the values of a function
at the lists of entries along them. -/
def pathSum (δ : Matrix H H A) : ℕ → (List A → R) → Matrix H H R
  | 0, f => Matrix.diagonal fun _ => f []
  | k + 1, f => Matrix.of fun y y' => ∑ z, pathSum δ k (fun l => f (δ y z :: l)) z y'

/-- The paths of length zero stay where they are. -/
theorem pathSum_zero (δ : Matrix H H A) (f : List A → R) (y y' : H) :
    pathSum δ 0 f y y' = if y = y' then f [] else 0 :=
  Matrix.diagonal_apply ..

/-- A path of positive length has a first step. -/
theorem pathSum_succ (δ : Matrix H H A) (k : ℕ) (f : List A → R) (y y' : H) :
    pathSum δ (k + 1) f y y' = ∑ z, pathSum δ k (fun l => f (δ y z :: l)) z y' :=
  rfl

/-- The recursive sum is the sum over the paths. -/
theorem pathSum_eq_sum (δ : Matrix H H A) (k : ℕ) (f : List A → R) (y y' : H) :
    pathSum δ k f y y' = ∑ w : Fin (k + 1) → H, if w 0 = y ∧ w (Fin.last k) = y' then
      f (List.ofFn fun j => δ (w j.castSucc) (w j.succ)) else 0 := by
  induction k generalizing f y with
  | zero =>
    rw [pathSum_zero, ← (Equiv.funUnique (Fin 1) H).symm.sum_comp,
      Finset.sum_eq_single y]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  | succ k ih =>
    rw [pathSum_succ, ← (Fin.consEquiv fun _ : Fin (k + 2) => H).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun w _ => ?_).trans Finset.sum_comm)
    simp [Fin.consEquiv, ← Fin.succ_last, List.ofFn_succ, ite_and]

/-- Only the values on the lists of the given length matter. -/
theorem pathSum_congr (δ : Matrix H H A) (k : ℕ) {f g : List A → R}
    (h : ∀ l, l.length = k → f l = g l) : pathSum δ k f = pathSum δ k g := by
  ext y y'
  simp only [pathSum_eq_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [h _ (List.length_ofFn ..)]

/-- A function vanishing on the lists of the given length has path sum zero. -/
theorem pathSum_eq_zero (δ : Matrix H H A) (k : ℕ) {f : List A → R}
    (h : ∀ l, l.length = k → f l = 0) : pathSum δ k f = 0 := by
  ext y y'
  rw [pathSum_eq_sum, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun w _ => by rw [h _ (List.length_ofFn ..), ite_self]

/-- A path sum commutes with additive maps. -/
theorem pathSum_map {R' : Type*} [AddCommMonoid R'] (φ : R →+ R') (δ : Matrix H H A) (k : ℕ)
    (f : List A → R) (y y' : H) :
    pathSum δ k (fun l => φ (f l)) y y' = φ (pathSum δ k f y y') := by
  simp only [pathSum_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-- A path sum is additive in the function. -/
theorem pathSum_add (δ : Matrix H H A) (k : ℕ) (f g : List A → R) :
    pathSum δ k (fun l => f l + g l) = pathSum δ k f + pathSum δ k g := by
  ext y y'
  simp only [Matrix.add_apply, pathSum_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-- A path sum commutes with finite sums. -/
theorem pathSum_sum {α : Type*} (s : Finset α) (δ : Matrix H H A) (k : ℕ)
    (f : α → List A → R) :
    pathSum δ k (fun l => ∑ a ∈ s, f a l) = ∑ a ∈ s, pathSum δ k (f a) := by
  classical
  induction s using Finset.induction with
  | empty => exact pathSum_eq_zero δ k fun _ _ => Finset.sum_empty
  | insert a s ha ih => simp only [Finset.sum_insert ha, pathSum_add, ih]

/-- The total of the path sums of all lengths. -/
noncomputable def pathTotal (δ : Matrix H H A) (f : List A → R) : Matrix H H R :=
  Matrix.of fun y y' => ∑ᶠ k, pathSum δ k f y y'

/-- The path sums vanish in all large lengths. -/
def IsPathFinite (δ : Matrix H H A) (f : List A → R) : Prop :=
  ∃ n, ∀ k, n ≤ k → pathSum δ k f = 0

/-- Where the path sums vanish from some length on, the total is a finite sum. -/
theorem pathTotal_eq_sum {δ : Matrix H H A} {f : List A → R} {n : ℕ}
    (h : ∀ k, n ≤ k → pathSum δ k f = 0) (y y' : H) :
    pathTotal δ f y y' = ∑ k ∈ range n, pathSum δ k f y y' := by
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Function.mem_support, ne_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  exact hk (by rw [h k (by omega)]; rfl)

/-- A finite sum of path-finite functions is path-finite. -/
theorem IsPathFinite.add {δ : Matrix H H A} {f g : List A → R} (hf : IsPathFinite δ f)
    (hg : IsPathFinite δ g) : IsPathFinite δ fun l => f l + g l := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨n + m, fun k hk => by rw [pathSum_add, hn k (by omega), hm k (by omega), add_zero]⟩

/-- The total is additive. -/
theorem pathTotal_add {δ : Matrix H H A} {f g : List A → R} (hf : IsPathFinite δ f)
    (hg : IsPathFinite δ g) :
    pathTotal δ (fun l => f l + g l) = pathTotal δ f + pathTotal δ g := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  ext y y'
  rw [Matrix.add_apply, pathTotal_eq_sum (n := n + m) (fun k hk => hn k (by omega)),
    pathTotal_eq_sum (n := n + m) (fun k hk => hm k (by omega)),
    pathTotal_eq_sum (n := n + m) (f := fun l => f l + g l)
      (fun k hk => by rw [pathSum_add, hn k (by omega), hm k (by omega), add_zero]),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [pathSum_add, Matrix.add_apply]

end Recursion

section Splitting

variable {A H G G' G'' : Type*} [Fintype H] [DecidableEq H]

/-- The sum over the splittings as a sum of products. -/
theorem splitSum_eq_sum (f : List A → G → G' →₀ ZMod 2) (g : List A → G' → G'' →₀ ZMod 2)
    (as : List A) :
    splitSum f g as = ∑ j ∈ range (as.length + 1), rowMul (f (as.take j)) (g (as.drop j)) :=
  funext fun x => by
    rw [Finset.sum_apply]
    rfl

/-- The entries of the sum over the splittings, if the generators in the middle are finite in
number. -/
theorem splitSum_apply [Fintype G'] (f : List A → G → G' →₀ ZMod 2)
    (g : List A → G' → G'' →₀ ZMod 2) (as : List A) (x : G) (z : G'') :
    splitSum f g as x z =
      ∑ j ∈ range (as.length + 1), ∑ y, f (as.take j) x y * g (as.drop j) y z := by
  simp only [splitSum_eq_sum, Finset.sum_apply, Finsupp.finsetSum_apply, rowMul_apply_eq_sum]

/-- The first splitting separates off the empty list. -/
theorem splitSum_cons (f : List A → G → G' →₀ ZMod 2) (g : List A → G' → G'' →₀ ZMod 2)
    (a : A) (l : List A) :
    splitSum f g (a :: l) = rowMul (f []) (g (a :: l)) + splitSum (fun t => f (a :: t)) g l := by
  rw [splitSum_eq_sum, List.length_cons, Finset.sum_range_succ', add_comm, splitSum_eq_sum]
  rfl

/-- The path sum of a splitting sum is the sum of the products of path sums. -/
theorem pathSum_splitSum (δ : Matrix H H A) (k : ℕ) (f : List A → G → G' →₀ ZMod 2)
    (g : List A → G' → G'' →₀ ZMod 2) (y y' : H) :
    pathSum δ k (splitSum f g) y y' =
      ∑ j ∈ range (k + 1), ∑ z, rowMul (pathSum δ j f y z) (pathSum δ (k - j) g z y') := by
  induction k generalizing f y with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_eq_single y, pathSum_zero, pathSum_zero, pathSum_zero]
    · by_cases h : y = y' <;> simp [h, splitSum_eq_sum]
    · intro z _ hz
      simp [pathSum_zero, hz.symm]
    · simp
  | succ k ih =>
    have hφ : ∀ z, pathSum δ k (fun l => rowMul (f []) (g (δ y z :: l))) z y' =
        rowMul (f []) (pathSum δ k (fun l => g (δ y z :: l)) z y') := fun z =>
      pathSum_map (rowMulHom (f [])) δ k (fun l => g (δ y z :: l)) z y'
    simp only [pathSum_succ, splitSum_cons, pathSum_add, Matrix.add_apply,
      Finset.sum_add_distrib, ih, hφ]
    rw [Finset.sum_range_succ' (n := k + 1), add_comm (∑ z, rowMul (f []) _)]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pathSum_succ, sum_rowMul, Nat.succ_sub_succ_eq_sub]
    · rw [← rowMul_sum]
      symm
      rw [Finset.sum_eq_single y]
      · rw [pathSum_zero, if_pos rfl, Nat.sub_zero]
        rfl
      · intro z _ hz
        simp [pathSum_zero, hz.symm]
      · simp

/-- The total of a splitting sum is the product of the totals. -/
theorem pathTotal_splitSum {δ : Matrix H H A} {f : List A → G → G' →₀ ZMod 2}
    {g : List A → G' → G'' →₀ ZMod 2} (hf : IsPathFinite δ f) (hg : IsPathFinite δ g) :
    IsPathFinite δ (splitSum f g) ∧ ∀ y y', pathTotal δ (splitSum f g) y y' =
      ∑ z, rowMul (pathTotal δ f y z) (pathTotal δ g z y') := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  have hfin : ∀ k, n + m ≤ k → pathSum δ k (splitSum f g) = 0 := by
    intro k hk
    ext y y' : 1
    rw [pathSum_splitSum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hj : n ≤ j
    · simp [hn j hj]
    · simp [hm (k - j) (by omega)]
  refine ⟨⟨_, hfin⟩, fun y y' => ?_⟩
  rw [pathTotal_eq_sum hfin]
  simp only [pathSum_splitSum, pathTotal_eq_sum hn, pathTotal_eq_sum hm, sum_rowMul, rowMul_sum]
  set P : ℕ → ℕ → G → G'' →₀ ZMod 2 := fun j l =>
    ∑ z, rowMul (pathSum δ j f y z) (pathSum δ l g z y') with hP
  have hj : ∀ j, n ≤ j → ∀ l, P j l = 0 := fun j h l => by simp [hP, hn j h]
  have hl : ∀ j l, m ≤ l → P j l = 0 := fun j l h => by simp [hP, hm l h]
  calc ∑ k ∈ range (n + m), ∑ j ∈ range (k + 1), P j (k - j)
      = ∑ j ∈ range (n + m), ∑ l ∈ range (n + m - j), P j l := Finset.sum_range_diag_flip ..
    _ = ∑ j ∈ range n, ∑ l ∈ range (n + m - j), P j l :=
      (Finset.sum_subset (Finset.range_mono (Nat.le_add_right n m)) fun j _ h =>
        Finset.sum_eq_zero fun l _ => hj j (by simpa using h) l).symm
    _ = ∑ j ∈ range n, ∑ l ∈ range m, P j l := Finset.sum_congr rfl fun j h =>
      (Finset.sum_subset (Finset.range_mono (by rw [Finset.mem_range] at h; omega))
        fun l _ h => hl j l (by simpa using h)).symm
    _ = _ := by
      simp only [hP]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans ?_
      exact Finset.sum_comm

end Splitting

section AlgebraTerms

variable {A H R : Type*} [Fintype H] [DecidableEq H]

/-- The sum over the positions of the values with that entry differentiated, recursively. -/
def diffTerms [AddCommMonoid R] (d : A → A) : (List A → R) → List A → R
  | _, [] => 0
  | f, a :: l => f (d a :: l) + diffTerms d (fun t => f (a :: t)) l

/-- The sum over the neighbouring positions of the values with them multiplied, recursively. -/
def mulTerms [Mul A] [AddCommMonoid R] : (List A → R) → List A → R
  | _, [] => 0
  | _, [_] => 0
  | f, a :: b :: l => f (a * b :: l) + mulTerms (fun t => f (a :: t)) (b :: l)

/-- The recursive differentiated sum is the sum over the positions. -/
theorem diffTerms_eq_sum [AddCommMonoid R] (d : A → A) : ∀ (f : List A → R) (l : List A),
    diffTerms d f l = ∑ i : Fin l.length, f (l.set (i : ℕ) (d l[(i : ℕ)]))
  | _, [] => by simp [diffTerms]
  | f, a :: l => by
    rw [diffTerms, diffTerms_eq_sum d (fun t => f (a :: t)) l]
    symm
    exact Fin.sum_univ_succ (n := l.length) _

/-- The recursive multiplied sum is the sum over the neighbours. -/
theorem mulTerms_eq_sum [Mul A] [AddCommMonoid R] : ∀ (f : List A → R) (as : List A),
    mulTerms f as = ∑ l : Fin (as.length - 1), f (as.take (l : ℕ) ++
      (as[(l : ℕ)]'(by omega) * as[(l : ℕ) + 1]'(by omega)) :: as.drop ((l : ℕ) + 2))
  | _, [] => by simp [mulTerms]
  | _, [_] => by simp [mulTerms]
  | f, a :: b :: r => by
    rw [mulTerms, mulTerms_eq_sum (fun t => f (a :: t)) (b :: r)]
    symm
    exact Fin.sum_univ_succ (n := r.length) _

/-- The function is additive in each entry of the list. -/
def IsEntryAdditive [Add A] [Add R] (f : List A → R) : Prop :=
  ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post)

/-- Fixing the first entry keeps additivity. -/
theorem IsEntryAdditive.cons [Add A] [Add R] {f : List A → R} (hf : IsEntryAdditive f) (c : A) :
    IsEntryAdditive fun t => f (c :: t) :=
  fun pre a b post => hf (c :: pre) a b post

/-- An additive function vanishes on a list with a zero entry. -/
theorem IsEntryAdditive.map_zero [AddMonoid A] [AddCommGroup R] {f : List A → R}
    (hf : IsEntryAdditive f) (pre post : List A) : f (pre ++ 0 :: post) = 0 := by
  simpa using hf pre 0 0 post

/-- An additive function commutes with finite sums in the first entry. -/
theorem IsEntryAdditive.map_sum [AddCommMonoid A] [AddCommGroup R] {f : List A → R}
    (hf : IsEntryAdditive f) {α : Type*} (s : Finset α) (a : α → A) (l : List A) :
    f ((∑ i ∈ s, a i) :: l) = ∑ i ∈ s, f (a i :: l) :=
  _root_.map_sum (AddMonoidHom.mk' (fun b => f (b :: l)) fun b c => hf [] b c l) a s

variable [Ring A] [AddCommGroup R]

/-- For a matrix with `δδ + dδ = 0` the differentiated terms of one length cancel the multiplied
terms of the next. -/
theorem pathSum_mulTerms_add_diffTerms (d : A → A) (δ : Matrix H H A)
    (hrel : ∀ y y', (∑ z, δ y z * δ z y') + d (δ y y') = 0) (k : ℕ) {f : List A → R}
    (hf : IsEntryAdditive f) (y y' : H) :
    pathSum δ (k + 1) (mulTerms f) y y' + pathSum δ k (diffTerms d f) y y' = 0 := by
  induction k generalizing f y with
  | zero =>
    rw [pathSum_eq_zero δ 1, pathSum_eq_zero δ 0]
    · exact add_zero 0
    · intro l hl
      rw [List.length_eq_zero_iff.1 hl, diffTerms]
    · intro l hl
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
      rw [mulTerms]
  | succ k ih =>
    have hmul : pathSum δ (k + 2) (mulTerms f) y y' =
        (∑ u, pathSum δ k (fun l => f ((∑ z, δ y z * δ z u) :: l)) u y') +
          ∑ z, pathSum δ (k + 1) (mulTerms fun t => f (δ y z :: t)) z y' := by
      simp only [pathSum_succ, mulTerms, pathSum_add, Matrix.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp only [hf.map_sum, pathSum_sum, Matrix.sum_apply]
    have hdiff : pathSum δ (k + 1) (diffTerms d f) y y' =
        (∑ u, pathSum δ k (fun l => f (d (δ y u) :: l)) u y') +
          ∑ z, pathSum δ k (diffTerms d fun t => f (δ y z :: t)) z y' := by
      simp only [pathSum_succ, diffTerms, pathSum_add, Matrix.add_apply, Finset.sum_add_distrib]
    rw [hmul, hdiff, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · exact fun z _ => ih (hf.cons _) z
    · intro u _
      rw [← Matrix.add_apply, ← pathSum_add, pathSum_eq_zero δ k]
      · rfl
      · intro l _
        have h := hf [] (∑ z, δ y z * δ z u) (d (δ y u)) l
        simp only [List.nil_append] at h
        rw [← h, hrel]
        exact hf.map_zero [] l

end AlgebraTerms

section Bounded

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {H G G' R : Type*}

/-- The algebra terms are the sum of the differentiated and the multiplied terms. -/
theorem algebraTerms_eq (f : List A → G → G' →₀ ZMod 2) (as : List A) :
    algebraTerms D f as = diffTerms D.d f as + mulTerms f as := by
  rw [diffTerms_eq_sum, mulTerms_eq_sum]
  rfl

/-- Substituting one entry of a listed tuple is setting that entry of the list. -/
theorem ofFn_update {α : Type*} {k : ℕ} [DecidableEq (Fin k)] (v : Fin k → α) (i : Fin k) (a : α) :
    List.ofFn (Function.update v i a) = (List.ofFn v).set (i : ℕ) a := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp [List.getElem_set, Function.update_apply, Fin.ext_iff, eq_comm]

variable [AddCommGroup R] [Module (ZMod 2) R]

/-- An additive function restricted to the lists of one length is multilinear over the field
with two elements. -/
def IsEntryAdditive.toMultilinearMap {f : List A → R} (hf : IsEntryAdditive f) (k : ℕ) :
    MultilinearMap (ZMod 2) (fun _ : Fin k => A) R where
  toFun v := f (List.ofFn v)
  map_update_add' v i a b := by
    simp only [ofFn_update, List.set_eq_take_append_cons_drop, List.length_ofFn, i.isLt, if_true]
    exact hf ..
  map_update_smul' v i c a := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · simp only [zero_smul, ofFn_update, List.set_eq_take_append_cons_drop, List.length_ofFn,
        i.isLt, if_true]
      exact hf.map_zero ..
    · simp

/-- Where an iterate of a type D structure vanishes, so do the path sums of the length of
multilinear functions. -/
theorem pathSum_eq_zero_of_iterate {N : TypeDStructure D} {k : ℕ}
    (hk : ∀ x y, N.iterate k x y = 0) {f : List A → R}
    (F : MultilinearMap (ZMod 2) (fun _ : Fin k => A) R)
    (hF : ∀ v, F v = f (List.ofFn v)) : pathSum N.δ k f = 0 := by
  ext x y
  have h := congr_arg (PiTensorProduct.lift F) (hk x y)
  rw [map_zero, TypeDStructure.iterate, map_sum] at h
  rw [Matrix.zero_apply]
  refine Eq.trans ?_ h
  rw [pathSum_eq_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [PiTensorProduct.lift.tprod, hF]
  · rw [map_zero]

/-- Over a bounded type D structure additive functions and their differentiated terms have
path sums of bounded length. -/
theorem isPathFinite_of_isBounded {N : TypeDStructure D} (hN : N.IsBounded) {f : List A → R}
    (hf : IsEntryAdditive f) :
    IsPathFinite N.δ f ∧ IsPathFinite N.δ (diffTerms D.d f) := by
  choose n hn using hN
  have hk : ∀ k, Finset.univ.sup n ≤ k → ∀ x y, N.iterate k x y = 0 := fun k hk x y =>
    hn x k ((Finset.le_sup (Finset.mem_univ x)).trans hk) y
  refine ⟨⟨_, fun k h => pathSum_eq_zero_of_iterate (hk k h) (hf.toMultilinearMap k)
    fun v => rfl⟩, ⟨_, fun k h => pathSum_eq_zero_of_iterate (hk k h)
      (∑ i : Fin k, (hf.toMultilinearMap k).compLinearMap
        (Function.update (fun _ => LinearMap.id) i D.d)) fun v => ?_⟩⟩
  rw [diffTerms_eq_sum, _root_.sum_apply]
  refine Fintype.sum_equiv (finCongr (List.length_ofFn (f := v)).symm) _ _ fun i => ?_
  simp only [MultilinearMap.compLinearMap_apply, finCongr_apply, Fin.val_cast, List.getElem_ofFn]
  rw [← ofFn_update]
  refine congr_arg f (congr_arg List.ofFn (funext fun j => ?_))
  by_cases h : j = i <;> simp [h]

omit [Module (ZMod 2) R] in
/-- A function vanishing on all long lists has path sums of bounded length, and so do its
differentiated terms. -/
theorem isPathFinite_of_vanishing [Fintype H] [DecidableEq H] (δ : Matrix H H A) {f : List A → R}
    {n : ℕ} (hf : ∀ as : List A, n ≤ as.length → f as = 0) :
    IsPathFinite δ f ∧ IsPathFinite δ (diffTerms D.d f) :=
  ⟨⟨n, fun k hk => pathSum_eq_zero δ k fun l hl => hf l (hl ▸ hk)⟩,
    ⟨n, fun k hk => pathSum_eq_zero δ k fun l hl => by
      rw [diffTerms_eq_sum]
      exact Finset.sum_eq_zero fun i _ => hf _ (by rw [List.length_set, hl]; exact hk)⟩⟩

/-- The total of the algebra terms vanishes over a matrix satisfying the structure equation. -/
theorem pathTotal_algebraTerms [Fintype H] [DecidableEq H] {δ : Matrix H H A}
    (hrel : δ * δ + δ.map D.d = 0) {f : List A → G → G' →₀ ZMod 2} (hf : IsEntryAdditive f)
    (hfin : IsPathFinite δ (diffTerms D.d f)) :
    IsPathFinite δ (algebraTerms D f) ∧ pathTotal δ (algebraTerms D f) = 0 := by
  obtain ⟨n, hn⟩ := hfin
  have hpair : ∀ k, pathSum δ (k + 1) (mulTerms f) + pathSum δ k (diffTerms D.d f) = 0 := by
    intro k
    ext y y' : 1
    exact pathSum_mulTerms_add_diffTerms D.d δ (fun a b => congrFun (congrFun hrel a) b) k hf y y'
  have hsplit : ∀ k, pathSum δ k (algebraTerms D f) =
      pathSum δ k (diffTerms D.d f) + pathSum δ k (mulTerms f) := fun k => by
    rw [← pathSum_add]
    exact pathSum_congr δ k fun l _ => algebraTerms_eq f l
  have halg : ∀ k, n + 1 ≤ k → pathSum δ k (algebraTerms D f) = 0 := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := hpair k
    rw [hn k (by omega), add_zero] at h
    rw [hsplit, hn (k + 1) (by omega), h, add_zero]
  refine ⟨⟨_, halg⟩, ?_⟩
  ext y y' : 1
  have hzero : pathSum δ 0 (mulTerms f) = 0 := pathSum_eq_zero δ 0 fun l hl => by
    rw [List.length_eq_zero_iff.1 hl, mulTerms]
  rw [pathTotal_eq_sum halg]
  simp only [hsplit, Matrix.add_apply, Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Finset.sum_range_succ, hn n le_rfl, Matrix.zero_apply, add_zero, Finset.sum_range_succ',
    hzero, Matrix.zero_apply, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => by
    rw [add_comm, ← Matrix.add_apply, hpair, Matrix.zero_apply]

end Bounded

end BorderedFloer
