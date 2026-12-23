import Canon.ChainFactorization.CalabiYau.Hochschild
import Canon.RingTheory.Hochschild.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

/-!
# The Hochschild chain complex: tests and examples

The examples are algebras in degree zero, seen as A∞ categories with one object, and the quiver
with two objects and the ground ring as each morphism module.
-/

namespace ChainFactorization.HochschildSanity

universe w u

open CategoryTheory GradedLinearQuiver Quiver
open scoped TensorProduct

noncomputable section

variable {K : Type w} [CommRing K]

section General

variable {Q : GradedLinearQuiver.{w, u} K} (A : AInfinityCategory Q)

/-- The differential of the complex is the boundary of closed paths. -/
theorem d_pathWord {m : ℤ} {X : Q.Obj} (t : Path X X) (ht : t.length ≠ 0)
    (hc : pathWord t ∈ hochschildChains Q (m + 1)) :
    (((hochschildChainComplex A).d (m + 1) m).hom ⟨pathWord t, hc⟩).1 = boundary A t := by
  simp only [hochschildChainComplex, ChainComplex.of_d]
  exact boundaryMap_pathWord A t ht

/-- A loop of cohomological degree `n` is a chain of homological degree `-n`. -/
theorem loop_mem {X : Q.Obj} {n : ℤ} (a : Q.homDeg X X n) :
    letter Q X X a.1 ∈ hochschildChains Q (-n) :=
  Submodule.subset_span ⟨X, Path.nil.cons ⟨n, a⟩, by simp, by simp [pathDeg],
    by simp [pathWord]⟩

/-- On one loop the differential is that of the morphism complex. -/
theorem boundary_one {X : Q.Obj} (a : X ⟶ X) :
    boundary A (Path.nil.cons a) = letter Q X X (A.μ (Path.nil.cons a)) := by
  simp [boundary, splitSum, splits, shiftedSign, pathWord, pathDeg, A.μ_nil]

/-- On two arrows: differentiate each factor with the Koszul sign of the suspension, multiply
them, and multiply them in the cyclically moved order. -/
theorem boundary_two {X Y : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ X) :
    boundary A ((Path.nil.cons a).cons b) =
      letter Q X Y (A.μ (Path.nil.cons a)) * letter Q Y X b.2.1 +
      ((a.1 - 1).negOnePow : ℤ) •
        (letter Q X Y a.2.1 * letter Q Y X (A.μ (Path.nil.cons b))) +
      letter Q X X (A.μ ((Path.nil.cons a).cons b)) +
      (((b.1 - 1) * (a.1 - 1)).negOnePow : ℤ) •
        letter Q Y Y (A.μ ((Path.nil.cons b).cons a)) := by
  simp [boundary, splitSum, splits, shiftedSign, pathWord, pathDeg, A.μ_nil]
  abel

/-- On three arrows: the differential of each factor with the Koszul sign of what it passes, the
products of neighbours, the full product, and the products of blocks through the first arrow with
the sign of moving their end to the front. -/
theorem boundary_three_arrows {X Y Z : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ X) :
    boundary A (((Path.nil.cons a).cons b).cons c) =
      letter Q X Y (A.μ (Path.nil.cons a)) * letter Q Y Z b.2.1 * letter Q Z X c.2.1 +
      ((a.1 - 1).negOnePow : ℤ) •
        (letter Q X Y a.2.1 * letter Q Y Z (A.μ (Path.nil.cons b)) * letter Q Z X c.2.1) +
      ((a.1 + b.1 - 2).negOnePow : ℤ) •
        (letter Q X Y a.2.1 * letter Q Y Z b.2.1 * letter Q Z X (A.μ (Path.nil.cons c))) +
      letter Q X Z (A.μ ((Path.nil.cons a).cons b)) * letter Q Z X c.2.1 +
      ((a.1 - 1).negOnePow : ℤ) •
        (letter Q X Y a.2.1 * letter Q Y X (A.μ ((Path.nil.cons b).cons c))) +
      (((c.1 - 1) * (a.1 + b.1 - 2)).negOnePow : ℤ) •
        (letter Q Z Y (A.μ ((Path.nil.cons c).cons a)) * letter Q Y Z b.2.1) +
      letter Q X X (A.μ (((Path.nil.cons a).cons b).cons c)) +
      (((c.1 - 1) * (a.1 + b.1 - 2)).negOnePow : ℤ) •
        letter Q Z Z (A.μ (((Path.nil.cons c).cons a).cons b)) +
      (((b.1 + c.1 - 2) * (a.1 - 1)).negOnePow : ℤ) •
        letter Q Y Y (A.μ (((Path.nil.cons b).cons c).cons a)) := by
  simp [boundary, splitSum, splits, shiftedSign, pathWord, pathDeg, A.μ_nil, mul_assoc]
  abel

/-- In the complex a single loop goes to its differential. -/
theorem d_loop {m : ℤ} {X : Q.Obj} (a : X ⟶ X)
    (hc : pathWord (Path.nil.cons a) ∈ hochschildChains Q (m + 1)) :
    (((hochschildChainComplex A).d (m + 1) m).hom ⟨pathWord (Path.nil.cons a), hc⟩).1 =
      letter Q X X (A.μ (Path.nil.cons a)) :=
  (d_pathWord A _ (by simp) hc).trans (boundary_one A a)

/-- In the complex two arrows go to the differential of either, with the Koszul sign of the
suspension, and to their two cyclic products. -/
theorem d_pair {m : ℤ} {X Y : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ X)
    (hc : pathWord ((Path.nil.cons a).cons b) ∈ hochschildChains Q (m + 1)) :
    (((hochschildChainComplex A).d (m + 1) m).hom ⟨pathWord ((Path.nil.cons a).cons b), hc⟩).1 =
      letter Q X Y (A.μ (Path.nil.cons a)) * letter Q Y X b.2.1 +
      ((a.1 - 1).negOnePow : ℤ) •
        (letter Q X Y a.2.1 * letter Q Y X (A.μ (Path.nil.cons b))) +
      letter Q X X (A.μ ((Path.nil.cons a).cons b)) +
      (((b.1 - 1) * (a.1 - 1)).negOnePow : ℤ) •
        letter Q Y Y (A.μ ((Path.nil.cons b).cons a)) :=
  (d_pathWord A _ (by simp) hc).trans (boundary_two A a b)

end General

section DegreeZero

variable (K) (ι : Type u) (A : Type u)

variable [AddCommGroup A] [Module K A]

/-- All morphism modules equal to `A`, in degree zero. -/
def degreeZero : GradedLinearQuiver.{w, u} K where
  Obj := ι
  Hom _ _ := A
  homDeg _ _ n := if n = 0 then ⊤ else ⊥
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun n => ?_, top_unique (le_iSup_of_le (0 : ℤ) (by simp))⟩
    by_cases h : n = 0
    · subst h
      rw [show (⨆ (j : ℤ) (_ : j ≠ 0), if j = 0 then (⊤ : Submodule K A) else ⊥) = ⊥ from by
        simp +contextual]
      exact disjoint_bot_right
    · simp [h]

variable {K ι A}

/-- A morphism in degree zero. -/
def arrow (X Y : (degreeZero K ι A).Obj) (a : A) : X ⟶ Y :=
  ⟨0, a, show a ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule K A) else ⊥) by simp⟩

/-- The element of the algebra that an arrow carries. -/
def val {X Y : (degreeZero K ι A).Obj} (e : X ⟶ Y) : A := e.2.1

theorem val_mk {X Y : (degreeZero K ι A).Obj} (n : ℤ) (x : A)
    (h : x ∈ (degreeZero K ι A).homDeg X Y n) : val (⟨n, x, h⟩ : X ⟶ Y) = x := rfl

theorem val_mem {X Y : (degreeZero K ι A).Obj} (e : X ⟶ Y) :
    val e ∈ (if e.1 = 0 then (⊤ : Submodule K A) else ⊥) := e.2.2

theorem val_arrow (X Y : (degreeZero K ι A).Obj) (a : A) : val (arrow X Y a) = a := rfl

theorem fst_arrow (X Y : (degreeZero K ι A).Obj) (a : A) : (arrow X Y a).1 = 0 := rfl

theorem snd_arrow (X Y : (degreeZero K ι A).Obj) (a : A) :
    ((arrow X Y a).2 : (degreeZero K ι A).Hom X Y) = a := rfl

theorem letter_zero (X Y : (degreeZero K ι A).Obj) :
    letter (degreeZero K ι A) X Y (0 : A) = 0 := map_zero (letter (degreeZero K ι A) X Y)

/-- Outside degree zero an arrow is zero. -/
theorem deg_zero_or {X Y : (degreeZero K ι A).Obj} (e : X ⟶ Y) : e.1 = 0 ∨ val e = 0 := by
  by_cases h : e.1 = 0
  · exact .inl h
  · exact .inr (by simpa [h] using val_mem e)

end DegreeZero

section Algebra

variable (K) {ι A : Type u} [Ring A] [Algebra K A]

/-- The product of a path of two arrows, zero on other paths. -/
def product {X : (degreeZero K ι A).Obj} :
    ∀ {Y : (degreeZero K ι A).Obj}, Path X Y → A
  | _, .nil => 0
  | _, .cons .nil _ => 0
  | _, .cons (.cons .nil a) b => val a * val b
  | _, .cons (.cons (.cons _ _) _) _ => 0

/-- The product only sees paths of two arrows. -/
theorem product_eq_zero {X Y : (degreeZero K ι A).Obj} (p : Path X Y) (h : p.length ≠ 2) :
    product K p = 0 := by
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, a⟩, b⟩, c⟩ <;> first | rfl | exact absurd rfl h

/-- A product has degree the sum of the degrees. -/
theorem product_mem {X Y : (degreeZero K ι A).Obj} (p : Path X Y) :
    product (A := A) K p ∈ (degreeZero K ι A).homDeg X Y (pathDeg p + 2 - p.length) := by
  show product K p ∈ (if pathDeg p + 2 - (p.length : ℤ) = 0 then (⊤ : Submodule K A) else ⊥)
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, a⟩, b⟩, c⟩
  · exact zero_mem _
  · exact zero_mem _
  · simp only [product, pathDeg, Path.length_cons, Path.length_nil]
    rcases deg_zero_or b with hb | hb
    · rcases deg_zero_or c with hc | hc
      · simp [hb, hc]
      · simp [hc]
    · simp [hb]
  · exact zero_mem _

variable (ι A)

/-- An algebra in degree zero, with the same morphisms between any two objects. -/
def algebraCategory : AInfinityCategory (degreeZero K ι A) where
  μ p := product (ι := ι) (A := A) K p
  μ_mem := product_mem K
  μ_nil _ := rfl
  μ_add {X Y Z W n} p f g s := by
    rcases p with _ | ⟨_ | ⟨p, a⟩, b⟩ <;> rcases s with _ | ⟨_ | ⟨s, c⟩, e⟩ <;>
      first
        | exact (zero_add (0 : A)).symm
        | exact mul_add (R := A) _ _ _
        | exact add_mul (R := A) _ _ _
        | (rw [product_eq_zero K _ (by simp), product_eq_zero K _ (by simp),
            product_eq_zero K _ (by simp)]
           exact (zero_add (0 : A)).symm)
  μ_smul {X Y Z W n} p c f s := by
    rcases p with _ | ⟨_ | ⟨p, a⟩, b⟩ <;> rcases s with _ | ⟨_ | ⟨s, c'⟩, e⟩ <;>
      first
        | exact (smul_zero (A := A) c).symm
        | exact mul_smul_comm (β := A) c _ _
        | exact smul_mul_assoc (β := A) c _ _
        | (rw [product_eq_zero K _ (by simp), product_eq_zero K _ (by simp)]
           exact (smul_zero (A := A) c).symm)
  relation {X Y} t := by
    change (splitSum t fun U u r => splitSum r fun V v q =>
      ((pathDeg u - u.length).negOnePow : ℤ) •
        (product (A := A) K
          ((u.cons (⟨_, product (A := A) K v, product_mem K v⟩ : U ⟶ V)).comp q) : A)) = 0
    by_cases h : t.length = 3
    · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨t, a⟩, b⟩, c⟩, e⟩ <;>
        simp only [Path.length_cons, Path.length_nil] at h <;> try omega
      simp [splitSum, splits, product, pathDeg]
      rcases deg_zero_or b with hb | hb
      · simp [hb]
        exact (congrArg₂ (· + ·) (mul_assoc (val b) (val c) (val e)) rfl).trans (add_neg_cancel _)
      · simp [hb]
        exact zero_mul (val e)
    · refine (splitSum_congr_mem t fun U u r hu => ?_).trans (splitSum_zero t)
      refine (splitSum_congr_mem r fun V v q hv => ?_).trans (splitSum_zero r)
      have hl : u.length + v.length + q.length = t.length := by
        rw [← hu, ← hv, Path.length_comp, Path.length_comp]; omega
      by_cases h2 : v.length = 2
      · rw [product_eq_zero (p := (u.cons _).comp q), smul_zero]
        rw [Path.length_comp, Path.length_cons]
        omega
      · have h0 : product K v = 0 := product_eq_zero K v h2
        refine (congrArg (HSMul.hSMul _) ?_).trans (smul_zero (A := A) _)
        rcases u with _ | ⟨_ | ⟨u, a⟩, b⟩ <;> rcases q with _ | ⟨_ | ⟨q, c⟩, e⟩ <;>
          first
            | rfl
            | (refine Eq.trans ?_ (mul_zero (val (A := A) b)); exact congrArg (val b * ·) h0)
            | (refine Eq.trans ?_ (zero_mul (val (A := A) e)); exact congrArg (· * val e) h0)
            | exact product_eq_zero K _ (by simp only [Path.length_comp, Path.length_cons]; omega)

variable {K ι A}

/-- The word of a sequence of elements of the algebra. -/
theorem pathWord_arrows {X Y Z : (degreeZero K ι A).Obj} (a b : A) :
    pathWord ((Path.nil.cons (arrow X Y a)).cons (arrow Y Z b) : Path X Z) =
      letter (degreeZero K ι A) X Y a * letter (degreeZero K ι A) Y Z b := by
  simp [pathWord, arrow]

/-- On `a ⊗ b` the differential is the commutator `a b - b a`. -/
theorem boundary_commutator (X : (degreeZero K ι A).Obj) (a b : A) :
    boundary (algebraCategory K ι A) ((Path.nil.cons (arrow X X a)).cons (arrow X X b)) =
      letter (degreeZero K ι A) X X (a * b - b * a : A) := by
  rw [boundary_two]
  simp [algebraCategory, product, letter_zero, fst_arrow, val_arrow, ← sub_eq_add_neg]
  exact (map_sub (letter (degreeZero K ι A) X X) _ _).symm

/-- On `a₀ ⊗ a₁ ⊗ a₂` it is the Hochschild differential of an algebra. -/
theorem boundary_three (X : (degreeZero K ι A).Obj) (a b c : A) :
    boundary (algebraCategory K ι A)
        (((Path.nil.cons (arrow X X a)).cons (arrow X X b)).cons (arrow X X c)) =
      letter (degreeZero K ι A) X X (a * b : A) * letter (degreeZero K ι A) X X c -
        letter (degreeZero K ι A) X X a * letter (degreeZero K ι A) X X (b * c : A) +
        letter (degreeZero K ι A) X X (c * a : A) * letter (degreeZero K ι A) X X b := by
  simp [boundary, splitSum, splits, shiftedSign, pathWord, pathDeg, algebraCategory, product,
    fst_arrow, snd_arrow, val_arrow, letter_zero]
  abel

/-- `a ⊗ b` is a chain of degree one. -/
theorem pair_mem (X : (degreeZero K ι A).Obj) (a b : A) :
    pathWord ((Path.nil.cons (arrow X X a)).cons (arrow X X b)) ∈
      hochschildChains (degreeZero K ι A) (0 + 1) :=
  Submodule.subset_span ⟨X, _, by simp, by simp [pathDeg, arrow], rfl⟩

/-- The loops at `X` that carry the members of a list. -/
def loops (X : (degreeZero K ι A).Obj) (l : List A) : Path X X :=
  l.foldl (fun p a => p.cons (arrow X X a)) Path.nil

theorem loops_concat (X : (degreeZero K ι A).Obj) (l : List A) (a : A) :
    loops X (l ++ [a]) = (loops X l).cons (arrow X X a) := by
  simp [loops, List.foldl_append]

theorem loops_append (X : (degreeZero K ι A).Obj) (l m : List A) :
    loops X (l ++ m) = (loops X l).comp (loops X m) := by
  induction m using List.reverseRecOn with
  | nil => simp [loops]
  | append_singleton m a ih => rw [← List.append_assoc, loops_concat, loops_concat, ih]; rfl

theorem length_loops (X : (degreeZero K ι A).Obj) (l : List A) :
    (loops X l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => simp [loops_concat, ih]

theorem shiftedSign_loops (X : (degreeZero K ι A).Obj) (l : List A) :
    shiftedSign (loops X l) = -(l.length : ℤ) := by
  have h : pathDeg (loops X l) = 0 := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih => simp [loops_concat, pathDeg, ih, fst_arrow]
  simp [shiftedSign, h, length_loops]

/-- An element of the algebra as a word of one loop at `X`. -/
def elt (X : (degreeZero K ι A).Obj) (a : A) : TensorAlgebra K (Arrows (degreeZero K ι A)) :=
  letter (degreeZero K ι A) X X a

theorem elt_zero (X : (degreeZero K ι A).Obj) : elt (K := K) (A := A) X 0 = 0 := letter_zero X X

/-- The word of a list of elements of the algebra at `X`. -/
def word (X : (degreeZero K ι A).Obj) (l : List A) : TensorAlgebra K (Arrows (degreeZero K ι A)) :=
  (l.map (elt (K := K) X)).prod

theorem pathWord_loops (X : (degreeZero K ι A).Obj) (l : List A) :
    pathWord (loops X l) = word X l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [loops_concat, pathWord, ih, word, word, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_singleton]
    rfl

/-- The cuts of a sequence of loops are the cuts of the list. -/
theorem splitSum_loops {M : Type*} [AddCommGroup M] (X : (degreeZero K ι A).Obj) (l : List A)
    (F : ∀ U, Path X U → Path U X → M) :
    splitSum (loops X l) F =
      ∑ k ∈ Finset.range (l.length + 1), F X (loops X (l.take k)) (loops X (l.drop k)) := by
  induction l using List.reverseRecOn generalizing F with
  | nil => simp [loops, splitSum, splits]
  | append_singleton l a ih =>
    have h : splitSum (loops X (l ++ [a])) F =
        splitSum (loops X l) (fun U u v => F U u (v.cons (arrow X X a))) +
          F X (loops X (l ++ [a])) (loops X []) := by
      rw [loops_concat]
      simp only [splitSum, splits, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    rw [h, ih, List.length_append, List.length_singleton, Finset.sum_range_succ _ (l.length + 1)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) ?_
    · have hk' : k ≤ l.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [List.take_append_of_le_length hk', List.drop_append_of_le_length hk', loops_concat]
    · rw [List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp)]

theorem product_loops (X : (degreeZero K ι A).Obj) (a b : A) :
    product K (loops X [a, b]) = a * b := by
  simp [loops, product, val_arrow]

/-- The differential of an algebra in degree zero: neighbours are multiplied with alternating
signs, and the last element is moved to the front with the sign `(-1) ^ n`. -/
theorem boundary_algebra (X : (degreeZero K ι A).Obj) (a z : A) (l : List A) :
    boundary (algebraCategory K ι A) (loops X (a :: l ++ [z])) =
      (∑ i ∈ Finset.range (l.length + 1), ((i : ℤ).negOnePow : ℤ) •
        word X ((a :: l ++ [z]).take i ++
          (((a :: l ++ [z]).drop i).take 2).prod :: (a :: l ++ [z]).drop (i + 2))) +
      (((l.length : ℤ) + 1).negOnePow : ℤ) • word X (z * a :: l) := by
  have hμ : ∀ m : List A, m.length ≠ 2 → product K (loops X m) = (0 : A) :=
    fun m hm => product_eq_zero K _ (by rwa [length_loops])
  have hpair : ∀ m : List A, m.length = 2 →
      product K (loops X m) = (m.prod : A) := fun m hm => by
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hm
    simpa using product_loops X x y
  have hw : ∀ (m : List A) (x : A) (m' : List A), word X (m ++ x :: m') =
      word X m * elt X x * word X m' := fun m x m' => by
    simp [word, mul_assoc]
  set w := a :: l ++ [z] with hwdef
  have hn : w.length = l.length + 2 := by simp [w]
  have hlet : ∀ (q : Path X X), letter (degreeZero K ι A) X X ((algebraCategory K ι A).μ q) =
      elt X (product K q) := fun _ => rfl
  rw [boundary]
  simp only [splitSum_loops, length_loops, shiftedSign_loops, pathWord_loops, ← loops_append, hlet]
  rw [hn, Finset.sum_range_succ' _ (l.length + 2)]
  simp only [List.take_zero, List.length_nil, if_true, add_zero]
  have inner : ∀ k ∈ Finset.range (l.length + 2),
      (if (w.take (k + 1)).length = 0 then 0 else
        ∑ j ∈ Finset.range ((w.drop (k + 1)).length + 1),
          ((-((w.take (k + 1)).length : ℤ)).negOnePow : ℤ) •
            (word X (w.take (k + 1)) *
              elt X
                (product K (loops X ((w.drop (k + 1)).take j))) *
              word X ((w.drop (k + 1)).drop j))) =
      if k < l.length then (((k + 1 : ℕ) : ℤ).negOnePow : ℤ) •
        word X (w.take (k + 1) ++ ((w.drop (k + 1)).take 2).prod :: w.drop (k + 1 + 2)) else 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hlen : (w.take (k + 1)).length = k + 1 := by rw [List.length_take, hn]; omega
    rw [if_neg (by omega), hlen]
    by_cases h2 : k < l.length
    · rw [if_pos h2, Finset.sum_eq_single 2 (fun j hj hj2 => ?_) (fun h => absurd
        (Finset.mem_range.2 (by rw [List.length_drop, hn]; omega)) h),
        hpair _ (by rw [List.length_take, List.length_drop, hn]; omega), hw, List.drop_drop,
        Int.negOnePow_neg]
      have hj' := Finset.mem_range.1 hj
      rw [hμ _ (by rw [List.length_take]; omega), elt_zero, mul_zero, zero_mul, smul_zero]
    · rw [if_neg h2]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hμ _ (by rw [List.length_take, List.length_drop, hn]; omega), elt_zero, mul_zero,
        zero_mul, smul_zero]
  rw [Finset.sum_congr rfl inner]
  have wrap : ∀ k ∈ Finset.range (l.length + 2 + 1),
      (∑ j ∈ Finset.range ((w.take k).length + 1),
        if ((w.take k).take j).length = 0 then 0 else
          ((-((w.drop k).length : ℤ) * -((w.take k).length : ℤ)).negOnePow : ℤ) •
            (elt X
                (product K (loops X (w.drop k ++ (w.take k).take j))) *
              word X ((w.take k).drop j))) =
      if k = l.length + 1 then (((l.length : ℤ) + 1).negOnePow : ℤ) • word X (z * a :: l)
      else if k = l.length + 2 then word X ((w.take 2).prod :: w.drop 2) else 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hlen : (w.take k).length = k := by rw [List.length_take, hn]; omega
    have hz : ∀ (t : ℤ) (m m' : List A), m.length ≠ 2 → t • (elt X
        (product K (loops X m)) * word X m') = 0 := fun t m m' hm => by
      rw [hμ m hm, elt_zero, zero_mul, smul_zero]
    rw [hlen]
    by_cases h1 : k = l.length + 1
    · subst h1
      rw [if_pos rfl, Finset.sum_eq_single 1 (fun j hj hj1 => ?_)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      · rw [if_neg (by rw [List.length_take, hlen]; omega),
          hpair _ (by simp [List.length_take, List.length_drop, hn])]
        have e₁ : w.drop (l.length + 1) = [z] := by
          rw [hwdef, List.drop_left' (by simp)]
        have e₂ : w.take (l.length + 1) = a :: l := by
          rw [hwdef, List.take_left' (by simp)]
        rw [e₁, e₂]
        simp [word]
      · have hj' := Finset.mem_range.1 hj
        by_cases h0 : ((w.take (l.length + 1)).take j).length = 0
        · rw [if_pos h0]
        · rw [if_neg h0, hz]
          rw [List.length_take, hlen] at h0
          rw [List.length_append, List.length_drop, List.length_take, hlen, hn]
          omega
    · rw [if_neg h1]
      by_cases h2 : k = l.length + 2
      · subst h2
        rw [if_pos rfl, Finset.sum_eq_single 2 (fun j hj hj1 => ?_)
          (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
        · rw [if_neg (by rw [List.length_take, hlen]; omega),
            List.drop_eq_nil_of_le (as := w) hn.le, List.take_of_length_le (l := w) hn.le,
            List.nil_append, hpair _ (by rw [List.length_take, hn]; omega)]
          simp [word]
        · have hj' := Finset.mem_range.1 hj
          by_cases h0 : ((w.take (l.length + 2)).take j).length = 0
          · rw [if_pos h0]
          · rw [if_neg h0, hz]
            rw [List.length_append, List.length_drop, List.length_take, hlen, hn]
            omega
      · rw [if_neg h2]
        refine Finset.sum_eq_zero fun j hj => ?_
        by_cases h0 : ((w.take k).take j).length = 0
        · rw [if_pos h0]
        · rw [if_neg h0, hz]
          rw [List.length_append, List.length_drop, hn]
          rw [List.length_take, hlen] at h0
          rw [List.length_take, hlen]
          omega
  rw [Finset.sum_congr rfl wrap, Finset.sum_range_succ _ (l.length + 2),
    Finset.sum_range_succ' _ l.length]
  simp only [Finset.sum_range_succ, lt_irrefl, if_false, add_zero]
  have h0 : ∀ T S : TensorAlgebra K (Arrows (degreeZero K ι A)), (∑ x ∈ Finset.range l.length,
      if x = l.length + 1 then T else if x = l.length + 2 then S else 0) = 0 := fun T S =>
    Finset.sum_eq_zero fun x hx => by
      have := Finset.mem_range.1 hx
      rw [if_neg (show x ≠ l.length + 1 by omega), if_neg (show x ≠ l.length + 2 by omega)]
  rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.1 hx), h0]
  simp only [show ¬ l.length + 1 < l.length by omega, show ¬ l.length + 2 = l.length + 1 by omega,
    show ¬ l.length = l.length + 1 by omega, show ¬ l.length = l.length + 2 by omega, if_false,
    if_true, add_zero, zero_add, List.take_zero, List.drop_zero, List.nil_append]
  simp [Int.negOnePow_zero, one_smul]
  abel

/-- A list of `n + 1` elements of the algebra is a chain of degree `n`. -/
theorem loops_mem (X : (degreeZero K ι A).Obj) (l : List A) (hl : l ≠ []) :
    pathWord (loops X l) ∈ hochschildChains (degreeZero K ι A) ((l.length : ℤ) - 1) :=
  Submodule.subset_span ⟨X, loops X l, by rw [length_loops]; simpa using hl, by
    have h := shiftedSign_loops (K := K) X l
    rw [shiftedSign, length_loops] at h
    rw [length_loops]
    omega, rfl⟩

/-- For an algebra the complex is the classical Hochschild complex in every degree:
`a₀ ⊗ ⋯ ⊗ aₙ ↦ Σ (-1)ⁱ a₀ ⊗ ⋯ ⊗ aᵢaᵢ₊₁ ⊗ ⋯ + (-1)ⁿ aₙa₀ ⊗ a₁ ⊗ ⋯`. -/
theorem d_algebra {m : ℤ} (X : (degreeZero K ι A).Obj) (a z : A) (l : List A)
    (hc : pathWord (loops X (a :: l ++ [z])) ∈ hochschildChains (degreeZero K ι A) (m + 1)) :
    (((hochschildChainComplex (algebraCategory K ι A)).d (m + 1) m).hom
        ⟨pathWord (loops X (a :: l ++ [z])), hc⟩).1 =
      (∑ i ∈ Finset.range (l.length + 1), ((i : ℤ).negOnePow : ℤ) •
        word X ((a :: l ++ [z]).take i ++
          (((a :: l ++ [z]).drop i).take 2).prod :: (a :: l ++ [z]).drop (i + 2))) +
      (((l.length : ℤ) + 1).negOnePow : ℤ) • word X (z * a :: l) :=
  (d_pathWord _ _ (by rw [length_loops]; simp) hc).trans (boundary_algebra X a z l)

/-- From degree one to degree zero the complex of an algebra takes commutators. -/
theorem d_commutator (X : (degreeZero K ι A).Obj) (a b : A)
    (hc : pathWord ((Path.nil.cons (arrow X X a)).cons (arrow X X b)) ∈
      hochschildChains (degreeZero K ι A) (0 + 1)) :
    (((hochschildChainComplex (algebraCategory K ι A)).d (0 + 1) 0).hom
        ⟨pathWord ((Path.nil.cons (arrow X X a)).cons (arrow X X b)), hc⟩).1 =
      letter (degreeZero K ι A) X X (a * b - b * a : A) :=
  (d_pathWord _ _ (by simp) hc).trans (boundary_commutator X a b)

/-- In the complex of an algebra every commutator is a boundary. -/
theorem commutator_mem_range (X : (degreeZero K ι A).Obj) (a b : A) :
    ∃ z, (((hochschildChainComplex (algebraCategory K ι A)).d (0 + 1) 0).hom z).1 =
      letter (degreeZero K ι A) X X (a * b - b * a : A) :=
  ⟨⟨_, pair_mem X a b⟩, (d_pathWord _ _ (by simp) _).trans (boundary_commutator X a b)⟩

end Algebra

section GroundRing

variable (K : Type w) [CommRing K]

/-- The ground ring as an algebra: one object, endomorphisms `K` in degree zero. -/
abbrev groundRing : AInfinityCategory (degreeZero K PUnit.{w + 1} K) :=
  algebraCategory K PUnit.{w + 1} K

/-- A path with non-zero word has degree zero. -/
theorem pathDeg_eq_zero {ι A : Type w} [AddCommGroup A] [Module K A]
    {X Y : (degreeZero K ι A).Obj} (t : Path X Y) (h : pathWord t ≠ 0) : pathDeg t = 0 := by
  induction t with
  | nil => rfl
  | @cons U W p e ih =>
    have hp : pathWord p ≠ 0 := fun h0 => h (by simp [pathWord, h0])
    rcases deg_zero_or e with he | he
    · simp [pathDeg, ih hp, he]
    · exact absurd (by
        rw [pathWord, show letter (degreeZero K ι A) U W (e.2 : (degreeZero K ι A).Hom U W) = 0
          from (congrArg (letter (degreeZero K ι A) U W) he).trans (letter_zero U W), mul_zero]) h

/-- One of two objects. -/
def obj (i : Fin 2) : (degreeZero K (ULift.{w} (Fin 2)) K).Obj := (⟨i⟩ : ULift.{w} (Fin 2))

/-- The number of an object. -/
def num (X : (degreeZero K (ULift.{w} (Fin 2)) K).Obj) : Fin 2 := ULift.down.{w} X

open Classical in
/-- The morphisms between two objects, put into the corner of a two by two matrix over the
polynomials, one variable for each arrow. -/
def corners : TensorAlgebra K (Arrows (degreeZero K (ULift.{w} (Fin 2)) K)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) (Polynomial K) :=
  TensorAlgebra.lift K (DirectSum.toModule K _ _ fun p =>
    (LinearMap.toSpanSingleton K _ (Matrix.single (num K p.1) (num K p.2)
      (Polynomial.X : Polynomial K)) : K →ₗ[K] Matrix (Fin 2) (Fin 2) (Polynomial K)))

/-- An arrow gives the variable in its corner. -/
theorem corners_letter (X Y : (degreeZero K (ULift.{w} (Fin 2)) K).Obj) (a : K) :
    corners K (letter (degreeZero K (ULift.{w} (Fin 2)) K) X Y a) =
      a • Matrix.single (num K X) (num K Y) (Polynomial.X : Polynomial K) := by
  classical
  simp only [corners, letter, arrowsIncl]
  erw [TensorAlgebra.lift_ι_apply, DirectSum.toModule_lof]
  rfl

/-- A path gives a multiple of a power of the variable, in the corner of its ends. -/
theorem corners_pathWord {X Y : (degreeZero K (ULift.{w} (Fin 2)) K).Obj} (t : Path X Y)
    (ht : t.length ≠ 0) : ∃ a : K, corners K (pathWord t) =
      a • Matrix.single (num K X) (num K Y) ((Polynomial.X : Polynomial K) ^ t.length) := by
  induction t with
  | nil => exact absurd rfl ht
  | @cons U W p e ih =>
    have hl : corners K (pathWord (p.cons e)) = corners K (pathWord p) *
        (val e • Matrix.single (num K U) (num K W) (Polynomial.X : Polynomial K)) := by
      rw [← corners_letter K U W (val e)]
      exact map_mul (corners K) _ _
    rcases p with _ | ⟨q, f⟩
    · exact ⟨val e, by simpa [pathWord] using hl⟩
    · obtain ⟨a, ha⟩ := ih (by simp)
      refine ⟨a * val e, ?_⟩
      rw [hl, ha, smul_mul_smul_comm, Matrix.single_mul_single_same, ← pow_succ]
      rfl

/-- The chains of degree `m` are diagonal with entries in the power `m + 1` of the variable. -/
theorem coeff_corners_eq_zero {m : ℤ} {c : TensorAlgebra K
    (Arrows (degreeZero K (ULift.{w} (Fin 2)) K))}
    (hc : c ∈ hochschildChains (degreeZero K (ULift.{w} (Fin 2)) K) m) (i j : Fin 2) (k : ℕ)
    (h : i ≠ j ∨ (k : ℤ) ≠ m + 1) : ((corners K c) i j).coeff k = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, t, hn, hd, rfl⟩ := hx
    by_cases h0 : pathWord t = 0
    · simp [h0]
    · obtain ⟨a, ha⟩ := corners_pathWord K t hn
      rw [pathDeg_eq_zero K t h0] at hd
      rw [ha, Matrix.smul_apply, Polynomial.coeff_smul, Matrix.single_apply]
      split_ifs with hi
      · rcases h with h | h
        · exact absurd (hi.1.symm.trans hi.2) h
        · rw [Polynomial.coeff_X_pow, if_neg (by omega), smul_zero]
      · simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- A morphism between two different objects is no chain, in any degree. -/
theorem not_mem_of_not_closed [Nontrivial K] (m : ℤ) :
    letter (degreeZero K (ULift.{w} (Fin 2)) K) (obj K 0) (obj K 1) (1 : K) ∉
      hochschildChains (degreeZero K (ULift.{w} (Fin 2)) K) m := fun h => by
  have := coeff_corners_eq_zero K h 0 1 1 (.inl (by decide))
  rw [corners_letter] at this
  simp [num, obj] at this

/-- A pair of loops is no chain of degree zero. -/
theorem pair_not_mem [Nontrivial K] :
    pathWord ((Path.nil.cons (arrow (obj K 0) (obj K 0) (1 : K))).cons
      (arrow (obj K 0) (obj K 0) (1 : K))) ∉
        hochschildChains (degreeZero K (ULift.{w} (Fin 2)) K) 0 := fun h => by
  have := coeff_corners_eq_zero K h 0 0 2 (.inr (by decide))
  rw [pathWord_arrows, map_mul, corners_letter] at this
  simp [num, obj, ← pow_two] at this

open Classical in
/-- Words of length one are kept by the first order part. -/
def firstOrder : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} K)) →ₐ[K] DualNumber K :=
  TensorAlgebra.lift K (DirectSum.toModule K _ _ fun _ =>
    (LinearMap.toSpanSingleton K _ (DualNumber.eps : DualNumber K) : K →ₗ[K] DualNumber K))

/-- For the ground ring the differential from degree one to degree zero vanishes. -/
theorem boundaryMap_groundRing_eq_zero {c : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} K))}
    (hc : c ∈ hochschildChains (degreeZero K PUnit.{w + 1} K) 1) :
    boundaryMap (groundRing K) c = 0 := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, t, hn, hd, rfl⟩ := hx
    by_cases h0 : pathWord t = 0
    · rw [h0, map_zero]
    · rw [boundaryMap_pathWord _ t hn]
      have hl : t.length = 2 := by rw [pathDeg_eq_zero K t h0] at hd; omega
      rcases t with _ | ⟨_ | ⟨_ | ⟨t, a⟩, b⟩, e⟩ <;>
        simp only [Path.length_cons, Path.length_nil] at hl <;> try omega
      rw [boundary_two]
      have hb : b.1 = 0 := (deg_zero_or b).resolve_right fun hz => h0 (by
        simp only [pathWord, one_mul]
        exact mul_eq_zero_of_left ((congrArg _ hz).trans (letter_zero _ _)) _)
      have he : e.1 = 0 := (deg_zero_or e).resolve_right fun hz => h0 (by
        simp only [pathWord, one_mul]
        exact mul_eq_zero_of_right _ ((congrArg _ hz).trans (letter_zero _ _)))
      simp [algebraCategory, product, letter_zero, hb, he, mul_comm (val b) (val e)]
      exact add_neg_eq_zero.2 rfl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- For the ground ring the element `1` of degree zero is not a boundary. -/
theorem one_not_boundary [Nontrivial K] (X : (degreeZero K PUnit.{w + 1} K).Obj)
    (z : hochschildChains (degreeZero K PUnit.{w + 1} K) (0 + 1)) :
    (((hochschildChainComplex (groundRing K)).d (0 + 1) 0).hom z).1 ≠
      letter (degreeZero K PUnit.{w + 1} K) X X (1 : K) := by
  intro h
  simp only [hochschildChainComplex, ChainComplex.of_d] at h
  have := congrArg (firstOrder K) ((boundaryMap_groundRing_eq_zero K z.2).symm.trans h)
  classical
  simp only [firstOrder, letter, arrowsIncl, map_zero] at this
  erw [TensorAlgebra.lift_ι_apply, DirectSum.toModule_lof] at this
  exact one_ne_zero (congrArg TrivSqZeroExt.snd
    (this.trans (one_smul K (DualNumber.eps : DualNumber K)))).symm

/-- Every arrow of the ground ring is a multiple of the arrow `1`. -/
theorem letter_val {X Y : (degreeZero K PUnit.{w + 1} K).Obj} (e : X ⟶ Y) :
    letter (degreeZero K PUnit.{w + 1} K) X Y e.2.1 =
      val e • letter (degreeZero K PUnit.{w + 1} K) X Y (1 : K) := by
  refine Eq.trans ?_ (map_smul (letter (degreeZero K PUnit.{w + 1} K) X Y) (val e) (1 : K))
  exact congrArg (letter (degreeZero K PUnit.{w + 1} K) X Y) (mul_one (val e)).symm

/-- The zeroth homology of the ground ring is spanned by `1`, which is no boundary. -/
theorem degree_zero_spanned (X : (degreeZero K PUnit.{w + 1} K).Obj)
    {c : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} K))}
    (hc : c ∈ hochschildChains (degreeZero K PUnit.{w + 1} K) 0) :
    ∃ a : K, c = a • letter (degreeZero K PUnit.{w + 1} K) X X (1 : K) := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, t, hn, hd, rfl⟩ := hx
    by_cases h0 : pathWord t = 0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    · rw [pathDeg_eq_zero K t h0] at hd
      rcases t with _ | ⟨_ | ⟨t, a⟩, b⟩ <;> simp only [Path.length_cons, Path.length_nil] at hd hn
      · exact absurd rfl hn
      · obtain rfl : Y = X := Subsingleton.elim (α := PUnit.{w + 1}) Y X
        exact ⟨val b, by simp only [pathWord, one_mul]; exact letter_val K b⟩
      · omega
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul _ _ _).symm⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r * a, (mul_smul _ _ _).symm⟩

/-- The first homology of the ground ring vanishes: `1 ⊗ 1` is the boundary of `1 ⊗ 1 ⊗ 1`. -/
theorem degree_one_exact {c : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} K))}
    (hc : c ∈ hochschildChains (degreeZero K PUnit.{w + 1} K) 1) :
    ∃ z ∈ hochschildChains (degreeZero K PUnit.{w + 1} K) 2, boundaryMap (groundRing K) z = c := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, t, hn, hd, rfl⟩ := hx
    by_cases h0 : pathWord t = 0
    · exact ⟨0, zero_mem _, by rw [h0, map_zero]⟩
    · rw [pathDeg_eq_zero K t h0] at hd
      rcases t with _ | ⟨_ | ⟨_ | ⟨t, a⟩, b⟩, e⟩ <;>
        simp only [Path.length_cons, Path.length_nil] at hd hn <;> try omega
      rename_i Z
      obtain rfl : Z = Y := Subsingleton.elim (α := PUnit.{w + 1}) Z Y
      let u : Z ⟶ Z := arrow Z Z (1 : K)
      refine ⟨(val b * val e) • pathWord (((Path.nil.cons u).cons u).cons u),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z, _, by simp,
          by simp [u, pathDeg, fst_arrow], rfl⟩), ?_⟩
      rw [map_smul, boundaryMap_pathWord _ _ (by simp), boundary_three]
      simp only [pathWord, one_mul, mul_one]
      rw [sub_add_cancel, letter_val K b, letter_val K e, smul_mul_smul_comm]
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨r • a, Submodule.smul_mem _ r ha, map_smul _ _ _⟩

end GroundRing

section Carrier

variable (K : Type w) [CommRing K]

/-- Over one object the word of a path is a word of elements of the algebra. -/
theorem exists_word {A : Type w} [Ring A] [Algebra K A]
    (X : (degreeZero K PUnit.{w + 1} A).Obj) :
    ∀ {Y : (degreeZero K PUnit.{w + 1} A).Obj} (t : Path X Y),
      ∃ l : List A, l.length = t.length ∧ pathWord t = word X l
  | _, .nil => ⟨[], rfl, rfl⟩
  | _, .cons (b := U) p e => by
    obtain ⟨l, hl, hw⟩ := exists_word X p
    refine ⟨l ++ [val e], by simp [hl], ?_⟩
    rw [pathWord, hw, word, word, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_singleton]
    rename_i Y
    obtain rfl : U = X := Subsingleton.elim (α := PUnit.{w + 1}) U X
    obtain rfl : Y = U := Subsingleton.elim (α := PUnit.{w + 1}) Y U
    rfl

variable {A : Type w} [Ring A] [Algebra K A]

/-- With an algebra in degree zero as morphisms the complex is zero in negative degrees. -/
theorem complex_algebra_of_neg (C : AInfinityCategory (degreeZero K PUnit.{w + 1} A)) {m : ℤ}
    (hm : m < 0) : Subsingleton ((hochschildChainComplex C).X m) := by
  change Subsingleton (hochschildChains (degreeZero K PUnit.{w + 1} A) m)
  rw [Submodule.subsingleton_iff_eq_bot, hochschildChains, Submodule.span_eq_bot]
  rintro x ⟨X, t, hn, hd, rfl⟩
  by_contra h0
  rw [pathDeg_eq_zero K t h0] at hd
  omega

/-- `a₀ ⊗ ⋯ ⊗ aₙ` goes to the word of the loops `a₀, …, aₙ`. -/
def tensorWord (X : (degreeZero K PUnit.{w + 1} A).Obj) (n : ℕ) :
    (⨂[K]^n A) →ₗ[K] TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} A)) :=
  PiTensorProduct.lift ((TensorAlgebra.tprod K (Arrows (degreeZero K PUnit.{w + 1} A)) n
    ).compLinearMap fun _ => arrowsIncl (degreeZero K PUnit.{w + 1} A) X X)

theorem tensorWord_tprod (X : (degreeZero K PUnit.{w + 1} A).Obj) {n : ℕ} (v : Fin n → A) :
    tensorWord K X n (PiTensorProduct.tprod K v) = word X (List.ofFn v) := by
  simp [tensorWord, word, List.map_ofFn, Function.comp_def, elt, letter]
  rfl

theorem tensorWord_injective (X : (degreeZero K PUnit.{w + 1} A).Obj) (n : ℕ) :
    Function.Injective (tensorWord (A := A) K X n) := by
  classical
  let back : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} A)) →ₐ[K] TensorAlgebra K A :=
    TensorAlgebra.lift K (TensorAlgebra.ι K ∘ₗ DirectSum.toModule K _ A fun _ => LinearMap.id)
  have h : back.toLinearMap ∘ₗ tensorWord K X n = TensorPower.toTensorAlgebra := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      tensorWord, PiTensorProduct.lift.tprod, TensorPower.toTensorAlgebra_tprod]
    erw [MultilinearMap.compLinearMap_apply]
    rw [TensorAlgebra.tprod_apply, TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply, back, arrowsIncl]
    erw [TensorAlgebra.lift_ι_apply, LinearMap.comp_apply, DirectSum.toModule_lof]
    rfl
  have hinj : Function.Injective (TensorPower.toTensorAlgebra (R := K) (M := A) (n := n)) := by
    have e : TensorAlgebra.toDirectSum.toLinearMap ∘ₗ
        TensorPower.toTensorAlgebra (R := K) (M := A) (n := n) =
          DirectSum.lof K ℕ (fun m => ⨂[K]^m A) n := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
      simpa [DirectSum.lof_eq_of, TensorAlgebra.tprod_apply] using
        TensorAlgebra.toDirectSum_tensorPower_tprod v
    refine Function.Injective.of_comp (f := TensorAlgebra.toDirectSum) ?_
    exact (congrArg (fun L : _ →ₗ[K] _ => Function.Injective L) e).mpr (DirectSum.of_injective n)
  refine Function.Injective.of_comp (f := back) ?_
  exact (congrArg (fun L : _ →ₗ[K] _ => Function.Injective L) h).mpr hinj

theorem tensorWord_range (X : (degreeZero K PUnit.{w + 1} A).Obj) (n : ℕ) :
    LinearMap.range (tensorWord (A := A) K X (n + 1)) =
      hochschildChains (degreeZero K PUnit.{w + 1} A) n := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [← Submodule.map_top, ← PiTensorProduct.span_tprod_eq_top, Submodule.map_span,
      Submodule.span_le]
    rintro x ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [tensorWord_tprod, ← pathWord_loops]
    have h := loops_mem (K := K) X (List.ofFn v) (by simp)
    simpa using h
  · rintro x ⟨Y, t, hn, hd, rfl⟩
    obtain rfl : Y = X := Subsingleton.elim (α := PUnit.{w + 1}) Y X
    by_cases h0 : pathWord t = 0
    · rw [h0]; exact zero_mem _
    rw [pathDeg_eq_zero K t h0] at hd
    obtain ⟨l, hl, hw⟩ := exists_word K Y t
    have hlen : l.length = n + 1 := by omega
    refine ⟨PiTensorProduct.tprod K fun i : Fin (n + 1) => l[i.1], ?_⟩
    rw [tensorWord_tprod, hw]
    exact congrArg (word Y) (List.ext_getElem (by simp [hlen]) fun i _ _ => List.getElem_ofFn ..)

/-- For an algebra in degree zero the chains of degree `n` are `A ⊗ ⋯ ⊗ A` with `n + 1` factors. -/
theorem complex_algebra_equiv (C : AInfinityCategory (degreeZero K PUnit.{w + 1} A))
    (X : (degreeZero K PUnit.{w + 1} A).Obj) (n : ℕ) :
    ∃ e : (⨂[K]^(n + 1) A) ≃ₗ[K] (hochschildChainComplex C).X n,
      ∀ v : Fin (n + 1) → A, (e (PiTensorProduct.tprod K v)).1 = word X (List.ofFn v) :=
  ⟨(LinearEquiv.ofInjective _ (tensorWord_injective K X (n + 1))).trans
      (LinearEquiv.ofEq _ _ (tensorWord_range K X n)),
    fun v => tensorWord_tprod K X v⟩

/-- The letter of an element, linear in it. -/
def eltHom (X : (degreeZero K PUnit.{w + 1} A).Obj) :
    A →ₗ[K] TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} A)) where
  toFun := elt X
  map_add' := map_add (letter (degreeZero K PUnit.{w + 1} A) X X)
  map_smul' := map_smul (letter (degreeZero K PUnit.{w + 1} A) X X)

open scoped TensorProduct in
/-- `a₀ ⊗ (a₁ ⊗ ⋯ ⊗ aₙ)`, a Hochschild chain of the algebra with coefficients in itself, goes to
the word of the loops `a₀, …, aₙ`. -/
def chainWord (X : (degreeZero K PUnit.{w + 1} A).Obj) (n : ℕ) :
    Algebra.HochschildChains K A A n →ₗ[K]
      TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} A)) :=
  TensorProduct.lift ((LinearMap.mul K _).compl₁₂ (eltHom K X) (tensorWord K X n))

open scoped TensorProduct in
theorem chainWord_tmul (X : (degreeZero K PUnit.{w + 1} A).Obj) {n : ℕ} (a₀ : A) (v : Fin n → A) :
    chainWord K X n (a₀ ⊗ₜ[K] PiTensorProduct.tprod K v) = word X (a₀ :: List.ofFn v) := by
  rw [chainWord, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', word, List.map_cons, List.prod_cons]
  rw [tensorWord_tprod]
  rfl

/-- Contracting two neighbours in a list of `n + 1` elements. -/
theorem ofFn_contractNth {n : ℕ} (i : Fin n) (a : Fin (n + 1) → A) :
    List.ofFn (Fin.contractNth i.castSucc (· * ·) a) =
      (List.ofFn a).take i ++
        (((List.ofFn a).drop i).take 2).prod :: (List.ofFn a).drop (i + 2) := by
  have hi := i.isLt
  refine List.ext_getElem (by simp [-List.ofFn_succ]; omega) fun k hk₁ hk₂ => ?_
  have hk : k < n := by simpa using hk₁
  rw [List.getElem_ofFn]
  rcases lt_trichotomy k (i : ℕ) with h | rfl | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h), List.getElem_append_left
      (by simp [-List.ofFn_succ]; omega)]
    simp [-List.ofFn_succ]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp),
      List.getElem_append_right (by simp [-List.ofFn_succ]), List.getElem_cons]
    rw [dif_pos (by simp [-List.ofFn_succ]; omega),
      List.drop_eq_getElem_cons (by simp [-List.ofFn_succ]),
      List.drop_eq_getElem_cons (by simp [-List.ofFn_succ])]
    simp [-List.ofFn_succ]
    rfl
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h), List.getElem_append_right
      (by simp [-List.ofFn_succ]; omega), List.getElem_cons,
      dif_neg (by simp [-List.ofFn_succ]; omega)]
    simp only [List.getElem_drop, List.getElem_ofFn, List.length_take, List.length_ofFn]
    refine congrArg a (Fin.ext ?_)
    simp
    omega

/-- On an algebra the differential is the Hochschild boundary of the algebra with coefficients in
itself. -/
theorem boundary_eq_hochschildChainBoundary (X : (degreeZero K PUnit.{w + 1} A).Obj) {n : ℕ}
    (a₀ : A) (a : Fin (n + 1) → A) :
    boundary (algebraCategory K PUnit.{w + 1} A) (loops X (a₀ :: List.ofFn a)) =
      chainWord K X n (Algebra.hochschildChainBoundary K a₀ a) := by
  have hlist : a₀ :: List.ofFn a =
      a₀ :: List.ofFn (Fin.init a) ++ [a (Fin.last n)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have hsign : ∀ j : ℕ, (((j : ℤ).negOnePow : ℤˣ) : ℤ) = (-1) ^ j := fun j => by
    simp [Int.negOnePow_def]
  rw [hlist, boundary_algebra, List.length_ofFn, Finset.sum_range_succ', ← hlist,
    Algebra.hochschildChainBoundary]
  simp only [map_add, map_sum, map_zsmul, chainWord_tmul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [Finset.sum_range fun k => (((k + 1 : ℕ) : ℤ).negOnePow : ℤ) • _]
  have h₀ : ((0 : ℕ) : ℤ).negOnePow = 1 := by simp
  have h₁ : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h₀, h₁, hsign, List.ofFn_succ (f := a)]
  simp only [hsign, Units.val_one, one_smul, List.take_zero, List.drop_zero, List.nil_append,
    List.take_succ_cons, List.prod_cons, List.prod_nil, mul_one, List.drop_succ_cons]
  rw [add_comm (∑ _ : Fin n, _) (word X _)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)) rfl
  rw [ofFn_contractNth, List.ofFn_succ (f := a)]
  rfl

/-- So the complex of an algebra in degree zero is the Hochschild complex of the algebra with
coefficients in itself, whose chains the words identify with these. -/
theorem d_eq_hochschildChainBoundary {m : ℤ} (X : (degreeZero K PUnit.{w + 1} A).Obj) {n : ℕ}
    (a₀ : A) (a : Fin (n + 1) → A)
    (hc : pathWord (loops X (a₀ :: List.ofFn a)) ∈
      hochschildChains (degreeZero K PUnit.{w + 1} A) (m + 1)) :
    (((hochschildChainComplex (algebraCategory K PUnit.{w + 1} A)).d (m + 1) m).hom
        ⟨pathWord (loops X (a₀ :: List.ofFn a)), hc⟩).1 =
      chainWord K X n (Algebra.hochschildChainBoundary K a₀ a) :=
  (d_pathWord _ _ (by rw [length_loops]; simp) hc).trans
    (boundary_eq_hochschildChainBoundary K X a₀ a)

end Carrier

section DualNumbers

variable (K : Type w) [CommRing K]

open Classical in
/-- A loop carrying `a + b ε` goes to `b` times the shift of four places. -/
def epsShift : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} (DualNumber K))) →ₐ[K]
    Matrix (Fin 4) (Fin 4) K :=
  TensorAlgebra.lift K (DirectSum.toModule K _ _ fun _ =>
    ((TrivSqZeroExt.sndHom K K).smulRight
      (Matrix.single 0 1 1 + Matrix.single 1 2 1 + Matrix.single 2 3 1) :
        DualNumber K →ₗ[K] Matrix (Fin 4) (Fin 4) K))

/-- The value on a letter. -/
theorem epsShift_elt (X : (degreeZero K PUnit.{w + 1} (DualNumber K)).Obj) (a : DualNumber K) :
    epsShift K (elt X a) =
      a.snd • (Matrix.single 0 1 1 + Matrix.single 1 2 1 + Matrix.single 2 3 1) := by
  classical
  simp only [epsShift, elt, letter, arrowsIncl]
  erw [TensorAlgebra.lift_ι_apply, DirectSum.toModule_lof]
  rfl

/-- The product of the coefficients of `ε` in a word of three letters. -/
def epsCoeff : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} (DualNumber K))) →ₗ[K] K :=
  Matrix.entryLinearMap K K (0 : Fin 4) (3 : Fin 4) ∘ₗ (epsShift K).toLinearMap

theorem epsCoeff_word (X : (degreeZero K PUnit.{w + 1} (DualNumber K)).Obj) (a b c : DualNumber K) :
    epsCoeff K (word X [a, b, c]) = a.snd * b.snd * c.snd := by
  simp [epsCoeff, word, map_mul, epsShift_elt, Matrix.mul_apply, Matrix.single_apply]
  ring

/-- The coefficient of `ε ⊗ ε ⊗ ε` is zero on boundaries: `ε`-coefficient is a derivation. -/
theorem epsCoeff_boundaryMap
    {z : TensorAlgebra K (Arrows (degreeZero K PUnit.{w + 1} (DualNumber K)))}
    (hz : z ∈ hochschildChains (degreeZero K PUnit.{w + 1} (DualNumber K)) 3) :
    epsCoeff K (boundaryMap (algebraCategory K PUnit.{w + 1} (DualNumber K)) z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, t, hn, hd, rfl⟩ := hx
    by_cases h0 : pathWord t = 0
    · rw [h0, map_zero, map_zero]
    rw [pathDeg_eq_zero K t h0] at hd
    obtain ⟨l, hl, hw⟩ := exists_word K X t
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hl <;> try omega
    rw [hw, ← pathWord_loops, boundaryMap_pathWord _ _ (by rw [length_loops]; simp),
      show [a, b, c, d] = a :: [b, c] ++ [d] from rfl, boundary_algebra]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_zero, map_zsmul,
      List.length_cons, List.length_nil, List.take_zero, List.take_succ_cons, List.drop_zero,
      List.drop_succ_cons, List.drop_nil, List.take_nil, List.nil_append, List.cons_append,
      List.prod_cons, List.prod_nil, mul_one, epsCoeff_word, DualNumber.snd_mul]
    norm_num [Int.negOnePow_succ, Int.negOnePow_def]
    ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]

/-- The second Hochschild homology of the dual numbers is not zero, over any non-zero ring:
`ε ⊗ ε ⊗ ε` is a cycle and no boundary. -/
theorem dualNumber_degree_two [Nontrivial K]
    (X : (degreeZero K PUnit.{w + 1} (DualNumber K)).Obj) :
    word X [DualNumber.eps, DualNumber.eps, (DualNumber.eps : DualNumber K)] ∈
        hochschildChains (degreeZero K PUnit.{w + 1} (DualNumber K)) 2 ∧
      boundaryMap (algebraCategory K PUnit.{w + 1} (DualNumber K))
        (word X [DualNumber.eps, DualNumber.eps, (DualNumber.eps : DualNumber K)]) = 0 ∧
      ∀ z ∈ hochschildChains (degreeZero K PUnit.{w + 1} (DualNumber K)) 3,
        boundaryMap (algebraCategory K PUnit.{w + 1} (DualNumber K)) z ≠
          word X [DualNumber.eps, DualNumber.eps, (DualNumber.eps : DualNumber K)] := by
  refine ⟨?_, ?_, fun z hz h => ?_⟩
  · rw [← pathWord_loops, show (2 : ℤ) = ((3 : ℕ) : ℤ) - 1 by norm_num]
    exact loops_mem X [DualNumber.eps, DualNumber.eps, (DualNumber.eps : DualNumber K)] (by simp)
  · rw [← pathWord_loops, boundaryMap_pathWord _ _ (by rw [length_loops]; simp),
      show [DualNumber.eps, DualNumber.eps, (DualNumber.eps : DualNumber K)] =
        DualNumber.eps :: [DualNumber.eps] ++ [DualNumber.eps] from rfl, boundary_algebra]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil,
      List.take_zero, List.take_succ_cons, List.drop_zero, List.drop_succ_cons, List.drop_nil,
      List.take_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
      DualNumber.eps_mul_eps, word, List.map_cons, List.map_nil, elt_zero, mul_zero, zero_mul,
      smul_zero, add_zero, zero_add]
  · have h' := epsCoeff_boundaryMap K hz
    rw [h, epsCoeff_word] at h'
    simp at h'

end DualNumbers

section Differential

variable (K : Type w) [CommRing K]

/-- The grading of `K × K`: the first entry in degree zero, the second in degree one. -/
def twoDeg (n : ℤ) : Submodule K (K × K) :=
  if n = 0 then LinearMap.range (LinearMap.inl K K K)
  else if n = 1 then LinearMap.range (LinearMap.inr K K K) else ⊥

/-- One object whose endomorphisms are `K` in the degrees zero and one. -/
def twoTerm : GradedLinearQuiver.{w, w} K where
  Obj := PUnit
  Hom _ _ := K × K
  homDeg _ _ := twoDeg K
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) LinearMap.disjoint_inl_inr
        by_cases h1 : j = 1
        · subst h1; simp [twoDeg]
        · simp [twoDeg, hj, h1]
      · by_cases h1 : i = 1
        · subst h1
          refine Disjoint.mono_right (iSup₂_le fun j hj => ?_) LinearMap.disjoint_inl_inr.symm
          by_cases h0 : j = 0
          · subst h0; simp [twoDeg]
          · simp [twoDeg, hj, h0]
        · simp [twoDeg, h0, h1]
    · rw [← LinearMap.sup_range_inl_inr]
      exact sup_le (le_iSup_of_le 0 (by simp [twoDeg])) (le_iSup_of_le 1 (by simp [twoDeg]))

/-- The pair of a morphism. -/
def pairVal {X Y : (twoTerm K).Obj} (e : X ⟶ Y) : K × K := e.2.1

/-- The operation on one morphism is `(x, y) ↦ (0, x)`, all others are zero. -/
def shift {X : (twoTerm K).Obj} : ∀ {Y : (twoTerm K).Obj}, Path X Y → K × K
  | _, .cons .nil e => (0, (pairVal K e).1)
  | _, _ => 0

theorem shift_eq_zero {X Y : (twoTerm K).Obj} (p : Path X Y) (h : p.length ≠ 1) :
    shift K p = 0 := by
  rcases p with _ | ⟨_ | ⟨p, a⟩, b⟩ <;> first | rfl | exact absurd rfl h

theorem shift_mem {X Y : (twoTerm K).Obj} (p : Path X Y) :
    shift K p ∈ twoDeg K (pathDeg p + 2 - p.length) := by
  rcases p with _ | ⟨_ | ⟨p, a⟩, b⟩
  · exact zero_mem _
  · rw [pathDeg_single b]
    obtain ⟨n, x, hx⟩ := b
    change x ∈ twoDeg K n at hx
    show ((0 : K), x.1) ∈ twoDeg K (n + 1)
    by_cases h0 : n = 0
    · subst h0
      simp [twoDeg]
    · by_cases h1 : n = 1
      · subst h1
        simp only [twoDeg, one_ne_zero, if_false, if_true] at hx
        obtain ⟨y, rfl⟩ := hx
        exact zero_mem (twoDeg K _)
      · simp only [twoDeg, h0, h1, if_false] at hx
        subst hx
        exact zero_mem (twoDeg K _)
  · exact zero_mem _

/-- The contractible complex `K → K` with zero products, as an A∞ category. -/
def contractible : AInfinityCategory (twoTerm K) where
  μ p := shift K p
  μ_mem := shift_mem K
  μ_nil _ := rfl
  μ_add p f g s := by
    rcases p with _ | ⟨p, a⟩ <;> rcases s with _ | ⟨s, c⟩
    · exact Prod.ext (add_zero _).symm rfl
    all_goals
      rw [shift_eq_zero K _ (by simp), shift_eq_zero K _ (by simp),
        shift_eq_zero K _ (by simp)]
      exact (add_zero (0 : K × K)).symm
  μ_smul p c f s := by
    rcases p with _ | ⟨p, a⟩ <;> rcases s with _ | ⟨s, e⟩
    · exact Prod.ext (smul_zero c).symm rfl
    all_goals
      rw [shift_eq_zero K _ (by simp), shift_eq_zero K _ (by simp)]
      exact (smul_zero (A := K × K) c).symm
  relation {X Y} t := by
    change (splitSum t fun U u r => splitSum r fun V v q =>
      ((pathDeg u - u.length).negOnePow : ℤ) •
        (shift K ((u.cons (⟨_, shift K v, shift_mem K v⟩ : U ⟶ V)).comp q) : K × K)) = 0
    refine (splitSum_congr t fun U u r => ?_).trans (splitSum_zero t)
    refine (splitSum_congr r fun V v q => ?_).trans (splitSum_zero r)
    refine (congrArg (HSMul.hSMul _) ?_).trans (smul_zero _)
    rcases u with _ | ⟨u, a⟩ <;> rcases q with _ | ⟨q, c⟩
    · show ((0 : K), (shift K v).1) = 0
      rcases v with _ | ⟨_ | ⟨v, a⟩, b⟩ <;> rfl
    all_goals exact shift_eq_zero K _ (by simp)

/-- The object. -/
def point : (twoTerm K).Obj := PUnit.unit.{w + 1}

/-- The generator in degree zero. -/
def zeroGen : point K ⟶ point K :=
  ⟨0, ((1 : K), (0 : K)), show ((1 : K), (0 : K)) ∈ twoDeg K 0 from ⟨1, rfl⟩⟩

/-- The generator in degree one. -/
def oneGen : point K ⟶ point K :=
  ⟨1, ((0 : K), (1 : K)), show ((0 : K), (1 : K)) ∈ twoDeg K 1 from ⟨1, rfl⟩⟩

/-- A pair as a word of one letter. -/
def pairWord (v : K × K) : TensorAlgebra K (Arrows (twoTerm K)) :=
  letter (twoTerm K) (point K) (point K) v

/-- With a differential, the sign of moving it past the arrows before it is that of the suspended
degree: for `f` in degree one and `a` in degree zero with differential `f`, the boundary of
`f ⊗ a ⊗ a` is `f ⊗ f ⊗ a - f ⊗ a ⊗ f`. -/
theorem boundary_internal :
    boundary (contractible K)
        (((Path.nil.cons (oneGen K)).cons (zeroGen K)).cons (zeroGen K)) =
      pairWord K (0, 1) * pairWord K (0, 1) * pairWord K (1, 0) -
        pairWord K (0, 1) * pairWord K (1, 0) * pairWord K (0, 1) := by
  rw [boundary_three_arrows]
  simp [contractible, shift, pairVal, oneGen, zeroGen, pairWord]
  erw [Prod.mk_zero_zero, map_zero]
  simp [sub_eq_add_neg]

open Classical in
/-- Each pair goes to its entries beside the diagonal of four by four matrices. -/
def pairShift : TensorAlgebra K (Arrows (twoTerm K)) →ₐ[K] Matrix (Fin 4) (Fin 4) K :=
  TensorAlgebra.lift K (DirectSum.toModule K _ _ fun _ =>
    ((LinearMap.snd K K K).smulRight (Matrix.single 0 1 1 + Matrix.single 1 2 1) +
      (LinearMap.fst K K K).smulRight (Matrix.single 2 3 1) :
        K × K →ₗ[K] Matrix (Fin 4) (Fin 4) K))

/-- This value is not zero. -/
theorem boundary_internal_ne_zero [Nontrivial K] :
    boundary (contractible K)
        (((Path.nil.cons (oneGen K)).cons (zeroGen K)).cons (zeroGen K)) ≠ 0 := fun h => by
  have hv : ∀ v : K × K, pairShift K (pairWord K v) =
      v.2 • (Matrix.single 0 1 1 + Matrix.single 1 2 1) + v.1 • Matrix.single 2 3 1 := fun v => by
    classical
    simp only [pairShift, pairWord, letter, arrowsIncl]
    erw [TensorAlgebra.lift_ι_apply, DirectSum.toModule_lof]
    rfl
  have := congrArg (fun x => pairShift K x 0 3) ((boundary_internal K).symm.trans h)
  simp [map_sub, map_mul, hv, Matrix.mul_apply, Fin.sum_univ_four] at this

end Differential

end

end ChainFactorization.HochschildSanity
