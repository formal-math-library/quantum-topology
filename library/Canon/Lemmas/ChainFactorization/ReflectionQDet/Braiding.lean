/-
The braiding operators on the tensor power of the vector representation.
-/
import Canon.QuantumGroup.QuantumQuiver.ReflectionDeterminant
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# The braiding on `(k^N)^⊗N`

The operators `Ř` on two factors: their action from either side on a matrix, their Hecke relation,
the braid relation, and the action of a matrix on one factor.
-/

noncomputable section

namespace QuantumGroup.BraidedCopies

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N m : ℕ}

/-- An operator on the tensor power. -/
abbrev Operator (B : Type*) (N m : ℕ) := Matrix (Fin m → Fin N) (Fin m → Fin N) B

/-- An entry of the braiding: `q` or `1` at the exchanged sequence, `q - q⁻¹` on the diagonal where
the two indices descend. -/
theorem braiding_apply {i j : Fin m} (hij : i ≠ j) (r s : Fin m → Fin N) :
    (braiding q i j : Operator B N m) r s = algebraMap k B
      ((if r ∘ Equiv.swap i j = s then (if r i = r j then (q : k) else 1) else 0) +
        if r = s ∧ r j < r i then (q : k) - ↑q⁻¹ else 0) := by
  simp only [braiding, onLegPair, Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply,
    id_eq, Prod.swap_prod_mk, glRMatrix, Prod.mk.injEq]
  by_cases h : ∀ l, l ≠ i → l ≠ j → r l = s l
  · rw [if_pos h]
    have h1 : r ∘ Equiv.swap i j = s ↔ s j = r i ∧ s i = r j := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨hj, hi⟩
        funext l
        rcases eq_or_ne l i with rfl | hli
        · simp [hi]
        rcases eq_or_ne l j with rfl | hlj
        · simp [hj]
        · simp [Equiv.swap_apply_of_ne_of_ne hli hlj, h l hli hlj]
    have h2 : (r = s ∧ r j < r i) ↔ (s j < r i ∧ r j = s j ∧ s i = r i) := by
      constructor
      · rintro ⟨rfl, hlt⟩
        exact ⟨hlt, rfl, rfl⟩
      · rintro ⟨hlt, hj, hi⟩
        refine ⟨funext fun l => ?_, hj ▸ hlt⟩
        rcases eq_or_ne l i with rfl | hli
        · exact hi.symm
        rcases eq_or_ne l j with rfl | hlj
        · exact hj
        · exact h l hli hlj
    simp only [h1, h2]
  · rw [if_neg h]
    have h1 : r ∘ Equiv.swap i j ≠ s := by
      rintro rfl
      exact h fun l hli hlj => by simp [Equiv.swap_apply_of_ne_of_ne hli hlj]
    have h2 : r ≠ s := by
      rintro rfl
      exact h fun _ _ _ => rfl
    simp [h1, h2]

/-- The braiding is a symmetric matrix. -/
theorem braiding_symm {i j : Fin m} (hij : i ≠ j) (r s : Fin m → Fin N) :
    (braiding q i j : Operator B N m) r s = braiding q i j s r := by
  rw [braiding_apply q hij, braiding_apply q hij]
  congr 2
  · have e : r ∘ Equiv.swap i j = s ↔ s ∘ Equiv.swap i j = r := by
      constructor <;> rintro rfl <;> funext l <;> simp
    by_cases h : r ∘ Equiv.swap i j = s
    · rw [if_pos h, if_pos (e.1 h)]
      subst h
      simp [eq_comm]
    · rw [if_neg h, if_neg (mt e.2 h)]
  · by_cases h : r = s
    · subst h
      rfl
    · simp [h, Ne.symm h]

/-- The braiding from the left exchanges two indices of the row, with `q - q⁻¹` times the row
where they descend. -/
theorem braiding_mul_apply {i j : Fin m} (hij : i ≠ j) {κ : Type*}
    (M : Matrix (Fin m → Fin N) κ B) (r : Fin m → Fin N) (s : κ) :
    ((braiding q i j : Operator B N m) * M) r s =
      (if r i = r j then (q : k) else 1) • M (r ∘ Equiv.swap i j) s +
        (if r j < r i then (q : k) - ↑q⁻¹ else 0) • M r s := by
  rw [Matrix.mul_apply]
  simp only [braiding_apply q hij, map_add, add_mul, Finset.sum_add_distrib, apply_ite
    (algebraMap k B), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ite_and]
  congr 1
  · split_ifs <;> simp [Algebra.smul_def]
  · split_ifs <;> simp [Algebra.smul_def]

/-- The braiding from the right exchanges two indices of the column, with `q - q⁻¹` times the
column where they descend. -/
theorem mul_braiding_apply {i j : Fin m} (hij : i ≠ j) {κ : Type*}
    (M : Matrix κ (Fin m → Fin N) B) (r : κ) (s : Fin m → Fin N) :
    (M * (braiding q i j : Operator B N m)) r s =
      (if s i = s j then (q : k) else 1) • M r (s ∘ Equiv.swap i j) +
        (if s j < s i then (q : k) - ↑q⁻¹ else 0) • M r s := by
  rw [Matrix.mul_apply]
  simp only [fun z => braiding_symm (B := B) q hij z s, braiding_apply q hij, map_add, mul_add,
    Finset.sum_add_distrib, apply_ite (algebraMap k B), map_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ite_and]
  congr 1
  · split_ifs <;> simp [Algebra.smul_def, Algebra.commutes]
  · split_ifs <;> simp [Algebra.smul_def, mul_sub, sub_mul, Algebra.commutes]

/-- The braiding satisfies `Ř (Ř - (q - q⁻¹)) = 1`. -/
theorem braiding_mul_inv {i j : Fin m} (hij : i ≠ j) :
    (braiding q i j : Operator B N m) * (braiding q i j - ((q : k) - ↑q⁻¹) • 1) = 1 := by
  refine Matrix.ext fun r s => ?_
  rw [braiding_mul_apply q hij]
  have hw : ∀ x : Fin m → Fin N, (braiding q i j : Operator B N m) x s =
      (if x i = x j then (q : k) else 1) • (1 : Operator B N m) (x ∘ Equiv.swap i j) s +
        (if x j < x i then (q : k) - ↑q⁻¹ else 0) • (1 : Operator B N m) x s := fun x => by
    rw [← braiding_mul_apply q hij, Matrix.mul_one]
  have hss : (r ∘ Equiv.swap i j) ∘ Equiv.swap i j = r := by funext l; simp
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    hw (r ∘ Equiv.swap i j), hw r, hss]
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  rcases lt_trichotomy (r i) (r j) with h | h | h
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h, h.ne, h.ne',
      h.not_gt, if_true, if_false]
    match_scalars <;> ring
  · have hr : r ∘ Equiv.swap i j = r := by
      funext l
      rcases eq_or_ne l i with rfl | hli
      · simp [h]
      rcases eq_or_ne l j with rfl | hlj
      · simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hli hlj]
    rw [hr]
    simp only [h, lt_irrefl, if_true, if_false]
    match_scalars
    linear_combination hq
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h, h.ne, h.ne',
      h.not_gt, if_true, if_false]
    match_scalars <;> ring

/-- The braiding satisfies `(Ř - (q - q⁻¹)) Ř = 1`. -/
theorem braiding_inv_mul {i j : Fin m} (hij : i ≠ j) :
    (braiding q i j - ((q : k) - ↑q⁻¹) • 1 : Operator B N m) * braiding q i j = 1 := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  conv_rhs => rw [← braiding_mul_inv q hij]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

/-- The braid relation on three factors. -/
theorem braiding_braid {i j l : Fin m} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    (braiding q i j : Operator B N m) * braiding q j l * braiding q i j =
      braiding q j l * braiding q i j * braiding q j l := by
  refine Matrix.ext fun r s => ?_
  rw [← Matrix.mul_one ((braiding q i j : Operator B N m) * braiding q j l * braiding q i j),
    ← Matrix.mul_one ((braiding q j l : Operator B N m) * braiding q i j * braiding q j l)]
  generalize (1 : Operator B N m) = M
  let w : Fin N → Fin N → Fin N → Fin m → Fin N := fun a b c =>
    Function.update (Function.update (Function.update r i a) j b) l c
  have wi : ∀ a b c, w a b c i = a := fun a b c => by
    simp [w, hij, hil]
  have wj : ∀ a b c, w a b c j = b := fun a b c => by
    simp [w, hjl]
  have wl : ∀ a b c, w a b c l = c := fun a b c => by
    simp [w]
  have wo : ∀ a b c x, x ≠ i → x ≠ j → x ≠ l → w a b c x = r x := fun a b c x h1 h2 h3 => by
    simp [w, h1, h2, h3]
  have s1 : ∀ a b c, w a b c ∘ Equiv.swap i j = w b a c := fun a b c => by
    funext x
    rcases eq_or_ne x i with rfl | h1
    · simp [wi, wj]
    rcases eq_or_ne x j with rfl | h2
    · simp [wi, wj]
    rcases eq_or_ne x l with rfl | h3
    · simp [wl, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simp [wo _ _ _ x h1 h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have s2 : ∀ a b c, w a b c ∘ Equiv.swap j l = w a c b := fun a b c => by
    funext x
    rcases eq_or_ne x j with rfl | h2
    · simp [wl, wj]
    rcases eq_or_ne x l with rfl | h3
    · simp [wl, wj]
    rcases eq_or_ne x i with rfl | h1
    · simp [wi, Equiv.swap_apply_of_ne_of_ne h2 h3]
    · simp [wo _ _ _ x h1 h2 h3, Equiv.swap_apply_of_ne_of_ne h2 h3]
  have hr : r = w (r i) (r j) (r l) := by
    funext x
    rcases eq_or_ne x i with rfl | h1
    · rw [wi]
    rcases eq_or_ne x j with rfl | h2
    · rw [wj]
    rcases eq_or_ne x l with rfl | h3
    · rw [wl]
    · rw [wo _ _ _ x h1 h2 h3]
  rw [hr]
  generalize r i = a
  generalize r j = b
  generalize r l = c
  simp only [Matrix.mul_assoc, braiding_mul_apply q hij, braiding_mul_apply q hjl, s1, s2, wi,
    wj, wl]
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy b c with h2 | h2 | h2 <;>
    rcases lt_trichotomy a c with h3 | h3 | h3 <;>
    first
    | omega
    | (subst_vars
       simp (discharger := omega) only [if_pos, if_neg, if_true]
       all_goals match_scalars <;> first | (ring; done) | linear_combination hq | grind)

/-- The braidings of disjoint pairs of factors commute. -/
theorem braiding_comm {i j p l : Fin m} (hij : i ≠ j) (hpl : p ≠ l) (hip : i ≠ p) (hil : i ≠ l)
    (hjp : j ≠ p) (hjl : j ≠ l) :
    (braiding q i j : Operator B N m) * braiding q p l = braiding q p l * braiding q i j := by
  refine Matrix.ext fun r s => ?_
  rw [← Matrix.mul_one ((braiding q i j : Operator B N m) * braiding q p l),
    ← Matrix.mul_one ((braiding q p l : Operator B N m) * braiding q i j)]
  generalize (1 : Operator B N m) = M
  have e1 : (r ∘ Equiv.swap p l) ∘ Equiv.swap i j = (r ∘ Equiv.swap i j) ∘ Equiv.swap p l := by
    funext z
    simp only [Function.comp_apply]
    congr 1
    rcases eq_or_ne z p with rfl | h1
    · simp [Equiv.swap_apply_of_ne_of_ne hip.symm hjp.symm,
        Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
    rcases eq_or_ne z l with rfl | h2
    · simp [Equiv.swap_apply_of_ne_of_ne hip.symm hjp.symm,
        Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
    rcases eq_or_ne z i with rfl | h3
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hjp hjl]
    rcases eq_or_ne z j with rfl | h4
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hip hil]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  simp only [Matrix.mul_assoc, braiding_mul_apply q hij, braiding_mul_apply q hpl,
    Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hip hil,
    Equiv.swap_apply_of_ne_of_ne hjp hjl, Equiv.swap_apply_of_ne_of_ne hip.symm hjp.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm, e1]
  module

/-- A braiding commutes with a matrix on another factor. -/
theorem braiding_onLeg_comm {i j p : Fin m} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j)
    (A : Matrix (Fin N) (Fin N) B) :
    (braiding q i j : Operator B N m) * onLeg p A = onLeg p A * braiding q i j := by
  refine Matrix.ext fun r s => ?_
  rw [braiding_mul_apply q hij, mul_braiding_apply q hij]
  have hp : Equiv.swap i j p = p := Equiv.swap_apply_of_ne_of_ne hpi hpj
  have key : ∀ x y : Fin m → Fin N,
      (∀ l, l ≠ p → (x ∘ Equiv.swap i j) l = y l) →
        ∀ l, l ≠ p → x l = (y ∘ Equiv.swap i j) l := fun x y H l hl => by
    have hl' : Equiv.swap i j l ≠ p := fun e => hl (by rw [← Equiv.swap_apply_self i j l, e, hp])
    simpa using H _ hl'
  have key' : ∀ x y : Fin m → Fin N,
      (∀ l, l ≠ p → x l = (y ∘ Equiv.swap i j) l) →
        ∀ l, l ≠ p → (x ∘ Equiv.swap i j) l = y l := fun x y H l hl => by
    have hl' : Equiv.swap i j l ≠ p := fun e => hl (by rw [← Equiv.swap_apply_self i j l, e, hp])
    simpa using H _ hl'
  congr 1
  · by_cases h : ∀ l, l ≠ p → (r ∘ Equiv.swap i j) l = s l
    · have hi : r j = s i := by simpa using h i hpi.symm
      have hj : r i = s j := by simpa using h j hpj.symm
      have e : (if r i = r j then (q : k) else 1) = if s i = s j then (q : k) else 1 := by
        simp [hi, hj, eq_comm]
      simp only [onLeg, Matrix.of_apply]
      rw [e, if_pos h, if_pos (key r s h)]
      simp [hp]
    · simp only [onLeg, Matrix.of_apply]
      rw [if_neg h, if_neg fun H => h (key' r s H), smul_zero, smul_zero]
  · simp only [onLeg, Matrix.of_apply]
    by_cases H : ∀ l, l ≠ p → r l = s l
    · rw [if_pos H, H i hpi.symm, H j hpj.symm]
    · rw [if_neg H, smul_zero, smul_zero]

/-- A matrix on one factor carries products to products. -/
theorem onLeg_mul (p : Fin m) (A A' : Matrix (Fin N) (Fin N) B) :
    onLeg p A * onLeg p A' = onLeg p (A * A') := by
  refine Matrix.ext fun r s => ?_
  simp only [onLeg, Matrix.mul_apply, Matrix.of_apply]
  split_ifs with h
  · symm
    refine Fintype.sum_of_injective (fun a => Function.update r p a) (fun a b e => ?_) _ _
      (fun z hz => ?_) fun a => ?_
    · simpa using congrFun e p
    · rw [if_neg, zero_mul]
      exact fun H => hz ⟨z p, funext fun l => by
        rcases eq_or_ne l p with rfl | hl
        · simp
        · simp [hl, H l hl]⟩
    · have c1 : ∀ l, l ≠ p → r l = Function.update r p a l := fun l hl => by simp [hl]
      have c2 : ∀ l, l ≠ p → Function.update r p a l = s l := fun l hl => by simp [hl, h l hl]
      rw [if_pos c1, if_pos c2, Function.update_self]
  · refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ l, l ≠ p → r l = z l
    · rw [if_neg (fun (h2 : ∀ l, l ≠ p → z l = s l) => h fun l hl => (h1 l hl).trans (h2 l hl)),
        mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The identity on one factor is the identity. -/
theorem onLeg_one (p : Fin m) : onLeg p (1 : Matrix (Fin N) (Fin N) B) = 1 := by
  refine Matrix.ext fun r s => ?_
  simp only [onLeg, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = s
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (funext fun l => (eq_or_ne l p).elim (fun e => e ▸ h2) (h1 l)) h

/-- A matrix on two factors carries products to products. -/
theorem onLegPair_mul {i j : Fin m} (hij : i ≠ j)
    (M M' : Matrix (Fin N × Fin N) (Fin N × Fin N) B) :
    onLegPair i j M * onLegPair i j M' = onLegPair i j (M * M') := by
  refine Matrix.ext fun r s => ?_
  simp only [onLegPair, Matrix.mul_apply, Matrix.of_apply]
  split_ifs with h
  · symm
    refine Fintype.sum_of_injective
      (fun a : Fin N × Fin N => Function.update (Function.update r i a.1) j a.2)
      (fun a b e => ?_) _ _ (fun z hz => ?_) fun a => ?_
    · exact Prod.ext (by simpa [hij] using congrFun e i) (by simpa using congrFun e j)
    · rw [if_neg, zero_mul]
      exact fun H => hz ⟨(z i, z j), funext fun l => by
        rcases eq_or_ne l j with rfl | hlj
        · simp
        rcases eq_or_ne l i with rfl | hli
        · simp [hlj]
        · simp [hli, hlj, H l hli hlj]⟩
    · have c1 : ∀ l, l ≠ i → l ≠ j →
          r l = Function.update (Function.update r i a.1) j a.2 l := fun l h1 h2 => by
        simp [h1, h2]
      have c2 : ∀ l, l ≠ i → l ≠ j →
          Function.update (Function.update r i a.1) j a.2 l = s l := fun l h1 h2 => by
        simp [h1, h2, h l h1 h2]
      rw [if_pos c1, if_pos c2, Function.update_self, Function.update_of_ne hij,
        Function.update_self]
  · refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ l, l ≠ i → l ≠ j → r l = z l
    · rw [if_neg (fun (h2 : ∀ l, l ≠ i → l ≠ j → z l = s l) =>
        h fun l a b => (h1 l a b).trans (h2 l a b)), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- A matrix in the first of two factors is the matrix on that factor. -/
theorem onLegPair_first {i j : Fin m} (hij : i ≠ j) (A : Matrix (Fin N) (Fin N) B) :
    onLegPair i j (Matrix.of fun x y => if x.2 = y.2 then A x.1 y.1 else 0) = onLeg i A := by
  refine Matrix.ext fun r s => ?_
  simp only [onLegPair, onLeg, Matrix.of_apply]
  by_cases h : ∀ l, l ≠ i → r l = s l
  · rw [if_pos h, if_pos fun l hl _ => h l hl, if_pos (h j hij.symm)]
  · rw [if_neg h]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (fun l hl => (eq_or_ne l j).elim (fun e => e ▸ h2) (h1 l hl)) h

end QuantumGroup.BraidedCopies

end
