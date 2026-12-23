import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Braiding data of Birman–Murakami–Wenzl type on a finite index type

A `BMW.Datum k R ι` is a braiding `X` on `V ⊗ V` for the free module `V` on `ι`,
with a cup `C` and a cap `D`, subject to the relations of the Dubrovnik
form of the Kauffman skein theory with parameters `q`, `a` and `z = q - q⁻¹`.
All tensors are given by their coordinates, and all relations are coordinate
identities with explicit sums, so that block decompositions of the index type
can be treated by case analysis. The parameters live in a field `k` and the
coordinates in a commutative `k`-algebra `R`; this keeps scalars and coordinates
apart in computations.
-/

open Finset

namespace BMW

/-- Coordinate form of a Birman–Murakami–Wenzl braiding datum on the free module with
basis `ι`: `X c d a b` is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b` under
the braiding, `C i j` is the coefficient of `e_i ⊗ e_j` in the cup, and `D i j` is the
value of the cap on `e_i ⊗ e_j`. The laws are the Dubrovnik quadratic relation
`X - X⁻¹ = z (1 - cup ∘ cap)` with `z = q - q⁻¹` in the form `X² = 1 + z X - z a⁻¹ cup ∘ cap`,
the twist relations, the two snake identities, the loop value, the sliding relations and
the Yang–Baxter equation. The charge `μ` is a diagonal operator with `μ ⊗ μ` commuting with
the braiding and fixing the cup and the cap; it enters the Markov trace. -/
structure Datum (k : Type*) [Field k] (R : Type*) [CommRing R] [Algebra k R]
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The quantum parameter. -/
  q : k
  /-- The twist parameter: a positive curl multiplies by `a`. -/
  a : k
  hq : q ≠ 0
  ha : a ≠ 0
  hz : q ^ 2 - 1 ≠ 0
  /-- The braiding. -/
  X : ι → ι → ι → ι → R
  /-- The cup. -/
  C : ι → ι → R
  /-- The cap. -/
  D : ι → ι → R
  quad : ∀ x y u v, ∑ p, ∑ r, X x y p r * X p r u v =
    (if x = u ∧ y = v then 1 else 0) + (q - q⁻¹) • X x y u v -
      ((q - q⁻¹) * a⁻¹) • (C x y * D u v)
  twist_cup : ∀ x y, ∑ p, ∑ r, X x y p r * C p r = a⁻¹ • C x y
  twist_cap : ∀ u v, ∑ p, ∑ r, D p r * X p r u v = a⁻¹ • D u v
  snake_DC : ∀ i l, ∑ j, D i j * C j l = if i = l then 1 else 0
  snake_CD : ∀ i l, ∑ j, C i j * D j l = if i = l then 1 else 0
  loop : ∑ i, ∑ j, D i j * C i j = (1 + (a - a⁻¹) / (q - q⁻¹)) • (1 : R)
  slide_cap : ∀ o u v t, ∑ p, X o p u v * D p t = ∑ p, D u p * X p o v t +
    (q - q⁻¹) • ((if o = u then D v t else 0) - (if o = t then D u v else 0))
  slide_cup : ∀ x y w i, ∑ p, X x y i p * C p w = ∑ p, C x p * X y w p i +
    (q - q⁻¹) • ((if x = i then C y w else 0) - (if w = i then C x y else 0))
  ybe : ∀ x y w u v t, ∑ p, ∑ r, ∑ s, X x y p r * X r w s t * X p s u v =
    ∑ p, ∑ r, ∑ s, X y w r s * X x r u p * X p s v t
  capXX : ∀ w u v t, ∑ i, ∑ j, ∑ l, D i j * X i l u v * X j w l t = if u = w then D v t else 0
  capXX' : ∀ x u v t, ∑ i, ∑ j, ∑ l, D i j * X l j v t * X x i u l = if t = x then D u v else 0
  XXcup : ∀ x y w t, ∑ i, ∑ j, ∑ l, C i j * X l w j t * X x y i l = if t = x then C y w else 0
  XXcup' : ∀ x y w u, ∑ i, ∑ j, ∑ l, C i j * X x l u i * X y w l j = if u = w then C x y else 0
  capXcup : ∀ w t, ∑ i, ∑ j, ∑ l, C i j * D i l * X l w j t = if t = w then a • (1 : R) else 0
  capXcup' : ∀ x u, ∑ i, ∑ j, ∑ l, C i j * D l j * X x l u i = if u = x then a • (1 : R) else 0
  /-- The charge: the diagonal entries of the product of the cup matrix with the transpose of
  the cap matrix, which is a diagonal matrix. -/
  μ : ι → k
  hμ : ∀ i, μ i ≠ 0
  charge : ∀ i l, ∑ j, C i j * D l j = if i = l then μ i • (1 : R) else 0
  charge_X : ∀ x y u v, (μ x * μ y) • X x y u v = (μ u * μ v) • X x y u v
  charge_C : ∀ i j, (μ i * μ j) • C i j = C i j
  charge_D : ∀ i j, (μ i * μ j) • D i j = D i j

/-- Reversal of the order of summation in a triple sum. -/
theorem sum₃_rev {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ i, ∑ j, ∑ l, f i j l = ∑ l, ∑ j, ∑ i, f i j l :=
  calc ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ i, ∑ l, f i j l := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ i, f i j l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ i, f i j l := Finset.sum_comm

/-- Exchange of the two inner summations in a triple sum. -/
theorem sum₃_swap {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ i, ∑ j, ∑ l, f i j l = ∑ i, ∑ l, ∑ j, f i j l :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Cyclic change of the order of summation in a triple sum. -/
theorem sum₃_rot {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ i, ∑ j, ∑ l, f i j l = ∑ l, ∑ i, ∑ j, f i j l :=
  calc ∑ i, ∑ j, ∑ l, f i j l = ∑ i, ∑ l, ∑ j, f i j l := sum₃_swap f
    _ = ∑ l, ∑ i, ∑ j, f i j l := Finset.sum_comm

namespace Datum

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum k R ι)

/-- The loop value with the factors in the other order. -/
theorem loop' : ∑ i, ∑ j, d.C i j * d.D i j = (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) • (1 : R) := by
  simp only [mul_comm (d.C _ _), d.loop]

/-- The twist relation for the cup with the factors in the other order. -/
theorem twist_cup' (x y : ι) : ∑ p, ∑ r, d.C p r * d.X x y p r = d.a⁻¹ • d.C x y := by
  simp only [mul_comm (d.C _ _), d.twist_cup]

/-- The twist relation for the cap with the factors in the other order. -/
theorem twist_cap' (u v : ι) : ∑ p, ∑ r, d.X p r u v * d.D p r = d.a⁻¹ • d.D u v := by
  simp only [mul_comm _ (d.D _ _), d.twist_cap]

/-- A snake identity with the factors in the other order. -/
theorem snake_DC' (i l : ι) : ∑ j, d.C j l * d.D i j = if i = l then 1 else 0 := by
  simp only [mul_comm (d.C _ _), d.snake_DC]

/-- A snake identity with the factors in the other order. -/
theorem snake_CD' (i l : ι) : ∑ j, d.D j l * d.C i j = if i = l then 1 else 0 := by
  simp only [mul_comm (d.D _ _), d.snake_CD]

/-- The rotated twist relation, other order of summation and of factors. -/
theorem capXcup₁ (w t : ι) :
    ∑ i, ∑ l, ∑ j, d.D i l * d.C i j * d.X l w j t = if t = w then d.a • (1 : R) else 0 := by
  rw [← d.capXcup w t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm (d.D _ _)]

/-- The rotated twist relation, other order of factors. -/
theorem capXcup₂ (w t : ι) :
    ∑ i, ∑ j, ∑ l, d.C i j * d.X l w j t * d.D i l = if t = w then d.a • (1 : R) else 0 := by
  rw [← d.capXcup w t]
  simp only [mul_assoc, mul_comm (d.X _ _ _ _)]

/-- The second rotated twist relation, other order of summation and of factors. -/
theorem capXcup'₁ (x u : ι) :
    ∑ l, ∑ j, ∑ i, d.D l j * d.C i j * d.X x l u i = if u = x then d.a • (1 : R) else 0 := by
  rw [← d.capXcup' x u, sum₃_rev]
  simp only [mul_comm (d.D _ _)]

/-- The second rotated twist relation, other order of factors. -/
theorem capXcup'₂ (x u : ι) :
    ∑ i, ∑ j, ∑ l, d.C i j * d.X x l u i * d.D l j = if u = x then d.a • (1 : R) else 0 := by
  rw [← d.capXcup' x u]
  simp only [mul_assoc, mul_comm (d.X _ _ _ _)]

/-- The rotated twist relation, a third arrangement. -/
theorem capXcup₃ (w t : ι) :
    ∑ i, ∑ l, ∑ j, d.D i l * d.X l w j t * d.C i j = if t = w then d.a • (1 : R) else 0 := by
  have h := d.capXcup w t
  rw [sum₃_swap] at h
  rw [← h]
  simp only [mul_comm, mul_left_comm]

/-- The second rotated twist relation, a third arrangement. -/
theorem capXcup'₃ (x u : ι) :
    ∑ i, ∑ l, ∑ j, d.D l j * d.X x l u i * d.C i j = if u = x then d.a • (1 : R) else 0 := by
  have h := d.capXcup' x u
  rw [sum₃_swap] at h
  rw [← h]
  simp only [mul_comm, mul_left_comm]

/-- The cap sliding relation with the factors in the other order. -/
theorem slide_cap' (o u v t : ι) : ∑ p, d.D p t * d.X o p u v = ∑ p, d.D u p * d.X p o v t +
    (d.q - d.q⁻¹) • ((if o = u then d.D v t else 0) - (if o = t then d.D u v else 0)) := by
  rw [← d.slide_cap o u v t]
  simp only [mul_comm]

/-- Commutation of the two factors in a partial contraction of the braiding with the cup. -/
theorem sum_X_mul_C (x y w v : ι) : ∑ p, d.X y w p v * d.C x p = ∑ p, d.C x p * d.X y w p v := by
  simp only [mul_comm]

/-- Commutation of the two factors in a partial contraction of the braiding with the cap. -/
theorem sum_X_mul_D (o v t u : ι) : ∑ p, d.X p o v t * d.D u p = ∑ p, d.D u p * d.X p o v t := by
  simp only [mul_comm]

/-- Sliding two strands under a cap, other order of factors. -/
theorem capXX₁ (w u v t : ι) :
    ∑ i, ∑ j, ∑ l, d.D i j * d.X j w l t * d.X i l u v = if u = w then d.D v t else 0 := by
  rw [← d.capXX w u v t]
  simp only [mul_comm, mul_left_comm]

/-- Sliding two strands under a cap on the other side, other arrangement. -/
theorem capXX'₁ (x u v t : ι) :
    ∑ l, ∑ i, ∑ j, d.D i j * d.X x i u l * d.X l j v t = if t = x then d.D u v else 0 := by
  have h := d.capXX' x u v t
  rw [sum₃_rot] at h
  rw [← h]
  simp only [mul_comm, mul_left_comm]

/-- Sliding two strands over a cup, other arrangement. -/
theorem XXcup₁ (x y w t : ι) :
    ∑ i, ∑ l, ∑ j, d.X x y i l * d.X l w j t * d.C i j = if t = x then d.C y w else 0 := by
  have h := d.XXcup x y w t
  rw [sum₃_swap] at h
  rw [← h]
  simp only [mul_comm, mul_assoc]

/-- Sliding two strands over a cup on the other side, other arrangement. -/
theorem XXcup'₁ (x y w u : ι) :
    ∑ i, ∑ l, ∑ j, d.X y w l j * d.X x l u i * d.C i j = if u = w then d.C x y else 0 := by
  have h := d.XXcup' x y w u
  rw [sum₃_swap] at h
  rw [← h]
  simp only [mul_comm, mul_left_comm, mul_assoc]

end Datum

/-- The index type of the one-step extension: a new lowest index, the old indices and a
new highest index. -/
inductive Ext3 (ι : Type) : Type
  | lo : Ext3 ι
  | mid : ι → Ext3 ι
  | hi : Ext3 ι
  deriving DecidableEq, Fintype

namespace Ext3

variable {ι : Type}

/-- `Ext3 ι` as `Option (Option ι)`. -/
def equivOption : Ext3 ι ≃ Option (Option ι) where
  toFun
    | lo => none
    | hi => some none
    | mid i => some (some i)
  invFun
    | none => lo
    | some none => hi
    | some (some i) => mid i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- A sum over `Ext3 ι` splits into the three blocks. -/
theorem sum_eq [Fintype ι] {M : Type*} [AddCommMonoid M] (f : Ext3 ι → M) :
    ∑ x, f x = f lo + f hi + ∑ i, f (mid i) := by
  rw [← Equiv.sum_comp equivOption.symm, Fintype.sum_option, Fintype.sum_option]
  simp [equivOption, add_assoc]

end Ext3

end BMW

/-!
# Transport of a braiding datum along a bijection of index types
-/

open Finset

namespace BMW

/-- A sum over the target of a bijection, as a sum over its source. -/
theorem sum_eq_sum_equiv {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M] (e : ι ≃ κ)
    (g : κ → M) : ∑ i : κ, g i = ∑ i : ι, g (e i) :=
  (e.sum_comp g).symm

namespace Datum

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The braiding datum obtained by renaming the indices along a bijection. -/
def reindex (d : Datum k R ι) (e : ι ≃ κ) : Datum k R κ where
  q := d.q
  a := d.a
  hq := d.hq
  ha := d.ha
  hz := d.hz
  X := fun x y u v => d.X (e.symm x) (e.symm y) (e.symm u) (e.symm v)
  C := fun i j => d.C (e.symm i) (e.symm j)
  D := fun i j => d.D (e.symm i) (e.symm j)
  quad := fun x y u v => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.quad (e.symm x) (e.symm y) (e.symm u) (e.symm v)
  twist_cup := fun x y => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply] using
      d.twist_cup (e.symm x) (e.symm y)
  twist_cap := fun u v => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply] using
      d.twist_cap (e.symm u) (e.symm v)
  snake_DC := fun i l => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.snake_DC (e.symm i) (e.symm l)
  snake_CD := fun i l => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.snake_CD (e.symm i) (e.symm l)
  loop := by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply] using d.loop
  slide_cap := fun o u v t => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.slide_cap (e.symm o) (e.symm u) (e.symm v) (e.symm t)
  slide_cup := fun x y w i => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.slide_cup (e.symm x) (e.symm y) (e.symm w) (e.symm i)
  ybe := fun x y w u v t => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply] using
      d.ybe (e.symm x) (e.symm y) (e.symm w) (e.symm u) (e.symm v) (e.symm t)
  capXX := fun w u v t => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.capXX (e.symm w) (e.symm u) (e.symm v) (e.symm t)
  capXX' := fun x u v t => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.capXX' (e.symm x) (e.symm u) (e.symm v) (e.symm t)
  XXcup := fun x y w t => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.XXcup (e.symm x) (e.symm y) (e.symm w) (e.symm t)
  XXcup' := fun x y w u => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.XXcup' (e.symm x) (e.symm y) (e.symm w) (e.symm u)
  capXcup := fun w t => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.capXcup (e.symm w) (e.symm t)
  capXcup' := fun x u => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.capXcup' (e.symm x) (e.symm u)
  μ := fun i => d.μ (e.symm i)
  hμ := fun i => d.hμ (e.symm i)
  charge := fun i l => by
    simpa only [sum_eq_sum_equiv e, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] using
      d.charge (e.symm i) (e.symm l)
  charge_X := fun x y u v => d.charge_X (e.symm x) (e.symm y) (e.symm u) (e.symm v)
  charge_C := fun i j => d.charge_C (e.symm i) (e.symm j)
  charge_D := fun i j => d.charge_D (e.symm i) (e.symm j)

end Datum

end BMW
