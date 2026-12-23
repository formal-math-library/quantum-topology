import Canon.Lemmas.Complexity.NumberField.PolyTime
import Canon.Lemmas.Complexity.PolyTime.RawCircuit

/-!
# Functions into a number field computed in polynomial time

Let `K` be a field with a finite basis `b` over `ℚ`. A function `f` from a coded type into `K` is
computed in polynomial time (`Complexity.FieldPolyTime b f`) when some function into fractions
of coordinate vectors with integer entries, computed in polynomial time, writes its values; the
same for functions into lists of elements of `K` (`Complexity.FieldListPolyTime b f`).

These functions contain the constants and the natural numbers computed in polynomial time, and
they are closed under sums, products, opposites, inverses, powers with an exponent computed in
unary, the choice by a truth value, and the sum and the product of a list;
the image of a list under such a function of the parameter and a member is such a list.
-/

namespace Complexity

open PCode

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

namespace Frac

variable {b : Module.Basis (Fin n) ℚ K} {T : MulTable n}

/-- The sum of a list of fractions along a multiplication table. -/
def sum (T : MulTable n) (i₀ : Fin n) (l : List (Frac n)) : Frac n :=
  l.foldl (add T) (ofNat i₀ 0)

/-- The product of a list of fractions along a multiplication table. -/
def prod (T : MulTable n) (i₀ : Fin n) (l : List (Frac n)) : Frac n :=
  l.foldl (mul T) (ofNat i₀ 1)

/-- A basis of a field has a first vector. -/
theorem nonempty_fin (b : Module.Basis (Fin n) ℚ K) : Nonempty (Fin n) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h1 : (1 : K) = 0 := by
      rw [← b.sum_repr 1, Finset.univ_eq_empty, Finset.sum_empty]
    exact absurd h1 one_ne_zero
  · exact hn

/-- Adding valid fractions to a valid fraction one after the other gives a valid fraction, whose
value is the sum of the values. -/
theorem foldl_add (hT : T.IsTableOf b) (l : List (Frac n)) (hl : ∀ x ∈ l, x.Valid b)
    (init : Frac n) (hinit : init.Valid b) :
    (l.foldl (add T) init).Valid b ∧
      (l.foldl (add T) init).val b = init.val b + (l.map (val b)).sum := by
  induction l generalizing init with
  | nil => exact ⟨hinit, by simp⟩
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (add T init x)
      (valid_add hT hinit hx)
    refine ⟨h₁, ?_⟩
    rw [List.foldl_cons, h₂, val_add hT hinit hx, List.map_cons, List.sum_cons, add_assoc]

/-- Multiplying a valid fraction by valid fractions one after the other gives a valid fraction,
whose value is the product of the values. -/
theorem foldl_mul (hT : T.IsTableOf b) (l : List (Frac n)) (hl : ∀ x ∈ l, x.Valid b)
    (init : Frac n) (hinit : init.Valid b) :
    (l.foldl (mul T) init).Valid b ∧
      (l.foldl (mul T) init).val b = init.val b * (l.map (val b)).prod := by
  induction l generalizing init with
  | nil => exact ⟨hinit, by simp⟩
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (mul T init x)
      (valid_mul hT hinit hx)
    refine ⟨h₁, ?_⟩
    rw [List.foldl_cons, h₂, val_mul hT, List.map_cons, List.prod_cons, mul_assoc]

/-- The sum of a list of valid fractions is valid. -/
theorem valid_sum (hT : T.IsTableOf b) (i₀ : Fin n) {l : List (Frac n)}
    (hl : ∀ x ∈ l, x.Valid b) : (sum T i₀ l).Valid b :=
  (foldl_add hT l hl _ (valid_ofNat i₀ 0)).1

/-- The value of the sum of a list of valid fractions is the sum of the values. -/
theorem val_sum (hT : T.IsTableOf b) (i₀ : Fin n) {l : List (Frac n)}
    (hl : ∀ x ∈ l, x.Valid b) : (sum T i₀ l).val b = (l.map (val b)).sum := by
  rw [sum, (foldl_add hT l hl _ (valid_ofNat i₀ 0)).2, val_ofNat, Nat.cast_zero, zero_add]

/-- The product of a list of valid fractions is valid. -/
theorem valid_prod (hT : T.IsTableOf b) (i₀ : Fin n) {l : List (Frac n)}
    (hl : ∀ x ∈ l, x.Valid b) : (prod T i₀ l).Valid b :=
  (foldl_mul hT l hl _ (valid_ofNat i₀ 1)).1

/-- The value of the product of a list of valid fractions is the product of the values. -/
theorem val_prod (hT : T.IsTableOf b) (i₀ : Fin n) {l : List (Frac n)}
    (hl : ∀ x ∈ l, x.Valid b) : (prod T i₀ l).val b = (l.map (val b)).prod := by
  rw [prod, (foldl_mul hT l hl _ (valid_ofNat i₀ 1)).2, val_ofNat, Nat.cast_one, one_mul]

end Frac

variable {α β γ : Type} [PCode α] [PCode β] [PCode γ]

/-- The sum of a list of fractions computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracSum (T : MulTable n) (i₀ : Fin n) {l : γ → List (Frac n)}
    (hl : PolyTime l) : PolyTime fun c => Frac.sum T i₀ (l c) :=
  PolyTime.fracFoldl (T.total + 1) (by fun_prop) (Frac.mass_add_le T) (polyTime_const _) hl

/-- The product of a list of fractions computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracProd (T : MulTable n) (i₀ : Fin n) {l : γ → List (Frac n)}
    (hl : PolyTime l) : PolyTime fun c => Frac.prod T i₀ (l c) :=
  PolyTime.fracFoldl (T.total + 1) (by fun_prop) (Frac.mass_mul_le T) (polyTime_const _) hl

/-- A function into the field `K` with the basis `b` is computed in polynomial time: a function
into fractions, computed in polynomial time, writes its values. -/
def FieldPolyTime (b : Module.Basis (Fin n) ℚ K) (f : α → K) : Prop :=
  ∃ c : α → Frac n, PolyTime c ∧ ∀ a, (c a).Valid b ∧ (c a).val b = f a

/-- A function into the lists of elements of the field `K` with the basis `b` is computed in
polynomial time: a function into lists of fractions, computed in polynomial time, writes its
values member by member. -/
def FieldListPolyTime (b : Module.Basis (Fin n) ℚ K) (f : α → List K) : Prop :=
  ∃ c : α → List (Frac n), PolyTime c ∧
    ∀ a, (∀ x ∈ c a, x.Valid b) ∧ (c a).map (Frac.val b) = f a

namespace FieldPolyTime

variable {b : Module.Basis (Fin n) ℚ K}

/-- Two functions with the same values are computed together. -/
theorem congr {f g : α → K} (hf : FieldPolyTime b f) (h : ∀ a, f a = g a) :
    FieldPolyTime b g := by
  obtain rfl : f = g := funext h
  exact hf

/-- A function computed in polynomial time after a function computed in polynomial time. -/
theorem comp {f : β → K} (hf : FieldPolyTime b f) {g : α → β} (hg : PolyTime g) :
    FieldPolyTime b fun a => f (g a) := by
  obtain ⟨c, hc, hc'⟩ := hf
  exact ⟨fun a => c (g a), hc.comp hg, fun a => hc' (g a)⟩

/-- Constant functions are computed in polynomial time. -/
theorem const (b : Module.Basis (Fin n) ℚ K) (y : K) : FieldPolyTime b fun _ : α => y := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  obtain ⟨x, hx, hx'⟩ := Frac.exists_val_eq hT y
  exact ⟨fun _ => x, polyTime_const x, fun _ => ⟨hx, hx'⟩⟩

/-- A natural number computed in polynomial time, as an element of the field. -/
theorem natCast (b : Module.Basis (Fin n) ℚ K) {k : α → ℕ} (hk : PolyTime k) :
    FieldPolyTime b fun a => (k a : K) := by
  obtain ⟨i₀⟩ := Frac.nonempty_fin b
  exact ⟨fun a => Frac.ofNat i₀ (k a), by fun_prop,
    fun a => ⟨Frac.valid_ofNat i₀ _, Frac.val_ofNat i₀ _⟩⟩

/-- The sum of two functions computed in polynomial time. -/
theorem add {f g : α → K} (hf : FieldPolyTime b f) (hg : FieldPolyTime b g) :
    FieldPolyTime b fun a => f a + g a := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  obtain ⟨c, hc, hc'⟩ := hf
  obtain ⟨d, hd, hd'⟩ := hg
  refine ⟨fun a => Frac.add T (c a) (d a), by fun_prop, fun a => ?_⟩
  exact ⟨Frac.valid_add hT (hc' a).1 (hd' a).1,
    by rw [Frac.val_add hT (hc' a).1 (hd' a).1, (hc' a).2, (hd' a).2]⟩

/-- The product of two functions computed in polynomial time. -/
theorem mul {f g : α → K} (hf : FieldPolyTime b f) (hg : FieldPolyTime b g) :
    FieldPolyTime b fun a => f a * g a := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  obtain ⟨c, hc, hc'⟩ := hf
  obtain ⟨d, hd, hd'⟩ := hg
  refine ⟨fun a => Frac.mul T (c a) (d a), by fun_prop, fun a => ?_⟩
  exact ⟨Frac.valid_mul hT (hc' a).1 (hd' a).1, by rw [Frac.val_mul hT, (hc' a).2, (hd' a).2]⟩

/-- The opposite of a function computed in polynomial time. -/
theorem neg {f : α → K} (hf : FieldPolyTime b f) : FieldPolyTime b fun a => -f a := by
  obtain ⟨c, hc, hc'⟩ := hf
  refine ⟨fun a => Frac.neg (c a), by fun_prop, fun a => ?_⟩
  exact ⟨Frac.valid_neg (hc' a).1, by rw [Frac.val_neg, (hc' a).2]⟩

/-- The difference of two functions computed in polynomial time. -/
theorem sub {f g : α → K} (hf : FieldPolyTime b f) (hg : FieldPolyTime b g) :
    FieldPolyTime b fun a => f a - g a :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

/-- The inverse of a function computed in polynomial time, the inverse of zero being zero. -/
theorem inv {f : α → K} (hf : FieldPolyTime b f) : FieldPolyTime b fun a => (f a)⁻¹ := by
  obtain ⟨i₀⟩ := Frac.nonempty_fin b
  obtain ⟨c, hc, hc'⟩ := hf
  refine ⟨fun a => Frac.inv i₀ (c a), by fun_prop, fun a => ?_⟩
  exact ⟨Frac.valid_inv i₀ _, by rw [Frac.val_inv, (hc' a).2]⟩

/-- The quotient of two functions computed in polynomial time. -/
theorem div {f g : α → K} (hf : FieldPolyTime b f) (hg : FieldPolyTime b g) :
    FieldPolyTime b fun a => f a / g a :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

/-- The choice between two functions computed in polynomial time by a truth value computed in
polynomial time. -/
theorem cond {t : α → Bool} (ht : PolyTime t) {f g : α → K} (hf : FieldPolyTime b f)
    (hg : FieldPolyTime b g) : FieldPolyTime b fun a => bif t a then f a else g a := by
  obtain ⟨c, hc, hc'⟩ := hf
  obtain ⟨d, hd, hd'⟩ := hg
  refine ⟨fun a => bif t a then c a else d a, PolyTime.bif ht hc hd, fun a => ?_⟩
  change ((bif t a then c a else d a).Valid b) ∧
    (bif t a then c a else d a).val b = bif t a then f a else g a
  cases t a
  · exact hd' a
  · exact hc' a

end FieldPolyTime

namespace FieldListPolyTime

variable {b : Module.Basis (Fin n) ℚ K}

/-- **The image of a list.** The image of a list computed in polynomial time under a function
of the parameter and a member that is computed in polynomial time. -/
theorem map {g : γ → α → K} {l : γ → List α} (hg : FieldPolyTime b fun p : γ × α => g p.1 p.2)
    (hl : PolyTime l) : FieldListPolyTime b fun c => (l c).map (g c) := by
  obtain ⟨d, hd, hd'⟩ := hg
  refine ⟨fun c => (l c).map fun a => d (c, a), PolyTime.map (g := fun c a => d (c, a)) hd hl,
    fun c => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact (hd' (c, a)).1
  · rw [List.map_map]
    exact List.map_congr_left fun a _ => (hd' (c, a)).2

/-- The sum of a list computed in polynomial time. -/
theorem sum {f : α → List K} (hf : FieldListPolyTime b f) :
    FieldPolyTime b fun a => (f a).sum := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  obtain ⟨i₀⟩ := Frac.nonempty_fin b
  obtain ⟨c, hc, hc'⟩ := hf
  refine ⟨fun a => Frac.sum T i₀ (c a), by fun_prop, fun a => ?_⟩
  exact ⟨Frac.valid_sum hT i₀ (hc' a).1, by rw [Frac.val_sum hT i₀ (hc' a).1, (hc' a).2]⟩

/-- The product of a list computed in polynomial time. -/
theorem prod {f : α → List K} (hf : FieldListPolyTime b f) :
    FieldPolyTime b fun a => (f a).prod := by
  obtain ⟨T, hT⟩ := MulTable.exists_isTableOf b
  obtain ⟨i₀⟩ := Frac.nonempty_fin b
  obtain ⟨c, hc, hc'⟩ := hf
  refine ⟨fun a => Frac.prod T i₀ (c a), by fun_prop, fun a => ?_⟩
  exact ⟨Frac.valid_prod hT i₀ (hc' a).1, by rw [Frac.val_prod hT i₀ (hc' a).1, (hc' a).2]⟩

end FieldListPolyTime

namespace FieldPolyTime

variable {b : Module.Basis (Fin n) ℚ K}

/-- The list of copies of a value computed in polynomial time, their number computed in
unary. -/
theorem replicate {f : α → K} (hf : FieldPolyTime b f) {k : α → ℕ}
    (hk : PolyTime fun a => List.replicate (k a) ()) :
    FieldListPolyTime b fun a => List.replicate (k a) (f a) := by
  obtain ⟨c, hc, hc'⟩ := hf
  refine ⟨fun a => List.replicate (k a) (c a), PolyTime.replicate hk hc, fun a => ⟨?_, ?_⟩⟩
  · intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact (hc' a).1
  · rw [List.map_replicate, (hc' a).2]

/-- **Powers.** The power of a function computed in polynomial time, with an exponent computed
in unary in polynomial time. -/
theorem pow {f : α → K} (hf : FieldPolyTime b f) {k : α → ℕ}
    (hk : PolyTime fun a => List.replicate (k a) ()) : FieldPolyTime b fun a => f a ^ k a :=
  (hf.replicate hk).prod.congr fun _ => List.prod_replicate _ _

/-- The power of a function computed in polynomial time, with the smaller of an exponent
computed in polynomial time and a bound computed in unary. -/
theorem pow_min {f : α → K} (hf : FieldPolyTime b f) {k B : α → ℕ} (hk : PolyTime k)
    (hB : PolyTime fun a => List.replicate (B a) ()) :
    FieldPolyTime b fun a => f a ^ min (k a) (B a) :=
  hf.pow (hk.unaryMin hB)

end FieldPolyTime

end Complexity
