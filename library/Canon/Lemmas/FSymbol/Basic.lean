/-
Multiplicity-free F-symbols: the pentagon system, inverses, gauge transformations.
Gauge transformations preserve the support, the pentagon equation and, when unital, the
triangle normalisation.

Conventions.  `S` is the set of labels of the simple objects.  `N s t u` says that the simple
object `u` occurs in `s ⊗ t` (with multiplicity one).  For basis vectors `v s t u : u ⟶ s ⊗ t`
the associator `α : (s ⊗ t) ⊗ u ⟶ s ⊗ (t ⊗ u)` acts on `Hom(v, (s ⊗ t) ⊗ u)` by

  α ∘ (v s t x ⊗ id) ∘ v x u v = ∑ y, F s t u v x y • (id ⊗ v t u y) ∘ v s y v ,

so `F s t u v x y` is the coefficient `F^{stu}_v(x, y)`; it is extended by zero to all labels.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FSymbol

variable {S : Type*} {k : Type*}

/-- The F-symbols vanish outside the admissible labels: `F s t u v x y ≠ 0` forces
`x ∈ s ⊗ t`, `v ∈ x ⊗ u`, `y ∈ t ⊗ u` and `v ∈ s ⊗ y`. -/
def Supported [Zero k] (N : S → S → S → Prop) (F : S → S → S → S → S → S → k) : Prop :=
  ∀ s t u v x y, F s t u v x y ≠ 0 → N s t x ∧ N x u v ∧ N t u y ∧ N s y v

/-- An F-symbol vanishes as soon as one of the four fusion constraints fails. -/
theorem Supported.eq_zero [Zero k] {N : S → S → S → Prop} {F : S → S → S → S → S → S → k}
    (h : Supported N F) {s t u v x y : S} (hn : ¬(N s t x ∧ N x u v ∧ N t u y ∧ N s y v)) :
    F s t u v x y = 0 :=
  by_contra fun hne => hn (h s t u v x y hne)

/-- The pentagon equation for multiplicity-free F-symbols (extended by zero):
`F^{xuw}_v(y,q) F^{stq}_v(x,p) = ∑_r F^{stu}_y(x,r) F^{srw}_v(y,p) F^{tuw}_p(r,q)`. -/
def Pentagon [Fintype S] [CommSemiring k] (F : S → S → S → S → S → S → k) : Prop :=
  ∀ s t u w v x y q p,
    F x u w v y q * F s t q v x p = ∑ r, F s t u y x r * F s r w v y p * F t u w p r q

/-- `G` is the blockwise inverse of `F`: for all `s t u v` the matrices `F s t u v` and
`G s t u v` are mutually inverse on the admissible labels. -/
def IsInverse [Fintype S] [DecidableEq S] [CommSemiring k] (N : S → S → S → Prop)
    [∀ s t u, Decidable (N s t u)] (F G : S → S → S → S → S → S → k) : Prop :=
  (∀ s t u v x x', ∑ y, F s t u v x y * G s t u v y x' =
      if x = x' ∧ N s t x ∧ N x u v then 1 else 0) ∧
  (∀ s t u v y y', ∑ x, G s t u v y x * F s t u v x y' =
      if y = y' ∧ N t u y ∧ N s y v then 1 else 0)

/-- An entry of an invertible block of F-symbols is non-zero when its row label is admissible
and its column label is the only admissible one. -/
theorem IsInverse.ne_zero [Fintype S] [DecidableEq S] [CommSemiring k] [Nontrivial k]
    {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)] {F G : S → S → S → S → S → S → k}
    (hG : IsInverse N F G) (hs : Supported N F) {s t u v x y₀ : S} (h1 : N s t x) (h2 : N x u v)
    (huniq : ∀ y, N t u y → N s y v → y = y₀) : F s t u v x y₀ ≠ 0 := by
  intro h0
  have h := hG.1 s t u v x x
  rw [if_pos ⟨rfl, h1, h2⟩, Finset.sum_eq_zero] at h
  · exact zero_ne_one h
  · intro y _
    by_cases hy : y = y₀
    · rw [hy, h0, zero_mul]
    · rw [hs.eq_zero (fun h => hy (huniq y h.2.2.1 h.2.2.2)), zero_mul]

/-- The blockwise inverse of a system of F-symbols is unique on the admissible labels. -/
theorem IsInverse.eq_of_isInverse [Fintype S] [DecidableEq S] [CommSemiring k]
    {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)] {F G G' : S → S → S → S → S → S → k}
    (hG : IsInverse N F G) (hG' : IsInverse N F G') {s t u v y x : S} (h1 : N s t x)
    (h2 : N x u v) (h3 : N t u y) (h4 : N s y v) : G s t u v y x = G' s t u v y x := by
  have e1 : ∑ x', G s t u v y x' * ∑ y', F s t u v x' y' * G' s t u v y' x = G s t u v y x := by
    rw [Finset.sum_eq_single x]
    · rw [hG'.1, if_pos ⟨rfl, h1, h2⟩, mul_one]
    · intro x' _ hx
      rw [hG'.1, if_neg (fun h => hx h.1), mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have e2 : ∑ y', (∑ x', G s t u v y x' * F s t u v x' y') * G' s t u v y' x =
      G' s t u v y x := by
    rw [Finset.sum_eq_single y]
    · rw [hG.2, if_pos ⟨rfl, h3, h4⟩, one_mul]
    · intro y' _ hy
      rw [hG.2, if_neg (fun h => hy h.1.symm), zero_mul]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  rw [← e1, ← e2]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Triangle normalisation with respect to the unit label `e`: `F^{s e t}_v(s, t) = 1`. -/
def Normalized [One k] (N : S → S → S → Prop) (e : S) (F : S → S → S → S → S → S → k) : Prop :=
  ∀ s t v, N s t v → F s e t v s t = 1

/-- The gauge action: rescaling the basis vector `v s t u` by `g s t u` changes the F-symbols to
`g s t x * g x u v * (g t u y)⁻¹ * (g s y v)⁻¹ * F s t u v x y`. -/
def gauge [Monoid k] (g : S → S → S → kˣ) (F : S → S → S → S → S → S → k) :
    S → S → S → S → S → S → k :=
  fun s t u v x y => (g s t x * g x u v * (g t u y)⁻¹ * (g s y v)⁻¹ : kˣ) * F s t u v x y

/-- A gauge is unital with respect to `e` if it does not rescale the basis vectors
`s ⟶ e ⊗ s` and `s ⟶ s ⊗ e`. -/
def UnitalGauge [Monoid k] (e : S) (g : S → S → S → kˣ) : Prop :=
  ∀ s, g e s s = 1 ∧ g s e s = 1

/-- Gauging by a product is gauging twice. -/
theorem gauge_mul [CommMonoid k] (g h : S → S → S → kˣ) (F : S → S → S → S → S → S → k) :
    gauge (g * h) F = gauge g (gauge h F) := by
  funext s t u v x y
  have e : (g * h) s t x * (g * h) x u v * ((g * h) t u y)⁻¹ * ((g * h) s y v)⁻¹ =
      (g s t x * g x u v * (g t u y)⁻¹ * (g s y v)⁻¹) *
        (h s t x * h x u v * (h t u y)⁻¹ * (h s y v)⁻¹) := by
    simp only [Pi.mul_apply, mul_inv]
    ac_rfl
  simp only [gauge]
  rw [e, Units.val_mul, mul_assoc]

/-- A gauge transformation rescales every entry by a unit. -/
theorem gauge_apply_ne_zero_iff [MonoidWithZero k] (g : S → S → S → kˣ)
    (F : S → S → S → S → S → S → k) (s t u v x y : S) :
    gauge g F s t u v x y ≠ 0 ↔ F s t u v x y ≠ 0 :=
  not_congr (Units.mul_right_eq_zero _)

/-- A gauge transformation preserves the support. -/
theorem Supported.gauge [MonoidWithZero k] {N : S → S → S → Prop}
    {F : S → S → S → S → S → S → k} (h : Supported N F) (g : S → S → S → kˣ) :
    Supported N (gauge g F) := by
  intro s t u v x y hne
  refine h s t u v x y (fun h0 => hne ?_)
  simp [FSymbol.gauge, h0]

/-- A gauge transformation preserves the pentagon equation. -/
theorem Pentagon.gauge [Fintype S] [Field k] {F : S → S → S → S → S → S → k} (h : Pentagon F)
    (g : S → S → S → kˣ) : Pentagon (gauge g F) := by
  intro s t u w v x y q p
  have key : ∀ r, FSymbol.gauge g F s t u y x r * FSymbol.gauge g F s r w v y p *
      FSymbol.gauge g F t u w p r q =
      ((g s t x * g x u y * g y w v * (g u w q)⁻¹ * (g t q p)⁻¹ * (g s p v)⁻¹ : kˣ) : k) *
        (F s t u y x r * F s r w v y p * F t u w p r q) := by
    intro r
    simp only [FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val]
    have h1 := (g t u r).ne_zero
    have h2 := (g s r y).ne_zero
    have h3 := (g r w p).ne_zero
    field_simp
  rw [Finset.sum_congr rfl (fun r _ => key r), ← Finset.mul_sum, ← h s t u w v x y q p]
  simp only [FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val]
  have h1 := (g x q v).ne_zero
  field_simp

/-- A unital gauge transformation preserves the triangle normalisation. -/
theorem Normalized.gauge [Monoid k] {N : S → S → S → Prop} {e : S}
    {F : S → S → S → S → S → S → k} (h : Normalized N e F) {g : S → S → S → kˣ}
    (hg : UnitalGauge e g) : Normalized N e (gauge g F) := by
  intro s t v hN
  simp [FSymbol.gauge, (hg s).2, (hg t).1, h s t v hN]

/-- The product of two unital gauges is unital. -/
theorem UnitalGauge.mul [Monoid k] {e : S} {g h : S → S → S → kˣ} (hg : UnitalGauge e g)
    (hh : UnitalGauge e h) : UnitalGauge e (g * h) := by
  intro s
  simp [(hg s).1, (hg s).2, (hh s).1, (hh s).2]

end FSymbol
