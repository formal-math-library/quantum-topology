/-
The value at `a = q ^ (-n)` of a Laurent series in `q` with Laurent polynomials in `a` as
coefficients.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Substituting a power of the variable for the variable of the coefficients

A Laurent series in `q` whose coefficients are Laurent polynomials in `a` has no value at
`a = q ^ (-n)` in general, since infinitely many terms may land in one degree.  It has one when
the exponents of `a` stay in a finite set, and this file shows that an identity of the shape
`(q - q⁻¹) X = (a - a⁻¹) P(a, q - q⁻¹)` then goes over to the values.

* `LaurentSeries.join`: a Laurent polynomial in `a` with Laurent series in `q` as coefficients,
  as a Laurent series in `q` with Laurent polynomials in `a` as coefficients; it is injective.
* `LaurentSeries.specialize`: the value at `a = q ^ (-n)` of a series with exponents of `a` in a
  finite set, with its coefficients `LaurentSeries.coeff_specialize`.
* `LaurentSeries.mul_specialize_eq`: the identity for the values.
-/

open LaurentPolynomial

namespace LaurentSeries

variable (k : Type*) [CommRing k]

/-- A Laurent series as a Laurent series with constant Laurent polynomials as coefficients. -/
noncomputable def mapC : LaurentSeries k →+* LaurentSeries k[T;T⁻¹] where
  toFun f := f.map (C : k →+* k[T;T⁻¹])
  map_one' := HahnSeries.map_one (C : k →+* k[T;T⁻¹]).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (C : k →+* k[T;T⁻¹]).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (C : k →+* k[T;T⁻¹]).toMonoidWithZeroHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (C : k →+* k[T;T⁻¹]).toAddMonoidHom

/-- The coefficients of `mapC k f` are the constants at the coefficients of `f`. -/
theorem coeff_mapC (f : LaurentSeries k) (g : ℤ) : (mapC k f).coeff g = C (f.coeff g) :=
  rfl

/-- The map `mapC` takes a monomial to the monomial with the constant coefficient. -/
theorem mapC_single (m : ℤ) (c : k) : mapC k (HahnSeries.single m c) = HahnSeries.single m (C c) :=
  HahnSeries.map_single (C : k →+* k[T;T⁻¹]).toMonoidWithZeroHom.toZeroHom

/-- The variable `a` of the coefficients, as a unit of the ring of Laurent series. -/
noncomputable def varUnit : (LaurentSeries k[T;T⁻¹])ˣ where
  val := HahnSeries.C (T 1)
  inv := HahnSeries.C (T (-1))
  val_inv := by rw [← map_mul, ← T_add]; simp
  inv_val := by rw [← map_mul, ← T_add]; simp

/-- The powers of the unit `varUnit` are the constant series at the powers of the variable. -/
theorem val_varUnit_zpow (m : ℤ) :
    ((varUnit k ^ m : (LaurentSeries k[T;T⁻¹])ˣ) : LaurentSeries k[T;T⁻¹]) =
      HahnSeries.C (T m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show _ * HahnSeries.C (T 1) = _
    rw [← map_mul, ← T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show _ * HahnSeries.C (T (-1)) = _
    rw [← map_mul, ← T_add, sub_eq_add_neg]

/-- A Laurent polynomial whose coefficients are Laurent series as a Laurent series whose
coefficients are Laurent polynomials. -/
noncomputable def join : (LaurentSeries k)[T;T⁻¹] →+* LaurentSeries k[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (mapC k) (varUnit k)

/-- The coefficient of `a ^ A q ^ g` is the same on the two sides of `join`. -/
theorem coeff_coeff_join (x : (LaurentSeries k)[T;T⁻¹]) (g A : ℤ) :
    ((join k x).coeff g).coeff A = (x.coeff A).coeff g := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, HahnSeries.coeff_add]
  | C_mul_T m f =>
    rw [join, eval₂_C_mul_T, val_varUnit_zpow]
    show ((mapC k f * HahnSeries.single 0 (T m)).coeff g).coeff A = _
    rw [HahnSeries.coeff_mul_single_zero, coeff_mapC, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

/-- The map `join` is injective. -/
theorem join_injective : Function.Injective (join k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext A g
  rw [← coeff_coeff_join, hx]
  simp

/-- The map `join` on a constant is `mapC`. -/
theorem join_C (f : LaurentSeries k) : join k (C f) = mapC k f := by
  rw [join, eval₂_C]

/-- The map `join` on a power of the variable is the constant series at that power. -/
theorem join_T (m : ℤ) : join k (T m) = HahnSeries.C (T m) := by
  rw [join, eval₂_T, val_varUnit_zpow]

/-- The coefficient of the power `a ^ A` of the variable of the coefficients, as a Laurent
series. -/
noncomputable def part (A : ℤ) (X : LaurentSeries k[T;T⁻¹]) : LaurentSeries k :=
  X.map ((Finsupp.applyAddHom A).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := k) (M := ℤ)).toAddMonoidHom)

/-- The coefficients of `part k A X` are the coefficients of `a ^ A` in those of `X`. -/
theorem coeff_part (A : ℤ) (X : LaurentSeries k[T;T⁻¹]) (g : ℤ) :
    (part k A X).coeff g = (X.coeff g).coeff A :=
  rfl

/-- A Laurent series whose coefficients have their exponents in the finite set `W`, as a Laurent
polynomial whose coefficients are Laurent series. -/
noncomputable def split (W : Finset ℤ) (X : LaurentSeries k[T;T⁻¹]) : (LaurentSeries k)[T;T⁻¹] :=
  ∑ A ∈ W, C (part k A X) * T A

/-- A Laurent series whose coefficients have their exponents in `W` is `join` of its `split`. -/
theorem join_split (W : Finset ℤ) (X : LaurentSeries k[T;T⁻¹])
    (hW : ∀ g A, A ∉ W → (X.coeff g).coeff A = 0) : join k (split k W X) = X := by
  ext g A
  rw [coeff_coeff_join, split, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' W A]
  split_ifs with hA
  · rfl
  · rw [hW g A hA]
    rfl

section Units

variable {R : Type*} [CommRing R]

/-- The variable of Laurent polynomials as a unit. -/
noncomputable def polyVarUnit : (R[T;T⁻¹])ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; simp
  inv_val := by rw [← T_add]; simp

/-- The powers of the unit `polyVarUnit` are the powers of the variable. -/
theorem val_polyVarUnit_zpow (m : ℤ) :
    ((polyVarUnit ^ m : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) = T m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show _ * T 1 = _
    rw [← T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show _ * T (-1) = _
    rw [← T_add, sub_eq_add_neg]

/-- Two ring homomorphisms on Laurent polynomials that agree on the constants and on the powers
of the variable are equal. -/
theorem laurentPolynomial_ringHom_ext {S : Type*} [Semiring S] {f g : R[T;T⁻¹] →+* S}
    (hC : ∀ r, f (C r) = g (C r)) (hT : ∀ m, f (T m) = g (T m)) : f = g :=
  AddMonoidAlgebra.ringHom_ext hC hT

end Units

/-- Laurent polynomials as Laurent polynomials whose coefficients are constant Laurent series. -/
noncomputable def constCoeff : k[T;T⁻¹] →+* (LaurentSeries k)[T;T⁻¹] :=
  LaurentPolynomial.eval₂ ((C : LaurentSeries k →+* (LaurentSeries k)[T;T⁻¹]).comp HahnSeries.C)
    polyVarUnit

/-- The substitution of a unit `u` of the ring of Laurent series for the variable of a Laurent
polynomial whose coefficients are Laurent polynomials: the result is a Laurent polynomial whose
coefficients are Laurent series. -/
noncomputable def substOuter (u : (LaurentSeries k)ˣ) :
    (k[T;T⁻¹])[T;T⁻¹] →+* (LaurentSeries k)[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (constCoeff k)
    (Units.map (C : LaurentSeries k →+* (LaurentSeries k)[T;T⁻¹]).toMonoidHom u)

/-- The map `join` after `constCoeff` is the inclusion of the constant series. -/
theorem join_comp_constCoeff : (join k).comp (constCoeff k) = HahnSeries.C := by
  refine laurentPolynomial_ringHom_ext (fun c => ?_) fun m => ?_
  · rw [RingHom.comp_apply, constCoeff, eval₂_C, RingHom.comp_apply, join_C]
    exact HahnSeries.map_C c (C : k →+* k[T;T⁻¹])
  · rw [RingHom.comp_apply, constCoeff, eval₂_T, val_polyVarUnit_zpow, join_T]

/-- The map `join` after the substitution of `u` is the substitution of `mapC k u`. -/
theorem join_comp_substOuter (u : (LaurentSeries k)ˣ) :
    (join k).comp (substOuter k u) =
      LaurentPolynomial.eval₂ HahnSeries.C (Units.map (mapC k).toMonoidHom u) := by
  refine laurentPolynomial_ringHom_ext (fun p => ?_) fun m => ?_
  · rw [RingHom.comp_apply, substOuter, eval₂_C, eval₂_C, ← RingHom.comp_apply,
      join_comp_constCoeff]
  · rw [RingHom.comp_apply, substOuter, eval₂_T, eval₂_T, ← map_zpow, ← map_zpow]
    exact join_C k _

/-- The substitution of a unit `v` for the variable, after `constCoeff`, is the substitution of
`v` in a Laurent polynomial. -/
theorem eval₂_id_comp_constCoeff (v : (LaurentSeries k)ˣ) :
    (LaurentPolynomial.eval₂ (RingHom.id (LaurentSeries k)) v).comp (constCoeff k) =
      LaurentPolynomial.eval₂ HahnSeries.C v := by
  refine laurentPolynomial_ringHom_ext (fun c => ?_) fun m => ?_
  · rw [RingHom.comp_apply, constCoeff, eval₂_C, RingHom.comp_apply, eval₂_C, eval₂_C]
    rfl
  · rw [RingHom.comp_apply, constCoeff, eval₂_T, val_polyVarUnit_zpow, eval₂_T, eval₂_T]

/-- The substitution of a unit `v` for the variable of the coefficients, after the substitution
of `u` for the variable, is the substitution of both. -/
theorem eval₂_id_comp_substOuter (u v : (LaurentSeries k)ˣ) :
    (LaurentPolynomial.eval₂ (RingHom.id (LaurentSeries k)) v).comp (substOuter k u) =
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ HahnSeries.C v) u := by
  refine laurentPolynomial_ringHom_ext (fun p => ?_) fun m => ?_
  · rw [RingHom.comp_apply, substOuter, eval₂_C, eval₂_C, ← RingHom.comp_apply,
      eval₂_id_comp_constCoeff]
  · rw [RingHom.comp_apply, substOuter, eval₂_T, eval₂_T, ← map_zpow]
    exact eval₂_C _ _ _

/-- **Substitution for the variable of the coefficients.**  Let `X` be a Laurent series in `q`
whose coefficients are Laurent polynomials in `a` with exponents in a finite set `W`, let `P` be
a Laurent polynomial in `z` whose coefficients are Laurent polynomials in `a`, and let `u` be a
unit of the ring of Laurent series in `q`.  If `u X = (a - a⁻¹) P(a, u)`, then for every unit `v`
of the ring of Laurent series in `q` the series `X(v)`, the sum over the exponents `A` in `W` of
`v ^ A` times the coefficient of `a ^ A` in `X`, satisfies `u X(v) = (v - v⁻¹) P(v, u)`. -/
theorem mul_sum_part_eq (W : Finset ℤ) (X : LaurentSeries k[T;T⁻¹])
    (hW : ∀ g A, A ∉ W → (X.coeff g).coeff A = 0) (P : (k[T;T⁻¹])[T;T⁻¹])
    (u v : (LaurentSeries k)ˣ)
    (h : mapC k u * X = HahnSeries.C (T 1 - T (-1)) *
      LaurentPolynomial.eval₂ HahnSeries.C (Units.map (mapC k).toMonoidHom u) P) :
    (u : LaurentSeries k) *
        ∑ A ∈ W, part k A X * ((v ^ A : (LaurentSeries k)ˣ) : LaurentSeries k) =
      ((v : LaurentSeries k) - ((v⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k)) *
        LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ HahnSeries.C v) u P := by
  have hj : C (u : LaurentSeries k) * split k W X =
      (T 1 - T (-1)) * substOuter k u P := by
    apply join_injective k
    rw [map_mul, map_mul, join_C, join_split k W X hW, map_sub, join_T, join_T, ← map_sub,
      ← RingHom.comp_apply, join_comp_substOuter]
    exact h
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id (LaurentSeries k)) v) hj
  rw [map_mul, map_mul, eval₂_C, map_sub, eval₂_T, eval₂_T, ← RingHom.comp_apply,
    eval₂_id_comp_substOuter, zpow_one, zpow_neg_one, RingHom.id_apply, split, map_sum] at he
  rw [← he]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [eval₂_C_mul_T, RingHom.id_apply]

/-- The power `q ^ m` of the variable as a unit of the ring of Laurent series. -/
noncomputable def unitSingle (m : ℤ) : (LaurentSeries k)ˣ where
  val := HahnSeries.single m 1
  inv := HahnSeries.single (-m) 1
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- The powers of the unit `q ^ m` are the monomials `q ^ (m A)`. -/
theorem val_unitSingle_zpow (m A : ℤ) :
    ((unitSingle k m ^ A : (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.single (m * A) 1 := by
  induction A using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show _ * HahnSeries.single m 1 = _
    rw [HahnSeries.single_mul_single, mul_one, mul_add, mul_one]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show _ * HahnSeries.single (-m) 1 = _
    rw [HahnSeries.single_mul_single, mul_one, mul_sub, mul_one, sub_eq_add_neg]

/-- The value at `a = q ^ (-n)` of a Laurent series in `q` whose coefficients are Laurent
polynomials in `a` with exponents in the finite set `W`: the coefficient of `a ^ A q ^ g` moves
to `q ^ (g - n A)`. -/
noncomputable def specialize (n : ℤ) (W : Finset ℤ) (X : LaurentSeries k[T;T⁻¹]) :
    LaurentSeries k :=
  ∑ A ∈ W, part k A X * HahnSeries.single (-n * A) 1

/-- The coefficient of `q ^ j` in the value at `a = q ^ (-n)` is the sum over the exponents `A`
of the coefficients of `a ^ A q ^ (j + n A)`. -/
theorem coeff_specialize (n : ℤ) (W : Finset ℤ) (X : LaurentSeries k[T;T⁻¹]) (j : ℤ) :
    (specialize k n W X).coeff j = ∑ A ∈ W, (X.coeff (j + n * A)).coeff A := by
  rw [specialize, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [HahnSeries.coeff_mul_single, mul_one, coeff_part, show j - -n * A = j + n * A by ring]

/-- The map `mapC` takes `q - q⁻¹` to `q - q⁻¹`. -/
theorem mapC_single_sub_single :
    mapC k (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1 := by
  rw [map_sub, mapC_single, mapC_single, map_one]

/-- The series `q - q⁻¹` is a unit of the ring of Laurent series. -/
theorem exists_unit_eq_single_sub_single [Nontrivial k] :
    ∃ u : (LaurentSeries k)ˣ,
      (u : LaurentSeries k) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 := by
  have h1 : IsUnit (HahnSeries.single (-1) 1 : LaurentSeries k) := (unitSingle k (-1)).isUnit
  have h2 : IsUnit (1 - HahnSeries.single 2 1 : LaurentSeries k) := by
    refine HahnSeries.isUnit_of_orderTop_pos ?_
    rw [sub_sub_cancel_left, HahnSeries.orderTop_neg, HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have e : (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries k) =
      -(HahnSeries.single (-1) 1 * (1 - HahnSeries.single 2 1)) := by
    rw [mul_sub, mul_one, HahnSeries.single_mul_single]
    norm_num
  obtain ⟨u, hu⟩ := (h1.mul h2).neg
  exact ⟨u, hu.trans e.symm⟩

/-- **The value at `a = q ^ (-n)`.**  Let `X` be a Laurent series in `q` whose coefficients are
Laurent polynomials in `a` with exponents in a finite set `W`, and `P` a Laurent polynomial in
`z` whose coefficients are Laurent polynomials in `a`.  If `(q - q⁻¹) X = (a - a⁻¹) P(a, q - q⁻¹)`
then the value of `X` at `a = q ^ (-n)` satisfies
`(q - q⁻¹) X(q ^ (-n)) = (q ^ (-n) - q ^ n) P(q ^ (-n), q - q⁻¹)`. -/
theorem mul_specialize_eq (n : ℤ) (W : Finset ℤ) (X : LaurentSeries k[T;T⁻¹])
    (hW : ∀ g A, A ∉ W → (X.coeff g).coeff A = 0) (P : (k[T;T⁻¹])[T;T⁻¹])
    (u : (LaurentSeries k)ˣ)
    (hu : (u : LaurentSeries k) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
    (u' : (LaurentSeries k[T;T⁻¹])ˣ)
    (hu' : (u' : LaurentSeries k[T;T⁻¹]) = HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
    (h : (u' : LaurentSeries k[T;T⁻¹]) * X = HahnSeries.C (T 1 - T (-1)) *
      LaurentPolynomial.eval₂ HahnSeries.C u' P) :
    (u : LaurentSeries k) * specialize k n W X =
      (HahnSeries.single (-n) 1 - HahnSeries.single n 1) *
        LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ HahnSeries.C (unitSingle k (-n))) u P := by
  have hu'' : u' = Units.map (mapC k).toMonoidHom u := by
    ext : 1
    rw [hu']
    show _ = mapC k u
    rw [hu, mapC_single_sub_single]
  have h' : mapC k u * X = HahnSeries.C (T 1 - T (-1)) *
      LaurentPolynomial.eval₂ HahnSeries.C (Units.map (mapC k).toMonoidHom u) P := by
    rw [← hu'']
    have : mapC k u = (u' : LaurentSeries k[T;T⁻¹]) := by rw [hu'']; rfl
    rw [this]
    exact h
  have key := mul_sum_part_eq k W X hW P u (unitSingle k (-n)) h'
  have hs : specialize k n W X =
      ∑ A ∈ W, part k A X * ((unitSingle k (-n) ^ A : (LaurentSeries k)ˣ) : LaurentSeries k) := by
    rw [specialize]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [val_unitSingle_zpow]
  rw [hs, key]
  congr 2
  show HahnSeries.single (- -n) 1 = _
  rw [neg_neg]

end LaurentSeries
