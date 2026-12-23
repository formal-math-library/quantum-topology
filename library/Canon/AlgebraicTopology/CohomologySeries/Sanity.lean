import Canon.AlgebraicTopology.CohomologySeries
import Canon.Lemmas.AlgebraicTopology.ProjectiveCupSquare
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests of the ring of formal cohomology series

* the terms of a product: in degree `0` and `1`, for two series with a single term, and the
  dependence of the term of degree `n` on the terms of degree at most `n` only;
* the unit, the characteristic `2`, series that are not units, and the units: the series whose
  term of degree `0` is `1`;
* the pull-back along a continuous map is a homomorphism of rings;
* a contractible space: the ring is `ℤ/2`; the empty space: the ring is zero;
* the real projective spaces: the square of the series `x` of degree `1` is not zero, and
  `(1 + x)² = 1 + x² ≠ 1`;
* the finite sums: the direct sum of the cohomology groups, with the multiplication of the
  cohomology ring, is a subring of the ring of formal series.
-/

namespace AlgebraicTopology.CohomologySeriesSanity

open CohomologySeries DirectSum

universe u

section General

variable {B : Type u} [TopologicalSpace B]

/-! ### The terms of a product -/

/-- The coefficient of degree `n` of the power series of a formal cohomology series is its term
of degree `n`, as an element of the direct sum of the cohomology groups. -/
theorem coeff_toPowerSeries (a : CohomologySeries B) (n : ℕ) :
    PowerSeries.coeff n (GradedSeries.toPowerSeries a) =
      DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) n (a n) :=
  GradedSeries.coeff_toPowerSeries a n

/-- In the direct sum of the cohomology groups, the term of degree `n` of a product of series is
the sum of the products of the terms of degrees `i` and `j` with `i + j = n`. -/
theorem of_mul_apply (a b : CohomologySeries B) (n : ℕ) :
    DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) n ((a * b) n) =
      ∑ p ∈ Finset.antidiagonal n,
        DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) p.1 (a p.1) *
          DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) p.2 (b p.2) := by
  have h := congrArg (PowerSeries.coeff n) (toPowerSeries_mul a b)
  rw [PowerSeries.coeff_mul] at h
  simp only [coeff_toPowerSeries] at h
  exact h

/-- The term of degree `0` of a product is the cup product of the terms of degree `0`. -/
theorem mul_apply_zero (a b : CohomologySeries B) :
    (a * b) 0 = cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (a 0) (b 0) := by
  refine DirectSum.of_injective (β := fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) 0 ?_
  rw [of_mul_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, DirectSum.of_mul_of]
  rfl

/-- The term of degree `1` of a product: `a 0 ⌣ b 1 + a 1 ⌣ b 0`. -/
theorem mul_apply_one (a b : CohomologySeries B) :
    (a * b) 1 =
      (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (a 0) (b 1) :
          singularCohomologyB (ZMod 2) B (ZMod 2) (0 + 1)) +
        (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (a 1) (b 0) :
          singularCohomologyB (ZMod 2) B (ZMod 2) (1 + 0)) := by
  refine DirectSum.of_injective (β := fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) 1 ?_
  have h : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), ((1 : ℕ), (0 : ℕ))} := rfl
  rw [of_mul_apply, h, Finset.sum_pair (by decide), DirectSum.of_mul_of, DirectSum.of_mul_of,
    map_add]
  rfl

/-- The term of degree `n` of a product depends only on the terms of degree at most `n` of the
factors. -/
theorem mul_apply_congr (n : ℕ) (a a' b b' : CohomologySeries B) (ha : ∀ i ≤ n, a i = a' i)
    (hb : ∀ i ≤ n, b i = b' i) : (a * b) n = (a' * b') n := by
  refine DirectSum.of_injective (β := fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) n ?_
  rw [of_mul_apply, of_mul_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.1 hp
  rw [ha p.1 (by omega), hb p.2 (by omega)]

/-- The power series of a series with a single term is a monomial. -/
theorem toPowerSeries_single (i : ℕ) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    GradedSeries.toPowerSeries (single i x) =
      PowerSeries.monomial i
        (DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) i x) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_toPowerSeries, PowerSeries.coeff_monomial]
  by_cases h : n = i
  · subst h
    rw [if_pos rfl]
    exact congrArg _ (Pi.single_eq_same n x)
  · rw [if_neg h]
    exact (congrArg _ (Pi.single_eq_of_ne h x)).trans (map_zero _)

/-- Series with a single term multiply by the cup product: the product of the class `x` in degree
`i` and the class `y` in degree `j` is the class `x ⌣ y` in degree `i + j`. -/
theorem single_mul_single (i j : ℕ) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i)
    (y : singularCohomologyB (ZMod 2) B (ZMod 2) j) :
    single i x * single j y =
      single (i + j) (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x y) := by
  refine GradedSeries.toPowerSeries_injective ?_
  refine (toPowerSeries_mul _ _).trans ?_
  rw [toPowerSeries_single, toPowerSeries_single, toPowerSeries_single,
    PowerSeries.monomial_mul_monomial, DirectSum.of_mul_of]
  rfl

/-! ### The unit and the characteristic -/

/-- The term of degree `0` of the unit is the class of the cocycle with the constant value `1`. -/
theorem one_apply_zero :
    (1 : CohomologySeries B) 0 = Submodule.Quotient.mk (constantCocycle (ZMod 2) B (1 : ZMod 2)) :=
  rfl

/-- The terms of positive degree of the unit are zero. -/
theorem one_apply_succ (n : ℕ) : (1 : CohomologySeries B) (n + 1) = 0 :=
  rfl

/-- The unit is the series with the single term `1` in degree `0`. -/
theorem one_eq_single :
    (1 : CohomologySeries B) =
      single 0 (Submodule.Quotient.mk (constantCocycle (ZMod 2) B (1 : ZMod 2))) :=
  rfl

/-- The ring of formal cohomology series has characteristic `2`: every series is its own
negative. -/
theorem add_self (a : CohomologySeries B) : a * 1 + a = 0 := by
  rw [mul_one]
  funext n
  exact ZModModule.add_self (a n)

/-- On a non-empty space the unit series is not zero. -/
theorem one_ne_zero_of_nonempty [Nonempty B] : (1 : CohomologySeries B) ≠ 0 := by
  intro h
  have h0 : (Submodule.Quotient.mk (constantCocycle (ZMod 2) B (1 : ZMod 2)) :
      singularCohomologyB (ZMod 2) B (ZMod 2) 0) =
      Submodule.Quotient.mk (constantCocycle (ZMod 2) B (0 : ZMod 2)) :=
    (congrFun h 0).trans (Submodule.Quotient.mk_zero _).symm
  exact one_ne_zero (mk_constantCocycle_injective (R := ZMod 2) (X := B) (A := ZMod 2) h0)

/-- On a non-empty space a series whose term of degree `0` is zero is not a unit: formal series
are not all invertible. -/
theorem not_isUnit_of_apply_zero [Nonempty B] (a : CohomologySeries B) (ha : a 0 = 0) :
    ¬ IsUnit a := by
  intro h
  obtain ⟨b, hab⟩ := h.exists_right_inv
  have h0 := congrFun hab 0
  rw [mul_apply_zero, ha, LinearMap.map_zero₂] at h0
  exact one_ne_zero_of_nonempty (funext fun n => by
    cases n with
    | zero => exact h0.symm
    | succ n => rfl)

/-- A homogeneous element of the direct sum of degree `i`, where `i = n`, is a homogeneous
element of degree `n`. -/
theorem of_mem_range_of_eq {i n : ℕ} (h : i = n) (y : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) i y ∈
      (DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) n).range := by
  subst h
  exact ⟨y, rfl⟩

/-- The coefficients of the inverse of the power series of a formal cohomology series are
homogeneous, the coefficient of degree `n` of degree `n`. -/
theorem coeff_invOfUnit_mem_range (a : CohomologySeries B) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit (GradedSeries.toPowerSeries a) 1) ∈
      (DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) n).range := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with h0
    · subst h0
      exact ⟨(1 : CohomologySeries B) 0, rfl⟩
    · rw [inv_one, Units.val_one, neg_one_mul]
      refine neg_mem (sum_mem fun x hx => ?_)
      split_ifs with hlt
      · obtain ⟨c, hc⟩ := ih x.2 hlt
        rw [← hc, coeff_toPowerSeries, DirectSum.of_mul_of]
        exact of_mem_range_of_eq (Finset.mem_antidiagonal.1 hx) _
      · exact zero_mem _

/-- A formal cohomology series whose term of degree `0` is that of the unit is invertible: the
terms of its inverse are found degree by degree, and there may be infinitely many of them. -/
theorem isUnit_of_apply_zero (a : CohomologySeries B) (ha : a 0 = (1 : CohomologySeries B) 0) :
    IsUnit a := by
  choose c hc using coeff_invOfUnit_mem_range a
  have hconst : PowerSeries.constantCoeff (GradedSeries.toPowerSeries a) = ((1 : (⨁ n : ℕ,
      singularCohomologyB (ZMod 2) B (ZMod 2) n)ˣ) : ⨁ n : ℕ,
      singularCohomologyB (ZMod 2) B (ZMod 2) n) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Units.val_one]
    exact (GradedSeries.coeff_toPowerSeries a 0).trans (congrArg _ ha)
  have hT : GradedSeries.toPowerSeries (c : CohomologySeries B) =
      PowerSeries.invOfUnit (GradedSeries.toPowerSeries a) 1 :=
    PowerSeries.ext fun n => (GradedSeries.coeff_toPowerSeries c n).trans (hc n)
  refine IsUnit.of_mul_eq_one (c : CohomologySeries B) (GradedSeries.toPowerSeries_injective ?_)
  exact (toPowerSeries_mul a c).trans
    ((congrArg _ hT).trans ((PowerSeries.mul_invOfUnit _ 1 hconst).trans toPowerSeries_one.symm))

end General

/-! ### The pull-back along a continuous map -/

section Map

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem map_castDeg (f : C(X, Y)) {i j : ℕ} (h : i = j)
    (x : singularCohomologyB (ZMod 2) Y (ZMod 2) i) :
    singularCohomologyB.map (ZMod 2) (ZMod 2) j f (castDeg h x) =
      castDeg h (singularCohomologyB.map (ZMod 2) (ZMod 2) i f x) := by
  subst h
  rfl

theorem map_cupProductB (f : C(X, Y)) {p q : ℕ} (x : singularCohomologyB (ZMod 2) Y (ZMod 2) p)
    (y : singularCohomologyB (ZMod 2) Y (ZMod 2) q) :
    singularCohomologyB.map (ZMod 2) (ZMod 2) (p + q) f
        (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x y) =
      cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
        (singularCohomologyB.map (ZMod 2) (ZMod 2) p f x)
        (singularCohomologyB.map (ZMod 2) (ZMod 2) q f y) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  rfl

/-- The pull-back of formal cohomology series along a continuous map `f : X → Y`, term by term,
is a homomorphism of rings from `H^∞(Y; ℤ/2)` to `H^∞(X; ℤ/2)`: the product of series is
natural. -/
noncomputable def map (f : C(X, Y)) : CohomologySeries Y →+* CohomologySeries X where
  toFun a n := singularCohomologyB.map (ZMod 2) (ZMod 2) n f (a n)
  map_one' := by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact map_zero _
  map_mul' a b := by
    funext n
    change singularCohomologyB.map (ZMod 2) (ZMod 2) n f
        (∑ p ∈ (Finset.antidiagonal n).attach, castDeg (Finset.mem_antidiagonal.mp p.2)
          (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) (a p.1.1) (b p.1.2))) =
      ∑ p ∈ (Finset.antidiagonal n).attach, castDeg (Finset.mem_antidiagonal.mp p.2)
        (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
          (singularCohomologyB.map (ZMod 2) (ZMod 2) p.1.1 f (a p.1.1))
          (singularCohomologyB.map (ZMod 2) (ZMod 2) p.1.2 f (b p.1.2)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_castDeg, map_cupProductB]
  map_zero' := by
    funext n
    exact map_zero _
  map_add' a b := by
    funext n
    exact map_add _ _ _

/-- The terms of the pull-back of a series are the pull-backs of its terms. -/
theorem map_apply (f : C(X, Y)) (a : CohomologySeries Y) (n : ℕ) :
    map f a n = singularCohomologyB.map (ZMod 2) (ZMod 2) n f (a n) :=
  rfl

/-- The pull-back along the identity is the identity. -/
theorem map_id (a : CohomologySeries X) : map (ContinuousMap.id X) a = a := by
  funext n
  rw [map_apply, singularCohomologyB.map_id]
  rfl

/-- The pull-back along a composite is the composite of the pull-backs, in the opposite order. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (a : CohomologySeries Z) :
    map (g.comp f) a = map f (map g a) := by
  funext n
  rw [map_apply, singularCohomologyB.map_comp]
  rfl

end Map

/-! ### A contractible space and the empty space -/

section Contractible

variable (X : Type u) [TopologicalSpace X]

/-- On a path-connected space every class of degree `0` is the class of a constant cocycle. -/
theorem eq_mk_constantCocycle [PathConnectedSpace X]
    (x : singularCohomologyB (ZMod 2) X (ZMod 2) 0) :
    x = Submodule.Quotient.mk (constantCocycle (ZMod 2) X
      (singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2) x)) := by
  refine (singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2)).injective ?_
  rw [singularCohomologyZeroEquivOfPathConnected_mk _ (Classical.arbitrary X)]
  rfl

/-- On a path-connected space the cup product of classes of degree `0` is the product of their
values in `ℤ/2`. -/
theorem zeroEquiv_cupProductB [PathConnectedSpace X]
    (x y : singularCohomologyB (ZMod 2) X (ZMod 2) 0) :
    singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2)
        (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2)) x y) =
      singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2) x *
        singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2) y := by
  conv_lhs => rw [eq_mk_constantCocycle X x, eq_mk_constantCocycle X y]
  rw [cupProductB_mk_constantCocycle,
    singularCohomologyZeroEquivOfPathConnected_mk _ (Classical.arbitrary X)]
  rfl

/-- **A contractible space**, for instance a point or a Euclidean space: its ring of formal
cohomology series is `ℤ/2`, a series going to the value of its term of degree `0`. -/
noncomputable def contractibleEquiv [ContractibleSpace X] : CohomologySeries X ≃+* ZMod 2 where
  toFun a := singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2) (a 0)
  invFun c := single 0 ((singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2)).symm c)
  left_inv a := by
    funext n
    cases n with
    | zero =>
      exact (singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2)).symm_apply_apply _
    | succ n =>
      exact (subsingleton_singularCohomology_of_contractibleSpace (ZMod 2) X (ZMod 2)
        (Nat.succ_ne_zero n)).elim _ _
  right_inv c :=
    (singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2)).apply_symm_apply c
  map_mul' a b := by
    rw [mul_apply_zero]
    exact zeroEquiv_cupProductB X (a 0) (b 0)
  map_add' a b :=
    (singularCohomologyZeroEquivOfPathConnected (ZMod 2) X (ZMod 2)).map_add (a 0) (b 0)

/-- On a contractible space the unit series goes to `1` and every series is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_contractible [ContractibleSpace X] (a : CohomologySeries X) :
    a = 0 ∨ a = 1 := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h (contractibleEquiv X a) with h0 | h1
  · exact Or.inl ((contractibleEquiv X).injective (h0.trans (map_zero _).symm))
  · exact Or.inr ((contractibleEquiv X).injective (h1.trans (map_one _).symm))

/-- **The empty space**: all its cohomology groups are zero, so its ring of formal cohomology
series is the zero ring. -/
theorem subsingleton_of_isEmpty [IsEmpty X] : Subsingleton (CohomologySeries X) := by
  refine ⟨fun a b => funext fun n => ?_⟩
  cases n with
  | zero =>
    have : IsEmpty (ZerothHomotopy X) := ⟨fun c => by
      induction c using Quotient.inductionOn with
      | _ x => exact isEmptyElim x⟩
    exact (singularCohomologyZeroEquiv (ZMod 2) X (ZMod 2)).injective (Subsingleton.elim _ _)
  | succ n =>
    exact (subsingleton_singularCohomology_of_subsingleton (ZMod 2) X (ZMod 2)
      (Nat.succ_ne_zero n)).elim _ _

/-- In the ring of formal cohomology series of the empty space, `1 = 0`. -/
theorem one_eq_zero_of_isEmpty [IsEmpty X] : (1 : CohomologySeries X) = 0 :=
  (subsingleton_of_isEmpty X).elim _ _

end Contractible

/-! ### The real projective spaces -/

section Projective

variable {B : Type u} [TopologicalSpace B]

/-- In characteristic `2` the square of `1 + a` is `1 + a²`. -/
theorem one_add_mul_self (a : CohomologySeries B) : (1 + a) * (1 + a) = 1 + a * a := by
  have h : a + a = 0 := funext fun n => ZModModule.add_self (a n)
  calc (1 + a) * (1 + a) = 1 + a * a + (a + a) := by ring
    _ = 1 + a * a := by rw [h, add_zero]

/-- On the real projective space `ℝPⁿ` let `x` be the series with the single term of degree `1`
given by the generator of `H¹(ℝPⁿ; ℤ/2)`.  Its square is the series with the single term `x ⌣ x`
in degree `2`. -/
theorem single_generator_mul_self : ∀ n : ℕ,
    single 1 (RealProjectiveSpace.generator n) * single 1 (RealProjectiveSpace.generator n) =
      single (1 + 1) (cupProductB (LinearMap.mul (ZMod 2) (ZMod 2))
        (RealProjectiveSpace.generator n) (RealProjectiveSpace.generator n)) :=
  fun _ => single_mul_single 1 1 _ _

/-- **The real projective spaces of dimension at least `2`**: the square of the series `x` is not
zero, so that the products of terms of positive degree count. -/
theorem single_generator_mul_self_ne_zero :
    ∀ n : ℕ, 2 ≤ n →
      single 1 (RealProjectiveSpace.generator n) * single 1 (RealProjectiveSpace.generator n) ≠
        0 := by
  intro n hn h
  rw [single_generator_mul_self] at h
  refine RealProjectiveSpace.cupProductB_generator_ne_zero hn ?_
  have h2 := congrFun h (1 + 1)
  exact (Pi.single_eq_same (M := fun i : ℕ =>
    singularCohomologyB (ZMod 2) (RealProjectiveSpace n) (ZMod 2) i) (1 + 1) _).symm.trans h2

/-- On the real projective space of dimension at least `2`, the square of `1 + x` is `1 + x²`,
which is not `1`: the series `1 + x` is not its own inverse. -/
theorem one_add_single_generator_mul_self_ne_one :
    ∀ n : ℕ, 2 ≤ n →
      (1 + single 1 (RealProjectiveSpace.generator n)) *
        (1 + single 1 (RealProjectiveSpace.generator n)) ≠ 1 := by
  intro n hn h
  rw [one_add_mul_self, add_eq_left] at h
  exact single_generator_mul_self_ne_zero n hn h

/-- On a real projective space the series `1 + x` is a unit, although for dimension at least
`2` it is not its own inverse. -/
theorem isUnit_one_add_single_generator (n : ℕ) :
    IsUnit (1 + single 1 (RealProjectiveSpace.generator n)) :=
  isUnit_of_apply_zero _ (by
    show (1 : CohomologySeries (RealProjectiveSpace n)) 0 +
      single 1 (RealProjectiveSpace.generator n) 0 = _
    rw [add_eq_left]
    exact Pi.single_eq_of_ne (by decide) _)

/-- The series `x` of a real projective space is not a unit. -/
theorem not_isUnit_single_generator (n : ℕ) :
    ¬ IsUnit (single 1 (RealProjectiveSpace.generator n)) :=
  not_isUnit_of_apply_zero _ (Pi.single_eq_of_ne (by decide) _)

/-- On the real projective space of dimension at least `2` the series `x` is neither `0` nor `1`:
the ring of formal cohomology series is not `ℤ/2`, as it is for a contractible space. -/
theorem single_generator_ne_zero_and_ne_one :
    ∀ n : ℕ, 2 ≤ n → single 1 (RealProjectiveSpace.generator n) ≠ 0 ∧
      single 1 (RealProjectiveSpace.generator n) ≠ 1 := by
  intro n hn
  refine ⟨fun h => single_generator_mul_self_ne_zero n hn (by rw [h, mul_zero]), fun h => ?_⟩
  exact not_isUnit_single_generator n (h ▸ isUnit_one)

end Projective

/-! ### The finite sums -/

section DirectSum

variable {B : Type u} [TopologicalSpace B]

/-- A homogeneous element of the direct sum of the cohomology groups, as a sequence of terms, is
a series with a single term. -/
theorem coe_of_eq_single (i : ℕ) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) :
    (fun n => DirectSum.of (fun n : ℕ => singularCohomologyB (ZMod 2) B (ZMod 2) n) i x n :
      CohomologySeries B) = single i x := by
  funext n
  by_cases h : n = i
  · subst h
    exact (DirectSum.of_eq_same n x).trans (Pi.single_eq_same n x).symm
  · exact (DirectSum.of_eq_of_ne i n x h).trans (Pi.single_eq_of_ne h x).symm

/-- The finite sums of cohomology classes, as formal series: an additive map. -/
noncomputable def ofDirectSumAddHom :
    (⨁ n : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) n) →+ CohomologySeries B where
  toFun x n := x n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofDirectSumAddHom_mul (x y : ⨁ n : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) n) :
    ofDirectSumAddHom (x * y) = ofDirectSumAddHom x * ofDirectSumAddHom y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | of j y =>
      rw [DirectSum.of_mul_of]
      exact (coe_of_eq_single (i + j) _).trans
        ((single_mul_single i j x y).symm.trans
          (congrArg₂ (· * ·) (coe_of_eq_single i x).symm (coe_of_eq_single j y).symm))
    | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
  | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']

/-- **The finite sums**: the direct sum of the groups `H^i(B; ℤ/2)`, with the multiplication of
the cohomology ring of `B`, maps to the ring of formal cohomology series by a homomorphism of
rings, a finite sum going to the series with the same terms. -/
noncomputable def ofDirectSum :
    (⨁ n : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) n) →+* CohomologySeries B where
  toFun x n := x n
  map_one' := coe_of_eq_single 0 _
  map_mul' := ofDirectSumAddHom_mul
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The terms of the series of a finite sum are its components. -/
theorem ofDirectSum_apply (x : ⨁ n : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) n) (n : ℕ) :
    ofDirectSum x n = x n :=
  rfl

/-- The finite sums form a subring of the ring of formal cohomology series: the homomorphism from
the direct sum is injective. -/
theorem ofDirectSum_injective : Function.Injective (ofDirectSum (B := B)) := fun _ _ h =>
  DFinsupp.ext fun n => congrFun h n

/-- The same homomorphism on the cohomology ring `H^*(B; ℤ/2)` of the library, whose elements are
the finite sums. -/
noncomputable def ofCohomologyRing : singularCohomologyRing (ZMod 2) B →+* CohomologySeries B :=
  ofDirectSum

end DirectSum

end AlgebraicTopology.CohomologySeriesSanity
