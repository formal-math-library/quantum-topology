import Canon.Lemmas.AlgebraicSet.PlaceOrder
import Canon.Lemmas.ClassicalLanglands.CurveField.Place
import Canon.NumberTheory.ClassFieldTheory.FunctionField

/-!
# Local orders of idèles

The component of an idèle at a closed point of a curve lies in the completion of the function field
there, and it has an order. On rational functions this is the order of vanishing.

## Main definitions and results

* `ComplementaryLemmas.FunctionField.placeOf`: the place that a closed point defines.
* `ComplementaryLemmas.FunctionField.localOrder`: the order at a closed point.
* `ComplementaryLemmas.FunctionField.localOrder_algebraMap`, `ComplementaryLemmas.FunctionField.localOrder_mul`.
* `ComplementaryLemmas.FunctionField.finite_support_localOrder`: an idèle has order zero at almost all
  closed points.
-/

open WithZero

universe u

namespace ComplementaryLemmas.FunctionField

/-- Two equivalent valuations with value group `ℤ` are equal. -/
theorem eq_of_isEquiv_of_surjective {K : Type*} [Field K]
    {v w : Valuation K (WithZero (Multiplicative ℤ))} (h : v.IsEquiv w)
    (hv : Function.Surjective v) (hw : Function.Surjective w) : v = w := by
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  obtain ⟨ϖ, hϖ⟩ := hw (exp (-1))
  have hπ0 : π ≠ 0 := (Valuation.ne_zero_iff v).1 (hπ ▸ exp_ne_zero)
  have hϖ0 : ϖ ≠ 0 := (Valuation.ne_zero_iff w).1 (hϖ ▸ exp_ne_zero)
  have hwπ : w π = exp (-1) := by
    have hwπ0 : w π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
    have hvϖ0 : v ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 hϖ0
    have h1 : w π < 1 := h.lt_one_iff_lt_one.1 (by rw [hπ, ← exp_zero, exp_lt_exp]; decide)
    have h2 : v ϖ < 1 := h.lt_one_iff_lt_one.2 (by rw [hϖ, ← exp_zero, exp_lt_exp]; decide)
    have h3 : v ϖ ≤ v π := by
      rw [hπ, ← log_le_iff_le_exp hvϖ0]
      rw [← exp_zero, ← log_lt_iff_lt_exp hvϖ0] at h2
      omega
    have h4 := (h ϖ π).1 h3
    refine le_antisymm ?_ (hϖ ▸ h4)
    rw [← log_le_iff_le_exp hwπ0]
    rw [← exp_zero, ← log_lt_iff_lt_exp hwπ0] at h1
    omega
  ext a
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have h1 : v a = v (π ^ (-log (v a))) := by
    rw [map_zpow₀, hπ, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one, exp_log h0]
  rw [h.eq_iff] at h1
  conv_rhs => rw [h1, map_zpow₀, hwπ, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one, exp_log h0]

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- The place that a closed point `x` of the curve defines: the valuation ring of the functions
regular at `x`, as a place in the sense of `FunctionField.Place`. -/
def placeOf (x : AlgebraicSet.Place k F) : FunctionField.Place k F :=
  ⟨x.ring, CurveField.ring_ne_top x, x.algebraMap_mem⟩

/-- The order at the closed point `x` of an element `a` of the completion of the function field at
`x`: the exponent `n` for which `a` is the `n`-th power of a uniformizer up to a unit. -/
noncomputable def localOrder (x : AlgebraicSet.Place k F) (a : (placeOf x).Completion) : ℤ :=
  -log ((placeOf x).normalizedValuation a)

open scoped Classical in
/-- A unit of the complete ring has order zero. -/
theorem localOrder_eq_zero (x : AlgebraicSet.Place k F) {a : (placeOf x).Completion}
    (ha : Valued.v a = 1) : localOrder x a = 0 := by
  rw [localOrder, FunctionField.Place.normalizedValuation]
  split_ifs with h
  · rw [h.choose_spec.1.eq_one_iff_eq_one.2 ha, log_one, neg_zero]
  · rw [Valuation.one_apply_of_ne_zero, log_one, neg_zero]
    rintro rfl
    simp at ha

/-- Different closed points define different places. -/
theorem placeOf_injective :
    Function.Injective (placeOf : AlgebraicSet.Place k F → FunctionField.Place k F) := by
  rintro ⟨R, _, _⟩ ⟨S, _, _⟩ hRS
  obtain rfl : R = S := congrArg (fun v : FunctionField.Place k F => v.1) hRS
  rfl

/-- Almost all components of an idèle are units, so its order is zero at almost all points. -/
theorem finite_support_localOrder (a : FunctionField.IdeleGroup k F) :
    (Function.support fun x : AlgebraicSet.Place k F =>
      localOrder x ((a : FunctionField.AdeleRing k F) (placeOf x))).Finite := by
  have h := (a : FunctionField.AdeleRing k F).2.and
    ((a⁻¹ : FunctionField.IdeleGroup k F) : FunctionField.AdeleRing k F).2
  refine ((Filter.eventually_cofinite.1 h).preimage placeOf_injective.injOn).subset
    fun x hx hux => hx ?_
  refine localOrder_eq_zero x (le_antisymm hux.1 ?_)
  have h1 : (a : FunctionField.AdeleRing k F) (placeOf x) *
      ((a⁻¹ : FunctionField.IdeleGroup k F) : FunctionField.AdeleRing k F) (placeOf x) = 1 := by
    rw [← RestrictedProduct.mul_apply, Units.mul_inv]; rfl
  have h2 := congrArg (Valued.v : Valuation (placeOf x).Completion _) h1
  rw [map_mul, map_one] at h2
  rw [← h2]
  exact mul_le_of_le_one_right' hux.2

/-- The component of an idèle is not zero. -/
theorem component_ne_zero (a : FunctionField.IdeleGroup k F) (v : FunctionField.Place k F) :
    (a : FunctionField.AdeleRing k F) v ≠ 0 := fun h => by
  have h1 : (a : FunctionField.AdeleRing k F) v *
      ((a⁻¹ : FunctionField.IdeleGroup k F) : FunctionField.AdeleRing k F) v = 1 := by
    rw [← RestrictedProduct.mul_apply, Units.mul_inv]; rfl
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

open scoped Classical in
/-- The idèle with the component `f` at the closed point `x` and the component `1` elsewhere. -/
noncomputable def singleIdele (x : AlgebraicSet.Place k F) (f : Fˣ) :
    FunctionField.IdeleGroup k F where
  val := RestrictedProduct.mulSingle _ (placeOf x) (algebraMap F (placeOf x).Completion f)
  inv := RestrictedProduct.mulSingle _ (placeOf x) (algebraMap F (placeOf x).Completion (f⁻¹ : Fˣ))
  val_inv := by
    rw [← RestrictedProduct.mulSingle_mul, ← map_mul, Units.mul_inv, map_one,
      RestrictedProduct.mulSingle_one]
  inv_val := by
    rw [← RestrictedProduct.mulSingle_mul, ← map_mul, Units.inv_mul, map_one,
      RestrictedProduct.mulSingle_one]

/-- The component at the chosen point. -/
theorem singleIdele_same (x : AlgebraicSet.Place k F) (f : Fˣ) :
    (singleIdele x f : FunctionField.AdeleRing k F) (placeOf x) =
      algebraMap F (placeOf x).Completion f := by
  classical exact RestrictedProduct.mulSingle_eq_same _ _ _

/-- The component at another point. -/
theorem singleIdele_of_ne {x y : AlgebraicSet.Place k F} (f : Fˣ) (h : y ≠ x) :
    (singleIdele x f : FunctionField.AdeleRing k F) (placeOf y) = 1 := by
  classical exact RestrictedProduct.mulSingle_eq_of_ne _ _ fun h' => h (placeOf_injective h')

/-- The inverse function gives the inverse idèle. -/
theorem singleIdele_inv (x : AlgebraicSet.Place k F) (f : Fˣ) :
    singleIdele x f⁻¹ = (singleIdele x f)⁻¹ :=
  Units.ext rfl

variable (x : AlgebraicSet.Place k F)

/-- The two valuations of the function field that a closed point defines are equivalent. -/
theorem isEquiv_adicValuation : (placeOf x).valuation.IsEquiv x.adicValuation := by
  refine Valuation.isEquiv_of_val_le_one fun {a} => ?_
  rw [x.adicValuation_le_one_iff]
  exact x.ring.valuation_le_one_iff a

/-- The valuation of a function in the completion is its valuation in the function field. -/
theorem valued_algebraMap (f : F) :
    Valued.v (algebraMap F (placeOf x).Completion f) = (placeOf x).valuation f :=
  Valued.valuedCompletion_apply ((WithVal.equiv (placeOf x).valuation).symm f)

/-- Every element of the completion has the valuation of a function. -/
theorem exists_valued_eq (a : (placeOf x).Completion) :
    ∃ f : F, Valued.v a = (placeOf x).valuation f := by
  obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v a
  exact ⟨WithVal.equiv _ r, hr⟩

/-- The valuation with values in `ℤ` of the function field extends to the completion. -/
theorem exists_normalized : ∃ w : Valuation (placeOf x).Completion (WithZero (Multiplicative ℤ)),
    w.IsEquiv Valued.v ∧ Function.Surjective w ∧
      ∀ f : F, w (algebraMap F (placeOf x).Completion f) = x.adicValuation f := by
  choose r hr using exists_valued_eq x
  have hx := isEquiv_adicValuation x
  have key (a : (placeOf x).Completion) (f : F) (h : Valued.v a = (placeOf x).valuation f) :
      x.adicValuation (r a) = x.adicValuation f := hx.eq_iff.1 ((hr a).symm.trans h)
  let w : Valuation (placeOf x).Completion (WithZero (Multiplicative ℤ)) :=
    { toFun a := x.adicValuation (r a)
      map_zero' := (key 0 0 (by rw [map_zero, map_zero])).trans (map_zero _)
      map_one' := (key 1 1 (by rw [map_one, map_one])).trans (map_one _)
      map_mul' a b := (key (a * b) (r a * r b) (by rw [map_mul, map_mul, hr, hr])).trans
        (map_mul _ _ _)
      map_add_le_max' a b := by
        rcases le_max_iff.1 ((Valued.v : Valuation (placeOf x).Completion _).map_add a b) with h | h
        · exact le_max_of_le_left ((hx _ _).1 (by rwa [← hr, ← hr]))
        · exact le_max_of_le_right ((hx _ _).1 (by rwa [← hr, ← hr])) }
  have hw (f : F) : w (algebraMap F (placeOf x).Completion f) = x.adicValuation f :=
    key _ f (valued_algebraMap x f)
  refine ⟨w, fun a b => ?_, fun n => ?_, hw⟩
  · rw [hr a, hr b]
    exact (hx _ _).symm
  · obtain ⟨f, hf⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_surjective F
      (IsDiscreteValuationRing.maximalIdeal x.ring) n
    exact ⟨_, (hw f).trans hf⟩

/-- The order of a function in the completion at `x` is its order of vanishing at `x`. -/
theorem localOrder_algebraMap (f : F) :
    localOrder x (algebraMap F (placeOf x).Completion f) = x.ord f := by
  classical
  obtain ⟨w, hw, hw', hf⟩ := exists_normalized x
  have h : ∃ w : Valuation (placeOf x).Completion (WithZero (Multiplicative ℤ)),
    w.IsEquiv Valued.v ∧ Function.Surjective w := ⟨w, hw, hw'⟩
  rw [localOrder, FunctionField.Place.normalizedValuation, dif_pos h,
    eq_of_isEquiv_of_surjective (h.choose_spec.1.trans hw.symm) h.choose_spec.2 hw', hf,
    AlgebraicSet.Place.ord]

/-- The orders of two elements of the completion are equal if and only if they differ by a unit. -/
theorem localOrder_eq_iff {a b : (placeOf x).Completion} (ha : a ≠ 0) (hb : b ≠ 0) :
    localOrder x a = localOrder x b ↔ Valued.v a = Valued.v b := by
  classical
  obtain ⟨w, hw, hw', -⟩ := exists_normalized x
  have h : ∃ w : Valuation (placeOf x).Completion (WithZero (Multiplicative ℤ)),
    w.IsEquiv Valued.v ∧ Function.Surjective w := ⟨w, hw, hw'⟩
  rw [localOrder, localOrder, neg_inj, FunctionField.Place.normalizedValuation, dif_pos h,
    ← h.choose_spec.1.eq_iff, ← exp_inj, exp_log ((Valuation.ne_zero_iff _).2 ha),
    exp_log ((Valuation.ne_zero_iff _).2 hb)]

/-- The order of a product is the sum of the orders. -/
theorem localOrder_mul {a b : (placeOf x).Completion} (ha : a ≠ 0) (hb : b ≠ 0) :
    localOrder x (a * b) = localOrder x a + localOrder x b := by
  rw [localOrder, map_mul, log_mul ((Valuation.ne_zero_iff _).2 ha)
    ((Valuation.ne_zero_iff _).2 hb), neg_add, localOrder, localOrder]

end ComplementaryLemmas.FunctionField
