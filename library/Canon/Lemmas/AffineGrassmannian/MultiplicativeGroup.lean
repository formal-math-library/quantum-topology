import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.LaurentSeries

/-!
# Points of the multiplicative group and cosets of Laurent series

The multiplicative group `𝔾_m` over `k` is the affine group scheme of the Hopf algebra
`k[T, T⁻¹]`; its points with values in a `k`-algebra `R` are the units of `R`.  For a field `F`
the units of `F((t))` modulo the units of `F[[t]]` are the integers, through the order of a
Laurent series.  Together these compute the cosets of `𝔾_m(F((t)))` by the image of
`𝔾_m(F[[t]])`.

## Main definitions

* `HopfAlgebra.gmPointValue k R`: the value `g(T)` of a point `g` of `𝔾_m(R)`, a unit of `R`.
* `HopfAlgebra.gmPointOfUnit k R u`: the point `T ↦ u` of `𝔾_m(R)` given by a unit `u`.
* `LaurentSeries.singleUnit F n`: the unit `tⁿ` of `F((t))`.

## Main results

* `HopfAlgebra.gmPointValue_bijective`: `𝔾_m(R) = Rˣ`.
* `HopfAlgebra.gmPointValue_pointsMap`: the identification is natural in `R`.
* `LaurentSeries.order_eq_zero_iff_mem_range`: a unit of `F((t))` has order `0` exactly when it
  is a unit of `F[[t]]`.
* `HopfAlgebra.mk_gmPointOfUnit_eq_iff`: two points of `𝔾_m(F((t)))` have the same class modulo
  the image of `𝔾_m(F[[t]])` exactly when their values have the same order.
* `HopfAlgebra.bijective_mk_gmPointOfUnit_singleUnit`: the cosets of `𝔾_m(F((t)))` by the image of
  `𝔾_m(F[[t]])` are the classes of the points `tⁿ`, one for each integer `n`.
* `HopfAlgebra.not_surjective_mk_gmPointOfUnit_singleUnit`: modulo a subgroup all of whose points
  have constant value, the class of `1 + t` is not the class of any `tⁿ`.
* `HopfAlgebra.mk_gmPointOfUnit_ne_one`: modulo such a subgroup, the class of `1 + t` is not the
  class of the unit point.
-/

noncomputable section

open WithConv

namespace HopfAlgebra

variable (k : Type*) [CommRing k] (R : Type*) [CommRing R] [Algebra k R]

/-- The value `g(T)` of a point `g` of the multiplicative group `Spec k[T, T⁻¹]` with values in
`R`, as a unit of `R`: the variable `T` is group-like, so the value is multiplicative in `g`. -/
def gmPointValue : Points k (LaurentPolynomial k) R →* Rˣ where
  toFun g := ⟨g.val (LaurentPolynomial.T 1), g.inv (LaurentPolynomial.T 1), by
      have e : (g.val * g.inv) (LaurentPolynomial.T 1) =
          (1 : WithConv (LaurentPolynomial k →ₐ[k] R)) (LaurentPolynomial.T 1) := by
        rw [g.val_inv]
      rwa [AlgHom.convMul_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.lift_tmul,
        AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one] at e,
    by
      have e : (g.inv * g.val) (LaurentPolynomial.T 1) =
          (1 : WithConv (LaurentPolynomial k →ₐ[k] R)) (LaurentPolynomial.T 1) := by
        rw [g.inv_val]
      rwa [AlgHom.convMul_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.lift_tmul,
        AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one] at e⟩
  map_one' := Units.ext (by simp [LaurentPolynomial.counit_T])
  map_mul' g h := Units.ext (by simp [AlgHom.convMul_apply, LaurentPolynomial.comul_T])

/-- The point `T ↦ u` of the multiplicative group with values in `R` given by a unit `u`. -/
def gmPointOfUnit (u : Rˣ) : Points k (LaurentPolynomial k) R :=
  Points.ofAlgHom k _ (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u)))

/-- The value of the point `T ↦ u` is `u`. -/
@[simp]
theorem gmPointValue_gmPointOfUnit (u : Rˣ) : gmPointValue k R (gmPointOfUnit k R u) = u := by
  refine Units.ext ?_
  change AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ u))
    (LaurentPolynomial.T 1) = u
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

/-- A point of the multiplicative group is determined by its value. -/
theorem gmPointValue_injective : Function.Injective (gmPointValue k R) := by
  intro g h hgh
  refine Units.ext (WithConv.ofConv_injective ?_)
  exact (AddMonoidAlgebra.lift k R ℤ).symm.injective
    (MonoidHom.ext_mint (congrArg Units.val hgh))

/-- The point `T ↦ 1` is the unit of the group of points. -/
@[simp]
theorem gmPointOfUnit_one : gmPointOfUnit k R 1 = 1 :=
  gmPointValue_injective k R (by rw [gmPointValue_gmPointOfUnit, map_one])

/-- The points of the multiplicative group with values in `R` are the units of `R`. -/
theorem gmPointValue_bijective : Function.Bijective (gmPointValue k R) :=
  ⟨gmPointValue_injective k R, fun u => ⟨gmPointOfUnit k R u, gmPointValue_gmPointOfUnit k R u⟩⟩

variable {R} in
/-- The value of a point is natural in the algebra of values. -/
theorem gmPointValue_pointsMap {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : Points k (LaurentPolynomial k) R) :
    gmPointValue k S (pointsMap k (LaurentPolynomial k) φ g) =
      Units.map (φ : R →* S) (gmPointValue k R g) :=
  Units.ext rfl

end HopfAlgebra

namespace LaurentSeries

variable (F : Type*) [Field F]

/-- The unit `tⁿ` of the field `F((t))` of Laurent series. -/
def singleUnit (n : ℤ) : (LaurentSeries F)ˣ where
  val := HahnSeries.single n 1
  inv := HahnSeries.single (-n) 1
  val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- The order of `tⁿ` is `n`. -/
@[simp]
theorem order_singleUnit (n : ℤ) : (singleUnit F n : LaurentSeries F).order = n :=
  HahnSeries.order_single one_ne_zero

variable {F}

/-- The order of a product of units of `F((t))` is the sum of the orders. -/
theorem order_units_mul (u v : (LaurentSeries F)ˣ) :
    ((u * v : (LaurentSeries F)ˣ) : LaurentSeries F).order =
      (u : LaurentSeries F).order + (v : LaurentSeries F).order := by
  rw [Units.val_mul]
  exact HahnSeries.order_mul u.ne_zero v.ne_zero

/-- The order of the inverse of a unit of `F((t))` is the negative of its order. -/
theorem order_units_inv (u : (LaurentSeries F)ˣ) :
    ((u⁻¹ : (LaurentSeries F)ˣ) : LaurentSeries F).order = -(u : LaurentSeries F).order := by
  have h := order_units_mul u u⁻¹
  rw [mul_inv_cancel, Units.val_one, HahnSeries.order_one] at h
  omega

/-- A power series, seen as a Laurent series, has non-negative order. -/
theorem order_ofPowerSeries_nonneg (p : PowerSeries F) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ F p).order := by
  by_contra! h
  have h0 : HahnSeries.ofPowerSeries ℤ F p ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.order_zero] at h
    exact lt_irrefl _ h
  refine HahnSeries.coeff_order_eq_zero.not.2 h0 ?_
  have hc := PowerSeries.coeff_coe (R := F) (f := p) (HahnSeries.ofPowerSeries ℤ F p).order
  rw [if_pos h] at hc
  exact hc

/-- A unit of `F((t))` has order `0` exactly when it is the image of a unit of `F[[t]]`. -/
theorem order_eq_zero_iff_mem_range (u : (LaurentSeries F)ˣ) :
    (u : LaurentSeries F).order = 0 ↔
      u ∈ (Units.map (HahnSeries.ofPowerSeries ℤ F : PowerSeries F →* LaurentSeries F)).range := by
  constructor
  · intro h
    have hu : HahnSeries.ofPowerSeries ℤ F (u : LaurentSeries F).powerSeriesPart = u := by
      have h1 := (u : LaurentSeries F).single_order_mul_powerSeriesPart
      rw [h] at h1
      have h2 : (HahnSeries.single (0 : ℤ) (1 : F) : LaurentSeries F) = 1 := rfl
      rwa [h2, one_mul] at h1
    have hp : IsUnit (u : LaurentSeries F).powerSeriesPart := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff, Nat.cast_zero,
        add_zero]
      exact HahnSeries.coeff_order_eq_zero.not.2 u.ne_zero
    exact ⟨hp.unit, Units.ext hu⟩
  · rintro ⟨p, rfl⟩
    have h1 := order_ofPowerSeries_nonneg (p : PowerSeries F)
    have h2 := order_ofPowerSeries_nonneg ((p⁻¹ : (PowerSeries F)ˣ) : PowerSeries F)
    have h3 := order_units_inv
      (Units.map (HahnSeries.ofPowerSeries ℤ F : PowerSeries F →* LaurentSeries F) p)
    rw [← map_inv] at h3
    change (HahnSeries.ofPowerSeries ℤ F ((p⁻¹ : (PowerSeries F)ˣ) : PowerSeries F)).order =
      -(HahnSeries.ofPowerSeries ℤ F (p : PowerSeries F)).order at h3
    change (HahnSeries.ofPowerSeries ℤ F (p : PowerSeries F)).order = 0
    omega

end LaurentSeries

namespace HopfAlgebra

open LaurentSeries

variable (F : Type*) [Field F] [Algebra F (LaurentSeries F)]

/-- A point of `𝔾_m(F((t)))` lies in the image of `𝔾_m(F[[t]])` under an algebra map
`φ : F[[t]] → F((t))` which is the inclusion exactly when its value has order `0`. -/
theorem mem_range_pointsMap_iff_order_eq_zero [Algebra F (PowerSeries F)]
    (φ : PowerSeries F →ₐ[F] LaurentSeries F)
    (hφ : ∀ p, φ p = HahnSeries.ofPowerSeries ℤ F p)
    (g : Points F (LaurentPolynomial F) (LaurentSeries F)) :
    g ∈ (pointsMap F (LaurentPolynomial F) φ).range ↔
      (gmPointValue F (LaurentSeries F) g : LaurentSeries F).order = 0 := by
  have hmap : (φ : PowerSeries F →* LaurentSeries F) =
      (HahnSeries.ofPowerSeries ℤ F : PowerSeries F →* LaurentSeries F) :=
    MonoidHom.ext hφ
  rw [order_eq_zero_iff_mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨gmPointValue F (PowerSeries F) a, by rw [gmPointValue_pointsMap, hmap]⟩
  · rintro ⟨p, hp⟩
    refine ⟨gmPointOfUnit F (PowerSeries F) p, gmPointValue_injective F _ ?_⟩
    rw [gmPointValue_pointsMap, gmPointValue_gmPointOfUnit, hmap, hp]

/-- Two points `T ↦ u` and `T ↦ v` of `𝔾_m(F((t)))` have the same class modulo the image of
`𝔾_m(F[[t]])` exactly when the Laurent series `u` and `v` have the same order. -/
theorem mk_gmPointOfUnit_eq_iff [Algebra F (PowerSeries F)]
    (φ : PowerSeries F →ₐ[F] LaurentSeries F)
    (hφ : ∀ p, φ p = HahnSeries.ofPowerSeries ℤ F p) (u v : (LaurentSeries F)ˣ) :
    (QuotientGroup.mk (gmPointOfUnit F (LaurentSeries F) u) :
        Points F (LaurentPolynomial F) (LaurentSeries F) ⧸
          (pointsMap F (LaurentPolynomial F) φ).range) =
      QuotientGroup.mk (gmPointOfUnit F (LaurentSeries F) v) ↔
        (u : LaurentSeries F).order = (v : LaurentSeries F).order := by
  rw [QuotientGroup.eq, mem_range_pointsMap_iff_order_eq_zero F φ hφ, map_mul, map_inv,
    gmPointValue_gmPointOfUnit, gmPointValue_gmPointOfUnit, order_units_mul, order_units_inv]
  omega

/-- The cosets of the multiplicative group of Laurent series by the image of the multiplicative
group of power series are the integers: for an algebra map `φ : F[[t]] → F((t))` which is the
inclusion, the map sending `n` to the class of the point `T ↦ tⁿ` modulo the image of
`𝔾_m(F[[t]])` under `φ` is a bijection from `ℤ` onto the cosets. -/
theorem bijective_mk_gmPointOfUnit_singleUnit [Algebra F (PowerSeries F)]
    (φ : PowerSeries F →ₐ[F] LaurentSeries F)
    (hφ : ∀ p, φ p = HahnSeries.ofPowerSeries ℤ F p) :
    Function.Bijective fun n : ℤ =>
      (QuotientGroup.mk (gmPointOfUnit F (LaurentSeries F) (singleUnit F n)) :
        Points F (LaurentPolynomial F) (LaurentSeries F) ⧸
          (pointsMap F (LaurentPolynomial F) φ).range) := by
  constructor
  · intro n m hnm
    simpa using (mk_gmPointOfUnit_eq_iff F φ hφ _ _).1 hnm
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, rfl⟩ : ∃ u, gmPointOfUnit F (LaurentSeries F) u = g :=
      ⟨gmPointValue F _ g, gmPointValue_injective F _ (gmPointValue_gmPointOfUnit F _ _)⟩
    exact ⟨(u : LaurentSeries F).order,
      (mk_gmPointOfUnit_eq_iff F φ hφ _ _).2 (order_singleUnit F _)⟩

/-- Modulo a subgroup `S` of `𝔾_m(F((t)))` all of whose points have a constant Laurent series as
value, the class of the point `T ↦ 1 + t` is not the class of any point `T ↦ tⁿ`: the classes
of the powers of `t` do not exhaust the cosets of `S`. -/
theorem not_surjective_mk_gmPointOfUnit_singleUnit
    (S : Subgroup (Points F (LaurentPolynomial F) (LaurentSeries F)))
    (hS : ∀ g ∈ S, ∀ i : ℤ, i ≠ 0 →
      (gmPointValue F (LaurentSeries F) g : LaurentSeries F).coeff i = 0) :
    ¬ Function.Surjective fun n : ℤ =>
      (QuotientGroup.mk (gmPointOfUnit F (LaurentSeries F) (singleUnit F n)) :
        Points F (LaurentPolynomial F) (LaurentSeries F) ⧸ S) := by
  intro hsurj
  have hne : (1 + HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ≠ 0 := fun h0 => by
    have := congrArg (fun f : LaurentSeries F => f.coeff 1) h0
    simp at this
  obtain ⟨n, hn⟩ := hsurj (QuotientGroup.mk (gmPointOfUnit F (LaurentSeries F) (Units.mk0 _ hne)))
  have h := hS _ (QuotientGroup.eq.1 hn)
  rw [map_mul, map_inv, gmPointValue_gmPointOfUnit, gmPointValue_gmPointOfUnit] at h
  have hval : (((singleUnit F n)⁻¹ * Units.mk0 _ hne : (LaurentSeries F)ˣ) : LaurentSeries F) =
      HahnSeries.single (-n) 1 + HahnSeries.single (1 - n) 1 := by
    change (HahnSeries.single (-n) (1 : F) : LaurentSeries F) * (1 + HahnSeries.single 1 1) = _
    rw [mul_add, mul_one, HahnSeries.single_mul_single, mul_one, neg_add_eq_sub]
  rw [hval] at h
  by_cases hn0 : n = 0
  · have := h (1 - n) (by omega)
    simp [hn0] at this
  · have := h (-n) (by omega)
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (by omega), add_zero] at this
    exact one_ne_zero this

/-- Modulo a subgroup `S` of `𝔾_m(F((t)))` all of whose points have a constant Laurent series as
value, the point `T ↦ u` with `u = 1 + t` does not have the class of the unit point. -/
theorem mk_gmPointOfUnit_ne_one
    (S : Subgroup (Points F (LaurentPolynomial F) (LaurentSeries F)))
    (hS : ∀ g ∈ S, ∀ i : ℤ, i ≠ 0 →
      (gmPointValue F (LaurentSeries F) g : LaurentSeries F).coeff i = 0)
    (u : (LaurentSeries F)ˣ) (hu : (u : LaurentSeries F) = 1 + HahnSeries.single 1 1) :
    (QuotientGroup.mk (gmPointOfUnit F (LaurentSeries F) u) :
        Points F (LaurentPolynomial F) (LaurentSeries F) ⧸ S) ≠ QuotientGroup.mk 1 := by
  intro h
  have hmem : gmPointOfUnit F (LaurentSeries F) u ∈ S := by
    have h1 := QuotientGroup.eq.1 h
    rw [mul_one] at h1
    exact (Subgroup.inv_mem_iff S).1 h1
  have h2 := hS _ hmem 1 one_ne_zero
  rw [gmPointValue_gmPointOfUnit, hu] at h2
  simp at h2

end HopfAlgebra
