/-
Loops with Laurent polynomials as entries, and how to glue them.
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.ClassicalLanglands.LoopQuotient.Patching
import Canon.RingTheory.LaurentSeries.Derivation
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Gluing polynomial loops up to polynomial arcs

A point of an affine group over the Laurent polynomials `R[t, t⁻¹]` is a polynomial loop.  Loops of
this kind over two open sets that cover the spectrum, which differ by a point over the polynomials
in `t` on the overlap, come from one loop up to points over the polynomials on the two open sets:
after a normalisation at `t = 1` the difference splits, as it is joined to the unit by the points
with `1 + z (t - 1)` in place of `t`.

## Main definitions

* `HopfAlgebra.PolynomialLoop.laurentSeriesHom`: Laurent polynomials as Laurent series.
* `HopfAlgebra.PolynomialLoop.laurentPolynomialHom`: polynomials in `t` as Laurent polynomials.

## Main results

* `HopfAlgebra.PolynomialLoop.IsPatchingSquare.exists_laurentPoint`: the gluing.
-/

noncomputable section

open Polynomial LaurentPolynomial WithConv

namespace HopfAlgebra.PolynomialLoop

section Maps

variable (k : Type*) [CommRing k] (R : Type*) [CommRing R] [Algebra k R]

/-- Laurent polynomials as Laurent series. -/
def laurentSeriesHom : R[T;T⁻¹] →ₐ[k] LaurentSeries R :=
  { LaurentPolynomial.toLaurentSeriesAlgHom R with
    commutes' := fun c => by
      refine ((LaurentPolynomial.toLaurentSeriesAlgHom R).commutes (algebraMap k R c)).trans ?_
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply] }

/-- Polynomials as Laurent polynomials. -/
def laurentPolynomialHom : R[X] →ₐ[k] R[T;T⁻¹] :=
  Polynomial.toLaurentAlg.restrictScalars k

/-- The value of a Laurent polynomial at `t = 1`. -/
def laurentAtOne : R[T;T⁻¹] →ₐ[k] R :=
  (AddMonoidAlgebra.lift R R ℤ 1).restrictScalars k

variable {R}

/-- The coefficients of a Laurent polynomial as a series. -/
theorem coeff_laurentSeriesHom (p : R[T;T⁻¹]) (n : ℤ) :
    (laurentSeriesHom k R p).coeff n = p.coeff n := by
  change (LaurentPolynomial.toLaurentSeriesAlgHom R p).coeff n = _
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single m r =>
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply]
    change (HahnSeries.single 0 r * HahnSeries.single m 1 : LaurentSeries R).coeff n = _
    rw [HahnSeries.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single]
    rcases eq_or_ne m n with rfl | h
    · simp
    · rw [HahnSeries.coeff_single_of_ne h.symm, Finsupp.single_eq_of_ne' h]

/-- Different Laurent polynomials are different series. -/
theorem laurentSeriesHom_injective : Function.Injective (laurentSeriesHom k R) := fun p q h =>
  LaurentPolynomial.ext fun n => by
    rw [← coeff_laurentSeriesHom k, h, coeff_laurentSeriesHom]

/-- The value at `t = 1` of a polynomial. -/
theorem laurentAtOne_laurentPolynomialHom (p : R[X]) :
    laurentAtOne k R (laurentPolynomialHom k R p) = evalAt k 1 p := by
  have : (laurentAtOne R R).comp (laurentPolynomialHom R R) = evalAt R 1 :=
    Polynomial.algHom_ext (by
      change AddMonoidAlgebra.lift R R ℤ 1 (toLaurentAlg X) = aeval 1 X
      rw [toLaurentAlg_apply, toLaurent_X, LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
      simp)
  exact DFunLike.congr_fun this p

/-- The value at `t = 1` after a change of coefficients. -/
theorem laurentAtOne_mapAlgHom {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (p : R[T;T⁻¹]) :
    laurentAtOne k S (AddMonoidAlgebra.mapAlgHom ℤ φ p) = φ (laurentAtOne k R p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | single m r =>
    rw [AddMonoidAlgebra.mapAlgHom_single]
    change AddMonoidAlgebra.lift S S ℤ 1 _ = φ (AddMonoidAlgebra.lift R R ℤ 1 _)
    rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
    simp

/-- Polynomials as Laurent polynomials with a change of coefficients. -/
theorem mapAlgHom_laurentPolynomialHom {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) :
    (AddMonoidAlgebra.mapAlgHom ℤ φ).comp (laurentPolynomialHom k R) =
      (laurentPolynomialHom k S).comp (Polynomial.mapAlgHom φ) := by
  refine AlgHom.ext fun p => ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n r =>
    change AddMonoidAlgebra.mapAlgHom ℤ φ (toLaurent (monomial n r)) =
      toLaurent ((monomial n r).map (φ : R →+* S))
    rw [map_monomial, toLaurent_C_mul_T, toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapAlgHom_single]
    rfl

/-- Laurent polynomials with a change of coefficients. -/
theorem laurentSeriesHom_mapAlgHom {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (p : R[T;T⁻¹]) : laurentSeriesHom k S (AddMonoidAlgebra.mapAlgHom ℤ φ p) =
      LaurentSeries.mapCoeffAlgHom φ (laurentSeriesHom k R p) := by
  ext n
  rw [coeff_laurentSeriesHom, LaurentSeries.coeff_mapCoeffAlgHom, coeff_laurentSeriesHom]
  simp

end Maps

section Patch

variable {k R R₁ R₂ R₁₂ : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing R₁]
  [Algebra k R₁] [CommRing R₂] [Algebra k R₂] [CommRing R₁₂] [Algebra k R₁₂] {α₁ : R →ₐ[k] R₁}
  {α₂ : R →ₐ[k] R₂} {β₁ : R₁ →ₐ[k] R₁₂} {β₂ : R₂ →ₐ[k] R₁₂} {f h : R}
  (hs : IsPatchingSquare α₁ α₂ β₁ β₂ f h)
include hs

/-- Laurent polynomials that agree on both open sets agree. -/
theorem IsPatchingSquare.laurent_ext {p q : R[T;T⁻¹]}
    (h₁ : AddMonoidAlgebra.mapAlgHom ℤ α₁ p = AddMonoidAlgebra.mapAlgHom ℤ α₁ q)
    (h₂ : AddMonoidAlgebra.mapAlgHom ℤ α₂ p = AddMonoidAlgebra.mapAlgHom ℤ α₂ q) : p = q :=
  LaurentPolynomial.ext fun n => sub_eq_zero.1 (hs.eq_zero
    (by simpa [sub_eq_zero] using congrArg (fun p => p.coeff n) h₁)
    (by simpa [sub_eq_zero] using congrArg (fun p => p.coeff n) h₂))

/-- Laurent polynomials over the two open sets that agree on the overlap come from one. -/
theorem IsPatchingSquare.exists_laurent_eq {a₁ : R₁[T;T⁻¹]} {a₂ : R₂[T;T⁻¹]}
    (ha : AddMonoidAlgebra.mapAlgHom ℤ β₁ a₁ = AddMonoidAlgebra.mapAlgHom ℤ β₂ a₂) :
    ∃ p : R[T;T⁻¹], AddMonoidAlgebra.mapAlgHom ℤ α₁ p = a₁ ∧
      AddMonoidAlgebra.mapAlgHom ℤ α₂ p = a₂ := by
  classical
  have hn : ∀ n, ∃ r, α₁ r = a₁.coeff n ∧ α₂ r = a₂.coeff n := fun n =>
    hs.exists_eq (by simpa using congrArg (fun p => p.coeff n) ha)
  choose r hr₁ hr₂ using hn
  refine ⟨.ofCoeff (Finsupp.onFinset (a₁.coeff.support ∪ a₂.coeff.support) r fun n hn => ?_),
    LaurentPolynomial.ext fun n => by simp [hr₁], LaurentPolynomial.ext fun n => by simp [hr₂]⟩
  by_contra hn'
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn'
  exact hn (hs.eq_zero ((hr₁ n).trans hn'.1) ((hr₂ n).trans hn'.2))

variable {H : Type*} [CommRing H] [HopfAlgebra k H]

omit hs in
/-- Points along two maps. -/
theorem pointsMap_comp_apply (u : R₁ →ₐ[k] R₂) (v : R →ₐ[k] R₁) (p : Points k H R) :
    pointsMap k H u (pointsMap k H v p) = pointsMap k H (u.comp v) p :=
  rfl

/-- Polynomial loops over the two open sets that agree on the overlap come from one. -/
theorem IsPatchingSquare.exists_laurentPoint_eq {g₁ : Points k H R₁[T;T⁻¹]}
    {g₂ : Points k H R₂[T;T⁻¹]} (hg : pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ β₁) g₁ =
      pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ β₂) g₂) :
    ∃ g : Points k H R[T;T⁻¹], pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ α₁) g = g₁ ∧
      pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ α₂) g = g₂ := by
  have hx : ∀ x, ∃ p : R[T;T⁻¹], AddMonoidAlgebra.mapAlgHom ℤ α₁ p = g₁.val.ofConv x ∧
      AddMonoidAlgebra.mapAlgHom ℤ α₂ p = g₂.val.ofConv x := fun x =>
    hs.exists_laurent_eq (congrArg (fun a => a.val.ofConv x) hg)
  choose g h₁ h₂ using hx
  let G : H →ₐ[k] R[T;T⁻¹] :=
    { toFun := g
      map_one' := hs.laurent_ext (by rw [h₁, map_one, map_one]) (by rw [h₂, map_one, map_one])
      map_mul' := fun x y => hs.laurent_ext (by rw [h₁, map_mul, map_mul, h₁, h₁])
        (by rw [h₂, map_mul, map_mul, h₂, h₂])
      map_zero' := hs.laurent_ext (by rw [h₁, map_zero, map_zero]) (by rw [h₂, map_zero, map_zero])
      map_add' := fun x y => hs.laurent_ext (by rw [h₁, map_add, map_add, h₁, h₁])
        (by rw [h₂, map_add, map_add, h₂, h₂])
      commutes' := fun c => hs.laurent_ext (by rw [h₁, AlgHom.commutes, AlgHom.commutes])
        (by rw [h₂, AlgHom.commutes, AlgHom.commutes]) }
  exact ⟨Points.ofAlgHom k H G, points_ext h₁, points_ext h₂⟩

/-- **Gluing polynomial loops**: loops over the two open sets which differ on the overlap by a point
over the polynomials in `t` come from one loop, up to points over the polynomials on the open
sets. -/
theorem IsPatchingSquare.exists_laurentPoint [Algebra.FinitePresentation k H]
    (p₁ : Points k H R₁[T;T⁻¹]) (p₂ : Points k H R₂[T;T⁻¹]) (q : Points k H R₁₂[X])
    (hq : pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ β₁) p₁ *
      pointsMap k H (laurentPolynomialHom k R₁₂) q =
        pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ β₂) p₂) :
    ∃ (p : Points k H R[T;T⁻¹]) (q₁ : Points k H R₁[X]) (q₂ : Points k H R₂[X]),
      pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ α₁) p =
        p₁ * pointsMap k H (laurentPolynomialHom k R₁) q₁ ∧
      pointsMap k H (AddMonoidAlgebra.mapAlgHom ℤ α₂) p =
        p₂ * pointsMap k H (laurentPolynomialHom k R₂) q₂ := by
  -- the values at `t = 1` as constant points
  let c₁ : Points k H R₁[X] := pointsMap k H CAlgHom (pointsMap k H (laurentAtOne k R₁) p₁)
  let c₂ : Points k H R₂[X] := pointsMap k H CAlgHom (pointsMap k H (laurentAtOne k R₂) p₂)
  let q' : Points k H R₁₂[X] := pointsMap k H (Polynomial.mapAlgHom β₁) c₁ * q *
    (pointsMap k H (Polynomial.mapAlgHom β₂) c₂)⁻¹
  have hq' : pointsMap k H (evalAt k 1) q' = 1 := by
    have e₁ : (evalAt k (1 : R₁₂)).comp ((Polynomial.mapAlgHom β₁).comp
        (CAlgHom.comp (laurentAtOne k R₁))) =
          (laurentAtOne k R₁₂).comp (AddMonoidAlgebra.mapAlgHom ℤ β₁) := AlgHom.ext fun p => by
      simp [laurentAtOne_mapAlgHom, evalAt]
    have e₂ : (evalAt k (1 : R₁₂)).comp ((Polynomial.mapAlgHom β₂).comp
        (CAlgHom.comp (laurentAtOne k R₂))) =
          (laurentAtOne k R₁₂).comp (AddMonoidAlgebra.mapAlgHom ℤ β₂) := AlgHom.ext fun p => by
      simp [laurentAtOne_mapAlgHom, evalAt]
    have e₃ : (laurentAtOne k R₁₂).comp (laurentPolynomialHom k R₁₂) = evalAt k (1 : R₁₂) :=
      AlgHom.ext fun p => laurentAtOne_laurentPolynomialHom k p
    have h₀ := congrArg (pointsMap k H (laurentAtOne k R₁₂)) hq
    rw [map_mul, pointsMap_comp_apply, pointsMap_comp_apply, pointsMap_comp_apply, e₃, ← e₁, ← e₂]
      at h₀
    simp only [q', c₁, c₂]
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one]
    exact h₀
  let τ : R₁₂[X] →ₐ[k] R₁₂[X][X] := (aeval (1 + X * (Polynomial.C X - 1))).restrictScalars k
  have hτ0 : (evalAt k (0 : R₁₂[X])).comp τ = (CAlgHom).comp (evalAt k 1) :=
    Polynomial.algHom_ext' (by ext; simp [τ, evalAt]) (by simp [τ, evalAt])
  have hτ1 : (evalAt k (1 : R₁₂[X])).comp τ = AlgHom.id k _ :=
    Polynomial.algHom_ext' (by ext; simp [τ, evalAt]) (by simp [τ, evalAt])
  obtain ⟨a, b, hab⟩ := exists_mul_eq (k := k) (H := H) (α₁ := Polynomial.mapAlgHom α₁)
    (α₂ := Polynomial.mapAlgHom α₂) (β₁ := Polynomial.mapAlgHom β₁)
    (β₂ := Polynomial.mapAlgHom β₂) (f := Polynomial.C f) (h := Polynomial.C h)
    (fun r => Polynomial.ext fun n => by simp [hs.comm]) (hs.isCoprime.map Polynomial.C)
    (by simpa using hs.denominators₁₂.polynomial) (by simpa using hs.denominators₂₁.polynomial)
    (pointsMap k H τ q') (by
      refine (congrArg (fun g => pointsMap k H g q') hτ0).trans ?_
      refine (congrArg (pointsMap k H CAlgHom) hq').trans (map_one _))
  replace hab : q' = _ := (congrArg (fun g => pointsMap k H g q') hτ1).symm.trans hab
  have key : pointsMap k H (Polynomial.mapAlgHom β₁) (c₁⁻¹ * a) =
      q * pointsMap k H (Polynomial.mapAlgHom β₂) (c₂⁻¹ * b⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, eq_mul_inv_iff_mul_eq, ← hab]
  obtain ⟨p, h₁, h₂⟩ := hs.exists_laurentPoint_eq (H := H)
    (g₁ := p₁ * pointsMap k H (laurentPolynomialHom k R₁) (c₁⁻¹ * a))
    (g₂ := p₂ * pointsMap k H (laurentPolynomialHom k R₂) (c₂⁻¹ * b⁻¹)) (by
      refine (map_mul _ p₁ _).trans (Eq.trans ?_ (map_mul _ p₂ _).symm)
      rw [pointsMap_comp_apply, pointsMap_comp_apply, mapAlgHom_laurentPolynomialHom,
        mapAlgHom_laurentPolynomialHom, ← pointsMap_comp_apply, ← pointsMap_comp_apply, key, ← hq,
        mul_assoc]
      exact congrArg _ (map_mul _ q _))
  exact ⟨p, c₁⁻¹ * a, c₂⁻¹ * b⁻¹, h₁, h₂⟩

end Patch

end HopfAlgebra.PolynomialLoop

end
