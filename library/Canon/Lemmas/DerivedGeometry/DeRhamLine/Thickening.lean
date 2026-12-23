import Canon.Lemmas.DerivedGeometry.DeRhamLine.Transport
import Mathlib.RingTheory.AdjoinRoot

/-!
# Thickenings of a point of the line

For a `k[X]`-algebra `A` with point `a`, the thickening `A[e]/e^m` carries the point `a + e`.
The inclusion of `A` moves the point by the nilpotent `e`, the map from `k[X]` does not move it,
and the system over `m` is a pro-coproduct of the two: a map out of `A` and a point nearby factor
through `A[e]/e^m` for large `m`, uniquely.
-/

noncomputable section

open Polynomial

namespace DerivedGeometry.DeRhamLine

universe u v w

/-- The algebra `A[e]/e^m`, with point `a + e`. -/
def Thickening (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k[X] A] (m : ℕ) :
    Type v :=
  AdjoinRoot ((X : A[X]) ^ m)

namespace Thickening

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k[X] A] {m : ℕ}

instance : CommRing (Thickening k A m) := inferInstanceAs (CommRing (AdjoinRoot _))

variable (k A m) in
/-- The generator `e`. -/
def eps : Thickening k A m := AdjoinRoot.root ((X : A[X]) ^ m)

variable (k A m) in
/-- The inclusion of `A` as a ring map. -/
def incl : A →+* Thickening k A m := AdjoinRoot.of ((X : A[X]) ^ m)

/-- `e ^ m = 0`. -/
theorem eps_pow : eps k A m ^ m = 0 := by
  change AdjoinRoot.root ((X : A[X]) ^ m) ^ m = 0
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

instance : Algebra A (Thickening k A m) := inferInstanceAs (Algebra A (AdjoinRoot _))

instance [Algebra ℚ A] : Algebra ℚ (Thickening k A m) :=
  ((incl k A m).comp (algebraMap ℚ A)).toAlgebra

variable [Algebra k A]

instance : Algebra k (Thickening k A m) := ((incl k A m).comp (algebraMap k A)).toAlgebra

instance : IsScalarTower k A (Thickening k A m) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : Algebra k[X] (Thickening k A m) :=
  (aeval (algebraMap A (Thickening k A m) (coord k A) + eps k A m)).toRingHom.toAlgebra

instance : IsScalarTower k k[X] (Thickening k A m) :=
  IsScalarTower.of_algebraMap_eq fun c =>
    ((aeval (algebraMap A (Thickening k A m) (coord k A) + eps k A m)).commutes c).symm

/-- The point of the thickening is `a + e`. -/
theorem coord_eq : coord k (Thickening k A m) =
    algebraMap A (Thickening k A m) (coord k A) + eps k A m := by
  change aeval _ X = _
  rw [aeval_X]

variable (k A m) in
/-- The inclusion of `A` over `k`. -/
def inclAlgHom : A →ₐ[k] Thickening k A m := IsScalarTower.toAlgHom k A (Thickening k A m)

/-- The inclusion moves the point by `-e`. -/
theorem inclAlgHom_coord_sub :
    inclAlgHom k A m (coord k A) - coord k (Thickening k A m) = -eps k A m := by
  rw [coord_eq]
  change algebraMap A (Thickening k A m) (coord k A) - _ = _
  abel

/-- The inclusion moves the point by a nilpotent. -/
theorem isNilpotent_inclAlgHom :
    IsNilpotent (inclAlgHom k A m (coord k A) - coord k (Thickening k A m)) := by
  rw [inclAlgHom_coord_sub]
  exact (IsNilpotent.mk _ _ eps_pow).neg

/-- A map of `k`-algebras out of the thickening is determined on `A` and on the point. -/
theorem algHom_ext {B : Type w} [CommRing B] [Algebra k B] {g g' : Thickening k A m →ₐ[k] B}
    (h : ∀ a, g (algebraMap A _ a) = g' (algebraMap A _ a))
    (he : g (coord k (Thickening k A m)) = g' (coord k (Thickening k A m))) : g = g' := by
  have he' : g (eps k A m) = g' (eps k A m) := by
    rw [coord_eq, map_add, map_add, h] at he
    exact add_left_cancel he
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (map_add g _ _).trans ((congrArg₂ (· + ·) hp hq).trans (map_add g' _ _).symm)
  | monomial n a =>
    have hx : (AdjoinRoot.mk ((X : A[X]) ^ m) (monomial n a) : Thickening k A m) =
        algebraMap A (Thickening k A m) a * eps k A m ^ n :=
      (congrArg (AdjoinRoot.mk _) C_mul_X_pow_eq_monomial.symm).trans ((map_mul _ _ _).trans
        (congrArg₂ (· * ·) (AdjoinRoot.mk_C a) ((map_pow _ _ _).trans
          (congrArg (· ^ n) AdjoinRoot.mk_X))))
    exact (congrArg g hx).trans ((by rw [map_mul, map_mul, map_pow, map_pow, h, he'] :
      g (algebraMap A (Thickening k A m) a * eps k A m ^ n) =
        g' (algebraMap A (Thickening k A m) a * eps k A m ^ n)).trans (congrArg g' hx).symm)

/-- **Coproduct.** A map out of `A` and a point `b` with `(b - f a) ^ m = 0` extend uniquely to
the thickening. -/
theorem existsUnique_lift {B : Type w} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (b : B)
    (hb : (b - f (coord k A)) ^ m = 0) :
    ∃! g : Thickening k A m →ₐ[k] B,
      g.comp (inclAlgHom k A m) = f ∧ g (coord k (Thickening k A m)) = b := by
  have h0 : eval₂ f.toRingHom (b - f (coord k A)) ((X : A[X]) ^ m) = 0 := by
    rw [eval₂_X_pow, hb]
  let g : Thickening k A m →ₐ[k] B :=
    { AdjoinRoot.lift f.toRingHom (b - f (coord k A)) h0 with
      commutes' := fun c => (AdjoinRoot.lift_of h0).trans (f.commutes c) }
  have hof : ∀ a, g (algebraMap A _ a) = f a := fun a => AdjoinRoot.lift_of h0
  have heps : g (eps k A m) = b - f (coord k A) := AdjoinRoot.lift_root h0
  have hpt : g (coord k (Thickening k A m)) = b := by
    rw [coord_eq, map_add, hof, heps, add_sub_cancel]
  refine ⟨g, ⟨AlgHom.ext hof, hpt⟩, fun g' hg' => algHom_ext (fun a => ?_) (hg'.2.trans hpt.symm)⟩
  exact (AlgHom.congr_fun hg'.1 a).trans (hof a).symm

variable (k A) in
/-- The projection to a lower thickening. -/
def proj {n : ℕ} (h : n ≤ m) : Thickening k A m →ₐ[A] Thickening k A n :=
  { AdjoinRoot.lift (incl k A n) (eps k A n)
      (by rw [eval₂_X_pow]; exact pow_eq_zero_of_le h eps_pow) with
    commutes' := fun _ => AdjoinRoot.lift_of _ }

omit [Algebra k A] in
/-- The projection sends `e` to `e`. -/
theorem proj_eps {n : ℕ} (h : n ≤ m) : proj k A h (eps k A m) = eps k A n :=
  AdjoinRoot.lift_root (by rw [eval₂_X_pow]; exact pow_eq_zero_of_le h eps_pow)

variable (k A m) in
/-- The coefficient of `e^i`, a linear form on the thickening. -/
def coeff (i : ℕ) : Thickening k A m →ₗ[A] A :=
  lcoeff A i ∘ₗ (AdjoinRoot.modByMonicHom (monic_X_pow (R := A) m) :
    AdjoinRoot ((X : A[X]) ^ m) →ₗ[A] A[X])

omit [Algebra k A] in
/-- The coefficient of `e^i` in the class of a polynomial, `i < m`. -/
theorem coeff_mk {i : ℕ} (hi : i < m) (p : A[X]) :
    coeff k A m i (AdjoinRoot.mk ((X : A[X]) ^ m) p) = p.coeff i := by
  change (AdjoinRoot.modByMonicHom (monic_X_pow (R := A) m) (AdjoinRoot.mk _ p)).coeff i = _
  have h := congrArg (Polynomial.coeff · i) (modByMonic_add_div p ((X : A[X]) ^ m))
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', if_neg (not_le.2 hi), add_zero] at h
  rw [AdjoinRoot.modByMonicHom_mk]
  exact h

omit [Algebra k A] in
/-- The coefficients of the powers of `e`. -/
theorem coeff_eps_pow {i : ℕ} (hi : i < m) (j : ℕ) :
    coeff k A m i (eps k A m ^ j) = if i = j then 1 else 0 := by
  refine (congrArg (coeff k A m i) ((congrArg (· ^ j) AdjoinRoot.mk_X.symm).trans
    (map_pow (AdjoinRoot.mk ((X : A[X]) ^ m)) X j).symm)).trans ?_
  rw [coeff_mk hi, coeff_X_pow]

omit [Algebra k A] in
/-- Every element is the combination of the `e^i`, `i < m`, with its coefficients. -/
theorem sum_coeff (x : Thickening k A m) :
    ∑ i ∈ Finset.range m, algebraMap A _ (coeff k A m i x) * eps k A m ^ i = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have h : ∀ i ∈ Finset.range m,
      algebraMap A (Thickening k A m) (coeff k A m i (AdjoinRoot.mk _ p)) * eps k A m ^ i =
        AdjoinRoot.mk ((X : A[X]) ^ m) (C (p.coeff i) * X ^ i) := fun i hi => by
    rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    exact congrArg (fun t => algebraMap A (Thickening k A m) t * eps k A m ^ i)
      (coeff_mk (Finset.mem_range.1 hi) p)
  refine (Finset.sum_congr rfl h).trans ((map_sum (AdjoinRoot.mk ((X : A[X]) ^ m)) _ _).symm.trans
    (AdjoinRoot.mk_eq_mk.2 (X_pow_dvd_iff.2 fun d hd => ?_)))
  rw [coeff_sub, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hd), sub_self]

end Thickening

end DerivedGeometry.DeRhamLine

end
