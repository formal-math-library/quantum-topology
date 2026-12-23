import Canon.AlgebraicGeometry.Group.Action.Hyperbolic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The line with the dilation action

For the action `t · z = t z` of `𝔾ₘ` on the line, the attractor is the whole line, and the repeller
and the fixed points are the origin.
-/

open AlgebraicGeometry CategoryTheory LaurentPolynomial

noncomputable section

namespace ComplementaryLemmas.Dilation

universe u

variable {k : Type u} [CommRing k]

variable (k) in
/-- The line `R ↦ R`. -/
abbrev line : CommAlgCat.{u} k ⥤ Type u := forget (CommAlgCat.{u} k)

variable (k) in
/-- The dilation `t · z = t z`. -/
def dilation : GmAction (line k) where
  smul {R} t z := (t : R) * (z : R)
  one_smul {R} z := one_mul (z : R)
  mul_smul {R} s t z := mul_assoc (s : R) t z
  map_smul f _ _ := map_mul f.hom _ _

variable {R : CommAlgCat.{u} k}

/-- The Laurent polynomials over `R`. -/
abbrev laurent (R : CommAlgCat.{u} k) : CommAlgCat.{u} k := .of k (LaurentPolynomial R)

/-- The constants `R → R[T, 1/T]`. -/
abbrev laurentC (R : CommAlgCat.{u} k) : R ⟶ laurent R :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (LaurentPolynomial R))

/-- The unit `T`. -/
def laurentT (R : CommAlgCat.{u} k) : (laurent R)ˣ where
  val := (T 1 : LaurentPolynomial R)
  inv := (T (-1) : LaurentPolynomial R)
  val_inv := (T_add (R := R) 1 (-1)).symm
  inv_val := (T_add (R := R) (-1) 1).symm

theorem eq_zero_of_mul_T {r : R} {n m : ℤ} (h : n ≠ m) (e : C r * T n = C r * T m) : r = 0 := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T] at e
  have := congrArg (fun p => p.coeff n) e
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true, if_neg h.symm] at this
  exact this

theorem coe_laurentT_zpow (n : ℤ) :
    ((laurentT R ^ n : (laurent R)ˣ) : laurent R) = (T n : LaurentPolynomial R) := by
  have h : laurentT R ^ n = ⟨(T n : LaurentPolynomial R), (T (-n) : LaurentPolynomial R),
      (T_add (R := R) n (-n)).symm.trans (by simp),
      (T_add (R := R) (-n) n).symm.trans (by simp)⟩ := by
    induction n with
    | zero => exact Units.ext (by simp)
    | succ n hn => rw [zpow_add_one, hn]; exact Units.ext (T_add (R := R) _ _).symm
    | pred n hn => rw [zpow_sub_one, hn]; exact Units.ext (T_sub (R := R) _ _).symm
  rw [h]

/-- The polynomial of a map from the line with weight `n` to the line. -/
def poly {n : ℤ} (p : ((dilation k).weightedAttractor n).toFunctor.obj R) : Polynomial R := p.1

/-- The polynomials `p` with `p(t^n X) = t p(X)` for all units `t`: the coefficient of `X^m` is zero
unless `m n = 1`. -/
theorem coeff_eq_zero {n : ℤ} (p : ((dilation k).weightedAttractor n).toFunctor.obj R) {m : ℕ}
    (h : m * n ≠ 1) : (poly p).coeff m = 0 := by
  have e : ((poly p).map C).comp (Polynomial.C (T n) * Polynomial.X) =
      Polynomial.C (T 1) * (poly p).map C := by
    rw [← coe_laurentT_zpow]
    exact p.2 (laurent R) (laurentC R) (laurentT R)
  have e' := congrArg (fun q => Polynomial.coeff q m) e
  simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map, T_pow,
    T_mul] at e'
  exact eq_zero_of_mul_T h e'

/-- The points of the attractor are the maps `X ↦ c X`. -/
theorem poly_attractor (p : (dilation k).attractor.toFunctor.obj R) :
    poly p = Polynomial.C ((poly p).coeff 1) * Polynomial.X := by
  refine Polynomial.ext fun m => ?_
  rw [Polynomial.coeff_C_mul_X]
  split_ifs with h
  · rw [h]
  · exact coeff_eq_zero p (by simpa using h)

/-- The repeller is the origin. -/
theorem poly_repeller (p : (dilation k).repeller.toFunctor.obj R) : poly p = 0 :=
  Polynomial.ext fun m => (coeff_eq_zero p (by lia)).trans (Polynomial.coeff_zero m).symm

/-- The fixed points are the origin. -/
theorem fixedPoints_eq_zero (z : R) (hz : z ∈ (dilation k).fixedPoints.obj R) : z = 0 := by
  have e : T 1 * C z = C z := hz (laurent R) (laurentC R) (laurentT R)
  refine eq_zero_of_mul_T (n := 1) (m := 0) one_ne_zero ?_
  rw [← T_mul, e, T_zero, mul_one]

/-- Every point of the line is attracted by the origin, in one way. -/
theorem bijective_attractorToSpace :
    Function.Bijective (((dilation k).attractorToSpace 1).app R) := by
  have key (p : (dilation k).attractor.toFunctor.obj R) :
      ((dilation k).attractorToSpace 1).app R p = (poly p).coeff 1 := by
    change Polynomial.aeval (1 : R) (poly p) = _
    rw [poly_attractor p]
    simp
  refine ⟨fun p q h => Subtype.ext ?_, fun c => ⟨⟨(Polynomial.C c * Polynomial.X : Polynomial R),
    fun R' φ t => ?_⟩, ?_⟩⟩
  · rw [key, key] at h
    exact (poly_attractor p).trans ((congrArg (fun c => Polynomial.C c * Polynomial.X) h).trans
      (poly_attractor q).symm)
  · change Polynomial.aeval (Polynomial.C ((t ^ (1 : ℤ) : R'ˣ) : R') * Polynomial.X)
      (Polynomial.map (φ.hom : R →+* R') (Polynomial.C c * Polynomial.X)) = Polynomial.C (t : R') *
        Polynomial.map (φ.hom : R →+* R') (Polynomial.C c * Polynomial.X)
    simp [mul_left_comm]
  · change Polynomial.aeval (1 : R) (Polynomial.C (c : R) * Polynomial.X) = c
    simp

end ComplementaryLemmas.Dilation
