import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.Lemmas.DerivedGeometry.Cells.PushExtension

/-!
# A cell extension as a semifree module

The total algebra of a cell extension of a connective algebra `B` is a semifree module over `B`
on the exponents of monomials, and its base change is the cobase change of the extension.

## Main definitions and results

* `DerivedGeometry.CellExtension.totalModule`: the semifree module.
* `DerivedGeometry.CellExtension.deriv_eq_extendD`: its differential is that of the algebra.
* `DerivedGeometry.CellExtension.totalModule_baseChange_differential`: base change.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B B' : CommDGAlgCat.{u} k}
  (E : CellExtension B)

attribute [local instance] CellExtension.order

/-- The exponents of the monomials of an extension. -/
abbrev Monomial : Type u := FreeExtension.Exponent E.degree

/-- The differential of a monomial, in coordinates. -/
noncomputable def monomialD (e : E.Monomial) : E.Monomial →₀ B.obj.carrier :=
  FreeExtension.deriv E.val_mem (FreeExtension.monomial B E.degree e.1 1)

/-- A coefficient of the differential of a monomial has the complementary degree. -/
theorem monomialD_mem (e j : E.Monomial) :
    E.monomialD e j ∈ B.obj.deg
      ((FreeExtension.weight E.degree e.1 : ℤ) - 1 - FreeExtension.weight E.degree j.1) :=
  FreeExtension.deriv_mem E.val_mem
    (FreeExtension.monomial_mem_deg (SetLike.one_mem_graded B.obj.deg) (zero_add _)) j

/-- The product with a coefficient is the scalar multiple. -/
theorem coeff_coeff_mul (a : B.obj.carrier) (p : FreeExtension B E.degree) (e : E.Monomial) :
    FreeExtension.coeff e (FreeExtension.monomial B E.degree 0 a * p) =
      a * FreeExtension.coeff e p := by
  induction p using FreeExtension.induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | mono f i b hb =>
    rw [FreeExtension.monomial_mul_monomial_of_mem 0 f a hb]
    simp only [FreeExtension.crossing_zero_left, FreeExtension.weight_zero, Nat.cast_zero,
      zero_mul, add_zero, Int.negOnePow_zero, Units.val_one, one_smul, zero_add]
    by_cases h : f = e.1
    · subst h
      rw [FreeExtension.coeff_monomial_self, FreeExtension.coeff_monomial_self]
    · rw [FreeExtension.coeff_monomial_of_ne h, FreeExtension.coeff_monomial_of_ne h, mul_zero]

/-- The differential of a term. -/
theorem deriv_monomial (e : E.Monomial) (a : B.obj.carrier) :
    (FreeExtension.deriv E.val_mem (FreeExtension.monomial B E.degree e.1 a) :
        E.Monomial →₀ B.obj.carrier) =
      Finsupp.single e (B.obj.d a) + Twist.twist B.obj a • E.monomialD e := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero =>
    simp
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, Finsupp.single_add, map_add, add_smul]
    exact (congrArg₂ (· + ·) ha hb).trans (by abel)
  | @homogeneous i a =>
    refine Finsupp.ext fun j => ?_
    rw [Twist.twist_apply a.2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h := FreeExtension.deriv_mul E.val_mem (FreeExtension.monomial B E.degree e.1 1)
      (FreeExtension.monomial_mem_deg (N := i) a.2 (by simp : i + FreeExtension.weight E.degree 0 = i))
    rw [← FreeExtension.monomial_eq_mul, FreeExtension.deriv_coeff,
      ← FreeExtension.monomial_eq_mul] at h
    refine (congrArg (FreeExtension.coeff j) h).trans ?_
    rw [map_add, map_zsmul, coeff_coeff_mul, smul_mul_assoc, FreeExtension.monomial_coe]
    rfl

variable (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0)

/-- The differential of the algebra is that of the module. -/
theorem deriv_eq_extendD (p : E.Monomial →₀ B.obj.carrier) :
    (FreeExtension.deriv E.val_mem p : E.Monomial →₀ B.obj.carrier) =
      SemifreeModule.extendD B.obj E.monomialD p := by
  induction p using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact map_zero (FreeExtension.deriv E.val_mem)
  | add p q hp hq =>
    rw [map_add, ← hp, ← hq]
    exact map_add (FreeExtension.deriv E.val_mem) p q
  | single e a =>
    rw [SemifreeModule.extendD_single]
    exact (congrArg (FreeExtension.deriv E.val_mem) (FreeExtension.monomial_coe e a).symm).trans
      (E.deriv_monomial e a)

/-- The extension as a semifree module over `B`, on the monomials. -/
noncomputable def totalModule : SemifreeModule B.obj where
  basis := E.Monomial
  degree e := (FreeExtension.weight E.degree e.1 : ℤ)
  rank e := FreeExtension.weight E.degree e.1
  differential := E.monomialD
  differential_mem := E.monomialD_mem
  rank_lt e j h := by
    by_contra hle
    refine h (hB ((FreeExtension.weight E.degree e.1 : ℤ) - 1 - FreeExtension.weight E.degree j.1)
      (by omega) _ (E.monomialD_mem e j))
  differential_sq e :=
    (E.deriv_eq_extendD _).symm.trans
      (FreeExtension.deriv_deriv E.val_mem E.d_val (FreeExtension.monomial B E.degree e.1 1))

/-- The map of extensions applies `φ` to the coordinates. -/
theorem coeff_pushHom (φ : B ⟶ B') (p : FreeExtension B E.degree) (e : E.Monomial) :
    FreeExtension.coeff e (E.pushCoeff φ p) = φ.hom.toAlgHom (FreeExtension.coeff e p) := by
  induction p using FreeExtension.induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mono f i b _ =>
    rw [pushCoeff_monomial]
    by_cases h : f = e.1
    · subst h
      rw [FreeExtension.coeff_monomial_self, FreeExtension.coeff_monomial_self]
    · rw [FreeExtension.coeff_monomial_of_ne h, FreeExtension.coeff_monomial_of_ne h, map_zero]

/-- The base change of the module has the differential of the cobase change. -/
theorem totalModule_baseChange_differential (φ : B ⟶ B') :
    ((E.totalModule hB).baseChange φ.hom).differential = (E.push φ).monomialD := by
  funext e
  refine Finsupp.ext fun j => ?_
  have h := (E.pushHom φ).hom.map_d (FreeExtension.monomial B E.degree e.1 1)
  change E.pushCoeff φ _ = FreeExtension.deriv _ (E.pushCoeff φ _) at h
  rw [pushCoeff_monomial, map_one φ.hom.toAlgHom] at h
  exact (E.coeff_pushHom φ _ j).symm.trans (congrArg (FreeExtension.coeff j) h)

end DerivedGeometry.CellExtension
