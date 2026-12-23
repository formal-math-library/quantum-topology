import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearComplex
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The linear complex as base change of the differentials

An algebra map `χ : H₀(A) → B` makes `B`, in degree zero, a target of `A`.  The base change of the
differentials of a semifree algebra to `B` has as differential the linear part with coefficients
pushed along `χ`.

* `DerivedGeometry.FreeGenerators.pointHom`: the map `A → B`;
* `DerivedGeometry.FreeGenerators.linearDWith`: the linear complex with coefficients in a module;
* `DerivedGeometry.FreeGenerators.classZero_partialD`: partial derivatives and linear parts;
* `DerivedGeometry.FreeGenerators.discreteD_single`: the differential of the base change.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

theorem classZero_twistPow (n : ℤ) (a : A.obj.carrier) :
    G.classZero (Twist.twistPow A.obj n a) = G.classZero a := by
  induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | @homogeneous m a =>
    rw [Twist.twistPow_apply n a.2, map_zsmul]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [G.classZero_of_ne hm a.2, smul_zero]

/-- A map from `H₀(A)` to an algebra in degree zero, as a map out of `A`. -/
noncomputable def pointHom {B : Type u} [CommRing B] [Algebra k B]
    (χ : A.zeroHomology →ₐ[k] B) : A ⟶ ofAlgebra k B :=
  ObjectProperty.homMk
    { toAlgHom := χ.comp G.classZero
      map_mem := fun {n x} hx => by
        show χ (G.classZero x) ∈ degreeZeroDeg k B n
        rcases eq_or_ne n 0 with rfl | hn
        · exact mem_degreeZeroDeg_zero _
        · rw [G.classZero_of_ne hn hx, map_zero]
          exact zero_mem _
      map_d := fun x => (congrArg χ (G.classZero_d x)).trans (map_zero χ) }

variable [Algebra ℚ k]

/-- The classes of the partial derivatives are the linear part. -/
theorem classZero_partialD (r : A.obj.carrier) (j : G.Index) :
    G.classZero (G.partialD r j) = G.linearPart r j := by
  induction r using G.induction_on generalizing j with
  | hone => simp [partialD_one, linearPart_one]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen i a ha =>
    rw [partialD_gen_mul, linearPart_mul, linearPart_gen, Finsupp.add_apply, Finsupp.add_apply,
      map_add, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, ha]
    by_cases h : j = i
    · subst h
      simp [classZero_twistPow]
    · simp [Finsupp.single_eq_of_ne h]

/-- The differential of the linear complex with coefficients in a module. -/
noncomputable def linearDWith (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] :
    (G.Index →₀ N) →ₗ[A.zeroHomology] (G.Index →₀ N) :=
  Finsupp.lsum A.zeroHomology fun i =>
    (G.linearPart (A.obj.d (G.gen i))).sum fun j h => h • Finsupp.lsingle j

omit [Algebra ℚ k] in
theorem linearDWith_single (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (i : G.Index)
    (y : N) (j : G.Index) :
    G.linearDWith N (Finsupp.single i y) j = G.linearPart (A.obj.d (G.gen i)) j • y := by
  classical
  rw [linearDWith, Finsupp.lsum_single]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lsingle_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [Finsupp.single_eq_of_ne hl.symm, smul_zero])
    (fun hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_smul]), Finsupp.single_eq_same]

omit [Algebra ℚ k] in
/-- With coefficients in `H₀` it is the differential of the linear complex. -/
theorem linearDWith_self : G.linearDWith A.zeroHomology = G.linearD :=
  Finsupp.lhom_ext fun i y => Finsupp.ext fun j => by
    rw [linearDWith_single, linearD_single, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The differential of the base change of the differentials to an algebra in degree zero, on
combinations of generators. -/
noncomputable def discreteD {B : Type u} [CommRing B] [Algebra k B]
    (χ : A.zeroHomology →ₐ[k] B) : (G.Index →₀ B) →+ (G.Index →₀ B) :=
  SemifreeModule.extendD (ofAlgebra k B).obj
    (fun i => (G.partialD (A.obj.d (G.gen i))).mapRange (G.pointHom χ).hom.toAlgHom (map_zero _))

theorem toDGModule_d_eq_discreteD {B : Type u} [CommRing B] [Algebra k B]
    (χ : A.zeroHomology →ₐ[k] B) (x : G.Index →₀ B) :
    (G.differentialsModule.baseChange (G.pointHom χ).hom).toDGModule.d x = G.discreteD χ x :=
  rfl

/-- The differential of a basis element with a coefficient. -/
theorem discreteD_single {B : Type u} [CommRing B] [Algebra k B]
    (χ : A.zeroHomology →ₐ[k] B) (i : G.Index) (b : B) (j : G.Index) :
    G.discreteD χ (Finsupp.single i b) j =
        b * χ (G.linearPart (A.obj.d (G.gen i)) j) := by
  have hd : (ofAlgebra k B).obj.d b = 0 := rfl
  rw [discreteD, SemifreeModule.extendD_single, hd, Finsupp.single_zero, zero_add, Finsupp.smul_apply,
    smul_eq_mul,
    Twist.twist_apply (show b ∈ (ofAlgebra k B).obj.deg 0 from mem_degreeZeroDeg_zero b),
    Int.negOnePow_zero, Units.val_one, one_smul, ← classZero_partialD]
  rfl

theorem degSubgroup_baseChange_iff {B : Type u} [CommRing B] [Algebra k B]
    (χ : A.zeroHomology →ₐ[k] B) (n : ℤ) (x : G.Index →₀ B) :
    x ∈ (G.differentialsModule.baseChange (G.pointHom χ).hom).degSubgroup n ↔
      ∀ i, (G.degree i : ℤ) ≠ n → x i = 0 := by
  refine ⟨fun h i hi => eq_zero_of_mem_degreeZeroDeg (n := n - G.degree i) (by omega) (h i),
    fun h i => ?_⟩
  by_cases hi : (G.degree i : ℤ) = n
  · show x i ∈ degreeZeroDeg k B (n - G.degree i)
    rw [hi, sub_self]
    exact mem_degreeZeroDeg_zero _
  · show x i ∈ degreeZeroDeg k B (n - G.degree i)
    rw [h i hi]
    exact zero_mem _

end DerivedGeometry.FreeGenerators
