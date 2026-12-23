/-
Ranks of the terms of complexes of finite-dimensional rational vector spaces, and the module of
integer sequences over the Laurent polynomials.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.VectorSpaces
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Graded ranks of complexes of finite-dimensional rational vector spaces

The cochain complexes of finite-dimensional rational vector spaces form an additive category with
the shifts `K ↦ K⟦s⟧`, `(K⟦s⟧)ⁱ = Kⁱ⁺ˢ`.  The dimensions of the terms of a complex are invariant
under isomorphism, additive on biproducts, and translated by the shifts.

The sequences of integers `ℤ → ℤ` are a module over the Laurent polynomials `ℤ[T;T⁻¹]`, the
variable `T` acting by the translation `a ↦ (i ↦ a (i + 1))`; the sequence of dimensions of the
terms of a complex takes the shifts to this action.
-/

namespace CategoryTheory.GradedRank

open Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Complexes of finite-dimensional rational vector spaces have binary biproducts. -/
instance hasBinaryBiproducts_cochainComplex :
    HasBinaryBiproducts (CochainComplex (FGModuleCat.{0} ℚ) ℤ) :=
  ⟨fun _ _ => inferInstance⟩

/-- Isomorphic complexes have terms of the same dimension. -/
theorem finrank_X_eq_of_iso {K L : CochainComplex (FGModuleCat.{0} ℚ) ℤ} (e : K ≅ L) (i : ℤ) :
    Module.finrank ℚ (K.X i) = Module.finrank ℚ (L.X i) :=
  KrullSchmidt.finrank_eq_of_iso ((HomologicalComplex.eval _ _ i).mapIso e)

/-- The dimension of a term of a biproduct of complexes is the sum of the dimensions. -/
theorem finrank_X_biprod (K L : CochainComplex (FGModuleCat.{0} ℚ) ℤ) (i : ℤ) :
    Module.finrank ℚ ((K ⊞ L).X i) = Module.finrank ℚ (K.X i) + Module.finrank ℚ (L.X i) := by
  rw [KrullSchmidt.finrank_eq_of_iso (HomologicalComplex.biprodXIso K L i),
    KrullSchmidt.finrank_biprod]

/-- The dimensions of the terms of a complex isomorphic to a biproduct. -/
theorem finrank_X_eq_add_of_iso {K K₁ K₂ : CochainComplex (FGModuleCat.{0} ℚ) ℤ}
    (e : K ≅ K₁ ⊞ K₂) (i : ℤ) :
    Module.finrank ℚ (K.X i) = Module.finrank ℚ (K₁.X i) + Module.finrank ℚ (K₂.X i) := by
  rw [finrank_X_eq_of_iso e, finrank_X_biprod]

/-- The terms of a shifted complex. -/
theorem finrank_X_shift (K : CochainComplex (FGModuleCat.{0} ℚ) ℤ) (s i : ℤ) :
    Module.finrank ℚ ((K⟦s⟧).X i) = Module.finrank ℚ (K.X (i + s)) :=
  rfl

/-- The dimensions of the terms of the complex with the line `ℚ` in degree `0` and zero
elsewhere. -/
theorem finrank_X_single (i : ℤ) :
    Module.finrank ℚ
        (((HomologicalComplex.single (FGModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
          (FGModuleCat.of ℚ ℚ)).X i) = if i = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [KrullSchmidt.finrank_eq_of_iso (HomologicalComplex.singleObjXSelf _ 0 _)]
    exact Module.finrank_self ℚ
  · exact (KrullSchmidt.isZero_iff_finrank_eq_zero _).1
      (HomologicalComplex.isZero_single_obj_X _ 0 _ i h)

end CategoryTheory.GradedRank

namespace LaurentPolynomial

open LaurentPolynomial

/-- The sequences of integers indexed by `ℤ`, as a module over the Laurent polynomials: `T s`
acts by the translation `a ↦ (i ↦ a (i + s))`. -/
def IntSeq : Type := ℤ → ℤ

namespace IntSeq

/-- Integer sequences form an additive commutative group under termwise addition. -/
instance : AddCommGroup IntSeq := inferInstanceAs (AddCommGroup (ℤ → ℤ))

/-- An integer sequence is applied to an index as a function `ℤ → ℤ`. -/
instance : CoeFun IntSeq fun _ => ℤ → ℤ := ⟨fun a => a⟩

/-- Two integer sequences with the same terms are equal. -/
@[ext]
theorem ext {a b : IntSeq} (h : ∀ i, a i = b i) : a = b :=
  funext h

/-- The terms of a sum of integer sequences are the sums of the terms. -/
@[simp]
theorem add_apply (a b : IntSeq) (i : ℤ) : (a + b) i = a i + b i :=
  rfl

/-- Every term of the zero sequence is `0`. -/
@[simp]
theorem zero_apply (i : ℤ) : (0 : IntSeq) i = 0 :=
  rfl

/-- The translations of sequences, as an action of the group `ℤ`. -/
def translate : Multiplicative ℤ →* Module.End ℤ (ℤ → ℤ) where
  toFun s := LinearMap.funLeft ℤ ℤ (· + s.toAdd)
  map_one' := by ext a i; simp
  map_mul' s t := by
    ext a i
    simp only [LinearMap.funLeft_apply, Module.End.mul_apply, toAdd_mul]
    congr 1
    omega

/-- The integer sequences are a module over the Laurent polynomials, a monomial `T s` acting by the
translation `a ↦ (i ↦ a (i + s))`. -/
noncomputable instance : Module ℤ[T;T⁻¹] IntSeq :=
  Module.compHom (ℤ → ℤ) (AddMonoidAlgebra.lift ℤ (Module.End ℤ (ℤ → ℤ)) ℤ translate).toRingHom

/-- The monomial `T s` acts on an integer sequence `a` by the translation `i ↦ a (i + s)`. -/
theorem T_smul_apply (s : ℤ) (a : IntSeq) (i : ℤ) : ((T s : ℤ[T;T⁻¹]) • a) i = a (i + s) := by
  change (AddMonoidAlgebra.lift ℤ (Module.End ℤ (ℤ → ℤ)) ℤ translate (T s)) a i = a (i + s)
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The term of `p • a` at `i` is the sum, over the exponents `s` of `p`, of the coefficient of `p`
at `s` times `a (i + s)`. -/
theorem smul_apply (p : ℤ[T;T⁻¹]) (a : IntSeq) (i : ℤ) :
    (p • a) i = p.coeff.sum fun s c => c * a (i + s) := by
  have h : ∀ b : ℤ → ℤ, (AddMonoidAlgebra.lift ℤ (Module.End ℤ (ℤ → ℤ)) ℤ translate p) b i =
      p.coeff.sum fun s c => c * b (i + s) := by
    intro b
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  exact h a

/-- The multiples of the sequence with the single nonzero term `1` in degree `0`: the coefficient
of `T s` appears in degree `-s`. -/
theorem smul_apply_of_delta (p : ℤ[T;T⁻¹]) (a : IntSeq) (ha : ∀ j, a j = if j = 0 then 1 else 0)
    (i : ℤ) : (p • a) i = p.coeff (-i) := by
  rw [smul_apply, Finsupp.sum, Finset.sum_eq_single (-i)]
  · rw [ha, if_pos (by omega), mul_one]
  · intro s _ hs
    rw [ha, if_neg (by omega), mul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_mul]

end IntSeq

end LaurentPolynomial
