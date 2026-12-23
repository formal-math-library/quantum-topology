/-
Finite-dimensional graded modules over the blocks of the tensor product algebras.
-/
import Canon.Bridge.Proofs.GradedModule.Transport
import Canon.Bridge.Proofs.Stendhal.AddStrand
import Canon.KLR.TensorProductAction
import Canon.Lemmas.GradedModule.InduceFinite
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Normalisation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional

/-!
# Finite-dimensional graded modules over the blocks of `T^λ` in the two parts of the library

The isomorphism of the tensor product algebras gives an equivalence of their categories of
finite-dimensional graded modules. It commutes with the shifts of the grading, carries the
restriction along a black strand added at the right to the restriction of this library, and any
left adjoint of that restriction to induction.

## Main definitions

* `KLR.TensorProductAlgebra.blockEquivalence`: the equivalence of the categories of modules.
* `KLR.TensorProductAlgebra.blockShiftIso`, `KLR.TensorProductAlgebra.blockRestrictionIso`,
  `KLR.TensorProductAlgebra.blockInductionIso`: shifts, restriction and induction.
-/

noncomputable section

universe u v

open CategoryTheory

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

/-- The isomorphism of a block keeps and reflects the degrees. -/
theorem otherEquiv_mem_iff (n : ℤ) (a : TensorProductAlgebra Q lam ν) :
    otherEquiv hQ.out lam hν a ∈
        Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ n ↔
      a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n := by
  refine ⟨fun h => ?_, fun h => otherEquiv_mem_degreePiece hQ.out hν h⟩
  simpa using otherEquiv_symm_mem_grading hQ.out hν h

/-- The finite-dimensional graded modules over a block in the two parts of the library are the same. -/
def blockEquivalence :
    (GradedModuleCatB.isFiniteDimensional k
        (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)).FullSubcategory ≌
      (Canon.GradedLeftModule.finiteDimensional.{max u v}
        (Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ)).FullSubcategory :=
  GradedModuleCatB.finiteOtherEquivalence (otherEquiv hQ.out lam hν)
    (otherEquiv_mem_iff Q lam hν)

/-- The equivalence of the modules is additive. -/
instance blockEquivalence_additive : (blockEquivalence (C := C) Q lam hν).functor.Additive where
  map_add := rfl

/-- The equivalence of the modules is linear. -/
instance blockEquivalence_linear :
    Functor.Linear k (blockEquivalence (C := C) Q lam hν).functor where
  map_smul _ _ := rfl

/-- The inverse equivalence of the modules is additive. -/
instance blockEquivalence_inverse_additive :
    (blockEquivalence (C := C) Q lam hν).inverse.Additive :=
  inferInstance

include hQ in
/-- A block of the tensor product algebra has finite dimension. -/
theorem finite_block : Module.Finite k (TensorProductAlgebra Q lam ν) := by
  classical
  exact
  Module.Finite.equiv
    (otherEquiv hQ.out lam (Multiset.toFinsupp_toMultiset ν)).symm.toLinearEquiv

/-- The equivalence commutes with the shifts of the grading. -/
def blockShiftIso (a : ℤ) :
    (blockEquivalence (C := C) Q lam hν).functor ⋙
        Canon.GradedLeftModule.finiteShiftFunctor a ⋙ (blockEquivalence (C := C) Q lam hν).inverse ⋙
          (GradedModuleCatB.isFiniteDimensional k
            (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)).ι ≅
      (GradedModuleCatB.isFiniteDimensional k
          (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)).ι ⋙
        CategoryTheory.shiftFunctor
          (GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) a :=
  GradedModuleCatB.finiteOtherShiftIso (otherEquiv hQ.out lam hν) (otherEquiv_mem_iff Q lam hν) a

section Strand

variable (i : I)

/-- The addition of a strand as a homomorphism of rings without unit. -/
abbrev addRight : TensorProductAlgebra Q lam ν →ₙ+* TensorProductAlgebra Q lam (ν + {i}) :=
  addStrand Q lam ν i

omit hQ in
/-- The addition of a strand is linear over the ground field. -/
theorem addRight_smul (r : k) (a : TensorProductAlgebra Q lam ν) :
    addRight Q lam i (r • a) = r • addRight Q lam i a :=
  map_smul (addStrand Q lam ν i) r a

include hν in
/-- The two additions of a strand correspond. -/
theorem otherEquiv_addStrand_symm (a : TensorProductAlgebra Q lam ν) :
    Canon.TensorProductAlgebra.addStrand μ hQ.out.toOther lam i (otherEquiv hQ.out lam hν a) =
      otherEquiv hQ.out lam (StendhalTriple.toMultiset_add_single hν i) (addRight Q lam i a) :=
  (otherEquiv_addStrand hQ.out hν i (StendhalTriple.toMultiset_add_single hν i) a).symm

include hν in
/-- The shift in the restriction functor of this library, read in the other one. -/
theorem restriction_shift :
    -(∑ m, (C.d i : ℤ) * (lam m i : ℤ) - (ν.map fun j => C.pairing i j).sum - (C.d i : ℤ)) =
      (C.d i : ℤ) * (1 - Canon.Stendhal.Components.loopIndex C.toOther lam μ i) := by
  classical
  have h : (ν.map fun j => C.pairing i j).sum =
      (C.d i : ℤ) * μ.sum fun b n => (n : ℤ) * C.cartan i b := by
    rw [← hν, Finset.sum_multiset_map_count, Finsupp.toFinset_toMultiset, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finsupp.count_toMultiset, nsmul_eq_mul, QuantumGroup.CartanDatum.pairing]
    ring
  rw [Canon.Stendhal.Components.loopIndex, h, ← Finset.mul_sum]
  simp only [QuantumGroup.CartanDatum.toOther_a]
  ring

/-- Restriction with the shift of the other part of the library is the restriction functor of this one. -/
def blockRestrictionIso :
    (blockEquivalence (C := C) Q lam (StendhalTriple.toMultiset_add_single hν i)).functor ⋙
        (Canon.TensorProductAlgebra.restrictAt hQ.out.toOther lam μ i ⋙
          Canon.GradedLeftModule.finiteShiftFunctor
            ((C.d i : ℤ) * (1 - Canon.Stendhal.Components.loopIndex C.toOther lam μ i))) ⋙
        (blockEquivalence (C := C) Q lam hν).inverse ⋙
          (GradedModuleCatB.isFiniteDimensional k
            (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)).ι ≅
      (GradedModuleCatB.isFiniteDimensional k
          (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i}))).ι ⋙
        restriction C.pairing (fun i => (C.d i : ℤ)) Q lam ν i :=
  GradedModuleCatB.finiteOtherRestrictShiftIso (otherEquiv hQ.out lam hν)
    (otherEquiv_mem_iff Q lam hν)
    (otherEquiv hQ.out lam (StendhalTriple.toMultiset_add_single hν i))
    (otherEquiv_mem_iff Q lam (StendhalTriple.toMultiset_add_single hν i))
    (addRight Q lam i) (fun _ _ ha => addStrand_mem_grading Q lam i C.pairing _ ha)
    (addRight_smul Q lam i) (Canon.TensorProductAlgebra.addStrand μ hQ.out.toOther lam i)
    (fun _ _ h => Canon.TensorProductAlgebra.addStrand_mem_degreePiece μ hQ.out.toOther lam i h)
    (otherEquiv_addStrand_symm Q lam hν i) (restriction_shift (C := C) lam hν i)

/-- Any left adjoint of the restriction of the other part of the library is induction. -/
def blockInductionIso
    {L : (Canon.GradedLeftModule.finiteDimensional.{max u v}
        (Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam μ)).FullSubcategory ⥤
      (Canon.GradedLeftModule.finiteDimensional.{max u v}
        (Canon.TensorProductAlgebra.degreePiece hQ.out.toOther lam
          (μ + Finsupp.single i 1))).FullSubcategory}
    (adj : L ⊣ Canon.TensorProductAlgebra.restrictAt hQ.out.toOther lam μ i) :
    (blockEquivalence (C := C) Q lam hν).functor ⋙ L ⋙
        (blockEquivalence (C := C) Q lam (StendhalTriple.toMultiset_add_single hν i)).inverse ⋙
          (GradedModuleCatB.isFiniteDimensional k
            (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i}))).ι ≅
      (GradedModuleCatB.isFiniteDimensional k
          (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)).ι ⋙
        induction C.pairing (fun i => (C.d i : ℤ)) Q lam ν i :=
  GradedModuleCatB.finiteOtherInduceIso (otherEquiv hQ.out lam hν)
    (otherEquiv_mem_iff Q lam hν)
    (otherEquiv hQ.out lam (StendhalTriple.toMultiset_add_single hν i))
    (otherEquiv_mem_iff Q lam (StendhalTriple.toMultiset_add_single hν i))
    (addRight Q lam i) (fun _ _ ha => addStrand_mem_grading Q lam i C.pairing _ ha)
    (addRight_smul Q lam i) (Canon.TensorProductAlgebra.addStrand μ hQ.out.toOther lam i)
    (fun _ _ h => Canon.TensorProductAlgebra.addStrand_mem_degreePiece μ hQ.out.toOther lam i h)
    (otherEquiv_addStrand_symm Q lam hν i) (finite_block (C := C) Q lam) adj

end Strand

end TensorProductAlgebra

end KLR
