import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.DerivedGeometry.Representation.Complex
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# A complex of comodules is semifree over the field

In a basis made, degree by degree, of a basis of the cycles and one of a complement, the
differential of a complex lowers the rank, zero on cycles and one on the complements.  So the
underlying complex of a complex of comodules is a semifree module over the ground algebra.

## Main results

* `DerivedGeometry.ComoduleComplex.model`: the semifree module.
* `DerivedGeometry.ComoduleComplex.toModel`: the isomorphism onto it.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  (M : ComoduleComplex k H)

/-- The cycles of one degree. -/
def cyclesIn (n : ℤ) : Submodule k (M.deg n) :=
  LinearMap.ker (M.diff ∘ₗ (M.deg n).subtype)

/-- A complement of the cycles of one degree. -/
def complementIn (n : ℤ) : Submodule k (M.deg n) :=
  (M.cyclesIn n).exists_isCompl.choose

theorem isCompl_complementIn (n : ℤ) : IsCompl (M.cyclesIn n) (M.complementIn n) :=
  (M.cyclesIn n).exists_isCompl.choose_spec

/-- The index of the adapted basis in one degree. -/
@[reducible] def IndexIn (n : ℤ) : Type u :=
  Module.Free.ChooseBasisIndex k (M.cyclesIn n) ⊕ Module.Free.ChooseBasisIndex k (M.complementIn n)

/-- The adapted basis of one degree. -/
def basisIn (n : ℤ) : Module.Basis (M.IndexIn n) k (M.deg n) :=
  ((Module.Free.chooseBasis k (M.cyclesIn n)).prod
      (Module.Free.chooseBasis k (M.complementIn n))).map
    (Submodule.prodEquivOfIsCompl _ _ (M.isCompl_complementIn n))

/-- The adapted basis. -/
def adaptedBasis : Module.Basis (Σ n, M.IndexIn n) k M.toComod.carrier :=
  M.isInternal.collectedBasis M.basisIn

theorem adaptedBasis_mem (a : Σ n, M.IndexIn n) : M.adaptedBasis a ∈ M.deg a.1 :=
  M.isInternal.collectedBasis_mem M.basisIn a

/-- The differential of an element of the adapted basis in the cycles vanishes. -/
theorem diff_adaptedBasis_inl (n : ℤ) (i : Module.Free.ChooseBasisIndex k (M.cyclesIn n)) :
    M.diff (M.adaptedBasis ⟨n, Sum.inl i⟩) = 0 := by
  have h : M.basisIn n (Sum.inl i) =
      ((Module.Free.chooseBasis k (M.cyclesIn n) i : M.cyclesIn n) : M.deg n) := by
    rw [basisIn, Module.Basis.map_apply]
    exact (Submodule.coe_prodEquivOfIsCompl' _ _ _ _).trans (by simp [Module.Basis.prod_apply])
  rw [adaptedBasis, DirectSum.IsInternal.collectedBasis_coe]
  change M.diff (M.basisIn n (Sum.inl i)).1 = 0
  rw [h]
  exact LinearMap.mem_ker.1 (Module.Free.chooseBasis k (M.cyclesIn n) i).2

/-- Only the cycle part of the adapted basis occurs in a cycle. -/
theorem repr_eq_zero_of_diff_eq_zero {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n)
    (hd : M.diff x = 0) (m : ℤ) (j : Module.Free.ChooseBasisIndex k (M.complementIn m)) :
    M.adaptedBasis.repr x ⟨m, Sum.inr j⟩ = 0 := by
  by_cases hm : n = m
  · subst hm
    rw [adaptedBasis, M.isInternal.collectedBasis_repr_of_mem M.basisIn hx, basisIn,
      Module.Basis.map_repr, LinearEquiv.trans_apply,
      show (⟨x, hx⟩ : M.deg n) = ((⟨⟨x, hx⟩, hd⟩ : M.cyclesIn n) : M.deg n) from rfl,
      Submodule.prodEquivOfIsCompl_symm_apply_left, Module.Basis.prod_repr_inr]
    simp
  · rw [adaptedBasis]
    exact M.isInternal.collectedBasis_repr_of_mem_ne M.basisIn hm hx

/-- The coordinates of a homogeneous element lie in its degree. -/
theorem repr_eq_zero_of_mem {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n)
    (a : Σ m, M.IndexIn m) (ha : n ≠ a.1) : M.adaptedBasis.repr x a = 0 :=
  M.isInternal.collectedBasis_repr_of_mem_ne M.basisIn ha hx

/-- The differential on combinations in the ground ring is the linear extension. -/
theorem extendD_groundAlgebra {ι : Type u} (δ : ι → (ι →₀ k)) (x : ι →₀ k) :
    SemifreeModule.extendD (groundAlgebra k).obj δ x = Finsupp.linearCombination k δ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    rw [SemifreeModule.extendD_single, Finsupp.linearCombination_single]
    have ht : Twist.twist (groundAlgebra k).obj c = c := by
      rw [Twist.twist_apply (n := 0) (by simp [groundDeg]), Int.negOnePow_zero]
      simp
    rw [ht]
    simp

/-- A complex of comodules as a semifree module over the ground algebra. -/
def model : SemifreeModule (groundAlgebra k).obj where
  basis := Σ n, M.IndexIn n
  degree a := a.1
  rank a := Sum.elim (fun _ => 0) (fun _ => 1) a.2
  differential a := M.adaptedBasis.repr (M.diff (M.adaptedBasis a))
  differential_mem a b := by
    by_cases h : a.1 - 1 = b.1
    · rw [← h, sub_self]
      simp [groundDeg]
    · rw [M.repr_eq_zero_of_mem (M.d_mem (M.adaptedBasis_mem a)) b h]
      exact zero_mem _
  rank_lt := by
    rintro ⟨n, i | i⟩ ⟨m, j | j⟩ h
    · exact absurd (by rw [M.diff_adaptedBasis_inl]; simp) h
    · exact absurd (by rw [M.diff_adaptedBasis_inl]; simp) h
    · exact Nat.zero_lt_one
    · exact absurd (M.repr_eq_zero_of_diff_eq_zero (M.d_mem (M.adaptedBasis_mem _))
        (M.diff_diff _) m j) h
  differential_sq a := by
    rw [extendD_groundAlgebra]
    refine (LinearMap.congr_fun (?_ : Finsupp.linearCombination k _ ∘ₗ
      M.adaptedBasis.repr.toLinearMap = M.adaptedBasis.repr.toLinearMap ∘ₗ M.diff) _).trans ?_
    · exact M.adaptedBasis.ext fun b => by simp
    · simp [M.diff_diff]

/-- The isomorphism of a complex onto its semifree model. -/
def toModel : M.toComod.carrier ≃ₗ[k] ((Σ n, M.IndexIn n) →₀ k) :=
  M.adaptedBasis.repr

/-- The isomorphism keeps degrees. -/
theorem toModel_mem {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n) :
    M.toModel x ∈ M.model.degSubgroup n := fun a => by
  by_cases h : n = a.1
  · subst h
    change _ ∈ groundDeg k (a.1 - a.1)
    simp [groundDeg]
  · change M.adaptedBasis.repr x a ∈ groundDeg k (n - a.1)
    rw [M.repr_eq_zero_of_mem hx a h]
    exact zero_mem _

/-- The inverse isomorphism keeps degrees. -/
theorem toModel_symm_mem {n : ℤ} {y : (Σ m, M.IndexIn m) →₀ k}
    (hy : y ∈ M.model.degSubgroup n) : M.toModel.symm y ∈ M.deg n := by
  change M.adaptedBasis.repr.symm y ∈ M.deg n
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases h : n = a.1
  · subst h
    exact Submodule.smul_mem _ _ (M.adaptedBasis_mem a)
  · change y a • M.adaptedBasis a ∈ M.deg n
    rw [show y a = 0 from eq_zero_of_mem_groundDeg k (n := n - a.1) (by omega) (hy a), zero_smul]
    exact zero_mem _

/-- The isomorphism commutes with the differentials. -/
theorem toModel_diff (x : M.toComod.carrier) :
    M.toModel (M.diff x) = M.model.toDGModule.d (M.toModel x) := by
  change M.adaptedBasis.repr (M.diff x) = SemifreeModule.extendD (groundAlgebra k).obj
    (fun a => M.adaptedBasis.repr (M.diff (M.adaptedBasis a))) (M.adaptedBasis.repr x)
  rw [extendD_groundAlgebra]
  refine LinearMap.congr_fun (?_ : M.adaptedBasis.repr.toLinearMap ∘ₗ M.diff =
    Finsupp.linearCombination k (fun a => M.adaptedBasis.repr (M.diff (M.adaptedBasis a))) ∘ₗ M.adaptedBasis.repr.toLinearMap) x
  exact M.adaptedBasis.ext fun b => by simp

end DerivedGeometry.ComoduleComplex
