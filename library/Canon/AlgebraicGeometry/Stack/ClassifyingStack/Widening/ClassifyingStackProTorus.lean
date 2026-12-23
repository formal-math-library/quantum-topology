import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality

universe u

noncomputable section

open TensorProduct

namespace WideningProbe.ProTorusBG

open AlgebraicGeometry.AffineGroupScheme

abbrev Lat : Type := Multiplicative (ℕ →₀ ℤ)

theorem not_fg_lat : ¬ Group.FG Lat := by
  rw [← AddGroup.fg_iff_mul_fg, ← Module.Finite.iff_addGroup_fg]
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne

theorem not_finiteType (k : Type u) [Field k] :
    ¬ Algebra.FiniteType k (MonoidAlgebra k Lat) := by
  rw [MonoidAlgebra.finiteType_iff_group_fg]
  exact not_fg_lat

theorem finiteType_finiteRank (k : Type u) [Field k] (n : ℕ) :
    Algebra.FiniteType k (MonoidAlgebra k (Multiplicative (Fin n →₀ ℤ))) := by
  rw [MonoidAlgebra.finiteType_iff_group_fg, ← AddGroup.fg_iff_mul_fg,
    ← Module.Finite.iff_addGroup_fg]
  infer_instance

variable (k : Type u) [Field k]

def splitCoact :
    MonoidAlgebra k Lat →ₐ[k] MonoidAlgebra k Lat ⊗[k] (k ⊗[k] MonoidAlgebra k Lat) :=
  (Algebra.TensorProduct.map (AlgHom.id k _)
    (Algebra.TensorProduct.lid k (MonoidAlgebra k Lat)).symm.toAlgHom).comp
    (Bialgebra.comulAlgHom k (MonoidAlgebra k Lat))

theorem splitCoact_single (g : Lat) :
    splitCoact k (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ ((1 : k) ⊗ₜ MonoidAlgebra.single g 1) := by
  simp [splitCoact]

def shear : Lat →* MonoidAlgebra k Lat ⊗[k] MonoidAlgebra k Lat where
  toFun g := MonoidAlgebra.single g⁻¹ 1 ⊗ₜ MonoidAlgebra.single g 1
  map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
  map_mul' a b := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_comm]

def galoisInv :
    MonoidAlgebra k Lat ⊗[k] (k ⊗[k] MonoidAlgebra k Lat) →ₐ[k]
      MonoidAlgebra k Lat ⊗[k] MonoidAlgebra k Lat :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((MonoidAlgebra.lift k _ Lat (shear k)).comp
      (Algebra.TensorProduct.lid k (MonoidAlgebra k Lat)).toAlgHom) fun _ _ => Commute.all _ _

def splitComod :
    RightComodule k (k ⊗[k] MonoidAlgebra k Lat) (MonoidAlgebra k Lat) where
  coact := (splitCoact k).toLinearMap
  coassoc := by
    ext g
    simp [splitCoact_single]
  coact_counit := by
    ext g
    simp [splitCoact_single]

theorem galoisInv_comp :
    (galoisInv k).comp (galoisMap k (MonoidAlgebra k Lat) (splitCoact k)) = AlgHom.id k _ := by
  ext g
  · simp [galoisInv, galoisMap]
  · simp [galoisInv, galoisMap, splitCoact_single, shear, ← MonoidAlgebra.one_def]

theorem comp_galoisInv :
    (galoisMap k (MonoidAlgebra k Lat) (splitCoact k)).comp (galoisInv k) = AlgHom.id k _ := by
  ext g
  · simp [galoisInv, galoisMap]
  · simp [galoisInv, galoisMap, splitCoact_single, shear, ← MonoidAlgebra.one_def]

def splitTorsor : Torsor k (MonoidAlgebra k Lat) k where
  carrier := MonoidAlgebra k Lat
  coact := splitCoact k
  comodule := splitComod k
  comodule_coact := rfl
  faithfullyFlat := inferInstance
  bijective_galoisMap := Function.bijective_iff_has_inverse.2
    ⟨galoisInv k, fun x => congrArg (· x) (galoisInv_comp k),
      fun x => congrArg (· x) (comp_galoisInv k)⟩

def splitPoint : (classifyingStack k (MonoidAlgebra k Lat)).obj ⟨CommAlgCat.of k k⟩ :=
  splitTorsor k

theorem e₀_ne_one : Multiplicative.ofAdd (Finsupp.single 0 1 : ℕ →₀ ℤ) ≠ 1 := by
  intro h
  have h0 := congrArg (fun x : Lat => Multiplicative.toAdd x 0) h
  simp at h0

theorem splitTorsor_coact : (splitTorsor k).coact = splitCoact k := rfl

theorem splitCoact_ne :
    splitCoact k (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1) ≠
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1 ⊗ₜ[k]
        (1 : k ⊗[k] MonoidAlgebra k Lat) := by
  intro h
  rw [splitCoact_single] at h
  have h2 := congrArg (Algebra.TensorProduct.lift
    ((Algebra.ofId k (MonoidAlgebra k Lat)).comp (Bialgebra.counitAlgHom k (MonoidAlgebra k Lat)))
    (Algebra.TensorProduct.lid k (MonoidAlgebra k Lat)).toAlgHom fun _ _ => Commute.all _ _) h
  simp [MonoidAlgebra.one_def] at h2
  exact e₀_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h2)

theorem witness :
    Nonempty ((classifyingStack k (MonoidAlgebra k Lat)).obj ⟨CommAlgCat.of k k⟩) ∧
      ¬ Algebra.FiniteType k (MonoidAlgebra k Lat) :=
  ⟨⟨splitPoint k⟩, not_finiteType k⟩

end WideningProbe.ProTorusBG
