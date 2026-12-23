/-
Tests for weight spaces and differentials of representations.
-/
import Canon.ClassicalLanglands.Representation.Weight
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for weight spaces and differentials

* The character representations of a diagonalisable group: one weight, of multiplicity one, and
  the differential of the multiplicative group acts on the character `n` by `n`.
* The trivial representation, morphisms and tensor products.
* The weight decomposition, and the action of the Lie algebra of the torus on a weight space.
* The differential is the derivative at the unit, over the dual numbers.
-/

namespace WeightSpaceTests

universe u w

open scoped TensorProduct

open AddMonoidAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Characters

variable (k : Type u) [Field k] {X : Type w} [AddCommGroup X]

/-- The one-dimensional representation of `D(X)` through the character `χ`. -/
noncomputable abbrev charRep (χ : X) : FDComod k k[X] where
  carrier := k
  coact := (TensorProduct.mk k k k[X]).flip (single χ 1)
  coassoc := by
    ext
    simp
  counit := by
    ext
    simp

/-- The character representation has only its own weight. -/
theorem weightSpace_charRep_self (χ : X) :
    FDComod.weightSpace (BialgHom.id k k[X]) (charRep k χ) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [FDComod.mem_weightSpace]
  show (LinearMap.id : k[X] →ₗ[k] k[X]).lTensor k (v ⊗ₜ[k] single χ 1) = v ⊗ₜ[k] single χ 1
  simp

/-- Other characters are not weights of a character representation. -/
theorem weightSpace_charRep_of_ne {χ ψ : X} (h : χ ≠ ψ) :
    FDComod.weightSpace (BialgHom.id k k[X]) (charRep k χ) ψ = ⊥ := by
  have hd := (FDComod.iSupIndep_weightSpace (BialgHom.id k k[X]) (charRep k χ)).pairwiseDisjoint h
  rw [Function.onFun, weightSpace_charRep_self, top_disjoint] at hd
  exact hd

/-- The differential of a character sends a point derivation to its value on the character. -/
theorem differential_charRep (χ : X) (D : HopfAlgebra.PointDerivation k k[X])
    (v : (charRep k χ).carrier) :
    HopfAlgebra.PointDerivation.differential (charRep k χ) D v = HopfAlgebra.PointDerivation.toForm k _ D (single χ 1) • v := by
  rw [HopfAlgebra.PointDerivation.differential_apply]
  show TensorProduct.rid k k ((HopfAlgebra.PointDerivation.toForm k _ D).lTensor k (v ⊗ₜ[k] single χ 1)) = _
  simp

/-- The multiplicative group: an element of the Lie algebra acts on the character `n` by `n`
times its value on the standard character. -/
theorem differential_charRep_int (n : ℕ) (D : HopfAlgebra.PointDerivation k k[ℤ])
    (v : (charRep k (n : ℤ)).carrier) :
    HopfAlgebra.PointDerivation.differential (charRep k (n : ℤ)) D v =
      ((n : k) * HopfAlgebra.PointDerivation.toForm k _ D (single (1 : ℤ) 1)) • v := by
  rw [differential_charRep]
  congr 1
  induction n with
  | zero =>
    have h := HopfAlgebra.PointDerivation.toForm_mul D 1 1
    rw [mul_one, Bialgebra.counit_one, one_mul, mul_one] at h
    have h1 := left_eq_add.mp h
    rw [AddMonoidAlgebra.one_def] at h1
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul]
    exact h1
  | succ n ih =>
    have h : (single ((n : ℤ) + 1) (1 : k) : k[ℤ]) = single (n : ℤ) 1 * single 1 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [Nat.cast_succ, h]
    refine (HopfAlgebra.PointDerivation.toForm_mul D _ _).trans ?_
    simp only [counit_single, CommSemiring.counit_apply, ih (v := v)]
    push_cast
    ring

/-- Every vector of the standard character of the multiplicative group has weight one. -/
theorem weightSpace_charRep_one :
    FDComod.weightSpace (BialgHom.id ℚ ℚ[ℤ]) (charRep ℚ (1 : ℤ)) 1 = ⊤ :=
  weightSpace_charRep_self ℚ 1

/-- The Lie algebra of the multiplicative group acts on the standard character through its value
there. -/
theorem differential_charRep_one :
    ∀ (D : HopfAlgebra.PointDerivation ℚ ℚ[ℤ]) (v : (charRep ℚ (1 : ℤ)).carrier),
      HopfAlgebra.PointDerivation.differential (charRep ℚ (1 : ℤ)) D v =
        HopfAlgebra.PointDerivation.toForm ℚ _ D (single (1 : ℤ) 1) • v :=
  differential_charRep ℚ 1

end Characters

section General

variable {k : Type u} [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A] {X : Type w}
  [AddCommMonoid X] (φ : A →ₐc[k] k[X])

/-- A representation is the direct sum of its weight spaces. -/
theorem isInternal_weightSpace [DecidableEq X] (M : FDComod k A) :
    DirectSum.IsInternal (FDComod.weightSpace φ M) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (FDComod.iSupIndep_weightSpace φ M) (FDComod.iSup_weightSpace φ M)

/-- The trivial representation has weight zero. -/
theorem weightSpace_unit_zero :
    FDComod.weightSpace φ (FDComod.unitObj k A) 0 = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [FDComod.mem_weightSpace]
  show φ.toCoalgHom.toLinearMap.lTensor k (v ⊗ₜ[k] (1 : A)) = v ⊗ₜ[k] single 0 1
  simp only [LinearMap.lTensor_tmul]
  exact congrArg (v ⊗ₜ[k] ·) ((map_one φ).trans AddMonoidAlgebra.one_def)

/-- A non-zero character is not a weight of the trivial representation. -/
theorem weightSpace_unit_of_ne {χ : X} (h : χ ≠ 0) :
    FDComod.weightSpace φ (FDComod.unitObj k A) χ = ⊥ := by
  have hd := (FDComod.iSupIndep_weightSpace φ (FDComod.unitObj k A)).pairwiseDisjoint h.symm
  rw [Function.onFun, weightSpace_unit_zero, top_disjoint] at hd
  exact hd

/-- The Lie algebra kills the trivial representation. -/
theorem differential_unit (D : HopfAlgebra.PointDerivation k A) :
    HopfAlgebra.PointDerivation.differential (FDComod.unitObj k A) D = 0 :=
  AffineGroup.infinitesimalAction_unitObj _

/-- Morphisms preserve weights. -/
theorem map_weightSpace {M N : FDComod k A} (f : M ⟶ N) {χ : X} {v : M}
    (hv : v ∈ FDComod.weightSpace φ M χ) :
    FDComod.Hom.toLinearMap f v ∈ FDComod.weightSpace φ N χ := by
  rw [FDComod.mem_weightSpace] at hv ⊢
  rw [FDComod.Hom.comm_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hv, LinearMap.rTensor_tmul]

/-- Weights add in a tensor product. -/
theorem tmul_mem_weightSpace {M N : FDComod k A} {χ ψ : X} {m : M} {n : N}
    (hm : m ∈ FDComod.weightSpace φ M χ) (hn : n ∈ FDComod.weightSpace φ N ψ) :
    m ⊗ₜ[k] n ∈ FDComod.weightSpace φ (FDComod.tensorObj M N) (χ + ψ) := by
  rw [FDComod.mem_weightSpace] at hm hn ⊢
  have h := LinearMap.congr_fun (FDComod.lTensor_comp_mulTensor (k := k) (M := M.carrier)
    (N := N.carrier) (φ : A →ₐ[k] k[X])) (M.coact m ⊗ₜ[k] N.coact n)
  refine h.trans ?_
  show FDComod.mulTensor k M N k[X] ((φ.toCoalgHom.toLinearMap.lTensor M (M.coact m)) ⊗ₜ[k]
    (φ.toCoalgHom.toLinearMap.lTensor N (N.coact n))) = _
  rw [hm, hn, FDComod.mulTensor_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- The differential satisfies the Leibniz rule on tensor products. -/
theorem differential_tensorObj (M N : FDComod k A) (D : HopfAlgebra.PointDerivation k A) :
    HopfAlgebra.PointDerivation.differential (FDComod.tensorObj M N) D =
      (HopfAlgebra.PointDerivation.differential M D).rTensor N + (HopfAlgebra.PointDerivation.differential N D).lTensor M :=
  AffineGroup.infinitesimalAction_tensorObj M N _

/-- The differential is natural in the representation. -/
theorem differential_comm {M N : FDComod k A} (f : M ⟶ N) (D : HopfAlgebra.PointDerivation k A) :
    FDComod.Hom.toLinearMap f ∘ₗ HopfAlgebra.PointDerivation.differential M D =
      HopfAlgebra.PointDerivation.differential N D ∘ₗ FDComod.Hom.toLinearMap f :=
  AffineGroup.infinitesimalAction_comm f _

/-- An element of the Lie algebra coming from `D(X)` acts on a weight space by its value on the
character. -/
theorem differential_weightSpace (M : FDComod k A) (D : HopfAlgebra.PointDerivation k A)
    (δ : k[X] →ₗ[k] k) (hD : HopfAlgebra.PointDerivation.toForm k A D = δ ∘ₗ φ.toCoalgHom.toLinearMap) {χ : X} {v : M}
    (hv : v ∈ FDComod.weightSpace φ M χ) :
    HopfAlgebra.PointDerivation.differential M D v = δ (single χ 1) • v := by
  rw [FDComod.mem_weightSpace] at hv
  rw [HopfAlgebra.PointDerivation.differential_apply, hD, LinearMap.lTensor_comp, LinearMap.comp_apply, hv]
  simp

/-- The differential is the derivative at the unit: a point `1 + ε D` of the group over the dual
numbers sends `v` to `v + ε (D v)`. -/
theorem differential_dualNumber (M : FDComod k A) (D : HopfAlgebra.PointDerivation k A)
    (g : A →ₐ[k] DualNumber k)
    (hg : ∀ a, g a = TrivSqZeroExt.inl (Coalgebra.counit (R := k) a) +
      TrivSqZeroExt.inr (HopfAlgebra.PointDerivation.toForm k A D a)) (v : M) :
    g.toLinearMap.lTensor M (M.coact v) =
      v ⊗ₜ[k] 1 + HopfAlgebra.PointDerivation.differential M D v ⊗ₜ[k] DualNumber.eps := by
  have h : ∀ z : M ⊗[k] A, g.toLinearMap.lTensor M z =
      TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := A)).lTensor M z) ⊗ₜ[k] 1 +
        TensorProduct.rid k M ((HopfAlgebra.PointDerivation.toForm k A D).lTensor M z) ⊗ₜ[k]
          DualNumber.eps := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]; abel
    | tmul m a =>
      have h1 : g a = Coalgebra.counit (R := k) a • (1 : DualNumber k) +
          HopfAlgebra.PointDerivation.toForm k A D a • DualNumber.eps := by
        rw [hg]
        ext <;> simp
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, h1, TensorProduct.rid_tmul,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [h, FDComod.counit_apply, TensorProduct.rid_tmul, one_smul,
    HopfAlgebra.PointDerivation.differential_apply]

end General

end WeightSpaceTests
