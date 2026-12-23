import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Components
import Mathlib.Algebra.DirectSum.Module

/-!
# The sum of the terms of a cochain complex of comodules

The direct sum of the terms of a cochain complex of comodules is a complex of comodules, the
cohomological degree `i` being the homological degree `-i`, and its cochain complex of pieces
is the one it came from.

## Main definitions

* `DerivedGeometry.ComoduleComplex.ofCochain K`, `DerivedGeometry.ComoduleComplex.toCochainIso K`.
-/

universe u

open CategoryTheory DirectSum
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A term in the sum of a family of comodules. -/
abbrev inSum (C : ℤ → Comod.{u, u, u} k H) (i : ℤ) :
    (C i).carrier →ₗ[k] ⨁ j, (C j).carrier :=
  DirectSum.lof k ℤ (fun j => (C j).carrier) i

/-- The coaction on a sum of comodules. -/
def sumCoact (C : ℤ → Comod.{u, u, u} k H) :
    (⨁ j, (C j).carrier) →ₗ[k] (⨁ j, (C j).carrier) ⊗[k] H :=
  DirectSum.toModule k ℤ _ fun i => (inSum C i).rTensor H ∘ₗ (C i).coact

/-- The coaction on a term of a sum. -/
theorem sumCoact_inSum (C : ℤ → Comod.{u, u, u} k H) (i : ℤ) (x : (C i).carrier) :
    sumCoact C (inSum C i x) = (inSum C i).rTensor H ((C i).coact x) :=
  DirectSum.toModule_lof (R := k) (M := fun j => (C j).carrier) i x

/-- The coaction on a sum is coassociative. -/
theorem sumCoact_coassoc (C : ℤ → Comod.{u, u, u} k H) :
    (TensorProduct.assoc k (⨁ j, (C j).carrier) H H).toLinearMap ∘ₗ
        (sumCoact C).rTensor H ∘ₗ sumCoact C =
      (Coalgebra.comul (R := k) (A := H)).lTensor (⨁ j, (C j).carrier) ∘ₗ sumCoact C := by
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
  have h₁ : ∀ z : ((C i).carrier ⊗[k] H) ⊗[k] H,
      TensorProduct.assoc k (⨁ j, (C j).carrier) H H (((inSum C i).rTensor H).rTensor H z) =
        (inSum C i).rTensor (H ⊗[k] H) (TensorProduct.assoc k (C i).carrier H H z) :=
    LinearMap.congr_fun (f := (TensorProduct.assoc k (⨁ j, (C j).carrier) H H).toLinearMap ∘ₗ
        ((inSum C i).rTensor H).rTensor H)
      (g := (inSum C i).rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k (C i).carrier H H).toLinearMap)
      (TensorProduct.ext_threefold fun _ _ _ => rfl)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [sumCoact_inSum, ← LinearMap.rTensor_comp_apply,
    show sumCoact C ∘ₗ inSum C i = (inSum C i).rTensor H ∘ₗ (C i).coact from
      LinearMap.ext (sumCoact_inSum C i),
    LinearMap.rTensor_comp_apply, h₁, (C i).coassoc_apply,
    ← LinearMap.comp_apply ((inSum C i).rTensor (H ⊗[k] H)), LinearMap.rTensor_comp_lTensor,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]

/-- The coaction on a sum is counital. -/
theorem sumCoact_counit (C : ℤ → Comod.{u, u, u} k H) :
    (Coalgebra.counit (R := k) (A := H)).lTensor (⨁ j, (C j).carrier) ∘ₗ sumCoact C =
      (TensorProduct.mk k (⨁ j, (C j).carrier) k).flip 1 := by
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [sumCoact_inSum, ← LinearMap.comp_apply (LinearMap.lTensor _ _),
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
    (C i).counit_apply]
  rfl

/-- The sum of a family of comodules. -/
abbrev sumComod (C : ℤ → Comod.{u, u, u} k H) : Comod.{u, u, u} k H where
  carrier := ⨁ j, (C j).carrier
  coact := sumCoact C
  coassoc := sumCoact_coassoc C
  counit := sumCoact_counit C

/-- The pieces of the sum, in homological degrees. -/
def sumDeg (C : ℤ → Comod.{u, u, u} k H) (n : ℤ) : Submodule k (⨁ j, (C j).carrier) :=
  LinearMap.range (inSum C (-n))

/-- The piece of degree `-i` is the term of degree `i`. -/
theorem sumDeg_neg (C : ℤ → Comod.{u, u, u} k H) (i : ℤ) :
    sumDeg C (-i) = LinearMap.range (inSum C i) :=
  congrArg (fun j => LinearMap.range (inSum C j)) (neg_neg i)

/-- The sum is the direct sum of its pieces. -/
theorem isInternal_sumDeg (C : ℤ → Comod.{u, u, u} k H) : DirectSum.IsInternal (sumDeg C) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ h₂
    let π := DirectSum.component k ℤ (fun j => (C j).carrier) (-n)
    have hle : ⨆ (j : ℤ) (_ : j ≠ n), sumDeg C j ≤ LinearMap.ker π := iSup₂_le fun j hj => by
      rintro _ ⟨y, rfl⟩
      change π (inSum C (-j) y) = 0
      simp only [π, DirectSum.component.of, dif_neg (fun h : -j = -n => hj (neg_injective h))]
    have h0 : π (inSum C (-n) x) = 0 := LinearMap.mem_ker.1 (hle h₂)
    rw [DirectSum.component.lof_self] at h0
    rw [h0, map_zero]
  · refine eq_top_iff.2 fun x _ => ?_
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i y => exact Submodule.mem_iSup_of_mem (-i) ((sumDeg_neg C i).ge ⟨y, rfl⟩)
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)

variable (K : CochainComplex (Comod.{u, u, u} k H) ℤ)

/-- The differential of the sum of the terms. -/
def sumDiff : (⨁ i, (K.X i).carrier) →ₗ[k] ⨁ i, (K.X i).carrier :=
  DirectSum.toModule k ℤ _ fun i => inSum K.X (i + 1) ∘ₗ Comod.Hom.toLinearMap (K.d i (i + 1))

/-- The differential on a term. -/
theorem sumDiff_inSum (i : ℤ) (x : (K.X i).carrier) :
    sumDiff K (inSum K.X i x) = inSum K.X (i + 1) (Comod.Hom.toLinearMap (K.d i (i + 1)) x) :=
  DirectSum.toModule_lof (R := k) (M := fun j => (K.X j).carrier) i x

/-- The sum of the terms of a cochain complex of comodules, as a complex of comodules. -/
def ofCochain : ComoduleComplex k H where
  toComod := sumComod K.X
  deg := sumDeg K.X
  isInternal := isInternal_sumDeg K.X
  coact_mem {n x} hx := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(inSum K.X (-n)).rangeRestrict.rTensor H ((K.X (-n)).coact y), ?_⟩
    refine Eq.trans ?_ (sumCoact_inSum K.X (-n) y).symm
    exact (LinearMap.rTensor_comp_apply H _ (inSum K.X (-n)).rangeRestrict _).symm
  d := Comod.ofHom (M := sumComod K.X) (N := sumComod K.X) (sumDiff K) (by
    refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
    change sumCoact K.X (sumDiff K (inSum K.X i x)) =
      (sumDiff K).rTensor H (sumCoact K.X (inSum K.X i x))
    rw [sumDiff_inSum, sumCoact_inSum, sumCoact_inSum, Comod.Hom.comm_apply,
      ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    exact congrArg (fun φ => LinearMap.rTensor H φ ((K.X i).coact x))
      (LinearMap.ext fun y => (sumDiff_inSum K i y).symm))
  d_mem {n x} hx := by
    obtain ⟨y, rfl⟩ := hx
    change sumDiff K (inSum K.X (-n) y) ∈ sumDeg K.X (n - 1)
    rw [sumDiff_inSum, show n - 1 = -(-n + 1) by omega, sumDeg_neg]
    exact LinearMap.mem_range_self _ _
  d_d := Comod.hom_ext <| DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
    change sumDiff K (sumDiff K (inSum K.X i x)) = 0
    rw [sumDiff_inSum, sumDiff_inSum, ← LinearMap.comp_apply (Comod.Hom.toLinearMap _),
      ← Comod.toLinearMap_comp, K.d_comp_d]
    exact map_zero _

/-- A term is the piece of its degree in the sum. -/
def termEquiv (i : ℤ) : (K.X i).carrier ≃ₗ[k] (ofCochain K).deg (-i) :=
  (LinearEquiv.ofInjective (inSum K.X i) (DirectSum.of_injective (β := fun j => (K.X j).carrier) i)).trans
    (LinearEquiv.ofEq _ _ (sumDeg_neg K.X i).symm)

/-- The value of the equivalence. -/
theorem termEquiv_val (i : ℤ) (x : (K.X i).carrier) : (termEquiv K i x).1 = inSum K.X i x :=
  rfl

/-- The cochain complex of pieces of the sum of a complex is the complex. -/
def toCochainIso : K ≅ (ofCochain K).toCochain :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => Comod.isoOfLinearEquiv (N := (ofCochain K).piece (-i)) (termEquiv K i)
      (LinearMap.ext fun x => by
        refine (ofCochain K).injective_rTensor_subtype _ ?_
        refine ((ofCochain K).rTensor_subtype_piece_coact _ _).trans ?_
        rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply]
        exact sumCoact_inSum K.X i x))
    fun i j hij => by
      obtain rfl : i + 1 = j := hij
      refine Comod.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      refine ((ofCochain K).toCochainVal_d i _).trans ?_
      exact sumDiff_inSum K i x

end DerivedGeometry.ComoduleComplex
