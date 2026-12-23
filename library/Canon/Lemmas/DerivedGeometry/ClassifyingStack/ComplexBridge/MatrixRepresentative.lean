import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.FiniteCohomology
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Sum
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.DualComplex

/-!
# Bounded complexes of finite-dimensional comodules have matrix data

A bounded cochain complex of finite-dimensional comodules is, up to isomorphism, the cochain
complex of pieces of a complex of matrix data.

## Main results

* `DerivedGeometry.ComoduleComplex.exists_matrixData_toCochain_iso`: a finite complex.
* `DerivedGeometry.ComoduleComplex.exists_matrixData_iso`: a bounded finite cochain complex.
-/

universe u

open CategoryTheory Limits
open scoped TensorProduct DirectSum

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A linear equivalence that keeps the pieces, the coactions and the differentials gives an
isomorphism of the cochain complexes of pieces. -/
def toCochainIsoOfEquiv {M N : ComoduleComplex k H} (φ : M.toComod.carrier ≃ₗ[k] N.toComod.carrier)
    (hdeg : ∀ n, (M.deg n).map φ.toLinearMap = N.deg n)
    (hco : ∀ x, N.toComod.coact (φ x) = φ.toLinearMap.rTensor H (M.toComod.coact x))
    (hd : ∀ x, φ (M.diff x) = N.diff (φ x)) : M.toCochain ≅ N.toCochain :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => Comod.isoOfLinearEquiv (M := M.piece (-i)) (N := N.piece (-i))
      (φ.ofSubmodules _ _ (hdeg (-i))) (LinearMap.ext fun x => by
        refine N.injective_rTensor_subtype _ ?_
        refine (N.rTensor_subtype_piece_coact _ _).trans ?_
        rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply,
          show (N.deg (-i)).subtype ∘ₗ (φ.ofSubmodules _ _ (hdeg (-i))).toLinearMap =
            φ.toLinearMap ∘ₗ (M.deg (-i)).subtype from rfl,
          LinearMap.rTensor_comp_apply, M.rTensor_subtype_piece_coact]
        exact hco x.1))
    fun i j hij => by
      obtain rfl : i + 1 = j := hij
      refine Comod.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      refine (N.toCochainVal_d i _).trans ((hd _).symm.trans ?_)
      exact congrArg φ (M.toCochainVal_d i x).symm

/-- A complex of finite total dimension has the pieces of a complex of matrix data. -/
theorem exists_matrixData_toCochain_iso (M : ComoduleComplex k H)
    [Module.Finite k M.toComod.carrier] :
    ∃ (d : ℕ) (e : Fin d → ℤ) (c : Fin d → Fin d → H) (D : Matrix (Fin d) (Fin d) k)
      (h : IsMatrixData e c D), Nonempty ((ofMatrixData h).toCochain ≅ M.toCochain) := by
  obtain ⟨d, b, e, c, D, h, hb, hc, hD⟩ := exists_isMatrixData M
  let φ : (Fin d → k) ≃ₗ[k] M.toComod.carrier := b.equivFun.symm
  have hφ : ∀ i, φ (Pi.single i 1) = b i := fun i => by
    rw [b.equivFun_symm_apply]
    simp [Pi.single_apply]
  have hle : ∀ n, (familyDegree k e n).map φ.toLinearMap ≤ M.deg n := fun n => by
    rintro _ ⟨v, hv, rfl⟩
    refine (congrArg (· ∈ M.deg n) (b.equivFun_symm_apply v)).mpr (sum_mem fun i _ => ?_)
    by_cases hi : e i = n
    · exact (M.deg n).smul_mem _ (hi ▸ hb i)
    · rw [mem_familyDegree.1 hv i hi, zero_smul]
      exact zero_mem _
  refine ⟨d, e, c, D, h, ⟨toCochainIsoOfEquiv (M := ofMatrixData h) (N := M) φ
    (fun n => le_antisymm (hle n) fun x hx => ?_) (fun v => ?_) fun v => ?_⟩⟩
  · refine ⟨fun i => if e i = n then b.equivFun x i else 0,
      mem_familyDegree.2 fun i hi => if_neg hi, ?_⟩
    refine (b.equivFun_symm_apply _).trans (Eq.trans ?_ (M.proj_of_mem hx))
    conv_rhs => rw [← b.sum_equivFun x, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Submodule.coe_smul]
    by_cases hi : e i = n
    · rw [if_pos hi, M.proj_of_mem (hi ▸ hb i)]
    · rw [if_neg hi, M.proj_of_mem_ne hi (hb i), ZeroMemClass.coe_zero, smul_zero, zero_smul]
  · refine LinearMap.congr_fun (f := M.toComod.coact ∘ₗ φ.toLinearMap)
      (g := φ.toLinearMap.rTensor H ∘ₗ FDComod.matrixCoact c)
      ((Pi.basisFun k (Fin d)).ext fun j => ?_) v
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hφ, hc,
      FDComod.matrixCoact_single, map_sum, LinearMap.rTensor_tmul]
  · refine LinearMap.congr_fun (f := φ.toLinearMap ∘ₗ D.toLin')
      (g := M.diff ∘ₗ φ.toLinearMap) ((Pi.basisFun k (Fin d)).ext fun j => ?_) v
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hφ, hD,
      toLin'_single, map_sum, map_smul]

/-- The sum of the terms of a bounded complex of finite-dimensional comodules is
finite-dimensional. -/
theorem finite_ofCochain (K : CochainComplex (Comod.{u, u, u} k H) ℤ) {a b : ℤ}
    (hzero : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hfin : ∀ i, Module.Finite k ((Comod.forget k H).obj (K.X i))) :
    Module.Finite k (ofCochain K).toComod.carrier := by
  change Module.Finite k (⨁ i, (K.X i).carrier)
  refine ⟨?_⟩
  have htop : (⊤ : Submodule k (⨁ i, (K.X i).carrier)) =
      ⨆ i ∈ Finset.Icc a b, LinearMap.range (inSum K.X i) := by
    refine (eq_top_iff.2 fun x _ => ?_).symm
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i y =>
      by_cases hi : i ∈ Finset.Icc a b
      · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨y, rfl⟩)
      · have := ModuleCat.subsingleton_of_isZero ((Comod.forget k H).map_isZero
          (hzero i (by rw [Finset.mem_Icc] at hi; omega)))
        rw [show y = 0 from Subsingleton.elim (α := (Comod.forget k H).obj (K.X i)) _ _, map_zero]
        exact zero_mem _
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
  rw [htop]
  refine Submodule.fg_biSup _ _ fun i _ => ?_
  have : Module.Finite k (K.X i).carrier := hfin i
  exact Submodule.fg_range (inSum K.X i)

/-- A bounded complex of finite-dimensional comodules has the pieces of a complex of matrix
data. -/
theorem exists_matrixData_iso (K : CochainComplex (Comod.{u, u, u} k H) ℤ) {a b : ℤ}
    (hzero : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hfin : ∀ i, Module.Finite k ((Comod.forget k H).obj (K.X i))) :
    ∃ (d : ℕ) (e : Fin d → ℤ) (c : Fin d → Fin d → H) (D : Matrix (Fin d) (Fin d) k)
      (h : IsMatrixData e c D), Nonempty ((ofMatrixData h).toCochain ≅ K) := by
  have := finite_ofCochain K hzero hfin
  obtain ⟨d, e, c, D, h, ⟨i⟩⟩ := exists_matrixData_toCochain_iso (ofCochain K)
  exact ⟨d, e, c, D, h, ⟨i ≪≫ (toCochainIso K).symm⟩⟩

end DerivedGeometry.ComoduleComplex
