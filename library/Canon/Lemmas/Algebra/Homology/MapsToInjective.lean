import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Maps of complexes to an injective object in one degree

Up to homotopy the maps from a complex to an injective object, placed in one degree, are the maps
from its cohomology in that degree to the object.

## Main results

* `CochainComplex.exists_homologyMap_single_eq`: every map from the cohomology occurs.
* `CochainComplex.nonempty_homotopy_to_single`: maps that agree on cohomology are homotopic.
-/

universe v u

open CategoryTheory Limits HomologicalComplex CochainComplex.HomComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {X : CochainComplex C ℤ} {V : C} [Injective V]
  {n : ℤ}

/-- A map from the cohomology to an injective object comes from a map of complexes. -/
theorem exists_homologyMap_single_eq (l : X.homology n ⟶ V) :
    ∃ φ : X ⟶ (single C (ComplexShape.up ℤ) n).obj V,
      homologyMap φ n ≫ (singleObjHomologySelfIso (ComplexShape.up ℤ) n V).hom = l := by
  let g : X.opcycles n ⟶ V := Injective.factorThru l (X.homologyι n)
  refine ⟨mkHomToSingle (X.pOpcycles n ≫ g) fun i _ => by
    rw [d_pOpcycles_assoc, zero_comp], ?_⟩
  rw [← homologyι_singleObjOpcyclesSelfIso_inv, homologyι_naturality_assoc]
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Injective.comp_factorThru l (X.homologyι n))
  rw [← cancel_epi (X.pOpcycles n), p_opcyclesMap_assoc, pOpcycles_singleObjOpcyclesSelfIso_inv,
    mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Maps of complexes to an injective object in one degree that agree on cohomology are
homotopic. -/
theorem nonempty_homotopy_to_single {φ ψ : X ⟶ (single C (ComplexShape.up ℤ) n).obj V}
    (h : homologyMap φ n = homologyMap ψ n) : Nonempty (Homotopy φ ψ) := by
  have h₀ : cyclesMap (φ - ψ) n ≫ (singleObjCyclesSelfIso (ComplexShape.up ℤ) n V).hom = 0 := by
    rw [← homologyπ_singleObjHomologySelfIso_hom, ← homologyπ_naturality_assoc, homologyMap_sub,
      h, sub_self, zero_comp, comp_zero]
  have h₁ : X.iCycles n ≫ (φ - ψ).f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n V).hom = 0 := by
    rw [← cyclesMap_i_assoc, ← singleObjCyclesSelfIso_hom, h₀]
  have hex := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (X.iCycles n) (X.d n (n + 1)) (X.iCycles_d n (n + 1)))
    (X.cyclesIsKernel n (n + 1) (by simp))
  let z : Cochain X ((single C (ComplexShape.up ℤ) n).obj V) (-1) :=
    Cochain.toSingleMk (hex.descToInjective _ h₁) (by omega)
  have hz : δ (-1) 0 z = Cochain.ofHom (φ - ψ) := by
    refine (Cochain.δ_toSingleMk _ _ 0 n (add_zero n)).trans ?_
    rw [Int.negOnePow_zero, one_smul, hex.comp_descToInjective]
    refine (Cochain.toSingleEquiv (add_zero n)).injective ?_
    rw [Cochain.toSingleEquiv_toSingleMk]
    exact congrArg (· ≫ _) (Cochain.ofHom_v (φ - ψ) n).symm
  exact ⟨(Cochain.equivHomotopy φ ψ).symm ⟨z, by rw [hz, Cochain.ofHom_sub, sub_add_cancel]⟩⟩

end CochainComplex
