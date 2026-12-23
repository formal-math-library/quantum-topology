import Canon.Lemmas.DerivedGeometry.VectRigid.Splitting
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Complexes with injective homology

A complex in an abelian category whose homology objects are injective is quasi-isomorphic to
its homology with zero differential.

## Main results

* `HomologicalComplex.toInjectiveHomology`: the map to the homology with zero differential.
* `HomologicalComplex.quasiIso_toInjectiveHomology`: it is a quasi-isomorphism.
-/

universe v u w

open CategoryTheory Category Limits

noncomputable section

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type w} {c : ComplexShape ι}
  (K : HomologicalComplex C c) [∀ i, Injective (K.homology i)]

/-- An extension to all chains of the projection from cycles to homology. -/
def homologyπExtension (i : ι) : K.X i ⟶ K.homology i :=
  Injective.factorThru (K.homologyπ i) (K.iCycles i)

@[reassoc (attr := simp)]
theorem iCycles_homologyπExtension (i : ι) :
    K.iCycles i ≫ K.homologyπExtension i = K.homologyπ i :=
  Injective.comp_factorThru _ _

/-- The map to the homology with zero differential, when the homology is injective. -/
def toInjectiveHomology : K ⟶ zeroDifferential c K.homologyObjects where
  f i := K.homologyπExtension i
  comm' i j _ := by
    change _ ≫ 0 = _
    rw [comp_zero, ← K.toCycles_i i j, assoc, iCycles_homologyπExtension,
      toCycles_comp_homologyπ]

/-- The map to the homology with zero differential is a quasi-isomorphism. -/
theorem quasiIso_toInjectiveHomology : QuasiIso K.toInjectiveHomology := by
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let Z := zeroDifferential c K.homologyObjects
  have h₁ : IsIso (Z.iCycles i) := Z.isIso_iCycles i _ rfl rfl
  have h₂ : IsIso (Z.homologyπ i) := Z.isIso_homologyπ _ i rfl rfl
  have key : homologyMap K.toInjectiveHomology i = inv (Z.iCycles i) ≫ Z.homologyπ i := by
    rw [← cancel_epi (K.homologyπ i), homologyπ_naturality, ← assoc]
    congr 1
    rw [IsIso.eq_comp_inv, cyclesMap_i]
    exact K.iCycles_homologyπExtension i
  rw [key]
  infer_instance

end HomologicalComplex
