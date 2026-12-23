import Canon.Lemmas.DerivedGeometry.DGModule.StrictModels
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalMaps

/-!
# Free modules in degree zero, base changed from different algebras

The base changes of the free modules on one set to one algebra are the same free module, whatever
the algebras they come from.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.freeCompare`: the comparison, the identity on combinations;
* `DerivedGeometry.DeRhamLine.changeTupleHom_freeCompare`: it commutes with changes of algebras.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.Koszul InfinityCat

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] {R₁ R₂ : CommDGAlgCat.{u} k} (ι : Type u)
  {S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}

/-- The comparison of two base changes of free modules. -/
def freeCompare (ψ₁ : R₁ ⟶ S.1) (ψ₂ : R₂ ⟶ S.1) :
    ((freeModule R₁ ι).baseChange ψ₁.hom).toDGModule ⟶
      ((freeModule R₂ ι).baseChange ψ₂.hom).toDGModule :=
  ((freeModule R₁ ι).baseChange ψ₁.hom).lift
    (N := ((freeModule R₂ ι).baseChange ψ₂.hom).toDGModule)
    (fun i => (((freeModule R₂ ι).baseChange ψ₂.hom).gen i).val)
    (fun i => ((freeModule R₂ ι).baseChange ψ₂.hom).gen_mem i)
    fun i => (((freeModule R₂ ι).baseChange ψ₂.hom).d_gen i).trans
      ((show ((freeModule R₂ ι).baseChange ψ₂.hom).differential i = 0 from
          Finsupp.ext fun _ => map_zero ψ₂.hom.toAlgHom).trans
        ((congrArg _ (show ((freeModule R₁ ι).baseChange ψ₁.hom).differential i = 0 from
          Finsupp.ext fun _ => map_zero ψ₁.hom.toAlgHom)).trans (map_zero _)).symm)

/-- The comparison is the identity on combinations. -/
theorem freeCompare_apply (ψ₁ : R₁ ⟶ S.1) (ψ₂ : R₂ ⟶ S.1) (x : ι →₀ S.1.obj.carrier) :
    (show ι →₀ S.1.obj.carrier from (freeCompare ι ψ₁ ψ₂).toLinearMap x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | single i r =>
    have h : (Finsupp.single i r : ι →₀ S.1.obj.carrier) = r • Finsupp.single i 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    refine (congrArg (freeCompare ι ψ₁ ψ₂).toLinearMap h).trans
      (((freeCompare ι ψ₁ ψ₂).toLinearMap.map_smul r _).trans ?_)
    exact (congrArg (r • ·) (((freeModule R₁ ι).baseChange ψ₁.hom).lift_gen
      (N := ((freeModule R₂ ι).baseChange ψ₂.hom).toDGModule) _ _ _ i)).trans h.symm

variable {ψ₁ : R₁ ⟶ S.1} {ψ₂ : R₂ ⟶ S.1} {χ₁ : R₁ ⟶ T.1} {χ₂ : R₂ ⟶ T.1} (f : S.1 ⟶ T.1)
  (h₁ : ψ₁ ≫ f = χ₁) (h₂ : ψ₂ ≫ f = χ₂)

/-- The comparisons commute with changes of algebras. -/
theorem changeTupleHom_freeCompare :
    StrictModels.changeTupleHom f h₁ (freeModule R₁ ι) ≫
        SemifreeTuples.oneHom (freeCompare ι χ₁ χ₂) =
      SemifreeTuples.oneHom (freeCompare ι ψ₁ ψ₂) ≫
        StrictModels.changeTupleHom f h₂ (freeModule R₂ ι) := by
  refine InducedCategory.hom_ext (ModuleTuple.Hom.ext ?_ ?_ fun j x => ?_)
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact rfl
  refine (ModuleTuple.comp_unaryHom_maps _ _ _ _ _ _ j x).trans ?_
  change _ = ((crossing _ _ _).negOnePow : ℤ) • _
  rw [show crossing (SemifreeTuples.oneHom (freeCompare ι ψ₁ ψ₂)).hom.indexHom _ _ = 0 from
    crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine (freeCompare_apply ι χ₁ χ₂ _).trans ?_
  exact congrArg (α := ι →₀ S.1.obj.carrier)
    ((freeModule R₁ ι).baseChangeMap ψ₁.hom χ₁.hom f.hom) (freeCompare_apply ι ψ₁ ψ₂ _).symm

end DerivedGeometry.DeRhamLine
