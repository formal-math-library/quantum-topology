import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Truncations in linear triangulated categories

The truncations of a t-structure on a linear triangulated category are linear, so an algebra that
acts on an object acts on its truncations.

## Main definitions and results

* `CategoryTheory.Functor.mapEndAlgHom`: linear functors on endomorphisms.
* `CategoryTheory.Triangulated.TStructure.bijective_comp_truncGEπ`,
  `CategoryTheory.Triangulated.TStructure.bijective_comp_truncLEι`: maps to truncations.
-/

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

variable {k C D : Type*} [Field k] [Category* C] [Preadditive C] [CategoryTheory.Linear k C]

/-- A linear functor on the endomorphisms of an object. -/
def Functor.mapEndAlgHom [Category* D] [Preadditive D] [CategoryTheory.Linear k D] (F : C ⥤ D)
    [F.Additive] [F.Linear k] (V : C) : End V →ₐ[k] End (F.obj V) where
  toFun f := F.map f
  map_one' := F.map_id V
  map_mul' _ _ := F.map_comp _ _
  map_zero' := F.map_zero _ _
  map_add' _ _ := F.map_add
  commutes' c := (F.map_smul _ _).trans (congrArg (c • ·) (F.map_id V))

namespace Triangulated.TStructure

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

instance (n : ℤ) : (t.truncGE n).Linear k where
  map_smul f r := t.from_truncGE_obj_ext (by simp [Linear.comp_smul])

instance (n : ℤ) : (t.truncLE n).Linear k where
  map_smul f r := t.to_truncLE_obj_ext (by simp [Linear.smul_comp])

/-- An object without maps to objects in negative degrees has the same maps to an object and to its
truncation in non-negative degrees. -/
theorem bijective_comp_truncGEπ {U : C} (hU : ∀ Z, t.IsLE Z (-1) → ∀ f : U ⟶ Z, f = 0) (V : C) :
    Function.Bijective fun g : U ⟶ V => g ≫ (t.truncGEπ 0).app V := by
  have hT := t.triangleLTGE_distinguished 0 V
  refine ⟨(injective_iff_map_eq_zero (Preadditive.rightComp U ((t.truncGEπ 0).app V))).2
    fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : U ⟶ (t.truncLT 0).obj V, g = f ≫ (t.truncLTι 0).app V :=
      Triangle.coyoneda_exact₂ _ hT g hg
    rw [hf, hU _ (t.isLE_truncLT_obj V 0 (-1)) f, zero_comp]
  · have := t.isLE_truncLT_obj V 0 0
    obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _ hT g
      (hU (((t.truncLT 0).obj V)⟦(1 : ℤ)⟧) (t.isLE_shift _ 0 1 (-1)) _)
    exact ⟨f, hf.symm⟩

/-- Objects in degrees at most `n` have the same maps to an object and to its truncation there. -/
theorem bijective_comp_truncLEι (n : ℤ) (V Z : C) [t.IsLE Z n] :
    Function.Bijective fun g : Z ⟶ (t.truncLE n).obj V => g ≫ (t.truncLEι n).app V :=
  ⟨fun _ _ h => t.to_truncLE_obj_ext h, fun g => ⟨t.liftTruncLE g n, t.liftTruncLE_ι g n⟩⟩

end Triangulated.TStructure

end CategoryTheory
