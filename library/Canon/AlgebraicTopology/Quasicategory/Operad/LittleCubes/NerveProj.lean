import Canon.AlgebraicTopology.Quasicategory.Operad.Btop

/-!
# The projection of the little cubes category to finite pointed sets

`Operad.LittleCubesTensor.forget` sends a family of cubes to its map of index sets; it is
continuous for the discrete topology on the maps of finite pointed sets.
-/

open CategoryTheory

namespace Operad.LittleCubesTensor

/-- The projection `tE⊗_k ⥤ Fin∗`, sending a family of cubes to its map of index sets.
See more: Lurie, Higher Algebra, p. 759 (after Definition 5.1.0.2).
Catalogue: ht-def-operad-of-little-k-cubes. -/
def forget (k : ℕ) : LittleCubesTensor k ⥤ FinPointed where
  obj n := FinPointed.of n
  map {m n} f := FinPointed.ofPartial fun a ↦ ((f : Hom k m n).1 a).map Prod.fst
  map_id n := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ by
    rcases o with _ | a <;> rfl))
  map_comp {l m n} f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ by
    rcases o with _ | a
    · rfl
    change ((Option.bind ((f : Hom k l m).1 a) fun p ↦
        ((g : Hom k m n).1 p.1).map fun q ↦ (q.1, q.2.comp p.2)).map Prod.fst) =
      (((f : Hom k l m).1 a).map Prod.fst).bind fun i ↦ ((g : Hom k m n).1 i).map Prod.fst
    rcases (f : Hom k l m).1 a with _ | ⟨i, c⟩
    · rfl
    change Option.map _ (Option.map _ ((g : Hom k m n).1 i)) = Option.map _ ((g : Hom k m n).1 i)
    rcases (g : Hom k m n).1 i with _ | ⟨j, d⟩ <;> rfl))

/-- Composition in `tE⊗_k` is continuous.
See more: Lurie, Higher Algebra, Definition 5.1.0.2 (pp. 758–759).
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem continuous_eComp (k : ℕ) (X Y Z : LittleCubesTensor k) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2 :=
  (eComp TopCat.{0} X Y Z).hom.continuous

/-- The projection to `Fin∗`, with discrete hom-sets, is continuous on morphisms.
See more: Lurie, Higher Algebra, p. 759 (after Definition 5.1.0.2).
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem continuous_forget_map (k m n : ℕ) :
    Continuous ((forget k ⋙ LocallyDiscreteTop.of FinPointed).map :
      ((show LittleCubesTensor k from m) ⟶ (show LittleCubesTensor k from n)) → _) := by
  have hφ : Continuous fun (f : Hom k m n) (a : Fin m) ↦
      Equiv.optionEquivSumPUnit.{0} _ (f.1 a) := continuous_induced_dom
  have hF : Continuous fun (f : Hom k m n) (a : Fin m) ↦
      Sum.map Prod.fst (id : PUnit.{1} → PUnit.{1}) (Equiv.optionEquivSumPUnit.{0} _ (f.1 a)) :=
    continuous_pi fun a ↦ (continuous_fst.sumMap continuous_id).comp
      ((continuous_apply a).comp hφ)
  let P := forget k ⋙ LocallyDiscreteTop.of FinPointed
  refine ((continuous_of_discreteTopology (f := fun φ : Fin m → Fin n ⊕ PUnit.{1} ↦
    show P.obj m ⟶ P.obj n from FinPointed.ofPartial fun a ↦ (φ a).elim some fun _ ↦ none)).comp
      hF).congr fun f ↦ ?_
  refine congrArg FinPointed.ofPartial (funext fun a ↦ ?_)
  change Sum.elim some (fun _ ↦ none) (Sum.map _ _ (Equiv.optionEquivSumPUnit.{0} _
    ((f : Hom k m n).1 a))) = ((f : Hom k m n).1 a).map Prod.fst
  rcases (f : Hom k m n).1 a with _ | ⟨j, c⟩ <;> rfl

end Operad.LittleCubesTensor
