import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.RegularModules
import Canon.Lemmas.FurtherTheory.GappedBoundary.WordLengthModel
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.TensorCat.TC.Presentation.Sanity

/-!
# A monad with product `-1` and its modules

In the double delooping of the integers a 2-morphism is an integer, its label. The monad of an
adjunction there has a product with label `-1`, which acts on its regular modules and on their bar
resolution.

## Main definitions

* `HigherFusion.FusEmbedding.IsFusionAlgebra.lengthMonad`: the monad.

## Main results

* `HigherFusion.LengthModel.label_monadProduct`: the label of its product.
* `HigherFusion.LengthModel.label_edge`: labels add up along strings.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open FurtherTheory.GappedBoundary (exists_segalPair exists_barPart_lift relabel incl_relabel WordLength.label
  WordLength.space WordLength.gamma)

open FurtherTheory.GappedBoundary.WordLength

noncomputable section

namespace HigherFusion

namespace FusEmbedding.IsFusionAlgebra

/-- The adjunction in the double delooping of the integers. -/
def lengthAdjunction : CoherentMap adjunctionShape space :=
  coherentNat.ofNatTrans adjunctionTrans

/-- Its monad, with product `-1`. -/
def lengthMonad : CoherentMap monadShape space :=
  coherentNat.ofNatTrans (monadToAdjunction ≫ adjunctionTrans)

end FusEmbedding.IsFusionAlgebra

namespace LengthModel

open CellStrings ModulePairs RegularModules FusEmbedding.IsFusionAlgebra

/-- The monad is that of the adjunction. -/
theorem precomp_lengthAdjunction :
    (coherentNat.precomp monadToAdjunction space).app (op ⦋0⦌) lengthAdjunction = lengthMonad :=
  coherentNat.precomp_ofNatTrans _ _

/-- The product of that monad has label `-1`. -/
theorem label_monadProduct :
    label (cellValue lengthMonad (stringIndex 1 twoMorphism) monadProduct) = -1 := by
  unfold lengthMonad cellValue
  erw [coherentNat.evalAt_ofNatTrans]
  exact (label_adjunctionTrans (stringIndex 1 twoMorphism)
    (monadProduct.1.ofMonad monadProduct.2)).trans rfl

/-- A constant diagram has trivial labels. -/
theorem label_constDiagram {D : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type} (z : space.Obj)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : D.obj K) :
    label (cellValue (constDiagram (D ⋙ discrete) space z) K w) = 0 := by
  rw [cellValue_constDiagram]
  exact ((show Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj (zeroIndex 3)) from z) 0).2.1 _ _
    ⟨0, le_of_eq (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- An identity 2-morphism has trivial label. -/
theorem label_identityOn (f : StringOf space 1 arrow) : label (identityOn f) = 0 :=
  ((show Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj (stringIndex 1 arrow).unop) from f) 0).2.1 _ _
    ⟨1, le_of_eq (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- The label over a string of two segments is the sum over the segments. -/
theorem label_edge (u : StringOf space 2 twoMorphism) :
    label (edge u 0 2) = label (edge u 0 1) + label (edge u 1 2) := by
  let f := (show Fin 1 → boxSubmonoid ℤ ((initFunctor 2).obj (stringIndex 2 twoMorphism).unop)
    from u) 0
  refine (f.2.2 0 _ _ (1 : Fin 3) ?_ ?_).trans ?_
  · exact Nat.zero_le _
  · exact Nat.le_succ 1
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ f.1 ?_ ?_ <;> funext t <;> fin_cases t <;> rfl
    · refine congrArg₂ f.1 ?_ ?_ <;> funext t <;> fin_cases t <;> rfl

/-- The one object is the unit. -/
theorem isUnitObj_length (v : space.Obj) : IsUnitObj gamma v := by
  obtain ⟨u, hu⟩ := exists_isUnitObj_of_isSymmetricMonoidal isSymmetricMonoidal_gamma
  obtain rfl : u = v := subsingleton_obj.elim u v
  exact hu

/-- Any two objects are equivalent, there being one. -/
theorem isEquivalentObj_length (v v' : space.Obj) : IsEquivalentObj space v v' := by
  obtain rfl : v = v' := subsingleton_obj.elim v v'
  exact IsEquivalentObj.refl _ _

/-- The action of the monad on a left module: the letter of the monad is absorbed. -/
def leftAction : (moduleCells ({2}ᶜ : Set (Fin 3))).obj (stringIndex 1 twoMorphism) :=
  ⟨MonadModulesCell.mk (a := 1) (b := 1)
    (obj := ![0, 1])
    (obj_monotone := by decide)
    (len := fun r i j _ => ((j : ℕ) - i) * (2 - r))
    (map := fun r s _ i j _ => clampMap _ _ (by
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp))
    (len_add := by decide)
    (map_refl := fun r i j _ x => Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt)))
    (map_trans := by decide)
    (map_fst := by decide)
    (map_snd := by decide)
    (first_pos := by decide)
    (map_first := by decide)
    (last_pos := by decide)
    (map_last := by decide)
    (two_le := by decide)
    (len_idle := by decide), fun i => by fin_cases i <;> decide⟩

/-- The two module arrows with the action of the monad on the right one. -/
def rightActionString : MonadModulesCell 2 1 :=
  MonadModulesCell.mk
    (obj := fun i => i)
    (obj_monotone := monotone_id)
    (len := fun r i j _ => ((j : ℕ) - i) + if r = 0 ∧ i ≤ 1 ∧ j = 2 ∧ i ≠ j then 1 else 0)
    (map := fun r s _ i j _ => clampMap _ _ (by
      fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;> simp))
    (len_add := by decide)
    (map_refl := fun r i j _ x => Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt x.isLt)))
    (map_trans := by decide)
    (map_fst := by decide)
    (map_snd := by decide)
    (first_pos := by decide)
    (map_first := by decide)
    (last_pos := by decide)
    (map_last := by decide)
    (two_le := by decide)
    (len_idle := by decide)

/-- The action of the monad on a right module. -/
def rightAction : (moduleCells ({0}ᶜ : Set (Fin 3))).obj (stringIndex 1 twoMorphism) :=
  ⟨MonadModulesCell.restrict (a := ⦋2⦌) (b := ⦋1⦌) (a' := ⦋1⦌) (b' := ⦋1⦌)
    (SimplexCategory.mkOfLe 1 2 (by decide)) (𝟙 _) rightActionString, fun i => by fin_cases i <;> decide⟩

/-- The face of the bar resolution that acts on the right module: `N Φ M ⟶ N M`. -/
def rightFace : (show BarIndex from (1 : ℕ)) ⟶ (show BarIndex from (0 : ℕ)) :=
  ⟨clampMap 3 2 (Or.inl (by decide)), rfl, rfl⟩

end LengthModel

end HigherFusion
