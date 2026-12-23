import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.Strings
import Canon.Lemmas.FurtherTheory.GappedBoundary.ModuleRelabel

/-!
# Monads as modules over themselves

A monad is a left and a right module over itself. At a unit object the regular right module makes a
pair with every left module in the arrows between two objects, and the pair has a bar resolution.

## Main definitions

* `HigherFusion.RegularModules.regularRight`, `HigherFusion.RegularModules.regularLeft`: the regular
  modules.

## Main results

* `HigherFusion.RegularModules.exists_isBarDiagram_regularRight`: the bar resolution with the
  regular right module.
* `HigherFusion.RegularModules.exists_isModulePair_regular`: the pair of the regular modules.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open FurtherTheory.GappedBoundary (relabel incl_relabel relabel_incl relabel_eq_incl
  relabel_congr moduleSubShapeIncl_refl cell_ext_zero exists_segalPair)

noncomputable section

namespace HigherFusion.RegularModules

open CellStrings ModulePairs

/-- Every object to the middle one. -/
abbrev toMiddle : Fin 3 → Fin 3 := fun _ => 1

/-- Every object is fixed or goes to the middle one. -/
theorem toMiddle_spec (o : Fin 3) : toMiddle o = o ∨ toMiddle o = 1 :=
  Or.inr rfl

/-- The last object to the middle one. -/
abbrev lastToMiddle : Fin 3 → Fin 3 := fun o => if o = 2 then 1 else o

/-- It is monotone. -/
theorem monotone_lastToMiddle : Monotone lastToMiddle := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [lastToMiddle]

/-- Every object is fixed or goes to the middle one. -/
theorem lastToMiddle_spec (o : Fin 3) : lastToMiddle o = o ∨ lastToMiddle o = 1 := by
  fin_cases o <;> simp [lastToMiddle]

variable {X : NUpleSimplicialSpace.{0} 3}

/-- A monad as a right module over itself, the regular one: every letter is a letter of it. -/
def regularRight (α : CoherentMap monadShape X) : CoherentMap rightModuleShape X :=
  (coherentNat.precomp (relabel toMiddle monotone_const toMiddle_spec (fun _ _ => rfl)) X).app
    (op ⦋0⦌) α

/-- A monad as a left module over itself, the regular one. -/
def regularLeft (α : CoherentMap monadShape X) : CoherentMap leftModuleShape X :=
  (coherentNat.precomp (relabel toMiddle monotone_const toMiddle_spec (fun _ _ => rfl)) X).app
    (op ⦋0⦌) α

/-- The regular right module restricts to the monad. -/
theorem precomp_regularRight (α : CoherentMap monadShape X) :
    (coherentNat.precomp monadToRightModule X).app (op ⦋0⦌) (regularRight α) = α := by
  refine (precomp_precomp _ _ α).trans ?_
  have e : monadToRightModule ≫ relabel toMiddle monotone_const toMiddle_spec
      (S := ({0}ᶜ : Set (Fin 3))) (T := {1}) (fun _ _ => rfl) = 𝟙 monadShape :=
    (incl_relabel _ _ _ _ _).trans
      ((relabel_eq_incl _ monotone_const toMiddle_spec (le_refl _) fun _ ho => ho.symm).trans
        moduleSubShapeIncl_refl)
  rw [e, coherentNat.precomp_id]
  rfl

/-- The regular left module restricts to the monad. -/
theorem precomp_regularLeft (α : CoherentMap monadShape X) :
    (coherentNat.precomp monadToLeftModule X).app (op ⦋0⦌) (regularLeft α) = α := by
  refine (precomp_precomp _ _ α).trans ?_
  have e : monadToLeftModule ≫ relabel toMiddle monotone_const toMiddle_spec
      (S := ({2}ᶜ : Set (Fin 3))) (T := {1}) (fun _ _ => rfl) = 𝟙 monadShape :=
    (incl_relabel _ _ _ _ _).trans
      ((relabel_eq_incl _ monotone_const toMiddle_spec (le_refl _) fun _ ho => ho.symm).trans
        moduleSubShapeIncl_refl)
  rw [e, coherentNat.precomp_id]
  rfl

/-- All objects of the regular right module are the object of the monad. -/
theorem cellValue_regularRight_zero (α : CoherentMap monadShape X)
    (w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3))) :
    cellValue (regularRight α) (op (zeroIndex 3)) w = cellValue α (op (zeroIndex 3)) monadPoint :=
  (cellValue_precomp _ α _ w).trans (congrArg (cellValue α _)
    (Subtype.ext (cell_ext_zero (funext fun i => (monadPoint.2 i).symm))))

/-- All objects of the regular left module are the object of the monad. -/
theorem cellValue_regularLeft_zero (α : CoherentMap monadShape X)
    (w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3))) :
    cellValue (regularLeft α) (op (zeroIndex 3)) w = cellValue α (op (zeroIndex 3)) monadPoint :=
  (cellValue_precomp _ α _ w).trans (congrArg (cellValue α _)
    (Subtype.ext (cell_ext_zero (funext fun i => (monadPoint.2 i).symm))))

section Pairs

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {α : CoherentMap monadShape (C.obj (1 : ℕ))} {x y : (C.obj (1 : ℕ)).Obj}
  {M : CoherentMap leftModuleShape (C.obj (1 : ℕ))}

/-- Over a monad at the unit the regular right module makes a pair with every left module: only the
monad and the source are asked of the left one. -/
theorem isModulePair_regularRight (hα : IsUnitObj C (cellValue α (op (zeroIndex 3)) monadPoint))
    (hP : ∃ P : CoherentMap monadShape (C.obj (2 : ℕ)),
      SSet.π₀.mk ((coherentNat.postcomp monadShape
        (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) P) = SSet.π₀.mk α ∧
      SSet.π₀.mk ((coherentNat.postcomp monadShape
        (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) P) =
          SSet.π₀.mk (constDiagram monadShape (C.obj (1 : ℕ)) y) ∧
      SSet.π₀.mk ((coherentNat.postcomp monadShape (C.map foldMorphism)).app (op ⦋0⦌) P) =
        SSet.π₀.mk ((coherentNat.precomp monadToLeftModule _).app (op ⦋0⦌) M))
    (hx : ∀ w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      IsEquivalentObj (C.obj (1 : ℕ)) (cellValue M (op (zeroIndex 3)) w) x) :
    IsModulePair C α x y M (regularRight α) :=
  ⟨congrArg SSet.π₀.mk (precomp_regularRight α), fun w =>
    (cellValue_regularRight_zero α w).symm ▸ hα, hP, hx⟩

/-- Every left module in the arrows between two objects has a bar resolution with the regular right
module. -/
theorem exists_isBarDiagram_regularRight (hC : IsSymmetricMonoidalComplete C)
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop} (hα : Alg α)
    (hp : IsModulePair C α x y M (regularRight α)) :
    ∃ D, IsBarDiagram C Alg x y M (regularRight α) D := by
  have hp' := hp
  obtain ⟨-, -, ⟨P, p₀, p₁, p₂⟩, -⟩ := hp'
  let r : rightModuleShape ⟶ monadShape :=
    relabel toMiddle monotone_const toMiddle_spec (fun _ _ => rfl)
  let t : moduleShape ⟶ leftModuleShape :=
    relabel lastToMiddle monotone_lastToMiddle lastToMiddle_spec
      (fun o _ => by fin_cases o <;> simp [lastToMiddle])
  refine exists_isBarDiagram_of_extension hC hα hp
    (R := (coherentNat.precomp r _).app (op ⦋0⦌) P)
    (G := (coherentNat.precomp t _).app (op ⦋0⦌) M) ?_ ?_ ?_ ?_
  · rw [← precomp_postcomp_app]
    exact π₀_precomp_congr r p₀
  · rw [← precomp_postcomp_app]
    exact (π₀_precomp_congr r p₁).trans (congrArg SSet.π₀.mk (precomp_constDiagram _ _))
  · rw [precomp_precomp]
    have e : leftModuleIncl ≫ t = 𝟙 leftModuleShape :=
      (incl_relabel _ _ _ _ _).trans
        ((relabel_eq_incl _ monotone_lastToMiddle lastToMiddle_spec (le_refl _)
          fun o ho => if_neg ho).trans moduleSubShapeIncl_refl)
    rw [e, coherentNat.precomp_id]
    rfl
  · rw [← precomp_postcomp_app]
    refine (π₀_precomp_congr r p₂).trans (congrArg SSet.π₀.mk ?_)
    rw [precomp_precomp, precomp_precomp]
    refine congrArg (fun i => (coherentNat.precomp i _).app (op ⦋0⦌) M) ?_
    refine (relabel_incl _ _ _ _ _).trans (Eq.trans ?_ (incl_relabel _ _ _ _ _).symm)
    exact relabel_congr _ _ _ _ _ _ _ fun o ho => by
      revert ho
      fin_cases o <;> simp [lastToMiddle]

/-- For every monad at the unit and every object `y` the regular modules form a pair, with the
tensor product of the monad with the identity of `y` as left module. -/
theorem exists_isModulePair_regular (hC : IsSymmetricMonoidalComplete C)
    (hα : IsUnitObj C (cellValue α (op (zeroIndex 3)) monadPoint)) (y : (C.obj (1 : ℕ)).Obj) :
    ∃ P : CoherentMap monadShape (C.obj (2 : ℕ)),
      SSet.π₀.mk ((coherentNat.postcomp monadShape
        (C.map (SegalGamma.segalMorphism 2 0))).app (op ⦋0⦌) P) = SSet.π₀.mk α ∧
      SSet.π₀.mk ((coherentNat.postcomp monadShape
        (C.map (SegalGamma.segalMorphism 2 1))).app (op ⦋0⦌) P) =
          SSet.π₀.mk (constDiagram monadShape (C.obj (1 : ℕ)) y) ∧
      IsModulePair C α y y
        (regularLeft ((coherentNat.postcomp monadShape (C.map foldMorphism)).app (op ⦋0⦌) P))
        (regularRight α) := by
  obtain ⟨P, p₀, p₁⟩ := exists_segalPair hC.1 (kanComplex_obj hC) α
    (constDiagram monadShape (C.obj (1 : ℕ)) y)
  refine ⟨P, p₀, p₁, isModulePair_regularRight hα
    ⟨P, p₀, p₁, congrArg SSet.π₀.mk (precomp_regularLeft _).symm⟩ fun w _ => ?_⟩
  rw [cellValue_regularLeft_zero]
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2
    (π₀_cellValue_fold hC p₀ p₁ monadPoint hα)

end Pairs

end HigherFusion.RegularModules
