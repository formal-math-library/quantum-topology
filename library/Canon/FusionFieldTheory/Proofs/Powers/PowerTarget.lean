/-
Levelwise powers of targets.
-/
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows

/-!
# Levelwise powers of targets

A target raised levelwise to a simplicial set is one, since it maps by a levelwise weak
equivalence to the power of its fibrant model. Powers commute with the maps of the space of
arrows, and the relation of having two different arrows is that of the powers of the fibrant
models.

## Main definitions and results

* `FusionFieldTheory.powerTarget`, `powerTargetUnit`: powers, and the map to powers of models.
* `FusionFieldTheory.isSymmetricMonoidalComplete_powerTarget`: powers are targets.
* `FusionFieldTheory.modelPowerHom`: maps of powers of models.
* `FusionFieldTheory.Extension.hasTwoCells_modelPower_iff`: two different arrows.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

section Whiskering

variable {Y : Type*} [Category Y] {X : Type*} [Category X] {M : Type*} [Category M] {V : Type*}
  [Category V] (Q : V ⥤ V) {u v w : X ⥤ M} (D : Y ⥤ M ⥤ V)

/-- A functor applied levelwise commutes with moving the index, up to an identification. -/
theorem map_whiskering_comp_eqToHom (a : u ⟶ v)
    (h : D ⋙ (Functor.whiskeringLeft X M V).obj v = D ⋙ (Functor.whiskeringLeft X M V).obj w)
    (h' : ((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight M _ _).obj Q)).obj D ⋙
        (Functor.whiskeringLeft X M V).obj v =
      ((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight M _ _).obj Q)).obj D ⋙
        (Functor.whiskeringLeft X M V).obj w) :
    ((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight X _ _).obj Q)).map
        (((Functor.whiskeringRight Y _ _).map ((Functor.whiskeringLeft X M V).map a)).app D ≫
          eqToHom h) =
      ((Functor.whiskeringRight Y _ _).map ((Functor.whiskeringLeft X M V).map a)).app
        (((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight M _ _).obj Q)).obj D) ≫
          eqToHom h' := by
  rw [Functor.map_comp, eqToHom_map]
  rfl

/-- A functor applied levelwise commutes with moving the index after an identification. -/
theorem map_eqToHom_comp_whiskering (a : v ⟶ u)
    (h : D ⋙ (Functor.whiskeringLeft X M V).obj w = D ⋙ (Functor.whiskeringLeft X M V).obj v)
    (h' : ((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight M _ _).obj Q)).obj D ⋙
        (Functor.whiskeringLeft X M V).obj w =
      ((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight M _ _).obj Q)).obj D ⋙
        (Functor.whiskeringLeft X M V).obj v) :
    ((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight X _ _).obj Q)).map
        (eqToHom h ≫
          ((Functor.whiskeringRight Y _ _).map ((Functor.whiskeringLeft X M V).map a)).app D) =
      eqToHom h' ≫ ((Functor.whiskeringRight Y _ _).map ((Functor.whiskeringLeft X M V).map a)).app
        (((Functor.whiskeringRight Y _ _).obj ((Functor.whiskeringRight M _ _).obj Q)).obj D) := by
  rw [Functor.map_comp, eqToHom_map]
  rfl

end Whiskering

/-- The units of the fibrant models of families, raised levelwise, are natural. -/
theorem map_currying_unit_naturality {A B : Type} [SmallCategory A] [SmallCategory B]
    (Q : SSet.{0} ⥤ SSet.{0}) {C D : A ⥤ B ⥤ SSet.{0}} (α : C ⟶ D) :
    ((Functor.whiskeringRight A _ _).obj ((Functor.whiskeringRight B _ _).obj Q)).map
      (Functor.currying.unitIso.hom.app C ≫
        Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))) ≫
        Functor.curry.map (Functor.whiskerRight
          (Canon.InjectiveReplacement.map (Functor.uncurry.map α)) Q) =
      ((Functor.whiskeringRight A _ _).obj ((Functor.whiskeringRight B _ _).obj Q)).map α ≫
        ((Functor.whiskeringRight A _ _).obj ((Functor.whiskeringRight B _ _).obj Q)).map
          (Functor.currying.unitIso.hom.app D ≫
            Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D))) := by
  let P := (Functor.whiskeringRight A _ _).obj ((Functor.whiskeringRight B _ _).obj Q)
  have e : (Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))) ≫
        Functor.curry.map (Canon.InjectiveReplacement.map (Functor.uncurry.map α)) =
      α ≫ Functor.currying.unitIso.hom.app D ≫
        Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)) :=
    NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun y ↦
        Canon.InjectiveReplacement.map_unit_apply (Functor.uncurry.map α) (m, k) y))
  exact (P.map_comp _ _).symm.trans ((congrArg P.map e).trans (P.map_comp _ _))

variable {n : ℕ} (K : SSet.{0})

/-- Targets raised levelwise to a simplicial set. -/
abbrev powerTarget : (SegalGamma ⥤ NUpleSimplicialSpace.{0} n) ⥤
    (SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :=
  (Functor.whiskeringRight SegalGamma _ _).obj ((Functor.whiskeringRight _ _ _).obj (ihom K))

/-- A map of fibrant models raised to a simplicial set. -/
abbrev modelPowerHom {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (α : C ⟶ D) :
    Functor.curry.obj (model C ⋙ ihom K) ⟶ Functor.curry.obj (model D ⋙ ihom K) :=
  Functor.curry.map (Functor.whiskerRight
    (Canon.InjectiveReplacement.map (Functor.uncurry.map α)) (ihom K))

/-- A power of a target maps to the power of its fibrant model. -/
def powerTargetUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (powerTarget K).obj C ⟶ Functor.curry.obj (model C ⋙ ihom K) :=
  (powerTarget K).map (Functor.currying.unitIso.hom.app C ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)))

/-- The map to powers of models is natural. -/
theorem powerTargetUnit_naturality {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (α : C ⟶ D) :
    powerTargetUnit K C ≫ modelPowerHom K α = (powerTarget K).map α ≫ powerTargetUnit K D :=
  map_currying_unit_naturality (ihom K) α

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)

include hC

/-- The levels of a power are Kan complexes. -/
theorem kanComplex_powerTarget (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((((powerTarget K).obj C).obj m).obj k) :=
  have := (hC.2 m).2.1 k.unop
  inferInstanceAs (SSet.KanComplex ((ihom K).obj _))

/-- The map to powers of models is a levelwise weak equivalence. -/
theorem isWeakEquivalence_powerTargetUnit (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((powerTargetUnit K C).app m).app k) := by
  have : SSet.KanComplex ((C.obj m).obj k) := (hC.2 m).2.1 k.unop
  have : SSet.KanComplex ((((𝟭 (SegalGamma ⥤ NUpleSimplicialSpace.{0} n)).obj C).obj m).obj k) :=
    this
  have : SSet.KanComplex (((Functor.curry.obj
      (Canon.InjectiveReplacement.obj (Functor.uncurry.obj C))).obj m).obj k) :=
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)).kanComplex_obj (m, k)
  exact (Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map K
    ((Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_of_isIso _).comp
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k))))))

/-- A power of the fibrant model of a target is a target. -/
theorem isSymmetricMonoidalComplete_modelPower :
    IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom K)) :=
  CobordismLow.Local.isSymmetricMonoidalComplete_curry_power
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
    (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) K

/-- **A power of a target is a target.** -/
theorem isSymmetricMonoidalComplete_powerTarget :
    IsSymmetricMonoidalComplete ((powerTarget K).obj C) :=
  have hZ := isSymmetricMonoidalComplete_modelPower K hC
  have kB : ∀ m k, SSet.KanComplex (((Functor.curry.obj (model C ⋙ ihom K)).obj m).obj k) :=
    fun m k ↦ (hZ.2 m).2.1 k.unop
  ⟨(isSymmetricMonoidal_iff_of_levelwise (powerTargetUnit K C)
    (kanComplex_powerTarget K hC) kB (isWeakEquivalence_powerTargetUnit K hC)).2 hZ.1, fun m ↦
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence ((powerTargetUnit K C).app m)
      (isWeakEquivalence_powerTargetUnit K hC m) (kanComplex_powerTarget K hC m) (kB m)).2
      (hZ.2 m)⟩

omit hC

/-- The source of arrows of a power is the power of that of the target. -/
theorem powerTarget_map_arrowSource (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    (powerTarget K).map (arrowSource D) = arrowSource ((powerTarget K).obj D) :=
  map_whiskering_comp_eqToHom (ihom K) D _ (fixLast_zero D)
    (fixLast_zero ((powerTarget K).obj D))

/-- The target of arrows of a power is the power of that of the target. -/
theorem powerTarget_map_arrowTarget (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    (powerTarget K).map (arrowTarget D) = arrowTarget ((powerTarget K).obj D) :=
  map_whiskering_comp_eqToHom (ihom K) D _ (fixLast_zero D)
    (fixLast_zero ((powerTarget K).obj D))

/-- The identity arrows of a power are the powers of those of the target. -/
theorem powerTarget_map_identityArrow (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    (powerTarget K).map (identityArrow D) = identityArrow ((powerTarget K).obj D) :=
  map_eqToHom_comp_whiskering (ihom K) D _ (fixLast_zero D).symm
    (fixLast_zero ((powerTarget K).obj D)).symm

/-- Composites to the identity give composites to the identity. -/
theorem modelPowerHom_comp_eq_id {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {i : C ⟶ D}
    {s : D ⟶ C} (h : i ≫ s = 𝟙 C) : modelPowerHom K i ≫ modelPowerHom K s = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.whiskerRight_comp, ← Canon.InjectiveReplacement.map_comp,
    ← Functor.map_comp, h, CategoryTheory.Functor.map_id, Canon.InjectiveReplacement.map_id,
    Functor.whiskerRight_id']
  exact Functor.curry.map_id _

namespace Extension

/-- The power of a truncation maps to the power of its fibrant model. -/
def truncationPowerUnit (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (powerTarget K).obj D ⋙ NUpleSimplicialSpace.truncation 2 1 ⟶
      Functor.curry.obj (model (D ⋙ NUpleSimplicialSpace.truncation 2 1) ⋙ ihom K) :=
  powerTargetUnit K (D ⋙ NUpleSimplicialSpace.truncation 2 1)

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
  {hP : IsSymmetricMonoidalComplete ((powerTarget K).obj D ⋙ NUpleSimplicialSpace.truncation 2 1)}
  {hPA : IsSymmetricMonoidalComplete (arrows ((powerTarget K).obj D))}
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ NUpleSimplicialSpace.truncation 2 1) ⋙ ihom K))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom K))}
  (hD : IsSymmetricMonoidalComplete D)

include hD in
/-- **In powers of the fibrant models two different arrows are those of the power.** -/
theorem hasTwoCells_modelPower_iff {a b : LabelBicat hP oneLabel} {a' b' : LabelBicat hM oneLabel}
    (ha : (targetMap hP hM (truncationPowerUnit K D)
      oneLabel).obj a = a')
    (hb : (targetMap hP hM (truncationPowerUnit K D)
      oneLabel).obj b = b') {f g : a ⟶ b} (p q : f ⟶ g) :
    HasTwoCells hMA (modelPowerHom_comp_eq_id K (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id K (identityArrow_arrowTarget D))
        ((targetHom (truncationPowerUnit K D) ha hb).map p)
        ((targetHom (truncationPowerUnit K D) ha hb).map q) ↔
      HasTwoCells hPA (identityArrow_arrowSource ((powerTarget K).obj D))
        (identityArrow_arrowTarget ((powerTarget K).obj D)) p q :=
  hasTwoCells_targetHom_iff (F := truncationPowerUnit K D) _ _ _ _
    (powerTargetUnit K (arrows D) : arrows ((powerTarget K).obj D) ⟶ _)
    ((congrArg (· ≫ _) (powerTarget_map_identityArrow K D).symm).trans
      (powerTargetUnit_naturality K (identityArrow D)).symm)
    ((powerTargetUnit_naturality K (arrowSource D)).trans
      (congrArg (· ≫ _) (powerTarget_map_arrowSource K D)))
    ((powerTargetUnit_naturality K (arrowTarget D)).trans
      (congrArg (· ≫ _) (powerTarget_map_arrowTarget K D)))
    (isWeakEquivalence_powerTargetUnit K
      ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌))
    (isWeakEquivalence_powerTargetUnit K (isSymmetricMonoidalComplete_fixLast hD ⦋1⦌)) ha hb p q

end Extension

end FusionFieldTheory
