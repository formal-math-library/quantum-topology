/-
The targets of families of cells over a level, and their universal arrows.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Push
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.LevelClasses

/-!
# Targets of families of cells over a level

In a symmetric monoidal complete `3`-fold space the families over a simplicial set of the cells
over a level form a target of dimension one, and constant degenerate families give a map to it
from the objects and arrows.  So the families constant at a universal arrow out of a fold are
universal over every level.

* `HigherFusion.LevelTheory.levelTheory`, `isSymmetricMonoidalComplete_levelTheory`: the targets.
* `HigherFusion.LevelTheory.baseTheory`, `toLevel`: objects and arrows, and their map to a level.
* `HigherFusion.LevelTheory.baseArrow`, `homClass_constant`: an arrow as a constant family.
* `HigherFusion.LevelTheory.isUniversalArrow_constant`: universality over every level.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open HigherFusion.LevelClasses FusionFieldTheory
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)
open MonoidalClosed

noncomputable section

namespace HigherFusion.LevelTheory

variable (L : SSet.{0}) (M : Fin 2 → SimplexCategory)
  (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The families over `L` of the cells over a level, at every number of objects. -/
abbrev levelTheory : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  (powerTarget L).obj (D ⋙ (Functor.whiskeringLeft _ _ _).obj (levelIndex M).op)

/-- The indices over a level of a pair are two last indices. -/
theorem levelIndex_eq : levelIndex M = appendIndex (M 0) ⋙ appendIndex (M 1) := by
  refine Functor.pi_ext _ _ fun j => ?_
  change _ = _ ⋙ appendEntry (M 1) j
  fin_cases j <;> rfl

/-- **The families of cells over a level form a target.** -/
theorem isSymmetricMonoidalComplete_levelTheory (hD : IsSymmetricMonoidalComplete D) :
    IsSymmetricMonoidalComplete (levelTheory L M D) := by
  refine isSymmetricMonoidalComplete_powerTarget L ?_
  rw [levelIndex_eq]
  exact isSymmetricMonoidalComplete_fixLast (isSymmetricMonoidalComplete_fixLast hD _) _

/-- Objects and arrows. -/
abbrev baseTheory : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  D ⋙ (Functor.whiskeringLeft _ _ _).obj (levelIndex (zeroIndex 2)).op

/-- Objects and arrows form a target. -/
theorem isSymmetricMonoidalComplete_baseTheory (hD : IsSymmetricMonoidalComplete D) :
    IsSymmetricMonoidalComplete (baseTheory D) := by
  rw [baseTheory, levelIndex_eq]
  exact isSymmetricMonoidalComplete_fixLast (isSymmetricMonoidalComplete_fixLast hD _) _

/-- The degeneracy to a level. -/
abbrev levelDeg : levelIndex M ⟶ levelIndex (zeroIndex 2) :=
  Functor.whiskerRight (NatTrans.prod' (𝟙 _) ((Functor.const _).map (toZero M))) (consFunctor 2)

/-- Constant degenerate families. -/
def toLevel : baseTheory D ⟶ levelTheory L M D where
  app m := Functor.whiskerRight (NatTrans.op (levelDeg M)) (D.obj m) ≫
    CobordismLow.DimensionOne.constPower _ L
  naturality m m' g := by
    refine NatTrans.ext (funext fun k => ?_)
    change ((D.map g).app _) ≫ (D.obj m').map _ ≫ Canon.constantFamilyMaps L _ =
      ((D.obj m).map _ ≫ Canon.constantFamilyMaps L _) ≫ (ihom L).map ((D.map g).app _)
    rw [Category.assoc, ← CobordismLow.DimensionOne.constantFamilyMaps_naturality,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Canon.constantFamilyMaps L _) ((D.map g).naturality _).symm

variable (Z : NUpleSimplicialSpace.{0} 3)

/-- The objects and arrows of a space. -/
abbrev baseSpace : NUpleSimplicialSpace.{0} 1 :=
  (levelIndex (zeroIndex 2)).op ⋙ Z

/-- An object as an object of the base. -/
abbrev baseObj (z : Z.Obj) : (baseSpace Z).Obj :=
  degenAt Z ⦋0⦌ (zeroIndex 2) z

/-- The degenerate constant family of an object of the base. -/
theorem objMap_toLevel_baseObj (m : SegalGamma) (z : (D.obj m).Obj) :
    objMap ((toLevel L M D).app m) (baseObj (D.obj m) z) = levelObj L M (D.obj m) z := by
  refine congrArg ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((D.obj m).map_comp _ _) (op ⦋0⦌)) z).symm
    |>.trans (congrArg (fun t => ((D.obj m).map (Quiver.Hom.op t)).app (op ⦋0⦌) z)
      (hom_zeroIndex_ext _ _))

/-- The degenerate image of an object of the base. -/
theorem objPoint_baseObj (z : Z.Obj) :
    (SSet.const (degenAt (baseSpace Z) ⦋0⦌ (zeroIndex 0) (baseObj Z z)) :
        Δ[0] ⟶ _) = SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) z) :=
  congrArg SSet.const ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (Z.map_comp _ _) (op ⦋0⦌)) z).symm.trans
      (congrArg (fun t => (Z.map (Quiver.Hom.op t)).app (op ⦋0⦌) z) (hom_zeroIndex_ext _ _)))

/-- The condition of an arrow as an arrow of the base. -/
theorem baseArrow_condition (z w : Z.Obj) :
    lift (SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) z) : Δ[0] ⟶ objSet Z (zeroIndex 2))
        (SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) w)) ≫ 𝟙 _ =
      𝟙 Δ[0] ≫ lift
        (SSet.const (degenAt (baseSpace Z) ⦋0⦌ (zeroIndex 0) (baseObj Z z)) :
          Δ[0] ⟶ objSet (baseSpace Z) (zeroIndex 0))
        (SSet.const
          (degenAt (baseSpace Z) ⦋0⦌ (zeroIndex 0) (baseObj Z w))) :=
  (Category.comp_id _).trans
    ((congrArg₂ lift (objPoint_baseObj Z z) (objPoint_baseObj Z w)).symm.trans
      (Category.id_comp _).symm)

/-- An arrow as an arrow of the base. -/
def baseArrowMap (z w : Z.Obj) : (Z.homSpace z w).obj (op (zeroIndex 2)) ⟶
    ((baseSpace Z).homSpace (baseObj Z z) (baseObj Z w)).obj
      (op (zeroIndex 0)) :=
  toHomSpace (S := hoPullback
      (lift ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex 2)))
        ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex 2))))
      (lift (SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) z) : Δ[0] ⟶ objSet Z (zeroIndex 2))
        (SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) w))))
    (hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      (baseArrow_condition Z z w))

/-- An arrow, as an object of the arrows of the base. -/
abbrev baseArrow {z w : Z.Obj} (a : (Z.homSpace z w).Obj) :
    ((baseSpace Z).homSpace (baseObj Z z) (baseObj Z w)).Obj :=
  (baseArrowMap Z z w).app (op ⦋0⦌) a

variable {Z}

/-- Constant families of arrows, at the level of the fibres. -/
theorem constantFamily_pairPoint {X A X' A' : SSet.{0}} {L : SSet.{0}} {u v : X ⟶ A}
    {a b : A _⦋0⦌} {u₂ v₂ : X' ⟶ A'} {a₂ b₂ : A' _⦋0⦌} {p : X ⟶ X'} {r : A ⊗ A ⟶ A' ⊗ A'}
    {r' : A ⟶ A'} {k₁ : lift u v ≫ r = p ≫ lift u₂ v₂}
    {k₂ : lift (SSet.const a) (SSet.const b) ≫ r =
      𝟙 Δ[0] ≫ lift (SSet.const a₂) (SSet.const b₂)}
    {u₂' v₂' : (ihom L).obj X' ⟶ (ihom L).obj A'}
    {g' hu hv hg} {u₃ v₃ : X ⟶ A} {g₃ : Δ[0] ⟶ A ⊗ A} {j₁ : lift u v ≫ 𝟙 _ = 𝟙 _ ≫ lift u₃ v₃}
    {j₂ : lift (SSet.const a) (SSet.const b) ≫ 𝟙 _ = 𝟙 _ ≫ g₃}
    {P : X ⟶ (ihom L).obj X'} {R : A ⟶ (ihom L).obj A'}
    {i₁ : lift u₃ v₃ ≫ (R ⊗ₘ R) = P ≫ lift u₂' v₂'}
    {i₂ : g₃ ≫ (R ⊗ₘ R) = 𝟙 Δ[0] ≫ g'} (hp : p ≫ Canon.constantFamilyMaps L X' = P)
    (hr : r = r' ⊗ₘ r') (hR : r' ≫ Canon.constantFamilyMaps L A' = R) :
    (hoPullback.map p (𝟙 _) r k₁ k₂ ≫ Canon.constantFamilyMaps L _) ≫
        LevelClasses.pairPoint (L := L) u₂ v₂ a₂ b₂ u₂' v₂' g' hu hv hg =
      hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _) j₁ j₂ ≫ hoPullback.map P (𝟙 _) (R ⊗ₘ R) i₁ i₂ := by
  rw [Category.assoc, LevelClasses.pairPoint, constantFamilyMaps_powerPoint, hoPullback.map_comp,
    hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.comp_id, Category.id_comp, hp]
  · rw [Category.id_comp, hr, ← hR, comp_lift]
    ext : 1
    · rw [Category.assoc, lift_fst,
        show Canon.constantFamilyMaps L (A' ⊗ A') ≫ (ihom L).map (fst A' A') =
          fst A' A' ≫ Canon.constantFamilyMaps L A' from
          (CobordismLow.DimensionOne.constantFamilyMaps_naturality _ _).symm,
        tensorHom_fst_assoc, tensorHom_fst]
    · rw [Category.assoc, lift_snd,
        show Canon.constantFamilyMaps L (A' ⊗ A') ≫ (ihom L).map (snd A' A') =
          snd A' A' ≫ Canon.constantFamilyMaps L A' from
          (CobordismLow.DimensionOne.constantFamilyMaps_naturality _ _).symm,
        tensorHom_snd_assoc, tensorHom_snd]

/-- The value of the map to a level, in the first direction. -/
theorem curryMap_toLevel_app (m : SegalGamma) (q : SimplexCategory) :
    ((D.obj m).curry.obj (op q)).map (toZero M).op ≫ Canon.constantFamilyMaps L _ =
      ((curryMap ((toLevel L M D).app m)).app (op q)).app (op (zeroIndex 0)) :=
  rfl

/-- The degeneracy of a space of arrows at a level. -/
theorem exists_homSpace_map_eq (z w : Z.Obj) :
    ∃ k₁ k₂, (Z.homSpace z w).map (toZero M).op = hoPullback.map
      (f := lift ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex 2)))
        ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex 2))))
      (g := lift (SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) z) : Δ[0] ⟶ objSet Z (zeroIndex 2))
        (SSet.const (degenAt Z ⦋0⦌ (zeroIndex 2) w)))
      (f' := lift ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op M))
        ((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op M)))
      (g' := lift (SSet.const (degenAt Z ⦋0⦌ M z) : Δ[0] ⟶ objSet Z M)
        (SSet.const (degenAt Z ⦋0⦌ M w)))
      ((Z.curry.obj (op ⦋1⦌)).map (toZero M).op) (𝟙 _)
      ((Z.curry.obj (op ⦋0⦌) ⊗ Z.curry.obj (op ⦋0⦌)).map (toZero M).op) k₁ k₂ :=
  ⟨((lift (Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality _).symm,
    ((lift (Z.objPoint z) (Z.objPoint w)).naturality _).symm, rfl⟩

/-- **A constant family at an arrow is the image of that arrow of the base.** -/
theorem homClass_constant (m : SegalGamma) {z w : (D.obj m).Obj}
    (a : ((D.obj m).homSpace z w).Obj) :
    homClass L M (D.obj m) (SSet.π₀.mk ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
        ((((D.obj m).homSpace z w).map (toZero M).op).app (op ⦋0⦌) a))) =
      eqToHom (congrArg hoCat.mk (objMap_toLevel_baseObj L M D m z).symm) ≫
        (hoCat.map ((toLevel L M D).app m)).map (hoCat.homMk (baseArrow (D.obj m) a)) ≫
          eqToHom (congrArg hoCat.mk (objMap_toLevel_baseObj L M D m w)) := by
  rw [homClass_mk]
  refine Eq.trans (congrArg hoCat.homMk ?_) (homMk_objMap_homSpaceMapOfEq _
    (objMap_toLevel_baseObj L M D m z) (objMap_toLevel_baseObj L M D m w) _)
  obtain ⟨_, _, e₁⟩ := exists_homSpace_map_eq M z w
  obtain ⟨_, _, e₂⟩ := homSpaceMapOfEq_app ((toLevel L M D).app m)
    (objMap_toLevel_baseObj L M D m z) (objMap_toLevel_baseObj L M D m w) (zeroIndex 0)
  refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
    (((D.obj m).homSpace z w).map (toZero M).op ≫ Canon.constantFamilyMaps L _) ≫
        homFamilies L M (D.obj m) z w = baseArrowMap (D.obj m) z w ≫
      (homSpaceMapOfEq ((toLevel L M D).app m) (objMap_toLevel_baseObj L M D m z)
        (objMap_toLevel_baseObj L M D m w)).app (op (zeroIndex 0))) (op ⦋0⦌)) a
  refine ((congrArg (fun t => (t ≫ Canon.constantFamilyMaps L _) ≫
    homFamilies L M (D.obj m) z w) e₁).trans ?_).trans
      (congrArg (fun t => baseArrowMap (D.obj m) z w ≫ t) e₂).symm
  unfold homFamilies baseArrowMap LevelClasses.fromHomSpace LevelClasses.toHomSpace
  exact constantFamily_pairPoint (curryMap_toLevel_app L M D m _) rfl
    (curryMap_toLevel_app L M D m _)

/-- A map carries constant families to constant families, in a level's theory. -/
theorem objMap_map_levelObj {m m' : SegalGamma} (g : m ⟶ m') (z : (D.obj m).Obj) :
    objMap ((levelTheory L M D).map g) (levelObj L M (D.obj m) z) =
      levelObj L M (D.obj m') (objMap (D.map g) z) :=
  objMap_levelFamiliesMap_levelObj L M (D.obj m) (D.map g) z

/-- A map carries objects of the base to those of the base. -/
theorem objMap_map_baseObj {m m' : SegalGamma} (g : m ⟶ m') (z : (D.obj m).Obj) :
    objMap ((baseTheory D).map g) (baseObj (D.obj m) z) =
      baseObj (D.obj m') (objMap (D.map g) z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((D.map g).naturality _) (op ⦋0⦌)) z

/-- Conjugations by equalities compose. -/
theorem eqToHom_conjugate {B C E : Type*} [Category B] [Category C] [Category E] (G : B ⥤ E)
    (F : C ⥤ E) {x y : B} (e : x = y) {a a' b b' : C} (f : a' ⟶ b') (ha : a = a') (hb : b' = b)
    {q r s : E} (h₁ : G.obj y = F.obj a) (h₂ : F.obj b = q) (h₄ : q = s) (k₁ : G.obj x = r)
    (k₂ : r = F.obj a') (k₃ : F.obj b' = s) :
    G.map (eqToIso e).hom ≫
        (eqToHom h₁ ≫ F.map (eqToHom ha ≫ f ≫ eqToHom hb) ≫ eqToHom h₂) ≫ (eqToIso h₄).hom =
      eqToHom k₁ ≫ eqToHom k₂ ≫ F.map f ≫ eqToHom k₃ := by
  subst e ha hb h₂ h₄ k₁
  simp

variable {D} (T : (D.obj (2 : ℕ)).Obj) (O : (D.obj (0 : ℕ)).Obj)
  (a : ((D.obj (1 : ℕ)).homSpace (objMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T)
    (objMap (D.map (SegalGamma.ofFun (m' := 1) ![])) O)).Obj)

/-- The morphism of an arrow out of a fold to a unit, over the objects and arrows. -/
def baseHom :
    (hoCat.map ((baseTheory D).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T)) ⟶
      (hoCat.map ((baseTheory D).map (SegalGamma.ofFun (m' := 1) ![]))).obj
        (hoCat.mk (baseObj (D.obj (0 : ℕ)) O)) :=
  eqToHom (congrArg hoCat.mk (objMap_map_baseObj D _ T)) ≫
    hoCat.homMk (baseArrow (D.obj (1 : ℕ)) a) ≫
      eqToHom (congrArg hoCat.mk (objMap_map_baseObj D _ O).symm)

/-- The constant family at an arrow out of a fold to a unit, as a morphism over a level. -/
def levelHom :
    (hoCat.map ((levelTheory L M D).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj
        (hoCat.mk (levelObj L M (D.obj (2 : ℕ)) T)) ⟶
      hoCat.mk (levelObj L M (D.obj (1 : ℕ))
        (objMap (D.map (SegalGamma.ofFun (m' := 1) ![])) O)) :=
  eqToHom (congrArg hoCat.mk (objMap_map_levelObj L M D _ T)) ≫
    homClass L M (D.obj (1 : ℕ)) (SSet.π₀.mk ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
      ((((D.obj (1 : ℕ)).homSpace _ _).map (toZero M).op).app (op ⦋0⦌) a)))

/-- **A universal arrow out of a fold is universal in the families over every level.** -/
theorem isUniversalArrow_constant (hD : IsSymmetricMonoidalComplete D)
    (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as) :
    IsUniversalArrow (levelTheory L M D) (levelHom L M T O a) := by
  have h := hf.map (isSymmetricMonoidalComplete_baseTheory D hD).1
    (isSymmetricMonoidalComplete_levelTheory L M D hD).1 (toLevel L M D) hd rfl
  refine h.of_iso (eqToIso (congrArg hoCat.mk (objMap_toLevel_baseObj L M D _ T).symm))
    (eqToIso ((congrArg (hoCat.map _).obj
      (congrArg hoCat.mk (objMap_toLevel_baseObj L M D _ O))).trans
        (congrArg hoCat.mk (objMap_map_levelObj L M D _ O)))) ?_
  rw [levelHom, homClass_constant, baseHom]
  exact eqToHom_conjugate _ _ _ _ _ _ _ _ _ _ _ _

end HigherFusion.LevelTheory

end
