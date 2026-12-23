import Canon.HigherFusion.Ribbon.Proofs.StepDefect
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.RibbonOfGrids

/-!
# A twist of sections is a ribbon structure

Where the calculus holds on the enlargement of a rigid braided category, a natural automorphism
of its identity is a ribbon structure as soon as every grid on an end of a step is the value of a
section that turns by it: along steps it compares with the ribbon pairs of the enlargement.

## Main results

* `HigherFusion.isRibbon_of_steps`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- An isomorphism on an end of a step from one of the grids. -/
theorem exists_levelIso {n : ℕ} {t : Fin 2}
    (x y : (cellGroupoids E).obj (op (levelBox n t)))
    (h : x.of.obj (0 : Fin 1) = y.of.obj (0 : Fin 1)) :
    ∃ e : x ≅ y, e.hom.iso.hom.app (0 : Fin 1) = eqToHom h :=
  let i : x.of ≅ y.of := ComposableArrows.isoMk₀ (eqToIso h)
  ⟨⟨⟨i⟩, ⟨i.symm⟩, Core.hom_ext i.hom_inv_id, Core.hom_ext i.inv_hom_id⟩, rfl⟩

/-- A natural endomorphism read through an isomorphism that is the image of one. -/
theorem inv_comp_map_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {p q : C} (u : p ≅ q)
    (A : F.obj p ≅ F.obj q) (hA : A.hom = F.map u.hom) {s : p ⟶ p} {s' : q ⟶ q}
    (h : s ≫ u.hom = u.hom ≫ s') : A.inv ≫ F.map s ≫ A.hom = F.map s' := by
  rw [Iso.inv_comp_eq, hA, ← F.map_comp, ← F.map_comp, h]

variable [RightRigidCategory E]

/-- **A natural automorphism by which sections turn is a ribbon structure**, given the calculus
on the enlargement and the values of the sections of ribbon pairs. -/
theorem isRibbon_of_steps (φ : 𝟭 E ≅ 𝟭 E)
    (hc : ∀ J : BoxCell, HasCalculusAt (gridDelooping (Enlargement E)) J)
    (hφ : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len 2 = 0 →
      (TwistedSection.value φ (J := J) (𝟙 (BoxCell.toPicture.obj J))).EssSurj)
    (hR : ∀ J : BoxCell,
      (TwistedSection.value (RibbonPair.twistAll (Enlargement E)) (J := J)
        (𝟙 (BoxCell.toPicture.obj J))).EssSurj) :
    TensorCat.IsRibbon φ := by
  refine isRibbon_of_grids φ (fun Y Z g => ?_) fun Y Z g => ?_
  · let F := Enlargement.incl E
    let G := RibbonPair.forget (Enlargement E)
    let z : (cellGroupoids (Enlargement E)).obj (op (stepBox 1)) := Core.mk (ComposableArrows.mk₁ g)
    let wY : (cellGroupoids E).obj (op (levelBox 1 0)) := Core.mk (ComposableArrows.mk₀ Y)
    let wZ : (cellGroupoids (RibbonPair (Enlargement E))).obj (op (levelBox 1 1)) :=
      Core.mk (ComposableArrows.mk₀ Z)
    have := hφ (levelBox 1 0) rfl rfl
    have := hR (levelBox 1 1)
    let ψ₀ := (TwistedSection.value φ (J := levelBox 1 0) (𝟙 _)).objPreimage wY
    let u₀ := (TwistedSection.value φ (J := levelBox 1 0) (𝟙 _)).objObjPreimageIso wY
    let ψ₁ :=
      (TwistedSection.value (RibbonPair.twistAll _) (J := levelBox 1 1) (𝟙 _)).objPreimage wZ
    let u₁ :=
      (TwistedSection.value (RibbonPair.twistAll _) (J := levelBox 1 1) (𝟙 _)).objObjPreimageIso wZ
    obtain ⟨j₀, hj₀⟩ := exists_levelIso (n := 1) (t := 0)
      (((gridDiagramMap F).app _).toFunctor.obj wY)
      (((cellGroupoids (Enlargement E)).map (stepLevelOperator 1 0).op).toFunctor.obj z) rfl
    obtain ⟨j₁, hj₁⟩ := exists_levelIso (n := 1) (t := 1)
      (((gridDiagramMap G).app _).toFunctor.obj wZ)
      (((cellGroupoids (Enlargement E)).map (stepLevelOperator 1 1).op).toFunctor.obj z) rfl
    have key := step_twist_sq hc z ψ₀ ψ₁
      (((gridDiagramMap F).app _).toFunctor.mapIso u₀ ≪≫ j₀)
      (((gridDiagramMap G).app _).toFunctor.mapIso u₁ ≪≫ j₁)
    let h : (0 : Fin 2) ≤ 1 := Fin.zero_le _
    let V := levelValue (Enlargement E) 0 (n := 1) h
    let W := levelValue (Enlargement E) 1 (n := 1) h
    have d₀ : V.map j₀.hom = 𝟙 _ := (congrArg (Grid.value h h).map hj₀).trans
      (CategoryTheory.Functor.map_id _ _)
    have d₁ : W.map j₁.hom = 𝟙 _ := (congrArg (Grid.value h h).map hj₁).trans
      (CategoryTheory.Functor.map_id _ _)
    have k₀ := inv_comp_map_comp F ((levelValue E 0 (n := 1) h).mapIso u₀)
      (V.mapIso (((gridDiagramMap F).app _).toFunctor.mapIso u₀ ≪≫ j₀))
      ((V.map_comp _ _).trans ((congrArg (_ ≫ ·) d₀).trans (Category.comp_id _)))
      (app_comp_app_comm φ _)
    have k₁ := inv_comp_map_comp G ((levelValue _ 1 (n := 1) h).mapIso u₁)
      (W.mapIso (((gridDiagramMap G).app _).toFunctor.mapIso u₁ ≪≫ j₁))
      ((W.map_comp _ _).trans ((congrArg (_ ≫ ·) d₁).trans (Category.comp_id _)))
      (app_comp_app_comm (RibbonPair.twistAll _) _)
    exact ((congrArg (fun q => q ≫ stepHom z h) k₀).symm.trans key).trans
      (congrArg (fun q => stepHom z h ≫ q) k₁)
  · let F := Enlargement.incl E
    let G := RibbonPair.forget (Enlargement E)
    let z : (cellGroupoids (Enlargement E)).obj (op (stepBox 2)) := Core.mk (ComposableArrows.mk₁ g)
    let wY : (cellGroupoids E).obj (op (levelBox 2 0)) := Core.mk (ComposableArrows.mk₀ Y)
    let wZ : (cellGroupoids (RibbonPair (Enlargement E))).obj (op (levelBox 2 1)) :=
      Core.mk (ComposableArrows.mk₀ Z)
    have := hφ (levelBox 2 0) rfl rfl
    have := hR (levelBox 2 1)
    let ψ₀ := (TwistedSection.value φ (J := levelBox 2 0) (𝟙 _)).objPreimage wY
    let u₀ := (TwistedSection.value φ (J := levelBox 2 0) (𝟙 _)).objObjPreimageIso wY
    let ψ₁ :=
      (TwistedSection.value (RibbonPair.twistAll _) (J := levelBox 2 1) (𝟙 _)).objPreimage wZ
    let u₁ :=
      (TwistedSection.value (RibbonPair.twistAll _) (J := levelBox 2 1) (𝟙 _)).objObjPreimageIso wZ
    obtain ⟨j₀, hj₀⟩ := exists_levelIso (n := 2) (t := 0)
      (((gridDiagramMap F).app _).toFunctor.obj wY)
      (((cellGroupoids (Enlargement E)).map (stepLevelOperator 2 0).op).toFunctor.obj z) rfl
    obtain ⟨j₁, hj₁⟩ := exists_levelIso (n := 2) (t := 1)
      (((gridDiagramMap G).app _).toFunctor.obj wZ)
      (((cellGroupoids (Enlargement E)).map (stepLevelOperator 2 1).op).toFunctor.obj z) rfl
    have key := step_twist_defect hc z ψ₀ ψ₁
      (((gridDiagramMap F).app _).toFunctor.mapIso u₀ ≪≫ j₀)
      (((gridDiagramMap G).app _).toFunctor.mapIso u₁ ≪≫ j₁)
    let h : (0 : Fin 3) ≤ 2 := Fin.zero_le _
    let h' : (0 : Fin 2) ≤ 1 := Fin.zero_le _
    let V := levelValue (Enlargement E) 0 (n := 2) h
    let W := levelValue (Enlargement E) 1 (n := 2) h
    have d₀ : V.map j₀.hom = 𝟙 _ := (congrArg (Grid.value h h').map hj₀).trans
      (CategoryTheory.Functor.map_id _ _)
    have d₁ : W.map j₁.hom = 𝟙 _ := (congrArg (Grid.value h h').map hj₁).trans
      (CategoryTheory.Functor.map_id _ _)
    have k₀ := inv_comp_map_comp F ((levelValue E 0 (n := 2) h).mapIso u₀)
      (V.mapIso (((gridDiagramMap F).app _).toFunctor.mapIso u₀ ≪≫ j₀))
      ((V.map_comp _ _).trans ((congrArg (_ ≫ ·) d₀).trans (Category.comp_id _)))
      (levelDefect_naturality φ u₀.hom)
    have k₁ := inv_comp_map_comp G ((levelValue _ 1 (n := 2) h).mapIso u₁)
      (W.mapIso (((gridDiagramMap G).app _).toFunctor.mapIso u₁ ≪≫ j₁))
      ((W.map_comp _ _).trans ((congrArg (_ ≫ ·) d₁).trans (Category.comp_id _)))
      (levelDefect_naturality (RibbonPair.twistAll _) u₁.hom)
    exact ((congrArg (fun q => q ≫ stepHom z h) k₀).symm.trans key).trans
      (congrArg (fun q => stepHom z h ≫ q) k₁)

end HigherFusion

end
