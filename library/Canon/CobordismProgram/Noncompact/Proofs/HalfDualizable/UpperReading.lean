import Canon.CobordismLow.DimensionTwo.Proofs.Slices.GoodBend
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapTransfer

/-!
# Good pairings of the model read in its truncation

The truncation of the model maps to the model of the truncation by a levelwise weak equivalence,
so a pairing of the model is good exactly when the morphism of its arrow is universal in the
truncation of the model, for targets whose truncation has duals.

## Main definitions and results

* `CobordismProgram.Noncompact.modelTruncation`, `isWeakEquivalence_modelTruncation`
* `CobordismProgram.Noncompact.cellHom`: the morphism of an edge of the cells.
* `CobordismProgram.Noncompact.mk_mem_pairingClasses_iff_isUniversalArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow CobordismLow.DimensionTwo.DualPart CobordismLow.Slices
open CobordismLow.DimensionOne (IsUniversalArrow homOfEdge_eq_eqToHom_comp_of_eq)

noncomputable section

namespace CobordismProgram.Noncompact

section Edges

variable {X Y : NUpleSimplicialSpace.{0} 2}

/-- An edge of the cells as a morphism between objects with the points of its ends. -/
def cellHom (e : levelPoint (X.cells 1) 1) {A B : hoCat ((truncation 1 1).obj X)}
    (hs : startOf e = cellPoint A.as) (ht : endOf e = cellPoint B.as) : A ⟶ B :=
  hoCat.homOfEdge (x := A.as) (y := B.as) (((cellsColumnIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌) e)
    ((edgeSource_hom_app e).1.trans ((congrArg _ hs).trans
      (congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) (((truncation 1 1).obj X).objZero A.as))
        (cellsColumnIso X).inv_hom_id)))
    ((edgeSource_hom_app e).2.trans ((congrArg _ ht).trans
      (congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) (((truncation 1 1).obj X).objZero B.as))
        (cellsColumnIso X).inv_hom_id)))

/-- An edge with constant pins has its morphism. -/
theorem reads_valueArr_cellHom (H : HasCompleteCells X) (e : levelPoint (X.cells 1) 1)
    {x y : levelPoint (X.cells 1) 0} (hx : startOf e = x) (hy : endOf e = y)
    {A B : hoCat ((truncation 1 1).obj X)} (hs : startOf e = cellPoint A.as)
    (ht : endOf e = cellPoint B.as) :
    Reads H (valueArr H.segalRow H.column e hx hy) (cellHom e hs ht) :=
  reads_valueArr H e hx hy _ _

end Edges

/-- Two names of a morphism between renamed objects. -/
theorem eq_rename_of_eq {D : Type*} [Category D] {X Y X' Y' X'' : D} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {a : X' = X} {b : Y = Y'} (hg : g = eqToHom a ≫ f ≫ eqToHom b) (c : X'' = X) (a' : X'' = X')
    (b' : Y' = Y) : eqToHom c ≫ f = eqToHom a' ≫ g ≫ eqToHom b' ∧
      g = eqToHom a'.symm ≫ (eqToHom c ≫ f) ≫ eqToHom b := by
  subst a b c
  simp [hg]

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The model, as a functor on labels. -/
abbrev modelTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  Functor.curry.obj (Local.model C)

/-- The truncation of the model, read in the model of the truncation. -/
def modelTruncation : modelTarget C ⋙ truncation 1 1 ⟶ readLevels C where
  app m :=
    { app K := readAt C (m, K)
      naturality K K' f := by
        refine Eq.trans ?_ ((Canon.InjectiveReplacement.reindex appendLast
          (Functor.uncurry.obj C)).naturality ((𝟙 m, f) : (m, K) ⟶ (m, K')))
        rfl }
  naturality m m' g := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    refine Eq.trans ?_ ((Canon.InjectiveReplacement.reindex appendLast
      (Functor.uncurry.obj C)).naturality ((g, 𝟙 K) : (m, K) ⟶ (m', K)))
    refine congrArg (· ≫ readAt C (m', K)) (congrArg (Local.model C).map (Prod.ext rfl ?_))
    exact ((appendZeroFunctor 1 1).op.map_id K).symm

/-- It is a levelwise weak equivalence. -/
theorem isWeakEquivalence_modelTruncation (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (((modelTruncation C).app m).app K) := by
  refine (Bridge.isWeakEquivalence_iff _).2 (IsWeakEquivalence.of_comp_left
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit
      (Functor.uncurry.obj C) (appendLast.obj (m, K)))) ((Bridge.isWeakEquivalence_iff _).1 ?_))
  refine Eq.subst (motive := fun t ↦ Canon.IsWeakEquivalence t)
    (congrArg (fun t : NatTrans _ _ ↦ t.app (m, K))
      (Canon.InjectiveReplacement.whiskerLeft_unit_reindex appendLast
        (Functor.uncurry.obj C))).symm ?_
  exact Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _

/-- The reading of an edge of the cells. -/
theorem modelTruncation_cellsColumnIso (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    (cellsColumnIso ((modelTarget C).obj m)).hom.app a ≫
        (zeroSliceMap ((modelTruncation C).app m)).app a =
      (levelReading C m).app a := by
  refine congrArg (· ≫ readAt C (m, op ((consFunctor 0).obj (a.unop, zeroIndex 0))))
    (congrArg (Local.model C).map (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The reading of the object of a point. -/
theorem objMap_modelTruncation_readPoint (m : SegalGamma)
    (z : levelPoint (modelCells C m) 0) :
    objMap ((modelTruncation C).app m) (readPoint (X := (modelTarget C).obj m) z) =
      levelObject C m z := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (((modelTruncation C).app m).naturality
    fromZero.op) (op ⦋0⦌))
      (((cellsColumnIso ((modelTarget C).obj m)).hom.app (op ⦋0⦌)).app (op ⦋0⦌) z)).trans ?_
  exact congrArg (readObj (X := (readLevels C).obj m))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (modelTruncation_cellsColumnIso C m (op ⦋0⦌))
      (op ⦋0⦌)) z)

variable {C}

/-- The map of homotopy categories of the reading is an equivalence. -/
theorem isEquivalence_hoCat_map_modelTruncation (hC : IsSymmetricMonoidalComplete C)
    (m : SegalGamma) : (hoCat.map ((modelTruncation C).app m)).IsEquivalence := by
  have hR := DimensionOne.isSymmetricMonoidalComplete_model
    (isSymmetricMonoidalComplete_truncation hC)
  exact HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence
    (hasCompleteCells (Local.isSymmetricMonoidalComplete_curry_model hC) m).segalTrunc
    (isSegalSpace_readLevels hC m) _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence ((modelTruncation C).app m)
      (fun K ↦ ((Local.isSymmetricMonoidalComplete_curry_model hC).2 m).2.1 _)
      (fun K ↦ (hR.2 m).2.1 K.unop)
      fun K ↦ (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_modelTruncation C m K))

/-- The functors of the reading commute with those of labels. -/
def readingSquare {m m' : SegalGamma} (g : m ⟶ m') :
    hoCat.map ((modelTarget C ⋙ truncation 1 1).map g) ⋙
        hoCat.map ((modelTruncation C).app m') ≅
      hoCat.map ((modelTruncation C).app m) ⋙ hoCat.map ((readLevels C).map g) :=
  eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, (modelTruncation C).naturality g])

variable (hC : IsSymmetricMonoidalComplete C)
  {u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C}

include hC in
/-- **A pairing of the model is good exactly when the morphism of its arrow is universal.** -/
theorem mk_mem_pairingClasses_iff_isUniversalArrow
    (hT' : HasDuals (C ⋙ truncation 1 1))
    {T : hoCat ((modelTarget C ⋙ truncation 1 1).obj (2 : ℕ))}
    {U : hoCat ((modelTarget C ⋙ truncation 1 1).obj (1 : ℕ))}
    (hT : T.as = readPoint (X := (modelTarget C).obj (2 : ℕ)) (curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))))
    (hs : startOf (pairingArrowCell u) =
      cellPoint ((foldFunctor (modelTarget C ⋙ truncation 1 1)).obj T).as)
    (ht : endOf (pairingArrowCell u) = cellPoint U.as) :
    SSet.π₀.mk (Canon.mapSpace.ofHom u) ∈ pairingClasses hC ↔
      IsUniversalArrow (modelTarget C ⋙ truncation 1 1)
        (cellHom (X := (modelTarget C).obj (1 : ℕ)) (pairingArrowCell u) hs ht :
          (foldFunctor (modelTarget C ⋙ truncation 1 1)).obj T ⟶ U) := by
  let K₁ := hoCat.map ((modelTruncation C).app (1 : ℕ))
  let K₂ := hoCat.map ((modelTruncation C).app (2 : ℕ))
  have : K₁.IsEquivalence := isEquivalence_hoCat_map_modelTruncation hC _
  have : K₂.IsEquivalence := isEquivalence_hoCat_map_modelTruncation hC _
  let A := modelTarget C ⋙ truncation 1 1
  let σ : partFunctor A 0 ⋙ K₁ ≅ K₂ ⋙ partFunctor (readLevels C) 0 :=
    readingSquare (SegalGamma.segalMorphism 2 0)
  let τ : foldFunctor A ⋙ K₁ ≅ K₂ ⋙ foldFunctor (readLevels C) :=
    readingSquare (SegalGamma.ofFun (m' := 1) ![1, 1])
  have hdual : ∀ x : ((C ⋙ truncation 1 1).obj (1 : ℕ)).Obj,
      IsDualizable (isSymmetricMonoidalComplete_truncation hC).1 x :=
    (DualLink.hasDuals_iff_forall_isDualizable _).1 hT'
  have e : (Bridge.coherentNatIso DimensionOne.dualBase
      (Functor.uncurry.obj (C ⋙ truncation 1 1))).hom.app (op ⦋0⦌)
        ((pairingReading C).app (op ⦋0⦌) (Canon.mapSpace.ofHom u)) = readPairing u :=
    Iso.inv_hom_id_app_apply _ _ _
  rw [mk_mem_pairingClasses, DimensionOne.IsGoodPairing, e]
  refine (and_iff_right (hdual _)).trans (Iff.trans ?_
    (existsUnique_lift_map σ τ (cellHom (X := (modelTarget C).obj (1 : ℕ))
      (pairingArrowCell u) hs ht :
        (foldFunctor A).obj T ⟶ U)).symm)
  obtain ⟨h₁, h₂, hmap⟩ := hoCat.exists_map_homOfEdge_eq ((modelTruncation C).app (1 : ℕ))
    (x := ((foldFunctor A).obj T).as) (x' := U.as)
    (((cellsColumnIso ((modelTarget C).obj (1 : ℕ))).hom.app (op ⦋1⦌)).app (op ⦋0⦌)
      (pairingArrowCell u))
    ((edgeSource_hom_app _).1.trans ((congrArg _ hs).trans
      (congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌)
        (((truncation 1 1).obj _).objZero ((foldFunctor A).obj T).as))
          (cellsColumnIso ((modelTarget C).obj (1 : ℕ))).inv_hom_id)))
    ((edgeSource_hom_app _).2.trans ((congrArg _ ht).trans
      (congrArg (fun k ↦ (k.app (op ⦋0⦌)).app (op ⦋0⦌) (((truncation 1 1).obj _).objZero U.as))
          (cellsColumnIso ((modelTarget C).obj (1 : ℕ))).inv_hom_id)))
  have hedge : DimensionOne.levelEdge (DimensionOne.pairingArrow (readPairing u)) =
      (((modelTruncation C).app (1 : ℕ)).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app
        (op ⦋0⦌) (((cellsColumnIso ((modelTarget C).obj (1 : ℕ))).hom.app (op ⦋1⦌)).app (op ⦋0⦌)
          (pairingArrowCell u)) :=
    (levelEdge_readPairing u).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (modelTruncation_cellsColumnIso C oneLabel (op ⦋1⦌)) (op ⦋0⦌)) _).symm
  have hpts : objMap ((modelTruncation C).app (2 : ℕ)) T.as =
      DimensionOne.pairingPoints (readPairing u) := by
    rw [hT]
    exact (objMap_modelTruncation_readPoint C _ _).trans (pairingPoints_readPairing u).symm
  -- the two arrows are one, between renamed objects
  have hfold : objMap ((modelTruncation C).app (1 : ℕ)) ((foldFunctor A).obj T).as =
      objMap ((readLevels C).map (SegalGamma.ofFun (m' := 1) ![1, 1]))
        (DimensionOne.pairingPoints (readPairing u)) := by
    rw [← hpts]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((modelTruncation C).naturality (SegalGamma.ofFun (m' := 1) ![1, 1])) _) (op ⦋0⦌)) T.as
  have hunit : objMap ((modelTruncation C).app (1 : ℕ)) U.as =
      objMap ((readLevels C).map (SegalGamma.ofFun (m' := 1) ![]))
        (DimensionOne.pairingUnit (readPairing u)) := by
    refine HigherBord.objZero_injective _ (h₂.symm.trans ?_)
    rw [← hedge]
    exact (DimensionOne.vertex_levelEdge _ 0 1 rfl).trans
      (congrArg _ (DimensionOne.map_endArrow_zero_pairingArrow _))
  have hE : DimensionOne.pairingHom (readPairing u) =
      eqToHom (congrArg hoCat.mk hfold.symm) ≫
        K₁.map (cellHom (X := (modelTarget C).obj (1 : ℕ)) (pairingArrowCell u) hs ht) ≫
          eqToHom (congrArg hoCat.mk hunit) := by
    refine Eq.trans ?_ (congrArg (fun t ↦ eqToHom _ ≫ t ≫ eqToHom _) hmap).symm
    exact homOfEdge_eq_eqToHom_comp_of_eq hedge hfold.symm hunit h₁ h₂ _ _
  have hτ : τ.inv.app T = eqToHom ((congrArg (fun G : _ ⥤ _ ↦ G.obj T) (by
      rw [← hoCat.map_comp, ← hoCat.map_comp,
        (modelTruncation C).naturality (SegalGamma.ofFun (m' := 1) ![1, 1])] :
      foldFunctor A ⋙ K₁ = K₂ ⋙ foldFunctor (readLevels C))).symm) := by
    simp only [τ, readingSquare, eqToIso.inv]
    exact eqToHom_app _ _
  refine ⟨fun h ↦ IsUniversalArrow.of_eq h (congrArg hoCat.mk hpts)
      (congrArg hoCat.mk hunit.symm) ?_,
    fun h ↦ IsUniversalArrow.of_eq h (congrArg hoCat.mk hpts.symm) (congrArg hoCat.mk hunit) ?_⟩
  · rw [hτ]
    exact (eq_rename_of_eq hE _ _ _).1
  · rw [hτ]
    exact (eq_rename_of_eq hE _
      (congrArg (foldFunctor (readLevels C)).obj (congrArg hoCat.mk hpts) :
        (foldFunctor (readLevels C)).obj (K₂.obj T) = _) (congrArg hoCat.mk hunit.symm)).2

end CobordismProgram.Noncompact
