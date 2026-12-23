import Canon.HigherFusion.Condensation.Proofs.Fibration.SliceFibre
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.AlgebraAtUnit
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.CollageValue
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.FamilyExtension
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.SliceAdjunction

/-!
# Left adjoints extend to coherent walking adjunctions

In an injectively fibrant complete 2-fold Segal space a 1-morphism with adjoints is, up to paths,
the value of a left adjoint of an adjunction of the slices at its ends. The collages of that
adjunction form a family equivalent to the two slices, on which the walking adjunction acts
strictly, and the nerve of the family maps to the space.

## Main results

* `HigherFusion.adjunctionExtension`: every 1-morphism with adjoints is the left adjoint of a
  coherent walking adjunction.
* `HigherFusion.isAlgebraObjectAtUnit_of_isFusionCat`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge TensorCat

attribute [local instance] Functor.functorCategoryMonoidalClosed

noncomputable section

namespace HigherFusion

open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace HigherFusion.Condensation WordCollage

attribute [local implicit_reducible] FamilyOver

variable {B : Canon.MultiSimplicialSpace.{0} 2} (hB : IsInjectivelyFibrant B)
  (hBc : IsCompleteNFoldSegal (n := 2) B)

include hB hBc

/-- The columns of the base are complete. -/
theorem isCompleteSegalSpace_innerColumn_base (a : SimplexCategory) :
    (innerColumn B a).IsCompleteSegalSpace :=
  ((Bridge.canon_isCompleteNFoldSegalSpace hBc).isCompleteSegalSpace_direction hB (1 : Fin 2)
    fun _ ↦ a).of_levelwise (F := (innerColumnIso B a).inv)
      (fun _ ↦ Canon.IsWeakEquivalence.of_isIso _) fun _ ↦ hB.kanComplex_obj _

/-- Slices have fibred complete columns. -/
theorem fibredColumns_sliceOver (y : (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌) :
    FibredColumns (sliceOver B y) where
  fibration := isInjectiveFibration_sliceProj B y hB
  complete a := isCompleteSegalSpace_innerColumn hB (Bridge.canon_isCompleteNFoldSegalSpace hBc)
    (isRightFibration_sliceProj B y hB hBc.1.1)
    (fun _ ↦ Bridge.canon_isCompleteNFoldSegalSpace (isCompleteNFoldSegal_sliceFibre hB hBc)) a

omit hB hBc in
/-- A trivial fibration of fibrant diagrams is surjective on points. -/
theorem surjective_app_of_fibration_of_levelwise {X Y : Canon.MultiSimplicialSpace.{0} 2}
    {q : X ⟶ Y} (hY : IsInjectivelyFibrant Y) (hq : IsInjectiveFibration q)
    (hw : IsLevelwiseWeakEquivalence q)
    (K : (Canon.MultiSimplex 2)ᵒᵖ) :
    Function.Surjective ((q.app K).app (op ⦋0⦌)) :=
  have := hY.kanComplex_obj K
  have := (hq.isInjectivelyFibrant hY).kanComplex_obj K
  have := hq.fibration_app K
  surjective_app_zero_of_rlp (hw K).rlp_of_fibration

omit hB hBc

/-- The unit arrow from the word of no letters out of `1` to the word of one letter. -/
def freeUnit : free false ⟶ (⟨true, 1, fun _ ↦ Nat.one_pos⟩ : WordCollage false) where
  toOrderHom := ⟨fun x ↦ x.elim0, fun x ↦ x.elim0⟩
  right_of_right h := absurd h (by simp [free])
  map_first h := absurd h (by simp)
  map_last h := absurd h (by simp [free])

theorem freeUnit_mem_unitEdges :
    (ComposableArrows.mk₁ freeUnit : (nerve (WordCollage false)) _⦋1⦌) ∈ unitEdges false :=
  ⟨rfl, rfl, rfl, fun x ↦ x.elim0⟩

section Family

variable {E₀ E₁ : Over B} (A : AdjunctionOver E₀ E₁) (hB : IsInjectivelyFibrant B)
  (h₀ : FibredColumns E₀) (h₁ : FibredColumns E₁)

/-- The index of the point, in the last direction. -/
abbrev cornerIdx : (Canon.MultiSimplex 1)ᵒᵖ :=
  op (constIndex.obj ⦋0⦌)

/-- The only segment of the left adjoint, as a morphism of the family. -/
abbrev leftAdjointHom :
    ((mapsAlongLevels (A.collageMember hB h₀ h₁ false) (A.collageMember hB h₀ h₁ true)).obj
      cornerIdx) _⦋0⦌ :=
  A.collageHom hB h₀ h₁ cornerIdx.unop ⦋0⦌ FreeAdjunctionCell.leftAdjoint
    (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)

/-- The left adjoint goes to the arrow of its segment. -/
theorem collageShape_leftAdjoint :
    ((A.collageShape hB h₀ h₁).app (op (consIndex 1 cornerIdx))).app (op ⦋0⦌)
        (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op (consIndex 1 cornerIdx))) =
      ((homToArrows (C := FamilyOver (A.collageFamily hB h₀ h₁)) false true).app cornerIdx).app
        (op ⦋0⦌) (leftAdjointHom A hB h₀ h₁) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The value of the left adjoint at a point agrees, up to paths, with the left adjoint of the
value of the point.** -/
theorem π₀_mk_collageEval₁_leftAdjoint
    (z : ((A.collageMember hB h₀ h₁ false).left.obj (op (consIndex 0 cornerIdx))) _⦋0⦌) :
    SSet.π₀.mk (((A.collageEval₁ hB h₀ h₁).left.app (op (consIndex 0 cornerIdx))).app (op ⦋0⦌)
        ((evalAtPoint z (A.collageMember hB h₀ h₁ true)).app (op ⦋0⦌)
          (leftAdjointHom A hB h₀ h₁))) =
      SSet.π₀.mk ((A.left.left.app (op (consIndex 0 cornerIdx))).app (op ⦋0⦌)
        (((A.collageEval₀ hB h₀ h₁).left.app (op (consIndex 0 cornerIdx))).app (op ⦋0⦌) z)) := by
  let K : (Canon.MultiSimplex 2)ᵒᵖ := op (consIndex 0 cornerIdx)
  let r : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let P := (A.collageMember hB h₀ h₁ false).left
  have hpt : (evalAtPoint z (A.collageMember hB h₀ h₁ true)).app (op ⦋0⦌)
      (leftAdjointHom A hB h₀ h₁) =
        ((A.collageAct hB h₀ h₁ FreeAdjunctionCell.leftAdjoint (i := (0 : Fin 2)) (j := 1)
          (Fin.zero_le _)).app K).app (op ⦋0⦌)
            (((innerSection P r).app K).app (op ⦋0⦌) z) := by
    refine congrArg (fun t ↦ ((A.collageAct hB h₀ h₁ FreeAdjunctionCell.leftAdjoint
      (i := (0 : Fin 2))
      (j := 1) (Fin.zero_le _)).app K).app (op ⦋0⦌) t) (Prod.ext ?_ ?_)
    · exact (congrArg (fun g ↦ (P.obj K).map g z)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory))))).trans
          (ConcreteCategory.congr_hom ((P.obj K).map_id (op ⦋0⦌)) z)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hact := app_app_eq (a := (innerSection P r ≫ A.collageAct hB h₀ h₁
    FreeAdjunctionCell.leftAdjoint
      (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)).app K) (c := 𝟙 (P.obj K))
    ((NatTrans.congr_app ((Category.assoc _ _ _).trans
      (A.innerSection_collageAct_value hB h₀ h₁ FreeAdjunctionCell.leftAdjoint (i := (0 : Fin 2))
        (j := 1)
        (Fin.zero_le _) r (freePoint true).1)) K).trans (Category.id_comp _).symm) z
  have hF := app_app_eq (a := (A.collageEval₀ hB h₀ h₁).left.app K) (c := 𝟙 (P.obj K))
    ((NatTrans.congr_app (A.collageEval₀_left_comp hB h₀ h₁) K).trans
      (Category.id_comp _).symm) z
  have hword : (actAt (concatNerve FreeAdjunctionCell.leftAdjoint (i := (0 : Fin 2)) (j := 1)
      (Fin.zero_le _)) r).app _ (freePoint true).1 =
        (nerve (WordCollage false)).map (SimplexCategory.δ (0 : Fin 2)).op
          (ComposableArrows.mk₁ freeUnit) :=
    ComposableArrows.ext₀ FreeAdjunctionCell.leftAdjoint_concat_free
  have hsrc : (freePoint false).1 = (nerve (WordCollage false)).map
      (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ freeUnit) :=
    ComposableArrows.ext₀ rfl
  rw [A.collageEval₁_left, hpt]
  refine Eq.trans ?_ (congrArg SSet.π₀.mk hF).symm
  refine (congrArg SSet.π₀.mk hact).trans ?_
  rw [hword, hsrc]
  exact (A.π₀_mk_collageValue_eq hB h₀ h₁ _ freeUnit_mem_unitEdges _ z).symm

end Family

include hB hBc

/-- A value at the point of the left adjoint of an adjunction of slices is the left adjoint of a
coherent walking adjunction. -/
theorem exists_coherentMap_of_adjunctionOver {u p : (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌}
    (A : AdjunctionOver (sliceOver B u) (sliceOver B p))
    {f : ((NUpleSimplicialSpace.cells 1 (N := 2) B _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hA : SSet.π₀.mk (((sliceInclusion B p).app cornerIdx).app (op ⦋0⦌)
          ((A.left.left.app (op (consIndex 0 cornerIdx))).app (op ⦋0⦌)
            (⟨degenerateAt B u _ _, fun _ h _ => degenerateAt_map B u h.op _⟩ :
              ((slice B u).obj (op (consIndex 0 cornerIdx))) _⦋0⦌))) =
        SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f)) :
    ∃ a : CoherentMap (n := 2) adjunctionShape₂ B,
      SSet.π₀.mk ((coherentNat.evalAt (G := B) (op edgeIndex₂)
          (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op edgeIndex₂))).app (op ⦋0⦌) a) =
        SSet.π₀.mk f := by
  let y : Bool → (B.obj (op fun _ : Fin 2 => ⦋0⦌)) _⦋0⦌ := fun s ↦ bif s then p else u
  have h₀ := fibredColumns_sliceOver hB hBc u
  have h₁ := fibredColumns_sliceOver hB hBc p
  have hc := isCompleteSegalSpace_innerColumn_base hB hBc
  let P := A.collageFamily hB h₀ h₁
  let ev : ∀ s, P s ⟶ slices (B := B) y s := fun s ↦
    Bool.rec (motive := fun s ↦ P s ⟶ slices (B := B) y s) (A.collageEval₀ hB h₀ h₁)
      (A.collageEval₁ hB h₀ h₁) s
  obtain ⟨ψ, hψ⟩ := exists_familyNerveMap ev hB hBc
    (fun s ↦ by
      cases s
      exacts [A.isInjectiveFibration_collageEval₀ hB h₀ h₁,
        A.isInjectiveFibration_collageEval₁ hB h₀ h₁])
    (fun s ↦ by
      cases s
      exacts [A.isLevelwiseWeakEquivalence_collageEval₀ hB hc h₀ h₁,
        A.isLevelwiseWeakEquivalence_collageEval₁ hB hc h₀ h₁])
  let α : adjunctionShape₂ ⟶ B := A.collageShape hB h₀ h₁ ≫ ψ
  refine ⟨coherentNat.ofNatTrans α, ?_⟩
  refine (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans _ _ _)).trans ?_
  -- a point of the first member over the point of the slice
  let s₀ : ((slice B u).obj (op (consIndex 0 cornerIdx))) _⦋0⦌ :=
    ⟨degenerateAt B u _ _, fun _ h _ => degenerateAt_map B u h.op _⟩
  obtain ⟨z, hz⟩ := surjective_app_of_fibration_of_levelwise
    (h₀.fibration.isInjectivelyFibrant hB)
    (A.isInjectiveFibration_collageEval₀ hB h₀ h₁)
    (A.isLevelwiseWeakEquivalence_collageEval₀ hB hc h₀ h₁) (op (consIndex 0 cornerIdx)) s₀
  have hval := hψ false true cornerIdx (leftAdjointHom A hB h₀ h₁) z (congrArg Subtype.val hz)
  have hend := (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
    (SSet.mapπ₀ ((sliceInclusion B p).app cornerIdx))
      (π₀_mk_collageEval₁_leftAdjoint A hB h₀ h₁ z)).trans (SSet.mapπ₀_mk _ _))
  have hzA : SSet.π₀.mk (((α.app (op (consIndex 1 cornerIdx))).app (op ⦋0⦌))
      (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op (consIndex 1 cornerIdx)))) =
      SSet.π₀.mk ((B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌) f) := by
    refine Eq.trans ?_ hA
    refine (congrArg (fun t ↦ SSet.π₀.mk ((ψ.app (op (consIndex 1 cornerIdx))).app (op ⦋0⦌) t))
      (collageShape_leftAdjoint A hB h₀ h₁)).trans (hval.trans (hend.trans ?_))
    rw [hz]
  refine (HigherCat.isWeakEquivalence_of_isIso
    (B.map (planeToCellIndex (⦋1⦌, ⦋0⦌)).op)).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (hzA.trans (SSet.mapπ₀_mk _ _).symm))
  refine congrArg SSet.π₀.mk ?_
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (α.naturality (planeToCellIndex (⦋1⦌, ⦋0⦌)).op) (op ⦋0⦌))
      (FreeAdjunctionCell.leftAdjoint : adjunctionCells₂.obj (op edgeIndex₂))).symm).trans
        (congrArg ((α.app (op (consIndex 1 cornerIdx))).app (op ⦋0⦌)) ?_)
  rfl

omit hB hBc

/-- **Every 1-morphism with adjoints is the left adjoint of a coherent walking adjunction.** -/
theorem adjunctionExtension : AdjunctionExtension := fun B hB hBc f hf ↦ by
  obtain ⟨ω, hω, e⟩ := hf.1
  obtain ⟨u, p, A, hA⟩ := exists_adjunctionOver_slices hB hBc hω e
  exact exists_coherentMap_of_adjunctionOver hB hBc A hA

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A fusion category is an algebra object among the endomorphisms of the unit.** -/
theorem isAlgebraObjectAtUnit_of_isFusionCat (E : FusEmbedding C) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) : E.IsAlgebraObjectAtUnit Φ :=
  isAlgebraObjectAtUnit_of_adjunctionExtension adjunctionExtension E hΦ

end HigherFusion
