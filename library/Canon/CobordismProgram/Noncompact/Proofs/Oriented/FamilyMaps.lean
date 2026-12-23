import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CellPairs
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounit

/-!
# Maps of families of discs

A map of parameters and one of diagrams which carry one family of discs to another restrict the
pairs of the second to those of the first.  These restrictions compose, commute with evaluation,
keep counits at cuts, and are weak equivalences when both maps induce weak equivalences.

## Main definitions

* `CobordismProgram.Oriented.discMap κ f h`: the restriction.

## Main results

* `CobordismProgram.Oriented.precomp_evalFamily_discMap`
* `CobordismProgram.Oriented.isWeakEquivalence_discMap`
* `CobordismProgram.Oriented.isCounitCut_discMap`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherBord
open CobordismLow.Local (Index)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

variable {K K' K'' : SSet.{0}} {F F' F'' : Index 2 ⥤ SSet.{0}}
  {d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F}
  {d' : (Functor.const (Ends × UnitalArrowShape)).obj K' ⟶ unitalCellIndex ⋙ F'}
  {d'' : (Functor.const (Ends × UnitalArrowShape)).obj K'' ⟶ unitalCellIndex ⋙ F''}
  (κ : K ⟶ K') (f : F ⟶ F')

/-- The maps of parameters and diagrams carry the first family to the second. -/
abbrev IsFamilyMap (d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F)
    (d' : (Functor.const (Ends × UnitalArrowShape)).obj K' ⟶ unitalCellIndex ⋙ F') : Prop :=
  (Functor.const (Ends × UnitalArrowShape)).map κ ≫ d' = pushFamily d f

variable {κ f} (h : IsFamilyMap κ f d d') (G : Index 2 ⥤ SSet.{0})

/-- Restriction of the parameters commutes with the faces. -/
theorem precomp_faceOn (κ : K ⟶ K') (j : Fin 2) :
    coherentNat.precomp ((Functor.const (Ends × UnitalArrowShape)).map κ) (unitalCellIndex ⋙ G) ≫
        faceOn K G j =
      faceOn K' G j ≫ coherentNat.precomp ((Functor.const UnitalArrowShape).map κ) _ := by
  rw [faceOn, faceOn, ← Category.assoc, coherentNat.precomp_reindex, Category.assoc,
    Category.assoc, ← coherentNat.precomp_postcomp]
  rfl

include h in
/-- The faces of the families. -/
theorem const_familyFace (j : Fin 2) :
    (Functor.const UnitalArrowShape).map κ ≫ familyFace d' j =
      familyFace d j ≫ Functor.whiskerLeft (unitalArrowIndex ⋙ lowIndex) f := by
  rw [← familyFace_pushFamily, familyFace, familyFace, ← Category.assoc,
    show pushFamily d f = _ from h.symm, Functor.whiskerLeft_comp]
  rfl

include h in
/-- Restriction commutes with the values on the faces. -/
theorem precomp_lowValues (j : Fin 2) :
    coherentNat.precomp (Functor.whiskerLeft lowIndex f) (lowIndex ⋙ G) ≫ lowValues d G j =
      lowValues d' G j ≫ coherentNat.precomp ((Functor.const UnitalArrowShape).map κ) _ := by
  rw [lowValues, lowValues, Category.assoc, ← coherentNat.precomp_comp, const_familyFace h,
    coherentNat.precomp_comp, ← Category.assoc, coherentNat.precomp_reindex, Category.assoc]
  rfl

/-- Restriction of the parameters of two rows. -/
abbrev rowsPrecomp (κ : K ⟶ K') : arrowsOn K' G ⊗ arrowsOn K' G ⟶ arrowsOn K G ⊗ arrowsOn K G :=
  coherentNat.precomp ((Functor.const UnitalArrowShape).map κ) _ ⊗ₘ
    coherentNat.precomp ((Functor.const UnitalArrowShape).map κ) _

/-- Restriction commutes with both faces. -/
theorem rowsPrecomp_faceOn (κ : K ⟶ K') :
    lift (faceOn K' G 0) (faceOn K' G 1) ≫ rowsPrecomp G κ =
      coherentNat.precomp ((Functor.const (Ends × UnitalArrowShape)).map κ) _ ≫
        lift (faceOn K G 0) (faceOn K G 1) := by
  rw [lift_map, comp_lift, precomp_faceOn, precomp_faceOn]

include h in
/-- Restriction commutes with the values on both faces. -/
theorem rowsPrecomp_lowValues :
    lift (lowValues d' G 0) (lowValues d' G 1) ≫ rowsPrecomp G κ =
      coherentNat.precomp (Functor.whiskerLeft lowIndex f) _ ≫
        lift (lowValues d G 0) (lowValues d G 1) := by
  rw [lift_map, comp_lift, precomp_lowValues h, precomp_lowValues h]

/-- **Restriction of pairs** along a map of families. -/
def discMap : discLifts d' G ⟶ discLifts d G :=
  pullback.map _ _ _ _
    (coherentNat.precomp ((Functor.const (Ends × UnitalArrowShape)).map κ) _)
    (coherentNat.precomp (Functor.whiskerLeft lowIndex f) _) (rowsPrecomp G κ)
    (rowsPrecomp_faceOn G κ) (rowsPrecomp_lowValues h G)

/-- The values on the discs of restricted pairs. -/
@[reassoc]
theorem discMap_fst :
    discMap h G ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      coherentNat.precomp ((Functor.const (Ends × UnitalArrowShape)).map κ) _ :=
  pullback.lift_fst _ _ _

/-- The theories of restricted pairs. -/
@[reassoc]
theorem discMap_snd :
    discMap h G ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ coherentNat.precomp (Functor.whiskerLeft lowIndex f) _ :=
  pullback.lift_snd _ _ _

variable {κ' : K' ⟶ K''} {f' : F' ⟶ F''}

include h in
/-- Maps of families compose. -/
theorem IsFamilyMap.comp (h' : IsFamilyMap κ' f' d' d'') :
    IsFamilyMap (κ ≫ κ') (f ≫ f') d d'' := by
  rw [IsFamilyMap, Functor.map_comp, Category.assoc, show _ ≫ d'' = _ from h', pushFamily,
    ← Category.assoc, show _ ≫ d' = _ from h]
  exact (Category.assoc _ _ _).trans
    (congrArg (d ≫ ·) (Functor.whiskerLeft_comp unitalCellIndex f f').symm)

/-- Restrictions compose. -/
theorem discMap_comp (h' : IsFamilyMap κ' f' d' d'') :
    discMap h' G ≫ discMap h G = discMap (h.comp h') G := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, discMap_fst, discMap_fst_assoc, Functor.map_comp,
      coherentNat.precomp_comp]
  · simp only [Category.assoc, discMap_snd, discMap_snd_assoc, Functor.whiskerLeft_comp,
      coherentNat.precomp_comp]

/-- **Evaluation commutes with restriction.** -/
theorem precomp_evalFamily_discMap :
    coherentNat.precomp f G ≫ evalFamily d G = evalFamily d' G ≫ discMap h G := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, discMap_fst, evalFamily, pullback.lift_fst, evalFamily,
      pullback.lift_fst_assoc, valuesOn, valuesOn, ← Category.assoc, coherentNat.precomp_reindex,
      Category.assoc, Category.assoc, ← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
    rw [show (Functor.const _).map κ ≫ d' = _ from h]
  · rw [Category.assoc, Category.assoc, discMap_snd, evalFamily, pullback.lift_snd, evalFamily,
      pullback.lift_snd_assoc, coherentNat.precomp_reindex]

section WeakEquivalence

variable {G} (hG : ∀ e, SSet.KanComplex (G.obj e))
include hG

/-- The pairs of a family into Kan levels form a Kan complex. -/
theorem kanComplex_discLifts : SSet.KanComplex (discLifts d G) := by
  have := fibration_lift_faceOn (K := K) hG
  have := HigherCat.Bridge.kanComplex_coherentNat (G := lowIndex ⋙ G) (lowIndex ⋙ F) fun _ ↦ hG _
  have : HomotopicalAlgebra.Fibration (pullback.snd (lift (faceOn K G 0) (faceOn K G 1))
      (lift (lowValues d G 0) (lowValues d G 1))) := Canon.fibration_pullback_snd _ _
  exact HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd
    (lift (faceOn K G 0) (faceOn K G 1)) (lift (lowValues d G 0) (lowValues d G 1)))

/-- **Restriction is a weak equivalence** when the map of parameters is one and restriction of
theories on objects and 1-morphisms is one. -/
theorem isWeakEquivalence_discMap (hκ : HigherCat.IsWeakEquivalence κ)
    (hf : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft lowIndex f) (lowIndex ⋙ G))) :
    HigherCat.IsWeakEquivalence (discMap h G) := by
  have := fibration_lift_faceOn (K := K) hG
  have := fibration_lift_faceOn (K := K') hG
  have hK := fun (K : SSet.{0}) ↦ HigherCat.Bridge.kanComplex_coherentNat
    (G := unitalArrowIndex ⋙ lowIndex ⋙ G) ((Functor.const UnitalArrowShape).obj K) fun _ ↦ hG _
  have := hK K
  have := hK K'
  have : SSet.KanComplex (arrowsOn K G ⊗ arrowsOn K G) := kanComplex_tensor _ _
  have : SSet.KanComplex (arrowsOn K' G ⊗ arrowsOn K' G) := kanComplex_tensor _ _
  have := HigherCat.Bridge.kanComplex_coherentNat (G := lowIndex ⋙ G) (lowIndex ⋙ F) fun _ ↦ hG _
  have := HigherCat.Bridge.kanComplex_coherentNat (G := lowIndex ⋙ G) (lowIndex ⋙ F') fun _ ↦ hG _
  have ha := HigherCat.Bridge.isWeakEquivalence_precomp
    (G := unitalArrowIndex ⋙ lowIndex ⋙ G) (α := (Functor.const UnitalArrowShape).map κ)
    (fun _ ↦ hκ) fun _ ↦ hG _
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.pullback_map
    (rowsPrecomp_faceOn G κ) (rowsPrecomp_lowValues h G)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (HigherCat.Bridge.isWeakEquivalence_precomp
      (α := (Functor.const (Ends × UnitalArrowShape)).map κ) (fun _ ↦ hκ) fun _ ↦ hG _))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hf)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_tensorHom_of_kanComplex ha ha)))

end WeakEquivalence

section Counit

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))
  (z : (discLifts d' (Functor.uncurry.obj C)) _⦋0⦌) (k : K _⦋0⦌)
  (T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌)

/-- **Counits at cuts are natural in parameters and diagrams.** -/
theorem isCounitCut_discMap :
    IsCounitCut d C ((discMap h (Functor.uncurry.obj C)).app _ z) k T ↔
      IsCounitCut d' C z (κ.app _ k) ((f.app _).app _ T) := by
  have hfst : (pullback.fst _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _
      ((discMap h (Functor.uncurry.obj C)).app _ z) =
      (coherentNat.precomp ((Functor.const (Ends × UnitalArrowShape)).map κ) _).app _
        ((pullback.fst _ _ : discLifts d' (Functor.uncurry.obj C) ⟶ _).app _ z) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    exact congrArg (fun g : discLifts d' _ ⟶ _ ↦ g.app _ z) (discMap_fst h _)
  have hsnd : (pullback.snd _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _
      ((discMap h (Functor.uncurry.obj C)).app _ z) =
      (coherentNat.precomp (Functor.whiskerLeft lowIndex f) _).app _
        ((pullback.snd _ _ : discLifts d' (Functor.uncurry.obj C) ⟶ _).app _ z) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    exact congrArg (fun g : discLifts d' _ ⟶ _ ↦ g.app _ z) (discMap_snd h _)
  have h₁ : cutPath d C ((discMap h _).app _ z) T =
      cutPath d' C z ((f.app _).app _ T) := by
    rw [cutPath, cutPath, hsnd, evalEdge_precomp]
    rfl
  have h₂ : discSourcePath d C ((discMap h _).app _ z) k =
      discSourcePath d' C z (κ.app _ k) := by
    rw [discSourcePath, discSourcePath, hfst, evalEdge_precomp]
    rfl
  have h₃ : discArrow d C ((discMap h _).app _ z) k = discArrow d' C z (κ.app _ k) := by
    rw [discArrow, discArrow, hfst]
    refine congrArg HoArrow.ofEdge (congrArg _ ?_)
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun g : coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K')
        (unitalCellIndex ⋙ Functor.uncurry.obj C) ⟶ _ ↦ g.app _ _)
          (coherentNat.precomp_evalAt _ _ _))
  have h₄ : cutTriangle d C ((discMap h _).app _ z) T = cutTriangle d' C z ((f.app _).app _ T) := by
    rw [cutTriangle, cutTriangle, hsnd]
    refine congrArg _ ?_
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg
      (fun g : coherentNat (lowIndex ⋙ F') _ ⟶ _ ↦ g.app _ _)
        (coherentNat.precomp_evalAt (Functor.whiskerLeft lowIndex f) _ _))
  simp only [IsCounitCut, h₁, h₂, h₃, h₄]

end Counit

end CobordismProgram.Oriented

end
