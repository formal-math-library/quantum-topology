import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.StepEnds
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Suspension

/-!
# Spaces of arrows as strict fibres

Let the source and the target of the arrows of an uple simplicial space be Kan fibrations.  Then
the arrows whose ends are degenerate images of two objects form the space of arrows between these
objects, up to levelwise weak equivalence.  In two directions the same strict fibre computes the
space of arrows of the underlying 2-fold Segal space, between any two objects over the given ones.

## Main results

* `Checks.MoritaMapping.exists_isWeakEquivalence_homSpace`
* `Checks.MoritaMapping.exists_isWeakEquivalence_homSpace_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

noncomputable section

namespace Checks.MoritaMapping

variable {n : ℕ}

/-- When the ends of arrows form a Kan fibration, the arrows whose ends are the degenerate images
of two objects are, level by level, the space of arrows between these objects. -/
theorem exists_isWeakEquivalence_homSpace (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj)
    {F : NUpleSimplicialSpace.{u} n} (e : F ⟶ X.curry _⦋1⦌)
    (hX : ∀ k, Fibration (endsAt X.curry k))
    (h : ∀ k, IsPullback (e.app k) ((toTerminal F).app k) (endsAt X.curry k)
      (lift ((X.objPoint x).app k) ((X.objPoint y).app k))) :
    ∃ φ : F ⟶ X.homSpace x y, ∀ k, IsWeakEquivalence (φ.app k) := by
  have w : e ≫ lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      toTerminal F ≫ lift (X.objPoint x) (X.objPoint y) :=
    NatTrans.ext (funext fun k => (h k).w)
  exact ⟨hoPullbackFunctor.lift w, fun k =>
    have : Fibration (endsAt X.curry k) := hX k
    isWeakEquivalence_hoPullback_lift_of_fibration_fst (f := endsAt X.curry k) (h k)⟩

/-- Let the arrows of `X` be those of `Y` with points of `X` over their ends.  Then the arrows of
`Y` whose ends are the degenerate images of two objects are, level by level, the space of arrows of
`X` between any two objects over the given ones. -/
theorem exists_isWeakEquivalence_homSpace_of_isPullback {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (c : X ⟶ Y) (sq : ∀ k, IsPullback (((curryMap c).app (op ⦋1⦌)).app k) (endsAt X.curry k)
      (endsAt Y.curry k) (((curryMap c).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap c).app (op ⦋0⦌)).app k))
    (a b : X.Obj) {F : NUpleSimplicialSpace.{u} n} (e : F ⟶ Y.curry _⦋1⦌)
    (hY : ∀ k, Fibration (endsAt Y.curry k))
    (h : ∀ k, IsPullback (e.app k) ((toTerminal F).app k) (endsAt Y.curry k)
      (lift ((Y.objPoint (objMap c a)).app k) ((Y.objPoint (objMap c b)).app k))) :
    ∃ φ : F ⟶ X.homSpace a b, ∀ k, IsWeakEquivalence (φ.app k) := by
  have hp : ∀ k, lift ((X.objPoint a).app k) ((X.objPoint b).app k) ≫
      (((curryMap c).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap c).app (op ⦋0⦌)).app k) =
      lift ((Y.objPoint (objMap c a)).app k) ((Y.objPoint (objMap c b)).app k) := fun k => by
    rw [lift_map, ← NatTrans.comp_app, ← NatTrans.comp_app, objPoint_comp_curryMap,
      objPoint_comp_curryMap]
  have hw : ∀ k, e.app k ≫ endsAt Y.curry k = ((toTerminal F).app k ≫
      lift ((X.objPoint a).app k) ((X.objPoint b).app k)) ≫
        (((curryMap c).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap c).app (op ⦋0⦌)).app k) := fun k => by
    rw [Category.assoc, hp]
    exact (h k).w
  let ε : F ⟶ X.curry _⦋1⦌ :=
    { app := fun k => (sq k).lift _ _ (hw k)
      naturality := fun k k' f => by
        refine (sq k').hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, (sq k').lift_fst,
            ((curryMap c).app (op ⦋1⦌)).naturality f, ← Category.assoc, (sq k).lift_fst,
            e.naturality]
        · have hn : (X.curry _⦋1⦌).map f ≫ endsAt X.curry k' = endsAt X.curry k ≫
              ((X.curry _⦋0⦌).map f ⊗ₘ (X.curry _⦋0⦌).map f) := by
            rw [comp_lift, lift_map]
            congr 1
            · exact (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).naturality f
            · exact (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).naturality f
          have ho : ∀ z : X.Obj, (X.objPoint z).app k ≫ (X.curry _⦋0⦌).map f =
              (X.objPoint z).app k' := fun z =>
            ((X.objPoint z).naturality f).symm.trans (Category.id_comp _)
          rw [Category.assoc, Category.assoc, (sq k').lift_snd]
          refine Eq.trans ?_ ((congrArg ((sq k).lift _ _ (hw k) ≫ ·) hn).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) ((sq k).lift_snd _ _ (hw k))))).symm
          rw [Category.assoc, lift_map, ho, ho, ← Category.assoc]
          exact congrArg (· ≫ _) (((toTerminal F).naturality f).trans (Category.comp_id _)) }
  have hε : ∀ k, ε.app k ≫ ((curryMap c).app (op ⦋1⦌)).app k = e.app k := fun k =>
    (sq k).lift_fst _ _ _
  refine exists_isWeakEquivalence_homSpace X a b ε (fun k => ?_) fun k => ?_
  · have := hY k
    exact fibration_of_isPullback (sq k)
  · refine IsPullback.of_right ?_ ((sq k).lift_snd _ _ (hw k)) (sq k)
    rw [hε, hp]
    exact h k

/-- An arrow of the underlying 2-fold Segal space is an arrow of the given space with points of the
underlying space over its ends. -/
theorem isPullback_underlyingSegalCounit_ends (Y : NUpleSimplicialSpace.{u} 2)
    (c : (underlyingSegal 2).obj Y ⟶ Y) (hc : (underlyingSegalCounit 2).app Y = c)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsPullback (((curryMap c).app (op ⦋1⦌)).app k)
      (endsAt ((underlyingSegal 2).obj Y).curry k) (endsAt Y.curry k)
      (((curryMap c).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap c).app (op ⦋0⦌)).app k) := by
  obtain ⟨e, he⟩ := exists_iso_splitFirst_map_underlyingSegalCounit 0 Y
  let E : ∀ a, (((underlyingSegal 2).obj Y).curry.obj a).obj k ≅
      (((restrictObjects 1).obj Y.curry).obj a).obj k := fun a => ((e.app a).app k)
  have hE : ∀ a, ((curryMap c).app a).app k = (E a).hom ≫ stepι Y.curry a k := fun a => by
    subst hc
    exact (congrArg (fun t => (t.app a).app k) he).trans
      (congrArg ((E a).hom ≫ ·) (Category.id_comp (stepι Y.curry a k)))
  have hv : ∀ v : Fin 2, vertexAt ((underlyingSegal 2).obj Y).curry (op ⦋1⦌) k v ≫
      (E (op ⦋0⦌)).hom = (E (op ⦋1⦌)).hom ≫
        vertexAt ((restrictObjects 1).obj Y.curry) (op ⦋1⦌) k v := fun v =>
    congrArg (fun t => t.app k) (e.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)
  refine (isPullback_restrictObjects_ends Y.curry k).of_iso (E (op ⦋1⦌)).symm (Iso.refl _)
    (MonoidalCategory.tensorIso (E (op ⦋0⦌)).symm (E (op ⦋0⦌)).symm) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [hE, Iso.refl_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
    exact Category.comp_id _
  · rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, MonoidalCategory.tensorIso_hom,
      comp_lift, lift_map]
    congr 1
    · rw [Iso.symm_hom, ← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [Iso.symm_hom, ← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [MonoidalCategory.tensorIso_hom, tensorHom_comp_tensorHom, hE, Iso.symm_hom,
      Iso.inv_hom_id_assoc]
    exact Category.comp_id _

/-- In two directions the arrows of a space with Kan fibrations to the ends whose ends are the
degenerate images of two objects are, level by level, the space of arrows of the underlying 2-fold
Segal space between any two objects over the given ones. -/
theorem exists_isWeakEquivalence_homSpace_underlyingSegal (Y : NUpleSimplicialSpace.{u} 2)
    (a b : ((underlyingSegal 2).obj Y).Obj) {x y : Y.Obj}
    (ha : objMap ((underlyingSegalCounit 2).app Y) a = x)
    (hb : objMap ((underlyingSegalCounit 2).app Y) b = y) {F : NUpleSimplicialSpace.{u} 1}
    (e : F ⟶ Y.curry _⦋1⦌) (hY : ∀ k, Fibration (endsAt Y.curry k))
    (h : ∀ k, IsPullback (e.app k) ((toTerminal F).app k) (endsAt Y.curry k)
      (lift ((Y.objPoint x).app k) ((Y.objPoint y).app k))) :
    ∃ φ : F ⟶ ((underlyingSegal 2).obj Y).homSpace a b, ∀ k, IsWeakEquivalence (φ.app k) := by
  subst ha hb
  exact exists_isWeakEquivalence_homSpace_of_isPullback ((underlyingSegalCounit 2).app Y)
    (isPullback_underlyingSegalCounit_ends Y _ rfl) a b e hY h

end Checks.MoritaMapping

end
