/-
Readings in a hub carried to a given point in their component.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PointedHomotopy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian

/-!
# Moved readings

A reading of a diagram in a fibrant hub which carries a point into the component of a given one
moves, by paths, to a reading which carries it to that one exactly, and which is cartesian on
edges if the first is.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_reading_at_point`: the moved reading.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit snd)
open FusionFieldTheory.Codiagonal (pairIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- Points in one component give maps in one component. -/
theorem sameClass_pointMapOf (hC : Canon.IsInjectivelyFibrant C)
    {a b : (C.obj (op (zeroIndex 2))) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SameClass (pointMapOf C a) (pointMapOf C b) := by
  have := hC.kanComplex_obj (op (zeroIndex 2))
  obtain ⟨ε⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  let e : Δ[1] ⟶ C.obj (op (zeroIndex 2)) := SSet.yonedaEquiv.symm ε.edge
  have he : ∀ (v : Fin 2) {c}, (C.obj (op (zeroIndex 2))).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op ε.edge = c →
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) ≫ e =
        (SSet.const c : 𝟙_ SSet.{0} ⟶ _) := fun v {c} hc ↦
    (SSet.const_comp _ _).trans (congrArg SSet.const hc)
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy
    { app := fun q ↦ snd _ _ ≫ e ≫ C.map (toZero q.unop).op
      naturality := fun q q' u ↦ ?_ } (fun q ↦ ?_) fun q ↦ ?_
  · have hu : (toZero q.unop).op ≫ u = (toZero q'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    change _ ▷ Δ[1] ≫ snd _ _ ≫ e ≫ _ = (snd _ _ ≫ e ≫ _) ≫ C.map u
    rw [← hu, C.map_comp, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    simp only [Category.assoc]
  · refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ C.map (toZero q.unop).op) ?_))
    rw [SSet.ι₀_snd]
    exact he 0 ((congrArg (fun t ↦ (C.obj _).map t ε.edge) (congrArg Quiver.Hom.op
      (by ext x; fin_cases x; rfl))).trans ε.src_eq)
  · refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ C.map (toZero q.unop).op) ?_))
    rw [SSet.ι₁_snd]
    exact he 1 ((congrArg (fun t ↦ (C.obj _).map t ε.edge) (congrArg Quiver.Hom.op
      (by ext x; fin_cases x; rfl))).trans ε.tgt_eq)

variable {X : NUpleSimplicialSpace.{0} 2}

/-- **The moved reading.** -/
theorem exists_reading_at_point (hX : Canon.IsInjectivelyFibrant (hubPlace.op ⋙ X))
    (kC : ∀ q, SSet.KanComplex (C.obj q)) (x : 𝟙_ _ ⟶ C) (ψ₀ : C ⟶ hubPlace.op ⋙ X)
    (b : ((hubPlace.op ⋙ X).obj (op (zeroIndex 2))) _⦋0⦌)
    (h : SSet.π₀.mk ((ψ₀.app _).app (op ⦋0⦌)
      ((x.app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit)) = SSet.π₀.mk b) :
    ∃ ψ : C ⟶ hubPlace.op ⋙ X, SameClass ψ₀ ψ ∧
      x ≫ ψ = pointMapOf _ b ∧
      (IsCartesianOnEdges (hubReading ψ₀) → IsCartesianOnEdges (hubReading ψ)) := by
  have hs : SameClass (x ≫ ψ₀) (pointMapOf _ b) := by
    rw [eq_pointMapOf x, pointMapOf_comp]
    exact sameClass_pointMapOf hX h
  obtain ⟨u, hu₀, hu₁⟩ := exists_paths_of_sameClass hX hs
  have := mono_point x
  obtain ⟨q, hxq, hq⟩ := exists_paths_lift hX x u ψ₀ 0 hu₀
  refine ⟨q ≫ Canon.pathDiagram.eval _ 1, ?_, by rw [← Category.assoc, hxq, hu₁], ?_⟩
  · subst hq
    exact Canon.mapSpace.π₀_mk_ofHom_of_homotopy (homotopyOf q)
      (fun j ↦ homotopyOf_vertex q 0 j) fun j ↦ homotopyOf_vertex q 1 j
  · subst hq
    have hH := Canon.pathDiagram.isInjectivelyFibrant hX
    have hev : ∀ v q, IsWeakEquivalence ((Canon.pathDiagram.eval (hubPlace.op ⋙ X) v).app q) :=
      fun v q ↦ (Bridge.isWeakEquivalence_iff _).1
        (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval (fun d ↦ hX.kanComplex_obj d) v q)
    have kX : ∀ s a, SSet.KanComplex (((X.cells 1).obj s).obj a) := fun s a ↦
      haveI : SSet.KanComplex (((stepSpace (hubPlace.op ⋙ X)).obj s).obj a) :=
        hX.kanComplex_obj _
      haveI : IsIso (((hubTransport X).app s).app a) :=
        Functor.map_isIso X (hubShift s.unop a.unop).hom.op
      kanComplex_of_isIso (inv (((hubTransport X).app s).app a))
    have key : ∀ v, IsCartesianOnEdges (stepSpaceMap q) ↔
        IsCartesianOnEdges (hubReading (q ≫ Canon.pathDiagram.eval _ v)) := fun v ↦
      isCartesianOnEdges_iff_of_square (p := 𝟙 _)
        (q := hubReading (Canon.pathDiagram.eval (hubPlace.op ⋙ X) v)) (Category.id_comp _).symm
        (fun _ _ ↦ isWeakEquivalence_id _) (fun s a ↦ isWeakEquivalence_hubReading (hev v) s a)
        (fun _ _ ↦ hH.kanComplex_obj _) (fun _ _ ↦ kC _) kX (fun _ _ ↦ kC _)
    exact fun h₀ ↦ (key 1).1 ((key 0).2 h₀)

end FusionFieldTheory.CosliceTwo
