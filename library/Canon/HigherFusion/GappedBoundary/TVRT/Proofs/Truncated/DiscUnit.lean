/-
The value of a theory at the disc is a unit.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.DiscAdjunction
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.UnitArrow

/-!
# The value of a theory at the disc

The disc fills the bounding circle, which is cut into two arcs.  A framed field theory in a
symmetric monoidal complete target takes one of them to a right adjoint, and the disc to the unit of
the adjunction.

## Main statements

* `FurtherProofs.TVRT.exists_unitCounitCellOf_disc`: the disc is the unit of an adjunction cell.
* `FurtherProofs.TVRT.exists_isUnitArrow_disc`: the disc is a unit.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  HigherBord HigherFusion HigherFusion.Arm FurtherTheory BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open CobordismGeneral.Algebras (exists_unitCounitCellOf_of_π₀_eq exists_unitCounitCellOf_of_map
  ReflectsArrows)

noncomputable section

namespace FurtherProofs.TVRT

/-- The values of a theory at the arc and the disc are the right adjoint and the unit of an
adjunction cell. -/
theorem exists_unitCounitCellOf_disc {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
    ∃ (z : levelPoint ((D.obj (1 : ℕ)).cells 1) 4) (η ε : HoArrow (((D.obj (1 : ℕ)).cells 1) _⦋1⦌)),
      UnitCounitCellOf ((D.obj (1 : ℕ)).cells 1) z η ε ∧
      SSet.π₀.mk (arrowPoint (D.obj (1 : ℕ))
          ((symmMonoidalFun.evalAt D (op _) mirrorArcCell).app (op ⦋0⦌) Z)) =
        SSet.π₀.mk (edgeOf ((D.obj (1 : ℕ)).cells 1) z 2 3) ∧
      η.edgeClass = SSet.π₀.mk (((cellsLevel (D.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt D (op _) discVertex).app (op ⦋0⦌) Z)) := by
  obtain ⟨P, u', f, hP, hPf, -, hu, huf⟩ := exists_theory_model hD Z
  let R : Canon.MultiSimplicialSpace.{0} 3 := P.level 1
  let φ : D.obj (1 : ℕ) ⟶ R := u'.app (1 : ℕ)
  let Φ : (Canon.PBordFr 3).level 1 ⟶ R :=
    { app := fun K => f.app (⟨1⟩, K)
      naturality := fun K K' a =>
        f.naturality (X := (⟨1⟩, K)) (Y := (⟨1⟩, K')) (𝟙 _, a) }
  have hR : Canon.IsInjectivelyFibrant R := Canon.GammaSpace.isInjectivelyFibrant_level hPf 1
  have hS : ∀ l, (Canon.MultiSimplicialSpace.direction (n := 3) R 0 l).IsSegalSpace := fun l =>
    (hP.isComplete 1).toIsNFoldSegalSpace.isSegal 0 l
  have hRc : IsCompleteNFoldSegal (n := 3) R := isCompleteNFoldSegal_of_canon (hP.isComplete 1)
  obtain ⟨z, η, ε, hz, h₂₃, hη⟩ := exists_disc_unitCounitCellOf hR hS Φ
  have kD : ∀ k, SSet.KanComplex ((D.obj (1 : ℕ)).obj k) := fun k => (hD.2 (1 : ℕ)).2.1 k.unop
  have kR : ∀ k, SSet.KanComplex (R.obj k) := fun k => hRc.2.1 k.unop
  have hφ : ∀ a b, IsWeakEquivalence (((cellsMap 1 φ).app a).app b) := fun a b => hu (1 : ℕ) _
  obtain ⟨t, ht⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨zD, rfl⟩ := t.mk_surjective
  rw [SSet.mapπ₀_mk] at ht
  obtain ⟨η', ε', hz', hη', -⟩ := exists_unitCounitCellOf_of_π₀_eq (fun _ _ => kR _) ht.symm hz
  have hrefl : ∀ a, ReflectsArrows ((cellsMap 1 φ).app a) := fun a =>
    .of_isWeakEquivalence (fun _ => kD _) (fun _ => kR _) (hφ a)
  obtain ⟨ηD, εD, hzD, hηD, -⟩ := exists_unitCounitCellOf_of_map (cellsMap 1 φ) (hrefl _) (hrefl _)
    hz'
  refine ⟨zD, ηD, εD, hzD, ?_, ?_⟩
  · refine (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine ((congrArg SSet.π₀.mk (arrowPoint_objMap φ _)).symm.trans
      (π₀_mk_arrowPoint_congr (huf 1 _ mirrorArcCell).symm)).trans (h₂₃.symm.trans ?_)
    have e := congrArg (SSet.mapπ₀ (((NUpleSimplicialSpace.cells (N := 3) 1 R).map
      (SimplexCategory.mkOfLe (2 : Fin 5) (2 ⊔ 3) le_sup_left).op).app (op ⦋0⦌))) ht
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    exact ((congrArg SSet.π₀.mk (edgeOf_map (cellsMap 1 φ) zD 2 3).symm).trans e).symm
  · refine (hφ (op ⦋1⦌) (op ⦋1⦌)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk]
    have e₁ : SSet.mapπ₀ (((cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋1⦌)) ηD.edgeClass =
        SSet.π₀.mk ((R.map discCellHom.op).app (op ⦋0⦌) ((Φ.app (op discLevel)).app (op ⦋0⦌)
          (((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc))) :=
      (CobordismGeneral.Algebras.edgeClass_map _ _).symm.trans
        ((congrArg HoArrow.edgeClass hηD).trans (hη'.trans hη))
    refine e₁.trans ?_
    have e₂ : (R.map discLevelHom.op).app (op ⦋0⦌) ((Φ.app (op discLevel)).app (op ⦋0⦌)
          (((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc)) =
        (Φ.app (op _)).app (op ⦋0⦌) ((framedRestrict 3 1 (op _)).app (op ⦋0⦌) discVertex) := by
      refine (congrArg (fun t => t.app (op ⦋0⦌)
        (((framedRestrict 3 1 (op discLevel)).app (op ⦋0⦌)) boundingDisc))
          (Φ.naturality discLevelHom.op)).symm.trans ?_
      exact congrArg ((Φ.app _).app (op ⦋0⦌)) (congrArg (fun t => t.app (op ⦋0⦌) boundingDisc)
        (((framedComparison 3).app (1 : ℕ)).naturality discLevelHom.op)).symm
    have e₃ : ∀ x, (R.map discCellHom.op).app (op ⦋0⦌) x =
        ((cellsLevel (n := 1) R (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          ((R.map discLevelHom.op).app (op ⦋0⦌) x) := fun x => by
      refine Eq.trans ?_ (HigherCat.Bridge.map_map_app R _ _ _).symm
      refine congrArg (fun m => (R.map (Quiver.Hom.op m)).app (op ⦋0⦌) x) (funext fun i => ?_)
      fin_cases i
      · rfl
      · rfl
      · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
    rw [e₃, e₂]
    refine (π₀_mk_app_eq ((cellsLevel (n := 1) R (op ⦋1⦌)).app (op ⦋1⦌))
      (huf 1 _ discVertex)).trans ?_
    exact congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt D (op _) discVertex).app (op ⦋0⦌) Z)))
        (cellsLevel_comp_cellsMap φ (op ⦋1⦌) (op ⦋1⦌))

set_option maxHeartbeats 400000 in
-- elaboration unfolds the levels of the mapping objects
/-- **The disc is the unit of the adjunction of the two arcs of the bounding circle.** -/
theorem exists_isUnitArrow_disc {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
    ∃ (u p : (D.obj (1 : ℕ)).Obj) (c : ((D.obj (1 : ℕ)).homSpace u p).Obj)
      (a : ((D.obj (1 : ℕ)).homSpace p u).Obj) (w : ((D.obj (1 : ℕ)).homSpace u u).Obj)
      (τ : (arrowSpan (n := 0) (hD.2 (1 : ℕ)) u p u).Point c a w)
      (η : hoCat (((D.obj (1 : ℕ)).homSpace u u).homSpace ((D.obj (1 : ℕ)).idHom u) w)),
      IsUnitArrow (n := 0) (hD.2 (1 : ℕ)) τ η ∧
      SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) p u) a) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) Arm.mirrorArcCell).app (op ⦋0⦌) Z) ∧
      SSet.π₀.mk (objMap (doubleArrowMap (D.obj (1 : ℕ)) ((D.obj (1 : ℕ)).idHom u) w) η.as) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) discVertex).app (op ⦋0⦌) Z) := by
  obtain ⟨z, η₀, ε₀, h, hq, hd⟩ := exists_unitCounitCellOf_disc hD Z
  obtain ⟨u, p, c, a, w, τ, η, hη, ha, e⟩ :=
    exists_isUnitArrow_of_unitCounitCellOf (n := 0) (hD.2 (1 : ℕ)) h _ hq _ hd
  refine ⟨u, p, c, a, w, τ, η, hη, ha, ?_⟩
  dsimp only [Nat.reduceAdd] at e
  delta doubleArrowMap
  exact e

end FurtherProofs.TVRT
