import Canon.Lemmas.CobordismLow.DimensionOne.BarPairing
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.CobordismProgram.HalfDualizable.LevelCells
import Canon.Lemmas.CobordismProgram.HalfDualizable.OneObject

/-!
# Adjoint arrows of a bar construction are duals

For a symmetric monoidal Segal space `C` whose value at `0` is a point, the bar construction is a
2-category with one object whose arrows are the objects of `C`.  An arrow is right adjoint to
another with fixed ends exactly when the two objects have an exact pairing.

## Main definitions and results

* `CobordismProgram.arrowObject C f`: the object of an arrow of the bar construction.
* `CobordismProgram.isRightAdjointArrow_deloopingSpace_iff`
* `CobordismProgram.exists_arrowObject_eq`: every object is the object of an arrow.
-/

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)

/-- When the value at `0` has at most one point in every degree, so do the levels of the bar
construction with first index `0`, which are that value. -/
theorem subsingleton_deloopingSpace
    (h : ∀ k d, Subsingleton (((C.obj (0 : ℕ)).obj k).obj d))
    (b : (Fin 1 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    Subsingleton (((((splitFirst 1).obj (deloopingSpace C)).obj (op ⦋0⦌)).obj b).obj d) :=
  h _ d

/-- The object of `C` of an arrow of its bar construction. -/
def arrowObject {a b : ((truncation 1 1).obj (deloopingSpace C)).Obj}
    (f : (((truncation 1 1).obj (deloopingSpace C)).homSpace a b).Obj) :
    (C.obj (1 : ℕ)).Obj :=
  ((C.obj (1 : ℕ)).map (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 1 ⟶ fun j : Fin 1 => (consFunctor 1).obj (⦋1⦌, fun _ => ⦋0⦌) j.succ))).app
    (op ⦋0⦌) (levelPoint (deloopingSpace C) f)

/-- Among the cells the level point of an arrow is the arrow of its object. -/
theorem pairLevelsCellsIso_levelPoint {a b : ((truncation 1 1).obj (deloopingSpace C)).Obj}
    (f : (((truncation 1 1).obj (deloopingSpace C)).homSpace a b).Obj) :
    (((pairLevelsCellsIso (deloopingSpace C)).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (levelPoint (deloopingSpace C) f) =
      deloopingArrow C (arrowObject C f) := by
  let ι : (fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ) ⟶
      fun j : Fin 1 => (consFunctor 1).obj (⦋1⦌, fun _ => ⦋0⦌) j.succ :=
    fun j => (cellIndexConsIso.hom.app (⦋1⦌, ⦋0⦌)) j.succ
  let γ : zeroIndex 1 ⟶ fun j : Fin 1 => (consFunctor 1).obj (⦋1⦌, fun _ => ⦋0⦌) j.succ :=
    fun _ => SimplexCategory.const ⦋0⦌ _ 0
  have hι : ι = toZero (fun i : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) i.succ) ≫ γ := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
  change ((C.obj (1 : ℕ)).map ι.op).app (op ⦋0⦌)
      (((C.map (SegalGamma.ofSimplex.map (𝟙 (op ⦋1⦌)))).app _).app (op ⦋0⦌)
        (levelPoint (deloopingSpace C) f)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, hι, op_comp,
    Functor.map_comp]
  rfl

/-- Every object is that of an arrow of the bar construction from its object to itself. -/
theorem exists_arrowObject_eq (h : ∀ k d, Subsingleton (((C.obj (0 : ℕ)).obj k).obj d))
    (a : ((truncation 1 1).obj (deloopingSpace C)).Obj) (x : (C.obj (1 : ℕ)).Obj) :
    ∃ f : (((truncation 1 1).obj (deloopingSpace C)).homSpace a a).Obj, arrowObject C f = x := by
  let K : Fin 2 → SimplexCategory :=
    (appendZeroFunctor 1 1).obj ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  let z := ((C.obj (1 : ℕ)).map (toZero fun j : Fin 1 => K j.succ).op).app (op ⦋0⦌) x
  refine ⟨hoPullback.vertex (z :) (SSet.yonedaEquiv (𝟙 Δ[0]))
    (Prod.ext ((h _ _).elim _ _) ((h _ _).elim _ _)), ?_⟩
  unfold arrowObject levelPoint
  erw [hoPullback.fst_app_vertex]
  change ((C.obj (1 : ℕ)).map _).app (op ⦋0⦌)
    (((C.obj (1 : ℕ)).map (Quiver.Hom.op fun j : Fin 1 => levelRelabel ⦋1⦌ j.succ)).app (op ⦋0⦌)
      (((C.map (SegalGamma.ofSimplex.map (𝟙 (op ⦋1⦌)))).app _).app (op ⦋0⦌) z)) = x
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  change ((C.obj (1 : ℕ)).map (toZero fun j : Fin 1 => K j.succ).op ≫
    (C.obj (1 : ℕ)).map (Quiver.Hom.op fun j : Fin 1 => levelRelabel ⦋1⦌ j.succ) ≫
      (C.obj (1 : ℕ)).map _).app (op ⦋0⦌) x = x
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  refine (congrArg (fun φ => ((C.obj (1 : ℕ)).map (Quiver.Hom.op φ)).app (op ⦋0⦌) x)
    (hom_zeroIndex_ext _ (𝟙 (zeroIndex 1)))).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

variable {C} (hC : IsSymmetricMonoidal C)
  (h : ∀ k d, Subsingleton (((C.obj (0 : ℕ)).obj k).obj d))

include hC h in
/-- **Adjoint arrows of the bar construction are duals.** -/
theorem isRightAdjointArrow_deloopingSpace_iff
    {a b : ((truncation 1 1).obj (deloopingSpace C)).Obj}
    (f : (((truncation 1 1).obj (deloopingSpace C)).homSpace a b).Obj)
    (g : (((truncation 1 1).obj (deloopingSpace C)).homSpace b a).Obj) :
    letI := (hoSymmMonoidal hC).1
    IsRightAdjointArrow (deloopingSpace C) f g ↔
      Nonempty (ExactPairing (hoCat.mk (arrowObject C f)) (hoCat.mk (arrowObject C g))) := by
  have h' : IsRightAdjointArrow (deloopingSpace C) f g ↔
      AdmitsAdjoints.IsAdjointPair ((deloopingSpace C).cells 1)
        (deloopingArrow C (arrowObject C f)) (deloopingArrow C (arrowObject C g)) := by
    rw [isRightAdjointArrow_iff_of_subsingleton _ (subsingleton_deloopingSpace C h) f g,
      ← pairLevelsCellsIso_levelPoint, ← pairLevelsCellsIso_levelPoint]
    refine ⟨CobordismLow.DualLink.isAdjointPair_map _, fun hp => ?_⟩
    have hq := CobordismLow.DualLink.isAdjointPair_map
      (pairLevelsCellsIso (deloopingSpace C)).inv hp
    simp only [← NatTrans.comp_app_apply, ← NatTrans.comp_app, Iso.hom_inv_id] at hq
    exact hq
  rw [h', CobordismLow.DualLink.isAdjointPair_deloopingSpace_iff hC]
  have hP := CobordismLow.DualLink.segalDiagram_hoDiagram hC
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) := hP.monoidalCategory
  let m₀ := (hoSymmMonoidal hC).1
  have hid : ∀ x, (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ))).obj (hoCat.mk x) = hoCat.mk x :=
    fun x => hoCat.map_obj_mk _ x
  constructor
  · rintro ⟨W, ⟨c⟩, ⟨i⟩, ⟨j⟩⟩
    obtain ⟨p⟩ := CobordismLow.DualLink.nonempty_exactPairing_of_adjunctionData hP c
    obtain ⟨br⟩ := @InducedComparisons.nonempty_braided_map C C m hP.symmetricCategory
      (CobordismLow.DualLink.nonempty_inducedComparisons_hoDiagram hC) hC
      m₀ (hoSymmMonoidal hC).2 (hoSymmMonoidal_nonempty_comparisons hC) (𝟙 C)
    have q := @Functor.Monoidal.mapExactPairing _ _ m _ _ m₀
      (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ))) br.toMonoidal _ _
      (@exactPairingCongr _ _ m _ _ _ _ p i.symm j.symm)
    rw [hid, hid] at q
    exact ⟨q⟩
  · rintro ⟨p⟩
    refine CobordismLow.DualLink.exists_adjunctionData_of_exactPairing hP _ _ ?_
    obtain ⟨br⟩ := @InducedComparisons.nonempty_braided_map C C m₀ (hoSymmMonoidal hC).2
      (hoSymmMonoidal_nonempty_comparisons hC) hC m hP.symmetricCategory
      (CobordismLow.DualLink.nonempty_inducedComparisons_hoDiagram hC) (𝟙 C)
    have q := @Functor.Monoidal.mapExactPairing _ _ m₀ _ _ m
      (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ))) br.toMonoidal _ _ p
    rw [hid, hid] at q
    exact ⟨q⟩

end CobordismProgram
