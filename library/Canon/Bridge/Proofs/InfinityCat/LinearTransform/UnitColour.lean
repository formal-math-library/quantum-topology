import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ModuleAction
import Canon.InfinityCat.MonoidalTensor

/-!
# Unit objects as objects over `{*, 1}`

A unit object of the monoidal infinity-category underlying a symmetric monoidal infinity-category
is the target of a coCartesian arrow out of an empty tuple, hence isomorphic to the unit of the
monoidal homotopy category (Lurie, *Higher algebra*, Remark 2.1.3.10).

## Main results

* `InfinityCat.Operators.nonempty_assocColours_obj_iso_unit`: a unit object is the unit.
* `InfinityCat.leftModuleOfFunctor.nonempty_markedColours_obj_iso_unit`: an object whose marked
  object is a unit object is the unit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- **A unit object is the unit** of the category of objects over `{*, 1}`. -/
theorem nonempty_assocColours_obj_iso_unit
    {a₀ : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (ha : IsMonoidalUnit (associativeMonoidal C.proj) a₀) :
    Nonempty ((assocColours C).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})) a₀) ≅
        𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := by
  obtain ⟨hd, U, y, f, hU, hf⟩ := ha
  obtain ⟨E, -, h₀, hp, hE⟩ := hU.exists_isCoCartesianEdge y
  have := hd.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hf' := (SSet.isInvertibleEdge_iff_isIso_homMk f).1 ((isInvertibleEdge_iff_edge f).1 hf)
  let e : Edge ((associativeMonoidalTotal C.proj).δ 1 E) (U.app _ y).1 := Edge.mk E rfl h₀
  let e' := e.map (pullback.fst C.proj (NDelta.cut 1))
  have hz : (pullback.fst C.proj (NDelta.cut.{u} 1)).app _
      ((associativeMonoidalTotal C.proj).δ 1 E) ∈ (fibre C.proj (NFin.pt 0)).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff C.proj _ _).2 ?_
    refine (congrArg (C.proj.app _)
      (δ_naturality_apply (pullback.fst C.proj (NDelta.cut.{u} 1)) 1 E)).trans ?_
    refine (δ_naturality_apply C.proj 1 _).trans ?_
    refine (congrArg (NFin.{u}.δ 1) (proj_app_fst hp)).trans ?_
    exact ComposableArrows.ext₀ rfl
  let hP := isOperatorCategory_homotopyIndex C
  let X : Colour (homotopyIndex C.proj) := (assocColours C).obj (HomotopyCategory.mk (U.app _ y))
  let g : HomotopyCategory.mk _ ⟶ X.1 := edgeClass C e'
  have hs : selection g = noPoint _ := by
    funext (k : Fin ((homotopyIndex C.proj).obj _).card)
    exact (Fin.cast (congrArg FinPtd.card ((mem_fibre_iff C _).1 hz)) k).elim0
  exact ⟨((assocColours C).mapIso (@asIso _ _ _ _ _ hf')).symm ≪≫
    descIso (f := g) (g := unitOp hP _) (x := X) (y := unitColour hP)
      (isUniversalArrow_edgeClass C (isCoCartesianEdge_fst hE)) (isUniversalArrow_unitOp hP _)
      (hs.trans (selection_unitOp hP _).symm)⟩

end Operators

namespace leftModuleOfFunctor

variable {C : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {g : A ⟶ associativeMonoidalTotal C.proj}

/-- An object whose marked object is equivalent to a unit object is the unit over `{*, 1}`. -/
theorem nonempty_markedColours_obj_iso_unit (hg : g ≫ associativeMonoidal C.proj = p)
    {v : (tensoredUnderlying p (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) _⦋0⦌}
    {a₀ : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (ha : IsMonoidalUnit (associativeMonoidal C.proj) a₀)
    (e : HomotopyCategory.mk
      (V := (truncation 2).obj (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}))
      ((fibreSource hg 0).app _ v) ≅ HomotopyCategory.mk a₀) :
    Nonempty ((markedColours hg).obj (HomotopyCategory.mk v) ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := by
  obtain ⟨i⟩ := nonempty_assocColours_obj_iso_unit ha
  exact ⟨(assocColours C).mapIso e ≪≫ i⟩

end leftModuleOfFunctor

end InfinityCat
