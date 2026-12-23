import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Other.Proofs.HigherCategory.EnAlgebra.Algebra
import Canon.Other.Proofs.Lemmas.Category.SliceCocartesian

/-!
# Algebras in a relative nerve as sections

A section over the maps into `I` gives a map over the base into the relative nerve. The map is an
algebra exactly when the section carries inert maps to equivalences.

## Main results

* `InfinityCat.sectionAlg`
* `InfinityCat.isDeltaAlg_sectionAlg_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open HigherCat.Bridge (diagramBase overUp overChainIso)
open Canon (NerveSection MultiSimplex)

namespace InfinityCat

variable {n : ℕ}

/-- The inert morphisms of the two parts of the library agree. -/
theorem DeltaN.isInert_iff_multiSimplex {X Y : MultiSimplex n} (g : X ⟶ Y) :
    DeltaN.IsInert (show DeltaN.of.{u} X ⟶ DeltaN.of Y from g) ↔ MultiSimplex.IsInert g := by
  refine forall_congr' fun i => ⟨fun h j => ?_, fun h j => ?_⟩
  · have h₁ := h j.succ
    have h₂ := h j.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc] at h₁ h₂
    omega
  · induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have := h j
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega

variable {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {I : Fin n → SimplexCategory}

/-- The map over the base given by a section over the maps into `I`. -/
abbrev sectionAlg (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F) :
    NDelta.over.{u} I ⟶ Canon.relativeNerve F :=
  (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1

theorem sectionAlg_diagramBase
    (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F) :
    sectionAlg s ≫ diagramBase F = NDelta.overProj.{u} I :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The edge of the value of a section is an equivalence exactly when the edge of the relative
nerve is coCartesian. -/
theorem isCocartesianEdge_ofSectionApp_iff {X : SSet.{0}} {J : Type} [SmallCategory J]
    {G : J ⥤ SSet.{u}} {p : X ⟶ nerve J} (s : NerveSection p G) (e : X _⦋1⦌) :
    Canon.RelativeNerve.IsCocartesianEdge (Canon.RelativeNerve.ofSectionApp s e) ↔
      IsEquivalenceEdge_o (Edge.mk' (s.app e)) := by
  have key : ∀ (y : X _⦋1⦌), y = e → ∀ {c : J} (h : (NerveSection.chain p y).right = c),
      IsEquivalenceEdge_o (Edge.mk' ((G.map (eqToHom h)).app (op ⦋1⦌) (s.app y))) ↔
        IsEquivalenceEdge_o (Edge.mk' (s.app e)) := by
    rintro y rfl c rfl
    have e' : (G.map (eqToHom rfl)).app (op ⦋1⦌) (s.app y) = s.app y := by
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]
      rfl
    exact ⟨SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) e',
      SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) e'.symm⟩
  exact key _ (X.map_id_apply _ e) _

variable [hF : ∀ c, Quasicategory (F.obj c)]

/-- The map of a section is an algebra exactly when the section carries inert maps to
equivalences. -/
theorem isDeltaAlg_sectionAlg_iff
    (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) F) :
    IsDeltaAlg (NDelta.overProj.{u} I) (diagramBase F) (sectionAlg s) ↔
      s.PreservesCocartesian (MultiSimplex.inert n) := by
  refine ⟨fun h e _ he => ?_, fun h => ⟨sectionAlg_diagramBase s, fun e _ he => ?_⟩⟩
  · have hc : IsCoCartesianEdge (NDelta.overProj.{u} I) (e ⋙ (overUp.{u} I).op) := by
      obtain ⟨x, y, f, hf⟩ :=
        ComposableArrows.mk₁_surjective (e ⋙ (overUp.{u} I).op :
          ComposableArrows (Over (DeltaN.of.{u} I))ᵒᵖ 1)
      rw [hf]
      exact isCoCartesianEdge_nerveMap_over_forget_op _ f
    refine (isCocartesianEdge_ofSectionApp_iff s e).1
      ((isCoCartesianEdge_diagramBase_iff _).1 (h.2 (e ⋙ (overUp.{u} I).op) hc ?_))
    exact (DeltaN.isInert_iff_multiSimplex _).2 he
  · refine (isCoCartesianEdge_diagramBase_iff _).2 ((isCocartesianEdge_ofSectionApp_iff s
      (e ⋙ (HigherCat.Bridge.overDown I).op : ComposableArrows _ 1)).2 ?_)
    exact h _ (isStronglyCocartesian_forget_op _ _) ((DeltaN.isInert_iff_multiSimplex _).1 he)

end InfinityCat
