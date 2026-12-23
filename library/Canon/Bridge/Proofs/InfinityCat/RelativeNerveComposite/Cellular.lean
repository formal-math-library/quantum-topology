import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Sections
import Canon.InfinityCat.RelativeTensor
import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor

/-!
# Algebras over cellular objects in a relative nerve

A section over the cellular maps into `[2]` gives a map over the base from the cellular objects
over `[2]` into the relative nerve, an algebra exactly when the section carries inert maps to
equivalences.

## Main results

* `InfinityCat.cellAlg`
* `InfinityCat.isDeltaAlg_cellAlg_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open HigherCat.Bridge (diagramBase overUp overDown)
open Canon (NerveSection MultiSimplex)

namespace InfinityCat

/-- The cellular maps into `[2]`, without the universe of the objects. -/
def cellDown : DeltaN.CellOver.{u} DeltaN.two ⥤ MultiSimplex.CellularOver MultiSimplex.two :=
  ObjectProperty.lift _ ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ overDown DeltaN.two)
    fun X => X.property

/-- The cellular maps into `[2]`, with their objects lifted. -/
def cellUp : MultiSimplex.CellularOver MultiSimplex.two ⥤ DeltaN.CellOver.{u} DeltaN.two :=
  ObjectProperty.lift _ ((MultiSimplex.cellularOver MultiSimplex.two).ι ⋙ overUp DeltaN.two)
    fun X => X.property

/-- The chains of cellular maps into `[2]` in the two universes. -/
def cellChainIso : NDelta.cellOver.{u} DeltaN.two ≅
    SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.CellularOver MultiSimplex.two)ᵒᵖ) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x ⋙ cellDown.op⟩
      invFun := fun y => y.down ⋙ cellUp.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

/-- The projection of the cellular maps into `[2]`. -/
abbrev cellularChains : nerve (MultiSimplex.CellularOver MultiSimplex.two)ᵒᵖ ⟶
    nerve (MultiSimplex 1)ᵒᵖ :=
  nerveMap (ObjectProperty.ι _ ⋙ Over.forget MultiSimplex.two :
    MultiSimplex.CellularOver MultiSimplex.two ⥤ MultiSimplex 1).op

variable {F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}}

/-- The map over the base given by a section over the cellular maps into `[2]`. -/
abbrev cellAlg (s : NerveSection cellularChains F) :
    NDelta.cellOver.{u} DeltaN.two ⟶ Canon.relativeNerve F :=
  cellChainIso.hom ≫ (Canon.RelativeNerve.sectionEquiv s).1

theorem cellAlg_diagramBase (s : NerveSection cellularChains F) :
    cellAlg s ≫ diagramBase F = NDelta.cellOverProj.{u} DeltaN.two :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A map over the base comes from a section. -/
theorem exists_cellAlg_eq (A : NDelta.cellOver.{u} DeltaN.two ⟶ Canon.relativeNerve F)
    (hA : A ≫ diagramBase F = NDelta.cellOverProj.{u} DeltaN.two) :
    ∃ s : NerveSection cellularChains F, cellAlg s = A := by
  refine ⟨Canon.RelativeNerve.sectionEquiv.symm ⟨cellChainIso.inv ≫ A, fun m x => ?_⟩, ?_⟩
  · exact congrArg (fun y : ComposableArrows (DeltaN.{u} 1)ᵒᵖ m.unop.len =>
      y ⋙ (HigherCat.Bridge.downFunctor 1).op)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA m) (cellChainIso.inv.app m x))
  · show cellChainIso.hom ≫ (Canon.RelativeNerve.sectionEquiv _).1 = A
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- Every edge of the cellular objects is coCartesian over the base. -/
theorem isCoCartesianEdge_cellOverProj {x y : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ} (f : x ⟶ y) :
    IsCoCartesianEdge (NDelta.cellOverProj.{u} DeltaN.two) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff
    ((DeltaN.cellular.{u} DeltaN.two).ι ⋙ Over.forget _).op f).2 ?_
  intro z g w hw
  have hw' : w.unop ≫ f.unop.hom.left = g.unop.hom.left := congrArg Quiver.Hom.unop hw
  have hw'' : w.unop ≫ y.unop.obj.hom = z.unop.obj.hom :=
    (congrArg (w.unop ≫ ·) (Over.w f.unop.hom).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.unop.obj.hom) hw').trans (Over.w g.unop.hom)))
  refine ⟨(ObjectProperty.homMk (Over.homMk w.unop hw'') : z.unop ⟶ y.unop).op, ⟨rfl, ?_⟩, ?_⟩
  · exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hw'))
  · rintro h' ⟨hh', -⟩
    exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (congrArg Quiver.Hom.unop hh')))

variable [hF : ∀ c, Quasicategory (F.obj c)]

/-- The map of a section over the cellular maps is an algebra exactly when the section carries
inert maps to equivalences. -/
theorem isDeltaAlg_cellAlg_iff (s : NerveSection cellularChains F) :
    IsDeltaAlg (NDelta.cellOverProj.{u} DeltaN.two) (diagramBase F) (cellAlg s) ↔
      s.PreservesCocartesian (MultiSimplex.inert 1) := by
  refine ⟨fun h e _ he => ?_, fun h => ⟨cellAlg_diagramBase s, fun e _ he => ?_⟩⟩
  · have hc : IsCoCartesianEdge (NDelta.cellOverProj.{u} DeltaN.two) (e ⋙ cellUp.{u}.op) := by
      obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (e ⋙ cellUp.{u}.op :
        ComposableArrows (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ 1)
      rw [hf]
      exact isCoCartesianEdge_cellOverProj f
    refine (isCocartesianEdge_ofSectionApp_iff s e).1
      ((isCoCartesianEdge_diagramBase_iff _).1 (h.2 (e ⋙ cellUp.{u}.op) hc ?_))
    exact (DeltaN.isInert_iff_multiSimplex _).2 he
  · refine (isCoCartesianEdge_diagramBase_iff _).2 ((isCocartesianEdge_ofSectionApp_iff s
      (e ⋙ cellDown.op : ComposableArrows _ 1)).2 ?_)
    exact h _ (isStronglyCocartesian_ι_forget_op _ _ _) ((DeltaN.isInert_iff_multiSimplex _).1 he)

end InfinityCat
