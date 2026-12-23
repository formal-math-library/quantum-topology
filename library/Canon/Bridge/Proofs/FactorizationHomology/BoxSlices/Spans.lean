import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Mixed
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Good
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.LargeSections

/-!
# Colimits on disjoint boxes and on their unions

Let a map out of families of opens of `ℝⁿ` send the maps of disjoint boxes to their unions to
coCartesian edges. Then its cocones on the disjoint boxes of a set `L` inside the opens are colimits
exactly when the diagram of its values at the opens is extended from the unions of these boxes.

See more: Lurie, *Higher algebra*, 5.4.5.

## Main definitions and results

* `FactorizationHomology.IsBoxMultiplicative`
* `FactorizationHomology.forall_isColimitCylinder_boxesInCocone_iff`
* `FactorizationHomology.valueDiagram_evalFibre`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace Set
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} (L : Set (RnBox n))

namespace BoxesIn

variable {X Y : SSet.{u}}

/-- Being extended from boxes does not change along a categorical equivalence. -/
theorem isExtendedFromBoxes_comp_iff [SSet.Quasicategory X] [SSet.Quasicategory Y] {f : X ⟶ Y}
    (hf : SSet.IsCategoricalEquivalence_o f)
    (G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ X) :
    IsExtendedFromBoxes L (G ≫ f) ↔ IsExtendedFromBoxes L G :=
  forall_congr' fun U => by
    have e : Canon.coneCylinder (G ≫ f) (spanFunctor (boxesInside L U)) (span_le U) =
        Canon.coneCylinder G (spanFunctor (boxesInside L U)) (span_le U) ≫ f := by
      simp only [Canon.coneCylinder, Category.assoc]
    rw [e]
    exact isColimitCylinder_comp_iff_of_isCategoricalEquivalence hf
      (Canon.ι₁_coneCylinder G _ _)

end BoxesIn

variable {L}

namespace Mixed

/-- The boxes of a whole choice are disjoint. -/
theorem pairwise_disjoint_family (s : BoxesIn L) :
    Pairwise fun a a' => Disjoint ((family.{u} (.ofBoxes s)).mem a : Set (ULift.{u} (Fin n → ℝ)))
      ((family.{u} (.ofBoxes s)).mem a') :=
  fun _ _ hne => (ActiveBoxes.disjoint_tuple (wholeChoice.{u} s)
    (Subsingleton.elim (α := Fin 1) _ _) hne).preimage ULift.down

/-- The union of the boxes of a whole choice. -/
theorem iSup_family (s : BoxesIn L) :
    ⨆ a, (family.{u} (.ofBoxes s)).mem a = BoxesIn.liftOpens n (BoxesIn.span s) := by
  refine le_antisymm (iSup_le fun a => ?_) ?_
  · exact (toOpen (.ofBoxes s) (BoxesIn.span s)
      (show BoxesIn.span s ≤ BoxesIn.span s from le_rfl)).2.1 a (0 : Fin 1) rfl
  · intro y (hy : y.down ∈ (BoxesIn.span s : Set (Fin n → ℝ)))
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    refine Opens.mem_iSup.2 ⟨ActiveBoxes.place (wholeChoice.{u} s) ⟨(0 : Fin 1), c⟩, ?_⟩
    show y ∈ ((ActiveBoxes.tuple (wholeChoice.{u} s)).box
      (ActiveBoxes.place (wholeChoice.{u} s) ⟨(0 : Fin 1), c⟩)).openSet
    rw [ActiveBoxes.box_place]
    exact hc

end Mixed

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  (b : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ elements q)
  (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = OpenFam.proj _)

/-- A map into the elements sends the maps of families of disjoint boxes to their unions to
coCartesian edges. -/
def IsBoxMultiplicative : Prop :=
  ∀ (s : BoxTuple n) (hs : Pairwise fun a a' =>
      Disjoint (((BoxTuple.toOpenFam.{u} n).obj s).mem a : Set (ULift.{u} (Fin n → ℝ)))
        (((BoxTuple.toOpenFam.{u} n).obj s).mem a')),
    IsCoCartesianEdge q ((b ≫ elementsToTotal q).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.toUnion _ hs)))

include hb in
/-- A map into the elements is equivalent to the map of its section. -/
theorem areNaturallyEquivalentOver_openSection (hq : IsSymmetricMonoidal q) :
    AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (b ≫ elementsToRelativeNerve q)
      (mapOfSection (p := OpenFam.proj _) (openSection b hb)) := by
  have := quasicategory_relativeNerve_finPtd (straighten q) fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
  show AreNaturallyEquivalentOver _ _ (mapOfSection (sectionOfMap _ hb))
  rw [mapOfSection_sectionOfMap _ hb]
  exact AreNaturallyEquivalentOver.refl_of_quasicategory _ _

include hb in
/-- The diagram of a map inverts the arrows that the map sends to coCartesian edges. -/
theorem isEquivalenceEdge_sectionDiagram_app (hq : IsSymmetricMonoidal q) {J : Type}
    [SmallCategory J] (G : J ⥤ OpenFam (ULift.{u} (Fin n → ℝ))) {c : SegalGamma}
    (β : G ⋙ openFamIndex _ ⟶ (Functor.const J).obj c) {i j : J} (f : i ⟶ j)
    (hf : IsCoCartesianEdge q
      ((b ≫ elementsToTotal q).app (op ⦋1⦌) (ComposableArrows.mk₁ (G.map f)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((sectionDiagram (openFamIndex _) (openSection b hb) G β).app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁ f⟩)) := by
  have e : (ComposableArrows.mk₁ f ⋙ G : ComposableArrows _ 1) =
      ComposableArrows.mk₁ (G.map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hc : IsCoCartesianEdge q ((b ≫ elementsToTotal q).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f ⋙ G : ComposableArrows _ 1)) := by rwa [e]
  exact isEquivalenceEdge_val_of_isCoCartesianEdge (p := OpenFam.proj _) hq
    (Φ := sectionOfMap _ hb) (areNaturallyEquivalentOver_openSection b hb hq) hc (c := c)
    (β.app ((ComposableArrows.mk₁ f).obj (Fin.last _)))

/-- At an inequality the diagram of a map inverts what the map sends to coCartesian edges. -/
theorem isEquivalenceEdge_edgeAt_mixedDiagram (hq : IsSymmetricMonoidal q) {x y : Mixed L}
    (h : x ≤ y) (hf : IsCoCartesianEdge q ((b ≫ elementsToTotal q).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Mixed.hom.{u} x y h)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Canon.edgeAt (mixedDiagram L b hb) h)) :=
  isEquivalenceEdge_sectionDiagram_app b hb hq (Mixed.toOpenFam L) (Mixed.leg L) (homOfLE h) hf

/-- The diagram of a multiplicative map inverts the inequality of a family of boxes and its
union. -/
theorem isEquivalenceEdge_edgeAt_span (hq : IsSymmetricMonoidal q) (hm : IsBoxMultiplicative b)
    (s : BoxesIn L) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Canon.edgeAt (mixedDiagram L b hb)
      (show Mixed.ofBoxes s ≤ Mixed.ofOpen (BoxesIn.span s) from le_refl (BoxesIn.span s)))) := by
  refine isEquivalenceEdge_edgeAt_mixedDiagram b hb hq _ ?_
  have key : ∀ {x : OpenFam (ULift.{u} (Fin n → ℝ))}
      (hx : Pairwise fun a a' => Disjoint (x.mem a : Set (ULift.{u} (Fin n → ℝ))) (x.mem a'))
      {W : Opens (ULift.{u} (Fin n → ℝ))} (_ : ⨆ a, x.mem a = W) (φ : x ⟶ OpenFam.single.obj W),
      (∀ a, φ.1 a = some (0 : Fin 1)) →
      IsCoCartesianEdge q ((b ≫ elementsToTotal q).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (x.toUnion hx))) →
      IsCoCartesianEdge q ((b ≫ elementsToTotal q).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
    intro x hx W e φ hφ h
    subst e
    rwa [show φ = x.toUnion hx from Subtype.ext (funext hφ)]
  exact key (Mixed.pairwise_disjoint_family s) (Mixed.iSup_family s) _ (fun _ => rfl)
    (hm _ (Mixed.pairwise_disjoint_family s))

variable (L)

/-- The value of the diagram at an open is the value of the map there. -/
theorem valueAt_mixedDiagram (U : Opens (Fin n → ℝ)) :
    Canon.valueAt (mixedDiagram L b hb) (Mixed.opens L U) =
      openValue b hb (BoxesIn.liftOpens n U) := by
  refine (sectionDiagram_app_mk₀ _ _ _ _ _).trans ?_
  refine congrArg (vertexValue (nerveProj (openFamIndex _)) (openSection b hb)
    (ComposableArrows.mk₀ (OpenFam.single.obj (BoxesIn.liftOpens n U)))) ?_
  refine (Category.comp_id _).trans ((congrArg FinPtd.toSegal.map ?_).trans
    (FinPtd.toSegal.map_id _))
  exact funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The diagram on single opens at an open. -/
theorem valueAt_valueDiagram (U : Opens (Fin n → ℝ)) :
    Canon.valueAt (valueDiagram L b hb) U = Canon.valueAt (mixedDiagram L b hb) (Mixed.opens L U) :=
  congrArg ((mixedDiagram L b hb).app _)
    (ULift.ext _ _ (Canon.functor_ext_thin fun i => by fin_cases i; rfl))

/-- **Colimits on boxes and on unions.** The cocones of a multiplicative map on the disjoint boxes
inside all opens are colimits exactly when its diagram on opens is extended from boxes. -/
theorem forall_isColimitCylinder_boxesInCocone_iff (hq : IsSymmetricMonoidal q)
    (hm : IsBoxMultiplicative b) :
    (∀ W, SSet.IsColimitCylinder (boxesInCocone L b hb W) (openValue b hb W)) ↔
      BoxesIn.IsExtendedFromBoxes L (valueDiagram L b hb) := by
  have : SSet.Quasicategory (oneValue n q) :=
    quasicategory_straightenObj hq.isCoCartesianFibration _
  refine (Equiv.forall_congr (BoxesIn.liftOpens.{u} n).toEquiv fun {U} => ?_).symm
  show _ ↔ SSet.IsColimitCylinder (boxesInCocone L b hb (BoxesIn.liftOpens n U))
    (openValue b hb (BoxesIn.liftOpens n U))
  rw [boxesInCocone_eq_coneCylinder, ← valueAt_mixedDiagram L]
  refine Iff.trans ?_ (Canon.isColimitCylinder_coneCylinder_iff_of_le (mixedDiagram L b hb)
    (Mixed.boxes L (U : Set (Fin n → ℝ)))
    (BoxesIn.spanFunctor (boxesInside L U) ⋙ (Mixed.opens L).monotone.functor)
    (d := Mixed.opens L U) (fun s => le_refl (BoxesIn.span s))
    (fun s => BoxesIn.span_le U s) fun s => ?_).symm
  · exact Iff.of_eq (congrArg₂ SSet.IsColimitCylinder
      (Canon.coneCylinder_map (mixedDiagram L b hb) (Mixed.opens L)
        (BoxesIn.spanFunctor (boxesInside L U)) fun s => BoxesIn.span_le U s)
      (valueAt_valueDiagram L b hb U))
  · exact isEquivalenceEdge_edgeAt_span b hb hq hm _

section Fibre

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  (b : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ elements C.proj)
  (hb : (b ≫ elementsToRelativeNerve C.proj) ≫ relativeNerveBase (straighten C.proj) =
    OpenFam.proj _)
  (hA : (b ≫ elementsToTotal C.proj) ≫ C.proj = OpenFam.proj _)

/-- **The diagram on opens.** Evaluation into the fibre at one point turns the diagram on single
opens into the values of the map. -/
theorem valueDiagram_evalFibre :
    valueDiagram L b hb ≫ evalFibre C.proj
        (FinPtd.ofSegal.{u}.obj ((openFamIndex _).obj ((BoxesIn.singleOpen.{u} n).obj ⊤))) =
      BoxesIn.opensDiagram (b ≫ elementsToTotal C.proj) hA := by
  refine (cancel_mono (underlying C.proj).ι).1 (SSet.hom_ext fun m =>
    ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine (sectionDiagram_single_evalFibre b hb (BoxesIn.liftOpens.{u} n).monotone.functor
    (Functor.whiskerLeft (Mixed.opens L).monotone.functor (Mixed.leg L)) (fun U => ?_) y).trans rfl
  refine (Category.comp_id _).trans ((congrArg FinPtd.toSegal.map ?_).trans
    (FinPtd.toSegal.map_id _))
  exact funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- **Colimits on boxes and codescent data.** The cocones of a multiplicative map on the disjoint
boxes inside all opens are colimits exactly when its values at the opens are extended from
boxes. -/
theorem forall_isColimitCylinder_boxesInCocone_iff_opensDiagram (hm : IsBoxMultiplicative b) :
    (∀ W, SSet.IsColimitCylinder (boxesInCocone L b hb W) (openValue b hb W)) ↔
      BoxesIn.IsExtendedFromBoxes L (BoxesIn.opensDiagram (b ≫ elementsToTotal C.proj) hA) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have : SSet.Quasicategory (oneValue n C.proj) := quasicategory_straightenObj hc _
  refine (forall_isColimitCylinder_boxesInCocone_iff L b hb C.isSymmetricMonoidal hm).trans ?_
  rw [← valueDiagram_evalFibre L b hb hA]
  have := hc.1
  exact (@BoxesIn.isExtendedFromBoxes_comp_iff n L (oneValue n C.proj) _ _
    (quasicategory_fibre C.proj _) _
    (SSet.isCategoricalEquivalence_of_rlp (rlp_evalFibre hc _)) _).symm

end Fibre

end FactorizationHomology

end
