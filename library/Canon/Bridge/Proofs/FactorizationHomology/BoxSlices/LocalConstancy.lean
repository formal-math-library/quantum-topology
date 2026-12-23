import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Spans
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Codescent
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.FactorizationHomology.BoxOperad.Algebras

/-!
# Local constancy and codescent from colimits on disjoint boxes

Let a map out of families of opens of `ℝⁿ` send the maps of disjoint boxes to their unions to
coCartesian edges, and also the renumberings of boxes of a basis `L` that keep the flats which the
boxes meet. If it has colimit cocones on the disjoint boxes of `L` inside all opens, it inverts the
inclusions of opens that are weak equivalences of levels of chains of disjoint boxes, and it has
codescent for Weiss families.

See more: Lurie, *Higher algebra*, 5.4.5; Costello and Gwilliam, *Factorization algebras in
quantum field theory* 1, Chapter 6.

## Main results

* `FactorizationHomology.invertsKeepingFlats_opensDiagram`
* `FactorizationHomology.isInvertibleEdge_of_isColimitCylinder_boxesInCocone`
* `FactorizationHomology.weissCodescent_of_isColimitCylinder_boxesInCocone`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace Set
open InfinityCat InfinityCat.Rectification
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}

/-- Refining a whole choice keeps flats if the refinement does. -/
theorem Mixed.keepsFlats_refine' {s t : BoxesIn L} (h : s ⟶ t)
    (hh : BoxTuple.keepsFlats S 𝒯 ((BoxesIn.toBoxTuple L).map h)) :
    BoxTuple.keepsFlats S 𝒯 (ActiveBoxes.refine' (s := Mixed.wholeChoice.{u} s)
      (t := Mixed.wholeChoice.{u} t) (ActiveBoxes.le_def.2 fun _ => leOfHom h)) := by
  have hb := (BoxesIn.reindexing_iff h).1 hh.1
  refine ⟨⟨(ActiveBoxes.place (Mixed.wholeChoice.{u} s)).symm.trans
    ((Equiv.sigmaCongrRight fun _ => Equiv.ofBijective _ hb).trans
      (ActiveBoxes.place (Mixed.wholeChoice.{u} t))), fun _ => rfl⟩, fun a b hab T hT hb => ?_⟩
  obtain ⟨z, rfl⟩ := (ActiveBoxes.place (Mixed.wholeChoice.{u} s)).surjective a
  obtain rfl := Option.some_injective _ hab
  have e : (ActiveBoxes.tuple (Mixed.wholeChoice.{u} t)).box _ =
      t.tuple.box (BoxesIn.index (leOfHom h) z.2) :=
    (congrArg _ (ActiveBoxes.indexMap_place (s := Mixed.wholeChoice.{u} s)
      (t := Mixed.wholeChoice.{u} t) (ActiveBoxes.le_def.2 fun _ => leOfHom h) z)).trans
        (ActiveBoxes.box_place (Mixed.wholeChoice.{u} t) ⟨z.1, BoxesIn.index (leOfHom h) z.2⟩)
  exact (congrArg (·.Meets S T) (ActiveBoxes.box_place _ z)).mpr
    (hh.2 z.2 _ rfl T hT ((congrArg (·.Meets S T) e).mp hb))

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  (b : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ elements C.proj)
  (hb : (b ≫ elementsToRelativeNerve C.proj) ≫ relativeNerveBase (straighten C.proj) =
    OpenFam.proj _)
  (hA : (b ≫ elementsToTotal C.proj) ≫ C.proj = OpenFam.proj _)

variable (L S 𝒯) in
/-- A map into the elements sends the renumberings of families of boxes of `L` that keep the flats
which the boxes meet to coCartesian edges. -/
def IsFlatInvariant : Prop :=
  ∀ ⦃s t : (BoxTuple.allIn L).FullSubcategory⦄ (f : s ⟶ t), BoxTuple.keepsFlats S 𝒯 f.hom →
    IsCoCartesianEdge C.proj ((b ≫ elementsToTotal C.proj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((BoxTuple.toOpens.{u + 1} L).map f)))

include hb in
/-- The values at unions of boxes invert the renumberings that keep flats. -/
theorem invertsKeepingFlats_opensDiagram (hm : IsBoxMultiplicative b)
    (hr : IsFlatInvariant L S 𝒯 b) :
    BoxesIn.InvertsKeepingFlats L S 𝒯 (BoxesIn.opensDiagram (b ≫ elementsToTotal C.proj) hA) := by
  intro s t f hf
  have hc := C.isSymmetricMonoidal
  have : SSet.Quasicategory (oneValue n C.proj) :=
    quasicategory_straightenObj hc.isCoCartesianFibration _
  have hst : Mixed.ofBoxes s ≤ Mixed.ofBoxes t := leOfHom f
  have hs : Mixed.ofBoxes s ≤ Mixed.ofOpen (BoxesIn.span s) := le_refl (BoxesIn.span s)
  have ht : Mixed.ofBoxes t ≤ Mixed.ofOpen (BoxesIn.span t) := le_refl (BoxesIn.span t)
  have hu : (Mixed.ofOpen (BoxesIn.span s) : Mixed L) ≤ Mixed.ofOpen (BoxesIn.span t) :=
    BoxesIn.span_mono (leOfHom f)
  let G := mixedDiagram L b hb
  have e₁ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Canon.edgeAt G hst)) :=
    isEquivalenceEdge_edgeAt_mixedDiagram b hb hc hst (hr
      (s := ⟨ActiveBoxes.tuple (Mixed.wholeChoice s), ActiveBoxes.tuple_mem _⟩)
      (t := ⟨ActiveBoxes.tuple (Mixed.wholeChoice t), ActiveBoxes.tuple_mem _⟩)
      (ObjectProperty.homMk _) (Mixed.keepsFlats_refine'.{u + 1} f hf))
  have e₂ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Canon.edgeAt G hu)) :=
    (Canon.isEquivalenceEdge_edgeAt_iff_trans_left G hs hu
      (isEquivalenceEdge_edgeAt_span b hb hc hm s)).2
      ((Canon.isEquivalenceEdge_edgeAt_iff_trans G hst ht
        (isEquivalenceEdge_edgeAt_span b hb hc hm t)).1 e₁)
  rw [← valueDiagram_evalFibre L b hb hA]
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (SSet.isEquivalenceEdge_mk'_app e₂ (evalFibre C.proj _))
  refine congrArg ((evalFibre C.proj _).app (op ⦋1⦌)) (congrArg (G.app _) ?_)
  exact ULift.ext _ _ (Canon.functor_ext_thin fun i => by fin_cases i <;> rfl)

section Colimit

variable (hm : IsBoxMultiplicative b) (hr : IsFlatInvariant L S 𝒯 b)
  (hcol : ∀ W, SSet.IsColimitCylinder (boxesInCocone L b hb W) (openValue b hb W))

include hb hA hm hr hcol

/-- **Constancy.** With colimit cocones on the disjoint boxes inside all opens, the inclusions of
opens that are weak equivalences of levels are inverted. -/
theorem isInvertibleEdge_of_isColimitCylinder_boxesInCocone {U W : Opens (Fin n → ℝ)} (hUW : U ≤ W)
    (hlev : ∀ k, Canon.IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L hUW k)) :
    IsInvertibleEdge (SSet.Edge.mk' ((b ≫ elementsToTotal C.proj).app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE ((BoxesIn.liftOpens.{u + 1} n).monotone hUW)))))) :=
  BoxesIn.isInvertibleEdge_of_opensDiagram hA hUW
    (BoxesIn.isEquivalenceEdge_of_isExtendedFromBoxes
      (invertsKeepingFlats_opensDiagram b hb hA hm hr)
      ((forall_isColimitCylinder_boxesInCocone_iff_opensDiagram L b hb hA hm).1 hcol) hUW hlev)

/-- **Weiss codescent.** With colimit cocones on the disjoint boxes of a basis inside all opens, the
values have codescent for every family with each finite subset in a member. -/
theorem weissCodescent_of_isColimitCylinder_boxesInCocone (hL : IsBoxBasis L)
    (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
    (U : Opens (ULift.{u + 1} (Fin n → ℝ))) (P : Set (Opens (ULift.{u + 1} (Fin n → ℝ))))
    (hP : ∀ W ∈ P, W ≤ U)
    (hfin : ∀ t : Finset (ULift.{u + 1} (Fin n → ℝ)),
      (t : Set (ULift.{u + 1} (Fin n → ℝ))) ⊆ U →
        ∃ W ∈ P, (t : Set (ULift.{u + 1} (Fin n → ℝ))) ⊆ W) :
    ∃ (h : nerve (OpenFam.Sieve P) ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u + 1}))
      (c : (underlying C.proj : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying C.proj).ι =
          nerveHomotopy (OpenFam.toTop hP) ≫ b ≫ elementsToTotal C.proj ∧
        c.1 = (b ≫ elementsToTotal C.proj).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
        IsColimitCocone h c :=
  (BoxesIn.hasWeissCodescent_opensDiagram_iff hA).1
    (BoxesIn.hasWeissCodescent_of_isExtendedFromBoxes
      (invertsKeepingFlats_opensDiagram b hb hA hm hr)
      ((forall_isColimitCylinder_boxesInCocone_iff_opensDiagram L b hb hA hm).1 hcol)
      fun U _ hP hfin k => BoxesInOne.isWeakEquivalence_level_of_weiss hL honce hP U.isOpen hfin k)
    U P hP hfin

end Colimit

end FactorizationHomology

end
