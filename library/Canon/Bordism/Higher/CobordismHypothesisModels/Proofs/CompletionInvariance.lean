import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.HigherCat.InftyNCat

/-!
# Restriction along completions

A completion between spaces with Kan levels is stably local, and so is a levelwise weak
equivalence followed by a completion, such as the map that exhibits a `Γ`-object as a category of
framed bordisms has at every value.

## Main results

* `CobordismGeneral.Models.isStablyLocal_of_isCompletion`
* `CobordismGeneral.Models.isWeakEquivalence_precomp_whiskerLeft_conj`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge
open Canon (mapSpace)
open Canon.MultiSimplicialSpace (IsStablyLocal isStablyLocal_of_levelwise)

namespace CobordismGeneral.Models

variable {n : ℕ}

/-- A stably local map may be cancelled from the back of a stably local composite. -/
theorem isStablyLocal_of_comp_right {X X' X'' : Canon.MultiSimplicialSpace.{u} n} {f : X ⟶ X'}
    {g : X' ⟶ X''} (hg : IsStablyLocal g) (h : IsStablyLocal (f ≫ g)) : IsStablyLocal f :=
  fun W Z hZ hZ' => by
    have h' : Canon.IsWeakEquivalence
        (mapSpace.precomp (W ◁ g) Z ≫ mapSpace.precomp (W ◁ f) Z) :=
      (mapSpace.precomp_comp (W ◁ f) (W ◁ g) Z) ▸ (MonoidalCategory.whiskerLeft_comp W f g) ▸
        h W Z hZ hZ'
    exact (Canon.IsWeakEquivalence.comp_iff_right (hg W Z hZ hZ')).1 h'

/-- A completion between spaces with Kan levels is stably local: it differs by levelwise weak
equivalences from a completion in the sense of the universal property. -/
theorem isStablyLocal_of_isCompletion_of_kan {X Y : NUpleSimplicialSpace.{u} n} {g : X ⟶ Y}
    (hg : IsCompletion g) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) : IsStablyLocal g := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} n
  have hX : Canon.MultiSimplicialSpace.IsCompletion (η.app X) :=
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells (canon_isNFoldSegalSpace hg.1 kX)
      (hL _).1 (hL _).2
  have hY : Canon.MultiSimplicialSpace.IsCompletion (η.app Y) :=
    Canon.MultiSimplicialSpace.isCompletion_of_completionCells
      (canon_isNFoldSegalSpace hg.2.1.1 kY) (hL _).1 (hL _).2
  have hl := hg.isWeakEquivalence_app_map_completion η
    ⟨hg.1, isCompleteNFoldSegal_of_canon hX.isComplete, isDwyerKanEquivalence_of_universal hX⟩
    ⟨hg.2.1.1, isCompleteNFoldSegal_of_canon hY.isComplete, isDwyerKanEquivalence_of_universal hY⟩
  refine isStablyLocal_of_comp_right hY.isStablyLocal ?_
  have e : g ≫ η.app Y = η.app X ≫ L.map g := η.naturality g
  rw [e]
  exact hX.isStablyLocal.comp
    (isStablyLocal_of_levelwise fun K => (isWeakEquivalence_iff _).2 (hl K))

/-- A levelwise weak equivalence followed by a completion is stably local. -/
theorem isStablyLocal_of_isCompletion {X P Y : NUpleSimplicialSpace.{u} n} {j : X ⟶ P}
    {i : P ⟶ Y} (hj : ∀ K, IsWeakEquivalence (j.app K)) (hi : IsCompletion i) :
    IsStablyLocal (j ≫ i) := by
  let W : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
    (Functor.whiskeringRight _ _ _).obj kanReplacement
  let N : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ W :=
    { app := fun X =>
        { app := fun K => kanReplacementUnit.app (X.obj K)
          naturality := fun _ _ g => kanReplacementUnit.naturality (X.map g) }
      naturality := fun _ _ g => NatTrans.ext (funext fun K =>
        kanReplacementUnit.naturality (g.app K)) }
  have hW : ∀ X K, SSet.KanComplex ((W.obj X).obj K) := fun _ _ => kanComplex_kanReplacement_obj _
  have hN : ∀ X K, IsWeakEquivalence ((N.app X).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  have hl : ∀ Z : NUpleSimplicialSpace.{u} n, IsStablyLocal (N.app Z) := fun Z =>
    isStablyLocal_of_levelwise fun K => (isWeakEquivalence_iff _).2 (hN Z K)
  have hc : IsStablyLocal (W.map (j ≫ i)) :=
    isStablyLocal_of_isCompletion_of_kan (hi.map_kanReplacement hj hW hN) (hW X) (hW Y)
  refine isStablyLocal_of_comp_right (hl Y) ?_
  have e : (j ≫ i) ≫ N.app Y = N.app X ≫ W.map (j ≫ i) := N.naturality _
  rw [e]
  exact (hl X).comp hc

/-- Restriction along an equivalence of indices, and conjugation by isomorphisms, keep the
property that restriction along a map of diagrams is a weak equivalence of mapping spaces. -/
theorem isWeakEquivalence_precomp_whiskerLeft_conj {I J : Type} [SmallCategory I]
    [SmallCategory J] (Ψ : I ⥤ J) [Ψ.IsEquivalence] {X Y Z : J ⥤ SSet.{0}} {g : X ⟶ Y}
    {F G : I ⥤ SSet.{0}} (eX : F ≅ Ψ ⋙ X) (eY : G ≅ Ψ ⋙ Y)
    (hg : Canon.IsWeakEquivalence (mapSpace.precomp g Z)) {f : F ⟶ G}
    (hf : ∀ d, f.app d = eX.hom.app d ≫ g.app (Ψ.obj d) ≫ eY.inv.app d) :
    Canon.IsWeakEquivalence (mapSpace.precomp f (Ψ ⋙ Z)) := by
  have hr : Canon.IsWeakEquivalence (CobordismLow.Powers.reindexMap Ψ Y Z ≫
      mapSpace.precomp (Functor.whiskerLeft Ψ g) (Ψ ⋙ Z)) :=
    CobordismLow.Powers.precomp_comp_reindexMap Ψ g ▸
      hg.comp (Canon.IsWeakEquivalence.of_isIso _)
  have hr' := (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)).1 hr
  have e : f = eX.hom ≫ Functor.whiskerLeft Ψ g ≫ eY.inv := NatTrans.ext (funext hf)
  rw [e, mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((Canon.IsWeakEquivalence.of_isIso (mapSpace.isoOfIso eY.symm (Ψ ⋙ Z)).inv).comp hr').comp
    (Canon.IsWeakEquivalence.of_isIso (mapSpace.isoOfIso eX (Ψ ⋙ Z)).inv)

/-- Lifting to the same universe changes no level. -/
noncomputable def uliftUnit (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    A ⟶ A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} :=
  (Functor.rightUnitor A).inv ≫ Functor.whiskerLeft A ((Functor.whiskeringRight _ _ _).map
    ({ app := fun _ => { app := fun _ => ↾ULift.up } } : 𝟭 SSet.{0} ⟶ SSet.uliftFunctor.{0, 0}))

end CobordismGeneral.Models
