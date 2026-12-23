import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Assembly
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairConfiguration
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Steps

/-!
# Evaluation on the framed bordisms from the two families of pairs

Both steps of the filtration above the minima attach families of one configuration of a
cancelling pair.  So evaluation at a point on the framed bordisms is a weak equivalence when maps
extend along the configuration over chosen components of its old data, the two families attach
the two steps, every map on the first step restricts to chosen components on both families, and
evaluation on the maps out of the minima over the chosen components is a weak equivalence.

## Main results

* `CobordismLow.Local.mono_whiskerRight`
* `CobordismLow.DimensionTwo.Generation.isWeakEquivalence_evalAt_framedSub_of_pairs`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open Canon (mapSpace componentsSubcomplex)

namespace CobordismLow.Local

/-- Monomorphisms of diagrams stay monomorphisms in families. -/
theorem mono_whiskerRight {N : ℕ} {X Y : Diagram N} (i : X ⟶ Y) [Mono i] (S : SSet.{0}) :
    Mono (Functor.whiskerRight i (tensorRight S)) :=
  (NatTrans.mono_iff_mono_app _).2 fun d ↦ (NatTrans.mono_iff_mono_app _).2 fun n ↦
    (mono_iff_injective _).2 fun _ _ h ↦ Prod.ext
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
        ((NatTrans.mono_iff_mono_app _).1 ‹Mono i› d) n) (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)

end CobordismLow.Local

namespace CobordismLow.DimensionTwo.Generation

open Framed Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The filtration by pairs:** `T₀` are the chosen components on the old data of a pair, `w` and
`w'` the old data of the families of pairs of the two steps. -/
theorem isWeakEquivalence_evalAt_framedSub_of_pairs (hC : IsTarget C)
    {T₀ : Set (SSet.π₀ (mapSpace (part pairOld).toDiagram (model C)))}
    (hA : ExtendsOver C (classesOver (Sub.homOfLE (part_mono pairOld_le_long)) T₀)
      (Sub.homOfLE (part_mono pairLong_le)))
    {S S' : SSet.{0}} {w : (part pairOld).toDiagram ⋙ tensorRight S ⟶ minimumSub.toDiagram}
    {w' : (part pairOld).toDiagram ⋙ tensorRight S' ⟶ birthSub.toDiagram}
    (hw : IsPairAttached w
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S))
      (Sub.homOfLE (minimumSub_le.trans saddleSub_le)))
    (hw' : IsPairAttached w'
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairOld_le_long)) (tensorRight S'))
      (Functor.whiskerRight (Sub.homOfLE (part_mono pairLong_le)) (tensorRight S'))
      (Sub.homOfLE (birthSub_le.trans maximumSub_le)))
    (hforce : ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver (w ≫ Sub.homOfLE (minimumSub_le.trans saddleSub_le))
        (pointClasses T₀ S))
    (hexchange : ∀ y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver w' (pointClasses T₀ S'))
    {d : Index 2} (p : corep d ⟶ minimumSub.toDiagram)
    (hp : Canon.IsWeakEquivalence ((componentsSubcomplex _ (classesOver w (pointClasses T₀ S))).ι ≫
      mapSpace.precomp p (model C))) :
    IsWeakEquivalence (coherentNat.evalAt (F := framedSub.toDiagram)
      (G := Functor.uncurry.obj C) d (((p ≫ (Sub.homOfLE (minimumSub_le.trans saddleSub_le) ≫
        Sub.homOfLE (birthSub_le.trans maximumSub_le))).app d).app (op ⦋0⦌) (𝟙 d))) := by
  have := mono_whiskerRight (Sub.homOfLE (part_mono pairLong_le)) S
  have := mono_whiskerRight (Sub.homOfLE (part_mono pairLong_le)) S'
  refine isWeakEquivalence_evalAt_framedSub_of_steps hC p _ hp
    (hw.extendsOver_family hC hA subset_rfl) (hw'.extendsOver_family hC hA ?_) fun y ↦ ?_
  · intro c _
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    exact hexchange y
  · rw [← classesOver_comp]
    exact hforce y

end CobordismLow.DimensionTwo.Generation
