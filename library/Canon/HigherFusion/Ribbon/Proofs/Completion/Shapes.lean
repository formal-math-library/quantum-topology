import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherFusion.Ribbon.Proofs.Completion.Homotopy

/-!
# The shapes of completeness in the last direction

A triple simplicial space is complete in its last direction when it inverts the spines of that
direction and the inclusions of the first vertex of the chain of invertible edges, at every value
of the other indices.  Two-monoidal complete Segal spaces invert them, and conversely the
replacement of a diagram of Kan complexes that inverts them has complete inner parts.

## Main definitions

* `StatementNotions.RibbonCompletion.innerShape`: these maps.

## Main results

* `StatementNotions.RibbonCompletion.isWeakEquivalence_precomp_innerShape`
* `StatementNotions.RibbonCompletion.isCompleteNFoldSegalSpace_innerPart`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open Canon.SimplicialSpace (pairShape frontIncl backIncl invertibleChainVertex)
open Canon.MultiSimplicialSpace (alongDirection)

noncomputable section

namespace StatementNotions.RibbonCompletion

/-- The index of a shape: a spine or a vertex of the chain of invertible edges. -/
abbrev InnerShapeIndex : Type :=
  ((Fin 3 → SimplexCategory) × ℕ × ℕ) ⊕ (Fin 3 → SimplexCategory)

/-- The Segal and completeness shapes of the last direction. -/
def innerShape (s : InnerShapeIndex) : Arrow (NUpleSimplicialSpace.{0} 3) :=
  match s with
  | .inl (k, m, l) => Arrow.mk ((alongDirection 2 k).map
      (Canon.discreteSpaceMap (pairShape (frontIncl m l) (backIncl m l)).ι))
  | .inr k => Arrow.mk ((alongDirection 2 k).map (Canon.discreteSpaceMap invertibleChainVertex))

/-- The shapes are monomorphisms. -/
theorem mono_innerShape (s : InnerShapeIndex) : Mono (innerShape s).hom := by
  rcases s with ⟨k, m, l⟩ | k
  · have := Canon.mono_discreteSpaceMap (pairShape.{0} (frontIncl m l) (backIncl m l)).ι
    exact Canon.MultiSimplicialSpace.mono_alongDirection_map _
  · have := Canon.mono_discreteSpaceMap invertibleChainVertex.{0}
    exact Canon.MultiSimplicialSpace.mono_alongDirection_map _

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- Directions of injectively fibrant diagrams are discretely fibrant. -/
theorem isDiscretelyFibrant_direction (hY : Canon.IsInjectivelyFibrant Y) (i : Fin 3)
    (k : Fin 3 → SimplexCategory) :
    (Canon.MultiSimplicialSpace.direction Y i k).IsDiscretelyFibrant := fun _ _ c _ =>
  have := Canon.mono_discreteSpaceMap c
  Canon.mapSpace.fibration_precomp _
    (Canon.MultiSimplicialSpace.isInjectivelyFibrant_direction hY i k)

/-- For a fibrant diagram the shapes say that the last direction is complete. -/
theorem forall_rlp_innerShape_iff (hY : Canon.IsInjectivelyFibrant Y) :
    (∀ s, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (mapSpace.precomp (innerShape s).hom Y)) ↔
      ∀ k, (Canon.MultiSimplicialSpace.direction Y 2 k).IsCompleteSegalSpace := by
  have hF := fun k => isDiscretelyFibrant_direction hY 2 k
  have hK := fun k a => Canon.MultiSimplicialSpace.kanComplex_direction
    (fun j => hY.kanComplex_obj j) 2 k a
  constructor
  · intro h k
    have hS : (Canon.MultiSimplicialSpace.direction Y 2 k).IsSegalSpace :=
      ⟨hK k, fun m l => by
        obtain ⟨e⟩ := Canon.SimplicialSpace.nonempty_arrowIso_spineMap
          (Canon.MultiSimplicialSpace.direction Y 2 k) m l
        exact ((hF k).isHomotopyPullback_iff (hK k) m l).2
          ((MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1
            ((Canon.MultiSimplicialSpace.rlp_precomp_alongDirection _ Y _).1
              (h (.inl (k, m, l)))))⟩
    exact ⟨hS, ((hF k).isWeakEquivalence_toInvertibleEdges_iff hS).2 (.of_rlp
      ((Canon.MultiSimplicialSpace.rlp_precomp_alongDirection _ Y _).1 (h (.inr k))))⟩
  · rintro h (⟨k, m, l⟩ | k) <;>
      refine (Canon.MultiSimplicialSpace.rlp_precomp_alongDirection _ Y _).2 ?_
    · obtain ⟨e⟩ := Canon.SimplicialSpace.nonempty_arrowIso_spineMap
        (Canon.MultiSimplicialSpace.direction Y 2 k) m l
      exact (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.2
        (((hF k).isHomotopyPullback_iff (hK k) m l).1 ((h k).segal m l))
    · have := Canon.mapSpace.kanComplex (X := Canon.discreteSpace (SSet.stdSimplex.{0}.obj ⦋0⦌))
        (Canon.MultiSimplicialSpace.isInjectivelyFibrant_direction hY 2 k)
      have := hF k invertibleChainVertex inferInstance
      exact Canon.IsWeakEquivalence.rlp_of_fibration
        (((hF k).isWeakEquivalence_toInvertibleEdges_iff (h k).toIsSegalSpace).1 (h k).complete)

/-- **Two-monoidal complete Segal spaces invert the shapes.** -/
theorem isWeakEquivalence_precomp_innerShape (hY : IsKMonoidal 2 0 Y) (s : InnerShapeIndex) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (innerShape s).hom (Canon.InjectiveReplacement.obj Y)) := by
  have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.1.2.1 K.unop
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant kY
  refine .of_rlp ((forall_rlp_innerShape_iff hR).2 (fun k => ?_) s)
  have e : zeroAfter (2 : Fin 3) k = k := funext fun j => if_neg (Fin.le_last j).not_gt
  have h : (Canon.MultiSimplicialSpace.direction Y 2 k).IsCompleteSegalSpace := by
    have h := hY.1.2.2.1 2 le_rfl k
    rw [e] at h
    exact Bridge.canon_isCompleteSegalSpace h
  exact h.of_levelwise
    (F := Functor.whiskerLeft _ (Canon.InjectiveReplacement.unit Y))
    (fun _ => Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y _)
    fun _ => hR.kanComplex_obj _

/-- In one direction nothing lies above. -/
theorem isWeakEquivalence_map_toZeroAbove (X : Canon.MultiSimplicialSpace.{0} 1) (i : Fin 1)
    (k : Canon.MultiSimplex 1) :
    Canon.IsWeakEquivalence (X.map (Canon.MultiSimplicialSpace.toZeroAbove i k).op) := by
  have hij : ∀ j : Fin 1, ¬ i < j := fun j => by omega
  have e : k = Canon.MultiSimplicialSpace.zeroAbove i k :=
    funext fun j => (if_neg (hij j)).symm
  have ht : Canon.MultiSimplicialSpace.toZeroAbove i k = eqToHom e := funext fun j => by
    rw [Canon.MultiSimplicialSpace.toZeroAbove, dif_neg (hij j)]
    have key : ∀ {a b : Canon.MultiSimplex 1} (h : a = b),
        eqToHom (congrFun h j) = (eqToHom h : a ⟶ b) j := by
      rintro a _ rfl
      rfl
    exact key e
  rw [ht]
  exact .of_isIso _

/-- **A diagram of Kan complexes that inverts the shapes has complete inner parts.** -/
theorem isCompleteNFoldSegalSpace_innerPart (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (h : ∀ s, Canon.IsWeakEquivalence
      (mapSpace.precomp (innerShape s).hom (Canon.InjectiveReplacement.obj Y)))
    (a : Canon.MultiSimplex 2) :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace
      (Canon.MultiSimplicialSpace.innerPart (k := 2) (n := 1)
        (Canon.InjectiveReplacement.obj Y) a) := by
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant kY
  have hc : ∀ k, (Canon.MultiSimplicialSpace.direction (Canon.InjectiveReplacement.obj Y) 2
      k).IsCompleteSegalSpace := (forall_rlp_innerShape_iff hR).1 fun s => by
    have := mono_innerShape s
    have := Canon.mapSpace.fibration_precomp (innerShape s).hom hR
    have := Canon.mapSpace.kanComplex (X := (innerShape s).left) hR
    exact Canon.IsWeakEquivalence.rlp_of_fibration (h s)
  have hd : ∀ (i : Fin 1) b, (Canon.MultiSimplicialSpace.direction
      (Canon.MultiSimplicialSpace.innerPart (k := 2) (n := 1)
        (Canon.InjectiveReplacement.obj Y) a) i b).IsCompleteSegalSpace := fun i b => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Canon.MultiSimplicialSpace.innerPart_direction]
    exact hc _
  exact {
    isKan := fun _ => hR.kanComplex_obj _
    isSegal := fun i b => (hd i b).toIsSegalSpace
    essentiallyConstant := fun i b _ => isWeakEquivalence_map_toZeroAbove _ i b
    isComplete := fun i b _ => hd i b }

end StatementNotions.RibbonCompletion

end
