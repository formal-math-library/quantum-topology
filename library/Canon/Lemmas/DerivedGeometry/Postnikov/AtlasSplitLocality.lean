import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSelf

/-!
# Stacks with a locally surjective atlas are local along squares of split extensions

The square of a split extension `T ⊕ N[m]` is, up to maps bijective on homology at every level, a
member of a family over the semifree algebras under a resolution of `T`; so the criterion at such
a family makes a derived stack with a locally surjective atlas local along it.

## Main results

* `DerivedGeometry.split_isLocalAlong_of_atlas`: the locality.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge locallyIn)

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {E W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Locality along the squares of split extensions.** -/
theorem split_isLocalAlong_of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k)) (p : E ⟶ W)
    (hW : IsDerivedStack W) (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (hR : IsPostnikovLocal (Over.mk (pullback.snd p.left p.left ≫ E.hom))) (hback : HasBackLifts p)
    (htriv : ∀ x, x ∈ locallyIn (etaleCoverings k) W (Set.range (p.left.app (op ⦋0⦌))))
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ) :
    SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N (m : ℤ)).squareCone) W := by
  obtain ⟨S₀, e, α, hα⟩ := exists_splitFamily_comparison (k := k) T N m
  let Q := fun S : Under S₀ =>
    splitSquareZero k S.right.obj.zeroHomology (underModule e N S) (m : ℤ)
  have hT₀ := squareZeroShift_connective k T N (Int.natCast_nonneg m)
  refine (isLocalAlong_resolvedDiagram_iff α (fun l => ?_)
    (fun l => splitFamily_connective e N m l _) hα hW.1).2 ?_
  · match l with
    | WithInitial.star => exact hT₀
    | WithInitial.of WalkingCospan.left => exact cover_connective _ hT₀
    | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ hT₀
    | WithInitial.of WalkingCospan.one => exact commQuotient_connective _ (cover_connective _ hT₀)
  refine isLocalAlong_member_of_atlas hT (splitFamily e N m) (splitUnit e N m)
    (splitFamily_connective e N m) (fun l _ _ f _ => isPushout_splitUnit e N m l f)
    (fun l _ _ f hf => isFlatMap_splitFamily e N m l f hf) WalkingCospan.left (fun S l hl => ?_)
    p hW hp hE htriv (fun S => hR.split S.right.obj.zeroHomology (underModule e N S) m)
    (fun S y hy => ?_) (fun S y hy v => ?_) (Under.mk (𝟙 S₀))
  · obtain rfl | rfl := hl
    · exact exists_retraction_splitUnit_star e N m S
    · exact exists_nilpotent_retraction_of_bijective (bijective_splitUnit e N m _ S)
  · have hbot : Function.Bijective (homologyZeroMap (Q S).bottom) := by
      let D := (splitFamily e N m).obj S
      have w : (levelUnit (splitUnit e N m) (WithInitial.of WalkingCospan.right)).app S ≫
          D.map (WithInitial.incl.map WalkingCospan.Hom.inr) =
            (levelUnit (splitUnit e N m) (WithInitial.of WalkingCospan.one)).app S := by
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact ((D.map_comp (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))
          (WithInitial.incl.map WalkingCospan.Hom.inr)).symm.trans (congrArg D.map
            (WithInitial.starInitial.hom_ext _
              (WithInitial.starInitial.to (WithInitial.of WalkingCospan.one)))) :)
      refine bijective_homologyZeroMap_of_comp
        ((levelUnit (splitUnit e N m) (WithInitial.of WalkingCospan.right)).app S) _
        (bijective_splitUnit e N m WalkingCospan.right S) ?_
      exact (congrArg (fun g => Function.Bijective (homologyZeroMap g)) w).mpr
        (bijective_splitUnit e N m WalkingCospan.one S)
    obtain ⟨z, hz⟩ := exists_lift_cospanDiagram hback hW.1 hp hE
      (cospan (Q S).toBase (Q S).bottom)
      (fun j => splitFamily_connective e N m (WithInitial.of j) S) hbot
      (Over.homMk y.left (Over.w y)) hy
    exact ⟨Over.homMk z.left (Over.w z), Over.OverMorphism.ext (congrArg CommaMorphism.left hz :)⟩
  · obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
    have hedge : ∀ {i j : WalkingCospan} (g : i ⟶ j),
        W.hom.app _ ((nerve.edgeMk (AsSmall.up.map g)).map y.left).edge =
          (resolutionEdge ((cospan (Q S).toBase (Q S).bottom).map g)).edge := fun g =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
        (resolvedDiagram_edge (cospan (Q S).toBase (Q S).bottom) g)
    have ho := hp.range_edge
      ((nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inl)).map y.left) hy
    match j with
    | WalkingCospan.left => exact hy
    | WalkingCospan.one => exact ho
    | WalkingCospan.right =>
      exact mem_range_of_retraction p hW.1 hp (Q S).bottom_baseRetraction _
        (hedge WalkingCospan.Hom.inr) ho

end DerivedGeometry

end
