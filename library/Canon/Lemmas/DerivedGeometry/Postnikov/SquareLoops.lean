import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LocalCospanLoops
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap

/-!
# Loops over the base of a square of square-zero extensions

Let a map of left fibrations over animated algebras have target local along the square of
square-zero ideals and source local there at the components of the base points, and let
the base points come from a family `T` that is a trivial fibration over animated
algebras. If the map is a weak equivalence on the loops at these points over the two feet and on
the points over the apex that lead to their components, it is one on their loops over the base.

## Main results

* `SSet.subsingleton_π₀_fibre_of_rlp`: connected fibres of trivial fibrations.
* `DerivedGeometry.SquareCorners`: the conditions over the corners.
* `DerivedGeometry.isWeakEquivalence_pathsMap_squareBase`
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SSet

/-- A trivial fibration has connected fibres. -/
theorem subsingleton_π₀_fibre_of_rlp {E B : SSet.{u}} {p : E ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (b : B _⦋0⦌) :
    Subsingleton (π₀ (pullback p (SSet.const (X := Δ[0]) b))) := by
  have h := HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) p
      (SSet.const (X := Δ[0]) b) hp)
  have : Subsingleton (π₀ (Δ[0] : SSet.{u})) := ⟨fun x y ↦ by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := π₀.mk_surjective y
    exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩
  exact h.bijective_mapπ₀.1.subsingleton

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y T : Over (animatedAlgebras k : SSet.{u + 1})} {A : CommDGAlgCat.{u} k}
  (S : SquareZeroIdeals A)

/-- The shape of a square. -/
abbrev squareShape : Type (u + 1) := AsSmall.{u + 1} (WithInitial WalkingCospan)

instance isThin_squareShape : Quiver.IsThin squareShape.{u} := fun a b ↦
  ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg ULift.up (by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
    · exact Subsingleton.elim (α := (_ : WalkingCospan) ⟶ _) f g
    · exact f.elim
    · rfl
    · rfl)⟩

/-- The conditions on a map of left fibrations over the corners of a square, at the points
coming from a family `T`: loops at the feet, and the points over the apex leading to their
components. -/
structure SquareCorners (f : X ⟶ Y) (π : T ⟶ X) : Prop where
  source_local : ∀ σ : Over.mk (resolvedDiagram (coneFunctor S.squareCone)) ⟶ T,
    LeftLocalization.Restricts
      (SSet.cospanToIndex (C := squareShape.{u}) (nerveMap (shapeIncl.{u} WalkingCospan)))
      (SSet.componentFibration (nerveMap (shapeIncl.{u} WalkingCospan))
        (SSet.alongDiagramSection (resolvedDiagram (coneFunctor S.squareCone)) (σ ≫ π)))
  target_local : SSet.IsLocalAlong (coneInclusion S.squareCone) Y
  cover : ∀ t : Δ[0] ⟶ algebraFibre T S.cover, HigherCat.IsWeakEquivalence (HigherCat.pathsMap
    (overFibreMap f (resolvedPoint S.cover)) (t ≫ overFibreMap π _) (t ≫ overFibreMap π _))
  quotient : ∀ t : Δ[0] ⟶ algebraFibre T (DGQuotient.commQuotient S.isDGIdeal_ann),
    HigherCat.IsWeakEquivalence (HigherCat.pathsMap
      (overFibreMap f (resolvedPoint (DGQuotient.commQuotient S.isDGIdeal_ann)))
      (t ≫ overFibreMap π _) (t ≫ overFibreMap π _))
  apex : ∀ (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (σ : Over.mk (resolvedDiagram (coneFunctor S.squareCone)) ⟶ T),
    HigherCat.IsWeakEquivalence (HigherCat.restrictFull
      (overFibreMap f ((resolvedDiagram (coneFunctor S.squareCone)).app _
        (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))))
      (SSet.fibreComponents_map (i := (nerveMap (shapeIncl.{u} WalkingCospan) :
          nerve (AsSmall.{u + 1, 0, 0} WalkingCospan) ⟶ nerve squareShape.{u}))
        (s := SSet.alongDiagramSection _ (σ ≫ π)) hX hY f _))

/-- A left fibration local along the square is local at all components. -/
theorem restricts_squareComponents (hX : leftFibrations X.hom)
    (hs : SSet.IsLocalAlong (coneInclusion S.squareCone) X)
    (σ : Over.mk (resolvedDiagram (coneFunctor S.squareCone)) ⟶ X) :
    LeftLocalization.Restricts
      (SSet.cospanToIndex (C := squareShape.{u}) (nerveMap (shapeIncl.{u} WalkingCospan)))
      (SSet.componentFibration (nerveMap (shapeIncl.{u} WalkingCospan))
        (SSet.alongDiagramSection (resolvedDiagram (coneFunctor S.squareCone)) σ)) :=
  have : Mono (nerveMap (shapeIncl.{u} WalkingCospan)) := mono_coneInclusion S.squareCone
  SSet.restricts_componentFibration_of_isLocalAlong hX hs

/-- **Loops over the base of a square.** -/
theorem isWeakEquivalence_pathsMap_squareBase (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (hT : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom)
    {f : X ⟶ Y} {π : T ⟶ X} (h : SquareCorners S f π) (t : Δ[0] ⟶ algebraFibre T S.base) :
    HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f (resolvedPoint S.base))
      (t ≫ overFibreMap π _) (t ≫ overFibreMap π _)) := by
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let D := nerveMap (shapeIncl.{u} WalkingCospan)
  have : Mono D := mono_coneInclusion S.squareCone
  obtain ⟨l, -, hl'⟩ := exists_lift_of_rlp_mono hT
    (⊥ : (nerve squareShape.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to T.left) d (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let σ : Over.mk d ⟶ T := Over.homMk l hl'
  -- the hypotheses at the feet
  have feet : ∀ (j : WalkingCospan),
      (∀ t : Δ[0] ⟶ algebraFibre T ((cospan S.toBase S.bottom).obj j),
        HigherCat.IsWeakEquivalence (HigherCat.pathsMap
          (overFibreMap f (resolvedPoint ((cospan S.toBase S.bottom).obj j)))
          (t ≫ overFibreMap π _) (t ≫ overFibreMap π _))) →
      HigherCat.IsWeakEquivalence (HigherCat.restrictFull
        (overFibreMap f (d.app _ (D.app _ (SSet.cospanVertex j))))
        (SSet.fibreComponents_map (i := D) (s := SSet.alongDiagramSection d (σ ≫ π)) hX hY f
          (D.app _ (SSet.cospanVertex j)))) := fun j hj ↦ by
    let v := D.app _ (SSet.cospanVertex j)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX (d.app _ v)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY (d.app _ v)
    have key : ∀ b, resolvedPoint ((cospan S.toBase S.bottom).obj j) = b →
        ∀ t : Δ[0] ⟶ pullback T.hom (SSet.const (X := Δ[0]) b),
          HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f b)
            (t ≫ overFibreMap π b) (t ≫ overFibreMap π b)) := by
      rintro _ rfl
      exact hj
    have hloop : HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f (d.app _ v))
        (SSet.sectionPoint d σ v ≫ overFibreMap π (d.app _ v))
        (SSet.sectionPoint d σ v ≫ overFibreMap π (d.app _ v))) :=
      key _ (squareCone_diagram_app S j).symm (SSet.sectionPoint d σ v)
    have hσ : SSet.sectionPoint d σ v ≫ overFibreMap π (d.app _ v) =
        SSet.sectionPoint d (σ ≫ π) v := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, InfinityCat.pathFibreProduct.overFibreMap_comp_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
      rfl
    rw [hσ] at hloop
    refine HigherCat.isWeakEquivalence_restrictFull _ _
      (fun x hx y hy _ ↦ ((SSet.mem_fibreComponents_iff hX).1 hx).trans
        ((SSet.mem_fibreComponents_iff hX).1 hy).symm)
      (fun y hy ↦ ⟨_, SSet.sectionPoint_mem_fibreComponents hX _, ?_⟩) fun x hx ↦ ?_
    · have hy' := hy
      rw [SSet.alongDiagramSection_comp, SSet.mem_fibreComponents_iff hY] at hy'
      refine Eq.trans ?_ hy'.symm
      refine congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ ?_))
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, InfinityCat.pathFibreProduct.overFibreMap_comp_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
      rfl
    · refine (HigherCat.isWeakEquivalence_pathsMap_self_iff _ ?_).2 hloop
      rw [SSet.yonedaEquiv_const]
      exact (SSet.mem_fibreComponents_iff hX).1 hx
  have main := SSet.isWeakEquivalence_pathsMap_cospanEnd (d := d) (D := D) (σ := σ ≫ π) hX hY f
    (h.source_local σ) h.target_local (t' := ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))
    (leftAnodyne_const_asSmall WithInitial.starInitial) fun v hv ↦ by
      rcases hv with rfl | rfl | rfl
      · exact feet WalkingCospan.left h.cover
      · exact feet WalkingCospan.right h.quotient
      · exact h.apex hX hY σ
  -- any point of `T` over the base
  have keyEnd : ∀ b, d.app _ (D.app _ (SSet.cospanVertex WalkingCospan.one)) = b →
      ∀ t : Δ[0] ⟶ pullback T.hom (SSet.const (X := Δ[0]) b),
        HigherCat.IsWeakEquivalence (HigherCat.pathsMap (overFibreMap f b)
          (t ≫ overFibreMap π b) (t ≫ overFibreMap π b)) := by
    rintro _ rfl t
    let v := D.app _ (SSet.cospanVertex WalkingCospan.one)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX (d.app _ v)
    have := InfinityCat.kanComplex_fibre_of_leftFibration hY (d.app _ v)
    have := SSet.subsingleton_π₀_fibre_of_rlp hT (d.app _ v)
    have hσ : SSet.sectionPoint d σ v ≫ overFibreMap π (d.app _ v) =
        SSet.sectionPoint d (σ ≫ π) v := by
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, InfinityCat.pathFibreProduct.overFibreMap_comp_fst,
        pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
      rfl
    refine (HigherCat.isWeakEquivalence_pathsMap_self_iff _ ?_).2 (hσ.symm ▸ main)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    exact congrArg _ (Subsingleton.elim _ _)
  exact keyEnd _ (squareCone_diagram_app S WalkingCospan.one) t

end DerivedGeometry

end
