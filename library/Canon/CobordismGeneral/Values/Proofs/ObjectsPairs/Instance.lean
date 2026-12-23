import Canon.CobordismGeneral.Generation.Proofs.Cap.Cap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Sides
import Canon.CobordismGeneral.Values.Proofs.CapShapes.Corner
import Canon.CobordismGeneral.Values.Proofs.CapShapes.Sides
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CubeCap
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.UpperCap

/-!
# Pairs with the universal cap, at the shapes of the cube times the corner

A map `g` of the sides of the cap whose left part lies in the lower half and whose right short
edge, times the cube, lies in the upper half gives the two halves of the boundary and their
overlap.  If the right side starts a path of reversed caps of one dimension less, which ends at
the upper tilt of a cap of a pairs form, theories without critical points with a universal cap are
objects, given the membership of right sides of universal caps over lower halves.

## Main definitions

* `CobordismGeneral.Values.IsLowerLeft`, `IsUpperRight`: where the parts of the sides lie.
* `CobordismGeneral.Values.lowerSide`, `rightSide`, `rightSideEnds`: those parts, lifted.
* `CobordismGeneral.Values.reversedCube`, `reversedCubeBoundary`: the cube in a reversed cap.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_cubeCapPairs_of_movedCap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism
  CobordismLow
open CobordismLow.Local (part part_mono boundary corep Sub.homOfLE pairCorner cornerLeft
  cornerLeft_le cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace componentsSubcomplex)
open CobordismGeneral.Slices (forgetLast slicedType regularMap labelledPoint)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeIndex cubeCapBoundary)

noncomputable section

namespace CobordismGeneral.Values

section Parts

variable {n : ℕ} (g : (part (cubeWith n pairCorner cornerSides)).toDiagram ⟶
  forgetLast (n + 1) ⋙ Opens.fieldBord (slicedType (n + 1)))

/-- The left part of the sides lies in the lower half. -/
def IsLowerLeft : Prop :=
  ∀ {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((part (cubeWith n pairCorner cornerLeft)).toDiagram.obj d).obj m),
    (halfSub n (-1)).Mem
      (((Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ g).app d).app m z)

/-- The right short edge times the cube lies in the upper half. -/
def IsUpperRight : Prop :=
  ∀ {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1)))).obj d).obj m),
    (halfSub n 1).Mem (((cubeEdgeFace n ≫ g).app d).app m z)

variable {g} (hlower : IsLowerLeft g) (hupper : IsUpperRight g)

/-- The left part, into the lower half. -/
def lowerSide : (part (cubeWith n pairCorner cornerLeft)).toDiagram ⟶ halfDiagram n (-1) :=
  liftForget (Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ g) (halfSub n (-1)) hlower

/-- The right short edge times the cube, into the upper half. -/
def rightSide :
    forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1))) ⟶ halfDiagram n 1 :=
  liftForget (cubeEdgeFace n ≫ g) (halfSub n 1) hupper

/-- The ends of the right short edge lie in both halves, so in the overlap. -/
theorem cubeEdgeEnds_mem_overlapSub (hlower : IsLowerLeft g) (hupper : IsUpperRight g)
    {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙
      (part (boundary 1 (cubeIndex (n + 1)))).toDiagram).obj d).obj m) :
    (overlapSub n).Mem (((cubeEdgeEnds n ≫
      Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ g).app d).app m z) := by
  refine mem_overlapSub_of_mem_halfSub (hlower (((cubeEdgeEnds n).app d).app m z)) ?_
  rw [← Category.assoc, isPushout_cubeSides.w, Category.assoc]
  exact hupper _

/-- The ends of the right short edge, into the overlap. -/
def rightSideEnds :
    forgetLast (n + 1) ⋙ (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⟶ overlapDiagram n :=
  liftForget (cubeEdgeEnds n ≫ Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ g)
    (overlapSub n) fun z ↦ cubeEdgeEnds_mem_overlapSub hlower hupper z

/-- The ends are those of the left part. -/
theorem cubeEdgeEnds_lowerSide :
    cubeEdgeEnds n ≫ lowerSide hlower = rightSideEnds hlower hupper ≫
      Functor.whiskerLeft (forgetLast (n + 1))
        (Sub.homOfLE (overlapSub_le (n := n) (ε := -1))) :=
  rfl

/-- The ends are those of the right side. -/
theorem rightSideEnds_rightSide :
    rightSideEnds hlower hupper ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) =
      Functor.whiskerLeft (forgetLast (n + 1)) (part (boundary 1 (cubeIndex (n + 1)))).ι ≫
        rightSide hupper := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  exact congrArg ((g.app d).app m) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app isPushout_cubeSides.w d) m) z)

end Parts

variable {j : ℕ}

/-- The boundary of the cube in the boundary of the reversed cap of one dimension less. -/
def reversedCubeBoundary (w : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (part (cubeCornerBoundary j)).toDiagram) :
    (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      revIndex (Fin.last (j + 1)) ⋙ (part (cubeCornerBoundary j)).toDiagram :=
  (revCellBoundary (Fin.last (j + 1)) 1 (cubeIndex (j + 2))).inv ≫
    Functor.whiskerLeft (revIndex (Fin.last (j + 1))) w

/-- The cube in the reversed cap of one dimension less. -/
def reversedCube (k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶
      (part (cubeCorner j)).toDiagram) :
    corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶
      revIndex (Fin.last (j + 1)) ⋙ (part (cubeCorner j)).toDiagram :=
  (revCell (Fin.last (j + 1)) (Local.Index.mk 1 (cubeIndex (j + 2)))).inv ≫
    Functor.whiskerLeft (revIndex (Fin.last (j + 1))) k

/-- A path in the overlap under a path in the upper half which starts at the right side starts at
the ends of the right side. -/
theorem ι₀_reversedCubeBoundary_path {e : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (part (cubeCornerBoundary j)).toDiagram}
    {k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram}
    (sq : IsPushout e (part (boundary 1 (cubeIndex (j + 2)))).ι
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) k)
    {g : (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
      forgetLast (j + 2) ⋙ Opens.fieldBord (slicedType (j + 2))}
    (hlower : IsLowerLeft g) (hupper : IsUpperRight g)
    {Hv : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        overlapDiagram (j + 1)}
    {Hk : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCorner j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        halfDiagram (j + 1) 1}
    (hH : Hv ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))) _ ≫ Hk)
    (hk₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight
        (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)) _ ≫ Hk).app d =
      (rightSide hupper).app d) (d : Local.Index (j + 3)) :
    SSet.ι₀ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
      (reversedCubeBoundary e)) _ ≫ Hv).app d = (rightSideEnds hlower hupper).app d := by
  let F := forgetLast (j + 2)
  let ι := (part (boundary 1 (cubeIndex (j + 2)))).ι
  let incl := Functor.whiskerLeft F (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1)))
  have : Mono (incl.app d) :=
    inferInstanceAs (Mono ((Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1))).app (F.obj d)))
  have hH' : (Functor.whiskerRight (Functor.whiskerLeft F (reversedCubeBoundary e)) _ ≫ Hv) ≫
      incl = Functor.whiskerRight (Functor.whiskerLeft F ι) _ ≫
        Functor.whiskerRight (Functor.whiskerLeft F (reversedCube k)) _ ≫ Hk := by
    rw [Category.assoc, hH, ← Category.assoc, ← Category.assoc, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
    exact congrArg (fun f ↦ Functor.whiskerRight (Functor.whiskerLeft F f) _ ≫ Hk)
      (isPushout_revCell (Fin.last (j + 1)) sq).w
  rw [← cancel_mono (incl.app d), Category.assoc, ← NatTrans.comp_app _ incl, hH',
    ← NatTrans.comp_app (rightSideEnds hlower hupper), rightSideEnds_rightSide,
    NatTrans.comp_app _ (rightSide hupper), ← hk₀ d,
    NatTrans.comp_app (Functor.whiskerRight (Functor.whiskerLeft F ι) _), ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ (Functor.whiskerRight (Functor.whiskerLeft F (reversedCube k)) _ ≫
    Hk).app d) (SSet.ι₀_comp _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Pairs with a universal cap are objects, at the shapes of the cube times the corner.**  Let
`c` be a cap of one dimension less in whose components framed theories of the reversed truncation
are pairs, and let the cube `k`, `e` be its square.  If a path `Hk` of reversed caps in the upper
half, `Hv` in the overlap on the boundary, starts on the cube at the right side of `g` and ends at
the upper tilt of the reversed `c`, and right sides of universal caps over lower halves are chosen,
evaluation at the labelled point is a weak equivalence on pairs with a universal cap. -/
theorem isWeakEquivalence_cubeCapPairs_of_movedCap (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 1) D))
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 2) D))
    {v₁ : (part (cubeCornerBoundary j)).toDiagram ⟶ (regularFrames (j + 1)).toDiagram}
    {c : (part (cubeCorner j)).toDiagram ⟶ Opens.fieldBord (frameType (j + 2) (j + 2))}
    {hc : v₁ ≫ (regularFrames (j + 1)).ι = Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c}
    {U : Set (SSet.π₀ (mapSpace (part (cubeCorner j)).toDiagram (Local.model
      ((revTarget (Fin.last (j + 1))).obj (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1)))))}
    (hP : IsPairsForm hc U)
    {e : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (part (cubeCornerBoundary j)).toDiagram}
    {k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram}
    (sq : IsPushout e (part (boundary 1 (cubeIndex (j + 2)))).ι
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) k)
    {g : (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
      forgetLast (j + 2) ⋙ Opens.fieldBord (slicedType (j + 2))}
    (hlower : IsLowerLeft g) (hupper : IsUpperRight g)
    (hhom : Canon.IsHomotopic
      (mapSpace.precomp (Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
        cubeCapBoundary (j + 1)) (Local.model C))
      (mapSpace.precomp (g ≫ regularMap (j + 2)) (Local.model C)))
    (hidle : ∀ z, SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (j + 1) ≫
        lowerSide hlower) (Local.model C)).app (op ⦋0⦌) z) ∈ leftSideClasses hC)
    {Hv : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        overlapDiagram (j + 1)}
    {Hk : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCorner j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        halfDiagram (j + 1) 1}
    (hH : Hv ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))) _ ≫ Hk)
    (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d =
      (Functor.whiskerLeft (forgetLast (j + 2)) (revCapBoundary (Fin.last (j + 1)) v₁) ≫
        Functor.whiskerLeft (forgetLast (j + 2)) (upperOverlapTilt (j + 1))).app d)
    (hk₁ : ∀ d, SSet.ι₁ ≫ Hk.app d =
      (Functor.whiskerLeft (forgetLast (j + 2)) (revCap (Fin.last (j + 1)) c) ≫
        Functor.whiskerLeft (forgetLast (j + 2)) (upperTilt (j + 1))).app d)
    (hk₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight
        (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)) _ ≫ Hk).app d =
      (rightSide hupper).app d)
    (hgood : ∀ (z : (mapSpace (halfDiagram (j + 1) (-1)) (Local.model C)) _⦋0⦌)
      (b : (mapSpace (part (cubeCorner (j + 1))).toDiagram (Local.model C)) _⦋0⦌)
      (y : (pullback (mapSpace.precomp (rightSideEnds hlower hupper) (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι) : SSet.{0}) _⦋0⦌),
      SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
        (cubeAll pairCorner (j + 1)) →
      (mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
          Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
            Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
              (Local.model C)).app (op ⦋0⦌) b =
        (mapSpace.precomp (lowerSide hlower) (Local.model C)).app (op ⦋0⦌) z →
      (pullback.fst (mapSpace.precomp (rightSideEnds hlower hupper) (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι)).app (op ⦋0⦌) y =
        (restrictOverlap (j + 1) (-1) (Local.model C)).app (op ⦋0⦌) z →
      (pullback.snd (mapSpace.precomp (rightSideEnds hlower hupper) (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι)).app (op ⦋0⦌) y =
        (mapSpace.precomp (cubeEdgeFace (j + 1) ≫
          Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
            Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
              (Local.model C)).app (op ⦋0⦌) b →
      SSet.π₀.mk y ∈ upperClasses (isPushout_revCell (Fin.last (j + 1)) sq)
        (Functor.whiskerLeft (forgetLast (j + 2)) (revCapBoundary (Fin.last (j + 1)) v₁) ≫
          Functor.whiskerLeft (forgetLast (j + 2)) (upperOverlapTilt (j + 1)))
        (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
          (reversedCubeBoundary e)) _ ≫ Hv)
        (rightSideEnds hlower hupper) (reversedCapClasses U)) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (cubeCapBoundary (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
              (cubeAll pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (elementMap (labelledPoint (j + 2))) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  let F := forgetLast (j + 2)
  let ι := (part (boundary 1 (cubeIndex (j + 2)))).ι
  let incl := Functor.whiskerLeft F (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1)))
  have : Mono (Functor.whiskerLeft F ι) := Canon.mono_whiskerLeft (F := F) ι inferInstance
  have hH' : (Functor.whiskerRight (Functor.whiskerLeft F (reversedCubeBoundary e)) _ ≫ Hv) ≫
      incl = Functor.whiskerRight (Functor.whiskerLeft F ι) _ ≫
        Functor.whiskerRight (Functor.whiskerLeft F (reversedCube k)) _ ≫ Hk := by
    rw [Category.assoc, hH, ← Category.assoc, ← Category.assoc, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp]
    exact congrArg (fun f ↦ Functor.whiskerRight (Functor.whiskerLeft F f) _ ≫ Hk)
      (isPushout_revCell (Fin.last (j + 1)) sq).w
  have hw₁ : ∀ d, SSet.ι₁ ≫ (Functor.whiskerRight (Functor.whiskerLeft F
      (reversedCubeBoundary e)) _ ≫ Hv).app d =
      (Functor.whiskerLeft F (reversedCubeBoundary e) ≫
        Functor.whiskerLeft F (revCapBoundary (Fin.last (j + 1)) v₁) ≫
          Functor.whiskerLeft F (upperOverlapTilt (j + 1))).app d := fun d ↦ by
    rw [NatTrans.comp_app _ Hv, NatTrans.comp_app (Functor.whiskerLeft F _), ← hv₁ d,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Hv.app d) (SSet.ι₁_comp _)
  have hw₀ := ι₀_reversedCubeBoundary_path sq hlower hupper hH hk₀
  exact isWeakEquivalence_cubeCapPairs_of_sides hC hd hframed
    ((isLocal_cubeSides_le (j + 1)).isWeakEquivalence_precomp_of_fibrant hF
      (Local.isTarget_of_isSymmetricMonoidalComplete hZ))
    (isWeakEquivalence_precomp_cubeSide_cornerLeft hF hZ) isPushout_cubeSides
    (cubeEdgeEnds_lowerSide hlower hupper) (rightSideEnds_rightSide hlower hupper)
    (g := g) rfl rfl hhom hidle _
    (exists_isWeakEquivalence_upperPairs_reversed hC hP hd j.succ_pos hlow hframed sq hw₀ hw₁ _
      hH' hk₀ (fun d ↦ by
        rw [NatTrans.comp_app _ Hk, NatTrans.comp_app (Functor.whiskerLeft F _), ← hk₁ d,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ Hk.app d) (SSet.ι₁_comp _))
      (rightSideEnds_rightSide hlower hupper))
    hgood

end CobordismGeneral.Values
