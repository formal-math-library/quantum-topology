import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CapElements
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CapMembership
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.Instance

/-!
# The right sides of universal caps, for caps moved to the hemispheres

Let theories in one dimension less, forwards and read backwards in their last direction, be pairs
with the same cap, carried into the lower half along a path from a lower cap `lc`.  When the left
short edge of the sides is the square of `lc` and the start of the path of the boundary in the
overlap is `lc` on the top, the right sides of universal caps over theories on the lower half lie
in the components of the upper half.

## Main results

* `CobordismGeneral.Values.mk_mem_upperClasses_of_movedCap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
  CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.Local (part part_mono boundary corep Sub.homOfLE pairCorner cornerLeft
  cornerLeft_le cornerSides cornerSides_le cornerBoundary_le)
open Canon (mapSpace)
open CobordismGeneral.Slices (forgetLast appendLast slicedType)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeIndex cornerCube cubeUnit_cubeAll_val)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- The reversed caps on the presentation are those on the reversed presentation. -/
theorem preimage_reversedCapClasses_presentedCaps {B : Local.Diagram (j + 2)}
    (hC : IsSymmetricMonoidalComplete C) (β : cubePart j pairCorner ⟶ B) :
    SSet.mapπ₀ (mapSpace.precomp (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) β)
        (Local.model (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1))) ⁻¹'
      (SSet.mapπ₀ (revReading (Fin.last (j + 1)) (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1)
          (cubePart j pairCorner)) ⁻¹'
        capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
          (Slices.isSymmetricMonoidalComplete_truncation hC))) ⊆
      reversedCapClasses (presentedCaps (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
        (Slices.isSymmetricMonoidalComplete_truncation hC)) β) := by
  intro y hy
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective y
  rename _ => hx
  simp only [Set.mem_preimage, presentedCaps, reversedCapClasses, SSet.mapπ₀_mk] at hx ⊢
  rw [← NatTrans.comp_app_apply] at hx ⊢
  rwa [← precomp_revReading]

/-- **Right sides of universal caps over lower halves.**  The hypothesis `hthree` is the theorem
on a cap, a lower and a reversed upper cap which share their cells. -/
theorem mk_mem_upperClasses_of_movedCap (hC : IsSymmetricMonoidalComplete C)
    (hthree : ∀ (fb : cubePart (j + 1) pairCorner ⟶ Local.model C)
      (fl : forgetLast (j + 2) ⋙ cubePart j pairCorner ⟶ Local.model C)
      (fu : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙ cubePart j pairCorner ⟶
        Local.model C),
      SSet.π₀.mk (mapSpace.ofHom fb) ∈ capClasses hC →
      SSet.π₀.mk (mapSpace.ofHom fl) ∈
        SSet.mapπ₀ (readTruncated j pairCorner (Local.model C)) ⁻¹'
          unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC) →
      ((Local.model C).map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
          (((cubeUnit (j + 1) (part pairCorner).toDiagram).app _).app (op ⦋0⦌)
            firstEdgeElement)) =
        (fl.app _).app (op ⦋0⦌) (truncatedElement _ boxElement) →
      ((Local.model C).map (eqToHom (planarIndex j))).app (op ⦋0⦌) ((fb.app _).app (op ⦋0⦌)
          (((cubeUnit (j + 1) (part pairCorner).toDiagram).app _).app (op ⦋0⦌)
            secondEdgeElement)) =
        (fu.app _).app (op ⦋0⦌) (reversedElement _ boxElement) →
      (fu.app _).app (op ⦋0⦌) (reversedElement _ topElement) =
        (fl.app _).app (op ⦋0⦌) (truncatedElement _ topElement) →
      SSet.π₀.mk (mapSpace.ofHom fu) ∈
        SSet.mapπ₀ (Slices.truncationReading C
            (revIndex (Fin.last (j + 1)) ⋙ cubePart j pairCorner)) ⁻¹'
          (SSet.mapπ₀ (revReading (Fin.last (j + 1))
              (C ⋙ NUpleSimplicialSpace.truncation (j + 2) 1) (cubePart j pairCorner)) ⁻¹'
            capClasses (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
              (Slices.isSymmetricMonoidalComplete_truncation hC))))
    {N T : Local.Diagram (j + 2)} {v₁ : (part (cubeCornerBoundary j)).toDiagram ⟶ N} {a : N ⟶ T}
    {c : (part (cubeCorner j)).toDiagram ⟶ T}
    {hc : v₁ ≫ a = Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c}
    (hP : IsPairsForm hc (presentedCaps (B := (part (cubeCorner j)).toDiagram)
      (Slices.isSymmetricMonoidalComplete_truncation hC) (cubeAll pairCorner j)))
    {e : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (part (cubeCornerBoundary j)).toDiagram}
    {k : corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram}
    (sq : IsPushout e (part (boundary 1 (cubeIndex (j + 2)))).ι
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) k)
    (hk : k ≫ (part (cubeCorner j)).ι = cornerCube j)
    {g : (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
      forgetLast (j + 2) ⋙ Opens.fieldBord (slicedType (j + 2))}
    (hlower : IsLowerLeft g) (hupper : IsUpperRight g)
    {φ : forgetLast (j + 2) ⋙ T ⟶ halfDiagram (j + 1) (-1)}
    {lc : forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram ⟶ halfDiagram (j + 1) (-1)}
    (H : (forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ halfDiagram (j + 1) (-1))
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = lc.app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = (Functor.whiskerLeft (forgetLast (j + 2)) c ≫ φ).app d)
    (hfirst : ((halfDiagram (j + 1) (-1)).map (eqToHom (planarIndex j))).app (op ⦋0⦌)
        (((lowerSide hlower).app _).app (op ⦋0⦌) (leftEdgePoint (j + 1))) =
      (lc.app _).app (op ⦋0⦌) (boxPoint j))
    {Hv : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        overlapDiagram (j + 1)}
    {Hk : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCorner j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        halfDiagram (j + 1) 1}
    {v₀ vT : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram ⟶ overlapDiagram (j + 1)}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d) (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = vT.app d)
    (hH : Hv ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))) _ ≫ Hk)
    (hk₀ : ∀ d, SSet.ι₀ ≫ (Functor.whiskerRight
        (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)) _ ≫ Hk).app d =
      (rightSide hupper).app d)
    (htop : ((v₀ ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)))).app
          ((appendLast (j + 2)).obj ((lastTwo j).obj
            (Local.Index.mk 1 (DualPart.cellIndex 2 0))))).app (op ⦋0⦌) (topPoint j) =
      (lc.app _).app (op ⦋0⦌)
        (((Functor.whiskerLeft (forgetLast (j + 2))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))).app _).app (op ⦋0⦌) (topPoint j)))
    (z : (mapSpace (halfDiagram (j + 1) (-1)) (Local.model C)) _⦋0⦌)
    (b : (mapSpace (part (cubeCorner (j + 1))).toDiagram (Local.model C)) _⦋0⦌)
    (y : (pullback (mapSpace.precomp (rightSideEnds hlower hupper) (Local.model C))
      (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι) : SSet.{0}) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
      (cubeAll pairCorner (j + 1)))
    (hbl : (mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
        Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
            (Local.model C)).app (op ⦋0⦌) b =
      (mapSpace.precomp (lowerSide hlower) (Local.model C)).app (op ⦋0⦌) z)
    (hfst : (pullback.fst (mapSpace.precomp (rightSideEnds hlower hupper) (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι)).app (op ⦋0⦌) y =
      (restrictOverlap (j + 1) (-1) (Local.model C)).app (op ⦋0⦌) z)
    (hsnd : (pullback.snd (mapSpace.precomp (rightSideEnds hlower hupper) (Local.model C))
        (sideRestriction C (part (boundary 1 (cubeIndex (j + 2)))).ι)).app (op ⦋0⦌) y =
      (mapSpace.precomp (cubeEdgeFace (j + 1) ≫
        Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
          Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
            (Local.model C)).app (op ⦋0⦌) b) :
    SSet.π₀.mk y ∈ upperClasses (isPushout_revCell (Fin.last (j + 1)) sq) vT
      (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (reversedCubeBoundary e)) _ ≫ Hv)
      (rightSideEnds hlower hupper)
      (reversedCapClasses (presentedCaps (B := (part (cubeCorner j)).toDiagram)
        (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1))
          (Slices.isSymmetricMonoidalComplete_truncation hC)) (cubeAll pairCorner j))) := by
  have : Mono (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) := inferInstance
  have : Mono (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
      (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))) :=
    Canon.mono_whiskerLeft (F := revIndex (Fin.last (j + 1))) _ inferInstance
  have hw₀ := ι₀_reversedCubeBoundary_path sq hlower hupper hH hk₀
  refine mk_mem_upperClasses_of_sides hC hthree (isPushout_revCell (Fin.last (j + 1)) sq)
    (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (cubeAll pairCorner j :
      cubePart j pairCorner ⟶ (part (cubeCorner j)).toDiagram))
    (preimage_reversedCapClasses_presentedCaps hC _) hv₀ hv₁ rfl hw₀
    (NatTrans.ext (funext fun d ↦ ?_)) (cubeAll pairCorner (j + 1))
    (σL := Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
      Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
        Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
    (σR := cubeEdgeFace (j + 1) ≫ Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
      Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
    (lc := Functor.whiskerLeft (forgetLast (j + 2)) (cubeAll pairCorner j) ≫ lc)
    (fun f ↦ mk_mem_preimage_unitCorners_of_pairsForm (B := (part (cubeCorner j)).toDiagram) hC
      (cubeAll pairCorner j) hP H h₀ h₁ f)
    ?_ ?_ ?_ z b y hb hbl hfst hsnd
  · rw [← hw₀ d, NatTrans.comp_app _ Hv, NatTrans.comp_app (Functor.whiskerLeft _ _), ← hv₀ d,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Hv.app d) (SSet.ι₀_comp _).symm
  · exact ⟨leftEdgePoint (j + 1), Subtype.ext ((cubeUnit_cubeSide_val _ (j + 1) _ _ _).trans
      (cubeUnit_cubeAll_val pairCorner (j + 1) _ _ firstEdgeElement).symm), hfirst⟩
  · obtain ⟨ey, hy⟩ := exists_rightEdgePoint (j + 1)
    obtain ⟨eb, hbox⟩ := reversedElement_val (j := j) _ boxElement
    obtain ⟨ec, hcube⟩ := exists_cornerCube_point j
    refine ⟨(eqToHom ey :), Subtype.ext (hy.trans
      (cubeUnit_cubeAll_val pairCorner (j + 1) _ _ secondEdgeElement).symm), Subtype.ext ?_⟩
    let r := Fin.last (j + 1)
    let f : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ (forgetLast (j + 2)).obj
        ((appendLast (j + 2)).obj ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 1)))) :=
      eqToHom ey ≫ (forgetLast (j + 2)).map (eqToHom (planarIndex j))
    have hr : ((revCell r (Local.Index.mk 1 (cubeIndex (j + 2)))).inv.app _).app (op ⦋0⦌) f =
        (revIndex r).map f := by
      refine Eq.trans (congrArg (((revCell r _).inv.app _).app (op ⦋0⦌))
        (revIndex_map_revIndex_map r f).symm) ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (revCell r (Local.Index.mk 1 (cubeIndex (j + 2)))).hom_inv_id _) (op ⦋0⦌)) _
    have hv : ∀ x, ((k.app ((forgetLast (j + 2)).obj ((appendLast (j + 2)).obj
        ((lastTwo j).obj (Local.Index.mk 1 (DualPart.cellIndex 1 1)))))).app (op ⦋0⦌) x).1 =
        Local.faceHom (q := cubeIndex (j + 2)) (Generation.cubeBox j Local.cornerVertices)
          (Function.Embedding.refl (Fin 1)) ≫ x := fun x ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hk
        ((forgetLast (j + 2)).obj ((appendLast (j + 2)).obj ((lastTwo j).obj
          (Local.Index.mk 1 (DualPart.cellIndex 1 1)))))) (op ⦋0⦌)) x :)
    refine (congrArg (fun x ↦ ((k.app _).app (op ⦋0⦌) x).1) hr).trans ((hv _).trans
      (Eq.trans ?_ hbox.symm))
    rw [hcube, Category.assoc, eqToHom_trans]
    refine congrArg (_ ≫ ·) ?_
    simp only [f, eqToHom_map, eqToHom_trans]
    rfl
  · refine ⟨topPoint j, Subtype.ext ?_, ?_⟩
    · obtain ⟨et, ht⟩ := topPoint_val j
      obtain ⟨er, hr⟩ := reversedElement_val (j := j) _ topElement
      exact ht.trans hr.symm
    · refine htop.trans (congrArg ((lc.app _).app (op ⦋0⦌)) (Subtype.ext ?_))
      obtain ⟨et, ht⟩ := topPoint_val j
      obtain ⟨er, hr⟩ := truncatedElement_val (j := j) _ topElement
      exact ht.trans hr.symm

end CobordismGeneral.Values
