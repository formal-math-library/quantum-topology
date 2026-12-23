import Canon.CobordismProgram.Wall.Proofs.Base.BaseTilt
import Canon.CobordismProgram.Wall.Proofs.Base.CornerPairs
import Canon.CobordismProgram.Wall.Proofs.Overlap.WallFrames

/-!
# Theories of the regular walls as pairs on the two parts

Maps out of the bordisms with regular walls are the pairs of maps out of the lower and the upper
part agreeing on the overlap.  The tilt of the framed bordisms with walls into the lower half, read
in one direction more, maps into the lower part; the tilts at height one into the upper half and,
of regular walls, into both halves agree.

## Main definitions

* `CobordismProgram.Walls.halfWallTilt k ε`: the tilt of walls into a half.
* `CobordismProgram.Walls.lowerWallMap k`: the map into the lower part.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_restrictBase`
* `CobordismProgram.Walls.baseTilt_homOfLE`: the tilts at height one agree.
-/

open CategoryTheory Limits Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.IsLocal Local.model
  Local.isTarget_of_isSymmetricMonoidalComplete)
open CobordismGeneral.Slices (forgetLast)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable (k : ℕ)

/-- **The tilt of the framed bordisms with walls into a half.** -/
def halfWallTilt {ε : ℝ} (h : ε ≠ 0) : (sideSub (wallSide k)).toDiagram ⟶
    (slicedWallSubOn (InWallHalf (k := k) ε)).toDiagram :=
  Local.Sub.homOfLE (wallFrames_eq_sideSub k).ge ≫ wallTilt k ε h ≫
    Local.Sub.homOfLE (slicePlaceSub_eq _).le

/-- It is local. -/
theorem isLocal_halfWallTilt {ε : ℝ} (h : ε ≠ 0) : Local.IsLocal (halfWallTilt k h) :=
  (isLocal_homOfLE_of_eq _ (wallFrames_eq_sideSub k).symm).comp
    ((CobordismLow.Local.isLocal_of_levelwise (isWeakEquivalence_wallTilt_app ε h)).comp
      (isLocal_homOfLE_of_eq _ (slicePlaceSub_eq _)))

/-- **The framed bordisms with walls into the lower part.** -/
def lowerWallMap : forgetLast (k + 1) ⋙ (sideSub (wallSide k)).toDiagram ⟶
    (lowerBase k).toDiagram :=
  Functor.whiskerLeft (forgetLast (k + 1)) (halfWallTilt k (neg_ne_zero.2 one_ne_zero)) ≫
    lowerProduct k

/-- Both halves are in the upper one. -/
theorem slicedWallSubOn_inBothHalves_le :
    slicedWallSubOn (InBothHalves (k := k)) ≤ slicedWallSubOn (InWallHalf 1) :=
  fun _ _ _ h ↦ ⟨h.1, h.2.1, fun q ↦ (h.2.2 q).1⟩

/-- The tilts into both halves and the upper one agree. -/
theorem baseTilt_homOfLE :
    baseTilt k ≫ Local.Sub.homOfLE (slicedWallSubOn_inBothHalves_le k) =
      Local.Sub.homOfLE (baseSub_le_wallSide k) ≫ halfWallTilt k one_ne_zero := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := z.1
  exact Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦
    value_heightHalfTilt one_ne_zero σ ⟨p, hp⟩)

variable {k}

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1 + 1)}
  (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- **Theories of the regular walls are pairs of theories of the two parts agreeing on the
overlap.** -/
theorem isWeakEquivalence_restrictBase :
    Canon.IsWeakEquivalence (pullback.lift
      (mapSpace.precomp (Local.Sub.homOfLE (lowerBase_le_baseSub (k := k))) (Local.model C))
      (mapSpace.precomp
        (Local.Sub.homOfLE (regularClass_le_baseSub (n := k + 1) (InWallHalf 1))) (Local.model C))
      (f := mapSpace.precomp (Local.Sub.homOfLE overlapBase_le_lowerBase) (Local.model C))
      (g := mapSpace.precomp (Local.Sub.homOfLE overlapBase_le_upperBase) (Local.model C))
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]; rfl)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hau := Local.Sub.le_union_left (lowerBase k) (upperBase k)
  have hbu := Local.Sub.le_union_right (lowerBase k) (upperBase k)
  have pb := Canon.mapSpace.isPullback_precomp
    (Local.Sub.isPushout_of_le_union overlapBase_le_lowerBase overlapBase_le_upperBase hau hbu
      inter_lowerBase_upperBase.le le_rfl) (Local.model C)
  have key : ∀ {w : mapSpace (baseSub (k + 1)).toDiagram (Local.model C) ⟶ _},
      w = mapSpace.precomp (Local.Sub.homOfLE union_lowerBase_upperBase_le) (Local.model C) ≫
        pb.isoPullback.hom → Canon.IsWeakEquivalence w := by
    rintro w rfl
    exact (isLocal_union_lowerBase_upperBase.isWeakEquivalence hT).comp
      (Canon.IsWeakEquivalence.of_isIso _)
  refine key (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) pb.isoPullback_hom_fst).symm
    rw [← Canon.mapSpace.precomp_comp]
    rfl
  · rw [pullback.lift_snd, Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) pb.isoPullback_hom_snd).symm
    rw [← Canon.mapSpace.precomp_comp]
    rfl

end CobordismProgram.Walls
