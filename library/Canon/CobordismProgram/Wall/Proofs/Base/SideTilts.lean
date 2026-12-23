import Canon.CobordismGeneral.Values.Proofs.Overlap.Equivalence
import Canon.CobordismProgram.Wall.Proofs.Base.IndexSwap
import Canon.CobordismProgram.Wall.Proofs.Base.Products
import Canon.CobordismProgram.Wall.Proofs.OffWall.Shift
import Canon.CobordismProgram.Wall.Proofs.Sides.Translation

/-!
# The tilts on one side of the wall

Moves to one side keep the last times of sliced values and of frames.  So on one side the tilt of
the framed bordisms into the half at the height before the last is a weak equivalence at every
index, and targets with duals see the tilt of those without critical points into the overlap as an
equivalence, when framed field theories in that dimension and the one below are objects.

## Main definitions

* `CobordismProgram.Walls.sideTilt`, `sideOverlapTilt`: the tilts on a side.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_sideTilt_app`.
* `CobordismProgram.Walls.isWeakEquivalence_precomp_sideOverlapTilt`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.Index Local.IsLocal Local.model Local.Sub.inter
  Opens.fieldBord Opens.value Local.isTarget_of_isSymmetricMonoidalComplete)
open CobordismLow.Tower (pointSub)
open CobordismGeneral.Slices (forgetLast slicedType lastTimes)
open CobordismGeneral.Values (regularFrames overlapTilt halfTilt)
open Canon (mapSpace TopologicalSimplex)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n k : ℕ} {r ε : ℝ}

section Shift

variable {m : ℕ} {a : SimplexCategory} {u : C(TopologicalSimplex a.len, I)}

/-- Moves to a side keep the last times of sliced values. -/
theorem exists_snd_value_shiftFamily {d : Fin n → ℕ}
    {τ : StructuredFamily (fieldStructure (slicedType n)) m d a}
    (p : (OffWall.shiftFamily r u τ).family.total) :
    ∃ q : τ.family.total,
      (Opens.value (OffWall.shiftFamily r u τ) p).2 = (Opens.value τ q).2 := by
  obtain ⟨q, -, -, -, hv⟩ := OffWall.exists_oldPoint p
  exact ⟨q, hv ▸ rfl⟩

/-- Moves to a side keep framed bordisms without critical points of the last time. -/
theorem isRegular_shiftFamily {d : Fin (n + 1) → ℕ}
    {τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m d a}
    (h : CobordismLow.Slices.IsRegular τ.family) :
    CobordismLow.Slices.IsRegular (OffWall.shiftFamily r u τ).family := by
  refine (isRegular_iff_lastTimes_ne_zero _).2 fun p ↦ ?_
  obtain ⟨q, -, -, -, hv⟩ := OffWall.exists_oldPoint p
  rw [hv]
  refine fun e ↦ (isRegular_iff_lastTimes_ne_zero _).1 h q (funext fun i ↦ ?_)
  refine Eq.trans ?_ (congrFun e i)
  exact (congrFun (OffWall.snd_tangentMap_shiftMove _ _) _).symm

end Shift

variable (k r) (h : ε ≠ 0)

/-- The half at the height on one side. -/
abbrev sideHalf (ε : ℝ) : Local.Sub (Opens.fieldBord (slicedType (k + 1))) :=
  Local.Sub.inter (sideOf (slicedType (k + 1)) r) (heightHalf k ε)

/-- The overlap at the height on one side. -/
abbrev sideHeightOverlap : Local.Sub (Opens.fieldBord (slicedType (k + 1))) :=
  Local.Sub.inter (sideOf (slicedType (k + 1)) r) (heightOverlap k)

/-- The framed bordisms without critical points on one side. -/
abbrev sideRegular : Local.Sub (Opens.fieldBord (frameType (k + 1) (k + 1))) :=
  Local.Sub.inter (sideOf (frameType (k + 1) (k + 1)) r) (regularFrames k)

/-- **The tilt on one side into the half at the height.** -/
def sideTilt : (sideOf (frameType (k + 1) (k + 1)) r).toDiagram ⟶ (sideHalf k r ε).toDiagram :=
  Local.Sub.lift ((sideOf (frameType (k + 1) (k + 1)) r).ι ≫ heightHalfTilt k h ≫
      (heightHalf k ε).ι) _
    fun {d L} z ↦ ⟨fun p ↦ z.2 ⟨p.1, p.2⟩, (((heightHalfTilt k h).app d).app L z.1).2⟩

/-- **The tilt on one side into the overlap at the height.** -/
def sideOverlapTilt : (sideRegular k r).toDiagram ⟶ (sideHeightOverlap k r).toDiagram :=
  Local.Sub.lift (Local.Sub.homOfLE (Local.Sub.inter_le_right _ _) ≫ heightOverlapTilt k h ≫
      (heightOverlap k).ι) _
    fun {d L} z ↦ ⟨fun p ↦ z.2.1 ⟨p.1, p.2⟩,
      (((heightOverlapTilt k h).app d).app L ⟨z.1, z.2.2⟩).2⟩

variable {k r} (hr : r ≠ 0)

include hr in
/-- **The tilt on one side is a weak equivalence at every index.** -/
theorem isWeakEquivalence_sideTilt_app (d : Local.Index (k + 1)) :
    HigherCat.IsWeakEquivalence ((sideTilt k r h).app d) := by
  refine IsWeakEquivalence.of_comp_right
    (OffWall.isWeakEquivalence_homOfLE_half hr (heightHalf k ε) (fun _ _ hz p ↦ ?_) d) ?_
  · obtain ⟨q, hq⟩ := exists_snd_value_shiftFamily p
    rw [hq]
    exact hz q
  · exact (isWeakEquivalence_sideOf_ι_app hr d).comp (isWeakEquivalence_heightHalfTilt_app h d)

include hr in
/-- **Targets with duals see the tilt on one side into the overlap as an equivalence**, given the
framed theorem in dimensions `k` and `k + 1`. -/
theorem isWeakEquivalence_precomp_sideOverlapTilt (hk : 0 < k)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint k D))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) (htop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1) C)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (sideOverlapTilt k r h) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have h₁ := (CobordismLow.Local.isLocal_of_levelwise (OffWall.isWeakEquivalence_homOfLE_half hr
    (regularFrames k) fun _ _ hz ↦ isRegular_shiftFamily hz)).isWeakEquivalence hT
  have h₂ := (CobordismLow.Local.isLocal_of_levelwise (OffWall.isWeakEquivalence_homOfLE_half hr
    (heightOverlap k) fun _ _ hz p ↦ by
      obtain ⟨q, hq⟩ := exists_snd_value_shiftFamily p
      rw [hq]
      exact hz q)).isWeakEquivalence hT
  have := isIso_swapOverlap (k := k)
  have h₃ : Canon.IsWeakEquivalence
      (mapSpace.precomp (heightOverlapTilt k h) (Local.model C)) := by
    rw [heightOverlapTilt, mapSpace.precomp_comp]
    exact ((CobordismLow.Local.isLocal_of_isIso (swapOverlap k)).isWeakEquivalence hT).comp
      (CobordismGeneral.Values.isWeakEquivalence_precomp_overlapTilt h hk hlow hC hd htop)
  have e : sideOverlapTilt k r h ≫
        Local.Sub.homOfLE (Local.Sub.inter_le_right _ (heightOverlap k)) =
      Local.Sub.homOfLE (Local.Sub.inter_le_right _ (regularFrames k)) ≫
        heightOverlapTilt k h := rfl
  have h₁' : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (sideOf (frameType (k + 1) (k + 1)) r) (regularFrames k)))
        (Local.model C)) := h₁
  have h₂' : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE
      (Local.Sub.inter_le_right (sideOf (slicedType (k + 1)) r) (heightOverlap k)))
        (Local.model C)) := h₂
  have hc := h₃.comp h₁'
  rw [← mapSpace.precomp_comp, ← e, mapSpace.precomp_comp] at hc
  exact (Canon.IsWeakEquivalence.comp_iff_right h₂').1 hc

end CobordismProgram.Walls
