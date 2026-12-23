import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.CobordismGeneral.Values.Proofs.Overlap.Cone
import Canon.CobordismProgram.Wall.Proofs.Sides.Translation

/-!
# The point on one side of the wall

The framed point translated off the wall lies on one side of it.  So when framed field theories
are objects, maps out of the framed bordisms on a side are determined by their value at this
point, also read in one direction more.  Its product with the interval is the translated point of
the next dimension.

## Main definitions

* `CobordismProgram.Walls.sidePoint k hr`: the translated point.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_sidePoint`,
  `isWeakEquivalence_precomp_sidePoint_read`
* `CobordismProgram.Walls.suspBordism_sidePoint`: its product with the interval.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.model Local.isTarget_of_isSymmetricMonoidalComplete
    Opens.value objectIndex)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast suspBordism dropPoint)
open CobordismGeneral.Assembly (framesPoint)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable (k : ℕ) {r : ℝ} (hr : r ≠ 0)

/-- The points of the translated point. -/
theorem mem_part_translate_framesPoint {β : Fin 1} {p : Point k 0} :
    p ∈ (translate (framesPoint k : StructuredFamily (fieldStructure (frameType k k)) 1
        (fun _ ↦ 0) ⦋0⦌) (ContinuousMap.const _ r)).family.part β ↔
      p.1.1 = Pi.single 0 r ∧ ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1 := by
  refine mem_part_translate.trans ?_
  change (p.1.1 - Pi.single 0 r = 0 ∧ ∀ i, p.1.2 i - 0 ∈ Ioo (0 : ℝ) 1) ↔ _
  simp only [sub_zero, sub_eq_zero]

include hr in
/-- The translated point lies on the side of its amount. -/
theorem mem_sideOf_translate_framesPoint :
    (sideOf (frameType k k) r).Mem (translate (framesPoint k : StructuredFamily
      (fieldStructure (frameType k k)) 1 (fun _ ↦ 0) ⦋0⦌) (ContinuousMap.const _ r)) := fun p ↦ by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨h, -⟩ := (mem_part_translate_framesPoint k).1 hβ
  change 0 < r * p.1.1.1 0
  rw [h, Pi.single_eq_same]
  exact mul_self_pos.2 hr

/-- **The point translated to one side.** -/
def sidePoint : ((sideOf (frameType k k) r).toDiagram.obj (objectIndex k)) _⦋0⦌ :=
  ⟨translate (framesPoint k : StructuredFamily (fieldStructure (frameType k k)) 1
    (fun _ ↦ 0) ⦋0⦌) (ContinuousMap.const _ r), mem_sideOf_translate_framesPoint k hr⟩

/-- Its frame is the standard one. -/
theorem value_sidePoint (p : (sidePoint k hr).1.family.total) :
    (Opens.value (sidePoint k hr).1 p : Fin k → Canon.Bordism.Ambient k) =
      fun i ↦ ((0, Pi.single i 1) : Canon.Bordism.Ambient k) :=
  (value_translate _ _ p).trans rfl

/-- The translated point among all framed bordisms. -/
theorem translateBord_app_framesPoint :
    ((translateBord (frameType k k) r).app (objectIndex k)).app (op ⦋0⦌) (framesPoint k) =
      ((sideOf (frameType k k) r).ι.app (objectIndex k)).app (op ⦋0⦌) (sidePoint k hr) := rfl

/-- **The translated point generates**, when framed field theories are objects. -/
theorem isWeakEquivalence_precomp_sidePoint
    (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) (hD : IsSymmetricMonoidalComplete D)
    (heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint k D)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (sidePoint k hr)) (Local.model D)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hD
  have := isIso_translateBord (D := frameType k k) r
  have e : elementMap (framesPoint k) ≫ translateBord (frameType k k) r =
      elementMap (sidePoint k hr) ≫ (sideOf (frameType k k) r).ι :=
    ((CobordismGeneral.Slices.elementMap_comp _ _).trans
      (congrArg (fun x ↦ elementMap (F := CobordismLow.Opens.fieldBord (frameType k k)) x)
        (translateBord_app_framesPoint k hr))).trans
      (CobordismGeneral.Slices.elementMap_comp (sidePoint k hr)
        (sideOf (frameType k k) r).ι).symm
  have ht : Canon.IsWeakEquivalence
      (mapSpace.precomp (translateBord (frameType k k) r) (Local.model D)) :=
    (CobordismLow.Local.isLocal_of_isIso (translateBord (frameType k k) r)).isWeakEquivalence hT
  have hs : Canon.IsWeakEquivalence
      (mapSpace.precomp (sideOf (frameType k k) r).ι (Local.model D)) :=
    (isLocal_sideOf_ι hr).isWeakEquivalence hT
  have h := ht.comp (CobordismGeneral.Values.isWeakEquivalence_precomp_framesPoint D hD heval)
  have h₁ : mapSpace.precomp (translateBord (frameType k k) r) (Local.model D) ≫
      mapSpace.precomp (elementMap (framesPoint k)) (Local.model D) =
      mapSpace.precomp (sideOf (frameType k k) r).ι (Local.model D) ≫
        mapSpace.precomp (elementMap (sidePoint k hr)) (Local.model D) := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
    exact congrArg (fun u ↦ mapSpace.precomp u (Local.model D)) e
  rw [h₁] at h
  exact (Canon.IsWeakEquivalence.comp_iff_right hs).1 h

/-- **The translated point read in one direction more generates**, when framed field theories one
dimension down are objects. -/
theorem isWeakEquivalence_precomp_sidePoint_read (hk : 0 < k)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint k D)) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (elementMap (F := forgetLast k ⋙ (sideOf (frameType k k) r).toDiagram)
        (d := objectIndex (k + 1)) (sidePoint k hr)) (Local.model C)) := by
  have hT := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  have := CobordismGeneral.Slices.isIso_pointForget k
  rw [← CobordismGeneral.Slices.pointForget_elementMap, Canon.mapSpace.precomp_comp]
  exact (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast_of hC
    (isWeakEquivalence_precomp_sidePoint k hr _ hT
      (hlow _ hT (CobordismGeneral.Slices.hasDuals_truncation hk hd)))).comp
    ((CobordismLow.Local.isLocal_of_isIso (CobordismGeneral.Slices.pointForget k)).isWeakEquivalence
      (Local.isTarget_of_isSymmetricMonoidalComplete hC))

/-- **The product of the translated point with the interval** is the translated point. -/
theorem suspBordism_sidePoint :
    suspBordism (k := fun _ : Fin (k + 1) ↦ 0) (sidePoint k hr).1.family =
      (sidePoint (k + 1) hr).1.family := by
  have h := CobordismGeneral.Slices.suspBordism_point (n := k) 0
  refine BordismFamily.ext (congrArg (fun σ ↦ σ.intervals) h :) (funext fun β ↦ Set.ext fun p ↦ ?_)
  refine Iff.trans ?_ (mem_part_translate_framesPoint (k + 1)).symm
  have hdrop := mem_part_translate_framesPoint (r := r) k (β := β) (p := dropPoint p)
  refine ⟨fun hp ↦ ?_, fun hp ↦ ⟨hp.2 _, hdrop.2 ⟨hp.1, fun i ↦ hp.2 i.castSucc⟩⟩⟩
  obtain ⟨h₁, h₂⟩ := hdrop.1 hp.2
  exact ⟨h₁, Fin.lastCases hp.1 h₂⟩

end CobordismProgram.Walls
