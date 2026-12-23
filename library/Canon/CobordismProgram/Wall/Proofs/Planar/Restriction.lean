import Canon.CobordismGeneral.Values.Proofs.Overlap.Glue
import Canon.CobordismProgram.Wall.Proofs.Planar.HalfSheets

/-!
# Restriction to the planar part

The surfaces with a planar wall are glued, for targets, from those off the wall and those in the
planar part along those which are both.  Off the wall they are glued from the two sides, on each of
which planar surfaces are all surfaces to targets in which framed theories are objects.  So these
targets do not see the difference between the surfaces with a planar wall in the planar part and
all surfaces with a planar wall.

## Main results

* `CobordismProgram.Walls.Planar.isWeakEquivalence_precomp_offWallPlanar`.
* `CobordismProgram.Walls.Planar.isWeakEquivalence_precomp_planarRegionSide`.
-/

open CategoryTheory Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open CobordismGeneral.Values (isWeakEquivalence_precomp_restrictMap_union)
open CobordismProgram.Excision (Side sideSub offWall isPointProperty_offWall)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

/-- An inclusion into a class no larger is local. -/
theorem isLocal_homOfLE_of_ge {N : ℕ} {F : Local.Diagram N} {A B : Local.Sub F} (h : A ≤ B)
    (h' : B ≤ A) : Local.IsLocal (Local.Sub.homOfLE h) := by
  have : IsIso (Local.Sub.homOfLE h) := ⟨Local.Sub.homOfLE h', rfl, rfl⟩
  exact Local.isLocal_of_isIso _

/-- Where each point with one condition has one of two others, the families all of whose points
have the one or all the other include locally in those all of whose points have the condition. -/
theorem isLocal_union_le_pointSub {n : ℕ} {D : FieldType (n + 1)} {P Q R : PointProperty D}
    (hP : IsPointProperty P) (hQ : IsPointProperty Q) (hR : IsPointProperty R)
    (hcover : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total),
        R σ p → P σ p ∨ Q σ p)
    (hle : Local.Sub.union (pointSub hP) (pointSub hQ) ≤ pointSub hR) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  let S : Side D :=
    { everywhere := R
      overCut := fun _ _ _ _ _ _ ↦ True
      isPointProperty_everywhere := hR
      isPointProperty_overCut := fun _ ↦ { congr := fun _ ↦ Iff.rfl, isOpen := fun _ ↦ by simp } }
  have hS : sideSub S = pointSub hR :=
    Local.Sub.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ _ ↦ trivial⟩⟩
  have hint : Local.Sub.inter (Local.Sub.union (pointSub hP) (pointSub hQ)) (sideSub S) =
      Local.Sub.union (pointSub hP) (pointSub hQ) :=
    Local.Sub.ext fun z ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS ▸ hle z h⟩⟩
  have hloc := Excision.isLocal_union_le_sideSub_of_wallThin (S := S) hP hQ
    (fun y p h ↦ hcover y p h) fun _ _ _ _ _ ↦ trivial
  revert hloc
  generalize Local.Sub.inter_le_right (Local.Sub.union (pointSub hP) (pointSub hQ)) (sideSub S) = e
  revert e
  rw [hint, hS]
  exact fun _ h ↦ h

/-- Off the wall and in the planar part. -/
def offWallPlanar : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ offWall _ σ p ∧ planarRegion σ p

/-- Being off the wall and planar is a condition at the points. -/
theorem isPointProperty_offWallPlanar : IsPointProperty offWallPlanar where
  congr h := and_congr ((isPointProperty_offWall _).congr h)
    (isPointProperty_planarRegion.congr h)
  isOpen σ := ((isPointProperty_offWall _).isOpen σ).inter
    (isPointProperty_planarRegion.isOpen σ)

/-- They are off the wall. -/
theorem pointSub_offWallPlanar_le :
    pointSub isPointProperty_offWallPlanar ≤ pointSub (isPointProperty_offWall (frameType 2 2)) :=
  fun _ _ _ h p ↦ (h p).1

/-- Off the wall the first coordinate has one of the two signs. -/
theorem offWall_iff {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a} {p : σ.family.total} :
    offWall _ σ p ↔ onSideOf _ (1 : ℝ) σ p ∨ onSideOf _ (-1 : ℝ) σ p := by
  change p.1.1.1 0 ≠ 0 ↔ 0 < (1 : ℝ) * p.1.1.1 0 ∨ 0 < (-1 : ℝ) * p.1.1.1 0
  rw [one_mul, neg_one_mul, neg_pos]
  exact lt_or_lt_iff_ne.symm.trans or_comm

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (hC : IsSymmetricMonoidalComplete C)
  (heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint 2 C))

include hC heval in
/-- **Off the wall.** Targets in which framed theories are objects do not see the difference
between the planar surfaces off the wall and all surfaces off the wall. -/
theorem isWeakEquivalence_precomp_offWallPlanar :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE pointSub_offWallPlanar_le) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let Q : ℝ → Local.Sub (Opens.fieldBord (frameType 2 2)) := fun ε ↦
    sideOf (frameType 2 2) ε
  let QP : ℝ → Local.Sub (Opens.fieldBord (frameType 2 2)) := fun ε ↦
    pointSub (isPointProperty_halfPlanar ε)
  have hboth : Local.Sub.inter (Q 1) (Q (-1)) ≤ Local.Sub.inter (QP 1) (QP (-1)) :=
    fun _ _ _ h ↦ ⟨fun p ↦ absurd (h.2 p) fun h' ↦ lt_asymm
      (show 0 < (1 : ℝ) * p.1.1.1 0 from h.1 p) (by simp [onSideOf] at h' ⊢; linarith),
      fun p ↦ absurd (h.2 p) fun h' ↦ lt_asymm
      (show 0 < (1 : ℝ) * p.1.1.1 0 from h.1 p) (by simp [onSideOf] at h' ⊢; linarith)⟩
  exact isWeakEquivalence_precomp_restrictMap_union
    (Local.isInjectivelyFibrant_model hT) (𝟙 _)
    (s₁ := QP 1) (s₂ := QP (-1)) (s := pointSub isPointProperty_offWallPlanar)
    (t₁ := Q 1) (t₂ := Q (-1)) (t := pointSub (isPointProperty_offWall (frameType 2 2))) rfl rfl
    (fun _ _ _ h ↦ h.elim (fun h p ↦ ⟨offWall_iff.2 (Or.inl (h p).1), (h p).2⟩)
      fun h p ↦ ⟨offWall_iff.2 (Or.inr (h p).1), (h p).2⟩)
    (fun _ _ _ h ↦ h.elim (fun h p ↦ offWall_iff.2 (Or.inl (h p)))
      fun h p ↦ offWall_iff.2 (Or.inr (h p)))
    ((isLocal_union_le_pointSub _ _ _ (fun σ p h ↦ (offWall_iff.1 h.1).imp
      (fun h' ↦ ⟨h', h.2⟩) fun h' ↦ ⟨h', h.2⟩) _).isWeakEquivalence hT)
    ((isLocal_union_le_pointSub _ _ _ (fun σ p h ↦ offWall_iff.1 h) _).isWeakEquivalence hT)
    (fun z h ↦ pointSub_halfPlanar_le 1 z h) (fun z h ↦ pointSub_halfPlanar_le (-1) z h)
    (fun z h ↦ ⟨pointSub_halfPlanar_le 1 z h.1, pointSub_halfPlanar_le (-1) z h.2⟩)
    (fun z h ↦ pointSub_offWallPlanar_le z h)
    (isWeakEquivalence_precomp_halfPlanar one_ne_zero hC heval)
    (isWeakEquivalence_precomp_halfPlanar (neg_ne_zero.2 one_ne_zero) hC heval)
    ((isLocal_homOfLE_of_ge (A := Local.Sub.inter (QP 1) (QP (-1)))
      (B := Local.Sub.inter (Q 1) (Q (-1)))
      (fun _ _ z h ↦ ⟨pointSub_halfPlanar_le 1 z h.1, pointSub_halfPlanar_le (-1) z h.2⟩)
      hboth).isWeakEquivalence hT)

/-- Off the wall every surface has a planar wall. -/
theorem pointSub_offWall_le_sideSub :
    pointSub (isPointProperty_offWall (frameType 2 2)) ≤ sideSub planarSide :=
  fun _ _ _ h ↦ ⟨fun p ↦ ⟨fun h0 ↦ absurd h0 (h p), fun h0 ↦ absurd h0 (h p)⟩,
    fun _ _ p _ h0 ↦ absurd h0 (h p)⟩

/-- The surfaces with a planar wall in the planar part are surfaces with a planar wall. -/
theorem sideSub_planarRegionSide_le : sideSub planarRegionSide ≤ sideSub planarSide :=
  fun _ _ _ h ↦ ⟨fun p ↦ (h.1 p).1, h.2⟩

include hC heval in
/-- **Restriction to the planar part.** Targets in which framed theories are objects do not see
the difference between the surfaces with a planar wall in the planar part and all surfaces with a
planar wall. -/
theorem isWeakEquivalence_precomp_planarRegionSide :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE sideSub_planarRegionSide_le) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let U := pointSub (isPointProperty_offWall (frameType 2 2))
  let I := pointSub isPointProperty_offWallPlanar
  have hI : I ≤ sideSub planarRegionSide := fun _ _ z h ↦
    ⟨fun p ↦ ⟨(pointSub_offWall_le_sideSub z (fun p ↦ (h p).1)).1 p, (h p).2⟩,
      (pointSub_offWall_le_sideSub z fun p ↦ (h p).1).2⟩
  have hu : Local.Sub.union U (sideSub planarRegionSide) ≤ sideSub planarSide := fun _ _ z h ↦
    h.elim (pointSub_offWall_le_sideSub z) (sideSub_planarRegionSide_le z)
  have hloc : Local.IsLocal (Local.Sub.homOfLE hu) := by
    have e : Local.Sub.inter (Local.Sub.union U (pointSub isPointProperty_planarRegion))
        (sideSub planarSide) = Local.Sub.union U (sideSub planarRegionSide) := by
      rw [sideSub_planarRegionSide]
      exact Local.Sub.ext fun z ↦ ⟨fun h ↦ h.1.imp id fun hp ↦ ⟨hp, h.2⟩,
        fun h ↦ h.elim (fun hz ↦ ⟨Or.inl hz, pointSub_offWall_le_sideSub z hz⟩)
          fun hz ↦ ⟨Or.inr hz.1, hz.2⟩⟩
    have h := isLocal_planarRegions
    revert h
    generalize Local.Sub.inter_le_right (Local.Sub.union U (pointSub isPointProperty_planarRegion))
      (sideSub planarSide) = e'
    revert e'
    rw [e]
    exact fun _ h ↦ h
  exact isWeakEquivalence_precomp_restrictMap_union
    (Local.isInjectivelyFibrant_model hT) (𝟙 _)
    (s₁ := I) (s₂ := sideSub planarRegionSide) (t₁ := U) (t₂ := sideSub planarRegionSide) rfl rfl
    (fun _ _ z h ↦ h.elim (hI z) id) hu
    ((isLocal_homOfLE_of_ge _ (Local.Sub.le_union_right _ _)).isWeakEquivalence hT)
    (hloc.isWeakEquivalence hT)
    (fun z h ↦ pointSub_offWallPlanar_le z h) (fun _ h ↦ h)
    (fun z h ↦ ⟨pointSub_offWallPlanar_le z h.1, h.2⟩)
    (fun z h ↦ sideSub_planarRegionSide_le z h)
    (isWeakEquivalence_precomp_offWallPlanar hC heval)
    ((isLocal_homOfLE_of_ge le_rfl le_rfl).isWeakEquivalence hT)
    ((isLocal_homOfLE_of_ge (A := Local.Sub.inter I (sideSub planarRegionSide))
      (B := Local.Sub.inter U (sideSub planarRegionSide))
      (fun _ _ z h ↦ ⟨pointSub_offWallPlanar_le z h.1, h.2⟩)
      fun _ _ _ h ↦ ⟨fun p ↦ ⟨h.1 p, (h.2.1 p).2⟩, h.2⟩).isWeakEquivalence hT)

end CobordismProgram.Walls.Planar
