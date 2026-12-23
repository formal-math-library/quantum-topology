import Canon.CobordismGeneral.Generation.Proofs.Models.MorseMap
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseMember
import Canon.CobordismProgram.Wall.Proofs.Collar.Centres
import Canon.CobordismProgram.Wall.Proofs.Models.Morse
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseAttached

/-!
# Morse data across the wall are new families of the step

For Morse data split along the wall the family with the positions of the wall is collared, has
the data of the step and the Morse form, and its one centre is the point of the origin on the
wall, where the data are not old and the rows are the framing.  So it is a new family of the step
along the wall, in the slot of the origin.

## Main definitions

* `CobordismProgram.Models.framingOfWall k n`: framings in the hyperplane as framings.
* `IsWallData.member`: the family at the label of a slot.

## Main results

* `IsWallData.member_mem_wallMorseStep`, `member_mem_wallNewPart`, `member_mem_wallSlotPart`:
  the step along the wall.
* `IsWallData.readAt_framingRows`: the rows.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Index Sub boundary part vertexMap)
open CobordismGeneral (labelType CriticalData IsCriticalIn HasCriticalPointsIn
  isPointProperty_isCriticalIn)
open CobordismGeneral.Generation (Coord FramingSpace QuadraticData IsCentre IsMorseForm
  IsMorseStepData IsCentredStep IsNewPoint morseFormPart morseFormPart_univ
  mem_singleSub_siteParts_iff cubeIndex slotMap slotAt slotAt_eq_iff offLabel readAt
  isReadable_framingRows isOpenCondition_morseStep isOpenCondition_isInFiltration)
open CobordismProgram.Collar (collarSub keepsCentresOnWall_collarSub)
open CobordismProgram.Relative (WallFramingSpace wallMorseStep atWall isPointProperty_atWall
  isCentredStepIn_wallMorseStep)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Models

/-- Framings in the hyperplane are framings. -/
def framingOfWall (k n : ℕ) : C(WallFramingSpace k n, FramingSpace k (n + 1)) :=
  ⟨fun y ↦ ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩

namespace IsWallData

section Family

variable {n m c : ℕ} {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  {k : Fin (n + 1) → ℕ} {θ : ∀ r, Fin (k r + 1) →o Fin 2} {X : QuadraticData n P k}
  {B : C(P, FramingSpace c (n + 1))} (h : IsWallData X) (hM : X.IsMorseData B θ) (β : Fin m)
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
include h

/-- It has the data of the step of its index. -/
theorem hasCriticalPointsIn_isMorseStepData :
    HasCriticalPointsIn (IsMorseStepData c) (h.family hM.admissible β g) :=
  h.hasCriticalPointsIn_family hM.admissible β g (isOpenCondition_morseStep c).isKernelDetermined
    (hM.hasCriticalPointsIn_isMorseStepData β g)

/-- It has the Morse form. -/
theorem morseFormPart_family : morseFormPart n c (h.family hM.admissible β g) univ :=
  h.isMorseForm_family hM.admissible β g (hM.isMorseForm β g)

/-- The data at the origin are not old. -/
theorem not_isInFiltration_centre {l : ℕ} (hl : l ≤ c) (s : Canon.TopologicalSimplex a.len) :
    ¬ IsCriticalIn (CriticalData.IsInFiltration l) (h.family hM.admissible β g)
      ⟨_, h.centrePoint_mem hM.admissible β g s⟩ := fun hs ↦
  hM.not_isCriticalIn_centre β g hl s ((h.isCriticalIn_centre_iff hM.admissible β g
    (isOpenCondition_isInFiltration l).isKernelDetermined s).1 hs)

/-- **The rows at its centre are the framing.** -/
theorem readAt_framingRows (p : (h.family hM.admissible β g).family.total)
    (hp : IsCentre (h.family hM.admissible β g) p.1.1 p.1.2) :
    readAt (fun J ↦ J.framingRows c) (h.family hM.admissible β g) p = (B (g p.1.2)).1 := by
  obtain ⟨⟨e, s⟩, hmem⟩ := p
  obtain rfl : e = X.centrePoint (g s) :=
    (h.isCentre_iff hM.admissible β g ⟨(e, s), hmem⟩).1 hp
  exact (h.readAt_centre hM.admissible β g (isReadable_framingRows c) s).trans
    (hM.readAt_centre β g ⟨_, hM.admissible.centrePoint_mem β g s⟩ rfl)

end Family

section Member

variable {n k : ℕ} {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
  {d : Index (n + 1)} {X : QuadraticData n P fun r ↦ (d.2.unop r).len}
  {B : C(P, FramingSpace k (n + 1))}
  {t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d}
  (h : IsWallData X) (hM : X.IsMorseData B fun r ↦ vertexMap t.1 r)
  {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P))

/-- The family as a bordism at the index, with the label of a slot. -/
abbrev member : ((fieldBord (labelType (n + 1))).obj d).obj L :=
  h.family hM.admissible (offLabel t) g

/-- It is collared. -/
theorem member_mem_collarSub : (collarSub n).Mem (h.member hM g) :=
  h.hasCollar_family hM.admissible (offLabel t) g

/-- **It is in the step along the wall.** -/
theorem member_mem_wallMorseStep : (wallMorseStep n k (collarSub n)).Mem (h.member hM g) :=
  ⟨(mem_singleSub_siteParts_iff _ fun σ W hW hσ ↦ morseFormPart_univ σ W hW hσ).2
    ⟨fun p _ _ ↦ h.hasCriticalPointsIn_isMorseStepData hM (offLabel t) g p,
      Or.inr (h.morseFormPart_family hM (offLabel t) g)⟩,
    h.member_mem_collarSub hM g⟩

/-- The origin is a point without old data on the wall. -/
theorem isNewPoint_wall (s : Canon.TopologicalSimplex L.unop.len) :
    IsNewPoint (atWall (IsCriticalIn (CriticalData.IsInFiltration k))) L (h.member hM g)
      (X.centrePoint (g s), s) :=
  ⟨h.centrePoint_mem hM.admissible (offLabel t) g s, fun hold ↦
    h.not_isInFiltration_centre hM (offLabel t) g le_rfl s (hold (centrePoint_fst_zero _))⟩

/-- It is in the slot of the origin. -/
theorem slotAt_centre (s : Canon.TopologicalSimplex L.unop.len) :
    slotAt (h.member hM g)
      ⟨_, h.centrePoint_mem hM.admissible (offLabel t) g s⟩ = t.1 :=
  (slotAt_eq_iff t _ _).2 ⟨h.centre_mem_part hM.admissible (offLabel t) g s, fun r ↦
    hM.admissible.slot_centrePoint g s r⟩

section Wall

variable (hk : k ≤ n + 1) (hC : Relative.KeepsCentresOnWall (collarSub n))

/-- **It is a new family of the step along the wall.** -/
theorem member_mem_wallNewPart : h.member hM g ∈ (Sub.newPart (W := Sub.union
    (wallMorseStep n k (collarSub n)) (Tower.pointSub (isPointProperty_atWall
      (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)))))
    (isCentredStepIn_wallMorseStep hk hC).step.mem_of_simplicial d).obj L :=
  ⟨Or.inl (h.member_mem_wallMorseStep hM g), fun hold ↦
    (h.isNewPoint_wall hM g (stdSimplex.vertex 0)).2 (hold _)⟩

/-- **In its slot.** -/
theorem member_mem_wallSlotPart :
    (⟨h.member hM g, h.member_mem_wallNewPart hM g hk hC⟩ : (Sub.newPart (W := Sub.union
      (wallMorseStep n k (collarSub n)) (Tower.pointSub (isPointProperty_atWall
        (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)))))
      (isCentredStepIn_wallMorseStep hk hC).step.mem_of_simplicial d : SSet.{0}).obj L) ∈
      (Sub.slotPart (isCentredStepIn_wallMorseStep hk hC).step.mem_of_simplicial
        (slotMap ((isCentredStepIn_wallMorseStep hk hC).step.isSiteMarking d)) t).obj L :=
  ((isCentredStepIn_wallMorseStep hk hC).step.mem_slotPart_iff t _).2
    ⟨⟨_, (h.isNewPoint_wall hM g (stdSimplex.vertex 0)).1⟩, h.isNewPoint_wall hM g _,
      h.slotAt_centre hM g _⟩

end Wall

end Member

end IsWallData

end CobordismProgram.Models
