import Canon.CobordismProgram.Strata.Proofs.Excision.TwoRegions
import Canon.CobordismProgram.Strata.Proofs.Excision.WallPoints
import Canon.CobordismProgram.Strata.Proofs.WallShear.Local

/-!
# Regions of the framed curves with a wall

The framed curves with a wall are the curves whose frame points into the side with positive first
coordinate along the wall and whose cuts avoid the wall.  When also the time is positive along the
wall, every point is off the wall or has a frame that moves in time, and the curves cross the
wall transversally.

## Main definitions

* `CobordismProgram.Excision.lineWallSide`: framed curves with a wall, as a side condition.
* `CobordismProgram.Excision.offWall`, `movingInTime`: the two regions.

## Main results

* `CobordismProgram.Excision.isWallTransverse_of_lineWallSide`.
* `CobordismProgram.Excision.offWall_or_movingInTime`: the two regions cover.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open CobordismProgram.Strata (positiveSide IsWallTransverse)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

/-- Off the wall. -/
def offWall {n : ℕ} (D : FieldType n) : PointProperty D :=
  fun _ _ _ _ p ↦ p.1.1.1 0 ≠ 0

/-- Being off the wall is a condition at the points. -/
theorem isPointProperty_offWall {n : ℕ} (D : FieldType n) : IsPointProperty (offWall D) where
  congr h := by simp only [offWall, h.fst_eq]
  isOpen _ := isOpen_ne_fun (by fun_prop) continuous_const

/-- The frame vector moves in time. -/
def movingInTime : PointProperty (frameType 1 1) :=
  fun _ _ _ σ p ↦ (Opens.value σ p 0).2 0 ≠ 0

/-- The frame vector pointing into the positive side along the wall. -/
def inwardAlongWall : PointProperty (frameType 1 1) :=
  fun _ _ _ σ p ↦ p.1.1.1 0 = 0 → 0 < (Opens.value σ p 0).1 0

/-- Alike points have one frame. -/
theorem value_eq_of_isAlikeAt {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {D : FieldType n} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b} {p : σ.family.total} {q : τ.family.total}
    (h : Tower.IsAlikeAt σ p τ q) : Opens.value τ q = Opens.value σ p := by
  have hp : (q.1.1, p.1.2) = p.1 := Prod.ext h.fst_eq rfl
  refine (h.value_eq q.1.1 q.2 (hp.symm ▸ p.2)).trans (congrArg (Opens.value σ) ?_)
  exact Subtype.ext hp

/-- The frame is continuous along a family of framed curves. -/
theorem continuous_frame {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) :
    Continuous fun p : σ.family.total ↦ (Opens.value σ p : Fin 1 → Ambient 1) 0 :=
  (continuous_apply (0 : Fin 1)).comp (σ.str : TangentField _ σ.family.total).continuous_value

/-- Pointing into the positive side along the wall is a condition at the points. -/
theorem isPointProperty_inwardAlongWall : IsPointProperty inwardAlongWall where
  congr h := by simp only [inwardAlongWall, value_eq_of_isAlikeAt h, h.fst_eq]
  isOpen σ := by
    simp only [inwardAlongWall, imp_iff_not_or, Set.ofPred_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union (isOpen_lt
      continuous_const (((continuous_apply 0).comp continuous_fst).comp (continuous_frame σ)))

/-- The framed curves with a wall: the frame points into the positive side along the wall and the
cuts avoid the wall. -/
def lineWallSide : Side (frameType 1 1) where
  everywhere := inwardAlongWall
  overCut _ := offWall _
  isPointProperty_everywhere := isPointProperty_inwardAlongWall
  isPointProperty_overCut _ := isPointProperty_offWall _

/-- The frame vector is tangent. -/
theorem frame_mem_verticalTangent {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) (p : σ.family.total) :
    (Opens.value σ p : Fin 1 → Ambient 1) 0 ∈ verticalTangent σ.family.total p.1 :=
  ((σ.str : TangentField _ σ.family.total).isAdmissible p).2 0

/-- The framed curves with a wall cross it transversally, also inside the cuts. -/
theorem isWallTransverse_of_lineWallSide {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}
    (h : IsAdmissible lineWallSide σ) : IsWallTransverse σ.family where
  exists_ne p hp h0 := ⟨_, frame_mem_verticalTangent σ ⟨p, hp⟩, (h.1 ⟨p, hp⟩ h0).ne'⟩
  exists_ne_of_mem p hp h0 i j hij := absurd h0 (h.2 i j ⟨p, hp⟩ hij)

/-- Where the time is positive along the wall every point is off the wall or moves in time. -/
theorem offWall_or_movingInTime {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) (p : σ.family.total)
    (h : (positiveSide lineWallSide).everywhere σ p) :
    offWall _ σ p ∨ movingInTime σ p := by
  refine or_iff_not_imp_left.2 fun h0 hv ↦ ?_
  rw [offWall, not_not] at h0
  obtain ⟨w, hw, -, hwt⟩ := h.2 h0
  set v := (Opens.value σ p : Fin 1 → Ambient 1) 0 with hvd
  obtain ⟨hrank, hfin⟩ := σ.family.finrank_verticalTangent_total p.2
  have hW : Submodule.span ℝ {v} = verticalTangent σ.family.total p.1 := by
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).2 (frame_mem_verticalTangent σ p)) ?_
    rw [finrank_span_singleton fun h' ↦ (h.1 h0).ne' (show v.1 0 = 0 by rw [h']; rfl), hrank]
  rw [← hW, Submodule.mem_span_singleton] at hw
  obtain ⟨r, rfl⟩ := hw
  change 0 < r * v.2 (Fin.last 0) + 0 * (r * v.1 0) at hwt
  simp [show v.2 0 = 0 from hv] at hwt

/-- Shears along the wall keep the framed curves with a wall. -/
theorem isAdmissible_moveField_lineWallSide {m : ℕ} {k : Fin 1 → ℕ}
    (x : StructuredFamily (fieldStructure (frameType 1 1)) m k ⦋0⦌) {N : ℕ}
    {F : Generic.Move 1 N (TopologicalSimplex 0)} (hF : F.Fits x.1)
    (h : Strata.IsWallShear F x.1) (hx : IsAdmissible lineWallSide x) :
    IsAdmissible lineWallSide (Generic.Move.moveField x hF) := by
  have hold : ∀ p : (Generic.Move.moveField x hF).family.total,
      F.apply (hF.oldPoint p).1 = p.1 := fun p ↦ F.homeo.apply_symm_apply p.1
  have h0 : ∀ p : (Generic.Move.moveField x hF).family.total,
      p.1.1.1 0 = (hF.oldPoint p).1.1.1 0 := fun p ↦ by
    rw [← congrFun (h.apply_fst (hF.oldPoint p).1) 0, hold]
  refine ⟨fun p hp ↦ ?_, fun i j p hp hz ↦ ?_⟩
  · change 0 < (F.tangentMap (hF.oldPoint p).1
      ((Opens.value x (hF.oldPoint p) : Fin 1 → Ambient 1) 0)).1 0
    rw [h.tangentMap_fst]
    exact hx.1 _ ((h0 p).symm.trans hp)
  · have he : (hF.oldPoint p).1 = p.1 :=
      (h.apply_eq _ ((h0 p).symm.trans hz)).symm.trans (hold p)
    exact hx.2 i j (hF.oldPoint p) (by rw [he]; exact hp) ((h0 p).symm.trans hz)

end CobordismProgram.Excision
