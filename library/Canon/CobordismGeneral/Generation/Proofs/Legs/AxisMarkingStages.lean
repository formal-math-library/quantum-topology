import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisStandard

/-!
# The stages which take a straightening to the marks

The end of the retraction of a stage, its birth moved to time zero, has constant data along the
axis.  A stage with such an end is continued by the move of the positions to the marks of the
coordinates of the frame in the even slots and by the move of these to the first slots, where the
models are those at the marks.

## Main definitions

* `CobordismGeneral.Generation.IsAxisStage.marking`, `packing`: the two stages.

## Main results

* `CobordismGeneral.Generation.IsAxisStage.isAxisLine_centring`: the end before them.
* `CobordismGeneral.Generation.IsAxisStage.isAxisStage_marking`, `isAxisStage_packing`.
* `CobordismGeneral.Generation.IsAxisStage.marking_start`, `packing_start`, `packing_finish`:
  the links and the end.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (spanFold)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

section Model

variable {j m : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {A A' : AxisModel P k m}

/-- Constant data along the axis pull back. -/
theorem IsAxisLine.comap (hl : IsAxisLine p A) (φ : C(P', P)) : IsAxisLine p (A.comap φ) where
  form_eq X s := hl.form_eq X (φ s)
  frame_eq X s := hl.frame_eq X (φ s)
  label_eq X s := hl.label_eq X (φ s)
  tilt_eq q := hl.tilt_eq (q.1, φ q.2)
  shift_eq X s := hl.shift_eq X (φ s)
  untimed_eq r hr s := hl.untimed_eq r hr (φ s)
  origin s := hl.origin (φ s)

variable {ℓ ℓ' : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2))} {Ψ : Coord (j + 2) × P → Coord (j + 2)}

/-- The moves to the even slots agree up to a change linear across the axis. -/
theorem IsLinearChange.marking (hΨ : IsLinearChange p A A' Ψ)
    (hℓ : ∀ q, ℓ' q.2 (Ψ q) = ℓ q.2 q.1) :
    IsLinearChange p (A.marking ℓ) (A'.marking ℓ') fun q ↦ Ψ (q.1, q.2.1) where
  toIsAxisChange := hΨ.toIsAxisChange.marking hℓ
  left_eq := congrArg (fun f : C(P, ℝ) ↦ f.comp (ContinuousMap.fst : C(P × I, P))) hΨ.left_eq
  right_eq := congrArg (fun f : C(P, ℝ) ↦ f.comp (ContinuousMap.fst : C(P × I, P))) hΨ.right_eq
  axis X w := hΨ.axis X w.1
  linear q := hΨ.linear (q.1, q.2.1)

/-- The moves to the first slots agree likewise. -/
theorem IsLinearChange.packing (hΨ : IsLinearChange p A A' Ψ)
    (hℓ : ∀ q, ℓ' q.2 (Ψ q) = ℓ q.2 q.1) :
    IsLinearChange p (A.packing ℓ) (A'.packing ℓ') fun q ↦ Ψ (q.1, q.2.1) where
  toIsAxisChange := hΨ.toIsAxisChange.packing hℓ
  left_eq := congrArg (fun f : C(P, ℝ) ↦ f.comp (ContinuousMap.fst : C(P × I, P))) hΨ.left_eq
  right_eq := congrArg (fun f : C(P, ℝ) ↦ f.comp (ContinuousMap.fst : C(P × I, P))) hΨ.right_eq
  axis X w := hΨ.axis X w.1
  linear q := hΨ.linear (q.1, q.2.1)

end Model

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)}

namespace IsAxisStage

variable {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card}
  (hR : IsAxisStage R)
include hR

/-- **The retraction, its birth moved to time zero, ends at constant data along the axis.** -/
theorem isAxisLine_centring
    (hQ : ∀ J : CriticalData (j + 1 + 1),
      Q J ↔ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ))
    {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    IsAxisLine p (((hR.isAxisStage_retracting hQ).centring x).comap (atTime 1)) := by
  set h := hR.birth_end x
  set h' := (hR.isAxisStage_retracting hQ).birth_end x
  have hb : ∀ (r : Fin (j + 1)) s,
      h'.birthShift r.castSucc s = (h.retraction.comap (atTime 1)).shift (h'.birthTime s, s) r :=
    fun r s ↦ by
    rw [IsAxisBirth.birthShift, dif_pos (show ((r.castSucc : Fin (j + 2)) : ℕ) < j + 1 from r.isLt)]
    rfl
  have hshift : ∀ X s r,
      (((hR.isAxisStage_retracting hQ).centring x).comap (atTime 1)).shift (X, s) r =
        (h.retraction.comap (atTime 1)).shift (X + h'.birthTime s, s) r -
          (h.retraction.comap (atTime 1)).shift (h'.birthTime s, s) r :=
    fun X s r ↦ by
      rw [← hb]
      change (h.retraction.comap (atTime 1)).shift (X + ((1 : I) : ℝ) * h'.birthTime s, s) r -
        ((1 : I) : ℝ) * h'.birthShift r.castSucc s = _
      simp
  let moved : ℝ → Canon.TopologicalSimplex L.unop.len → ℝ := fun X s ↦
    X + ((1 : I) : ℝ) * h'.birthTime s
  refine
    { form_eq := fun X s ↦ (h.form_retraction_one (moved X s, s)).trans
        (h.form_retraction_one (moved 0 s, s)).symm
      frame_eq := fun X s ↦ (h.frame_retraction_one (moved X s, s)).trans
        (h.frame_retraction_one (moved 0 s, s)).symm
      label_eq := fun X s ↦ (h.label_retraction_one (moved X s, s)).trans
        (h.label_retraction_one (moved 0 s, s)).symm
      tilt_eq := fun q ↦ h.tilt_retraction_one _
      shift_eq := fun X s r _ ↦ ?_
      untimed_eq := fun r hr s ↦ ?_
      origin := fun s ↦ ?_ }
  · simp only [hshift, IsAxisBirth.shift_retraction_one]
    split_ifs <;> ring
  · simp only [hshift, IsAxisBirth.shift_retraction_one, show ¬ j ≤ (r : ℕ) + p from not_le.2 hr,
      and_false, if_false]
    ring
  · change (0 : ℝ) ∈ ((hR.isAxisStage_retracting hQ).centring x).axisSpan (s, 1)
    rw [centring, AxisModel.translation, AxisModel.mem_axisSpan_translate]
    simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul, zero_add]
    exact h'.birthTime_mem s

variable (hline : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L),
    IsAxisLine p ((R x).comap (atTime 1)))
include hline

/-- The coordinates of the frames at the end agree on faces. -/
theorem lineCoords_change {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : (starPart p Q d : SSet.{0}).obj L)
    {Ψ : Coord (j + 2) × Canon.TopologicalSimplex L'.unop.len → Coord (j + 2)}
    (hΨ : IsLinearChange p (((R x).comap (atTime 1)).comap (Canon.TopologicalSimplex.map f.unop))
      ((R ((starPart p Q d : SSet.{0}).map f x)).comap (atTime 1)) Ψ)
    (q : Coord (j + 2) × Canon.TopologicalSimplex L'.unop.len) :
    (hR.birth_end ((starPart p Q d : SSet.{0}).map f x)).lineCoords q.2 (Ψ q) =
      (hR.birth_end x).lineCoords (Canon.TopologicalSimplex.map f.unop q.2) q.1 :=
  ((hline x).comap _).coords_eq_of_change ((hR.birth_end x).comap _) (hline _) (hR.birth_end _)
    hΨ.toIsAxisChange q

omit hline

/-- The next stage: the positions of the end moved to the even slots. -/
def marking : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card :=
  fun _ x ↦ ((R x).comap (atTime 1)).marking (hR.birth_end x).lineCoords

/-- The stage after it: the marks moved to the first slots. -/
def packing : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card :=
  fun _ x ↦ ((R x).comap (atTime 1)).packing (hR.birth_end x).lineCoords

include hline

/-- **The move to the even slots is a stage.** -/
theorem isAxisStage_marking : IsAxisStage hR.marking where
  birth _ x := (hR.birth_end x).marking (hR.birth_end x).injective_lineCoords
  face _ _ f x := by
    obtain ⟨Ψ, hΨ⟩ := hR.face_end f x
    exact ⟨_, hΨ.marking (ℓ := (hR.birth_end x).lineCoords.comp _)
      (hR.lineCoords_change hline f x hΨ)⟩
  slope _ x q := hR.slope x (q.1, 1)
  rise _ x q := hR.rise x (q.1, 1)
  fall _ x q := hR.fall x (q.1, 1)

/-- **The move to the first slots is a stage.** -/
theorem isAxisStage_packing : IsAxisStage hR.packing where
  birth _ x := (hR.birth_end x).packing (hR.birth_end x).injective_lineCoords
  face _ _ f x := by
    obtain ⟨Ψ, hΨ⟩ := hR.face_end f x
    exact ⟨_, hΨ.packing (ℓ := (hR.birth_end x).lineCoords.comp _)
      (hR.lineCoords_change hline f x hΨ)⟩
  slope _ x q := hR.slope x (q.1, 1)
  rise _ x q := hR.rise x (q.1, 1)
  fall _ x q := hR.fall x (q.1, 1)

/-- **The move to the even slots starts at the end of the stage.** -/
theorem marking_start {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    (hR.isAxisStage_marking hline).sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      hR.sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  ((((hR.isAxisStage_marking hline).birth x).family_comap (atTime 0) (a := L.unop)
    (ContinuousMap.id _)).symm.trans (isAxisChange_marking_zero.family_eq
      (hR.birth_end x).toIsAxisModel _ (a := L.unop) (ContinuousMap.id _))).trans
    (hR.sweep_one x).symm

/-- **The move to the first slots starts where that to the even ones ends.** -/
theorem packing_start {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    (hR.isAxisStage_packing hline).sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (hR.isAxisStage_marking hline).sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  ((((hR.isAxisStage_packing hline).birth x).family_comap (atTime 0) (a := L.unop)
    (ContinuousMap.id _)).symm.trans (isAxisChange_packing_zero.family_eq
      ((hR.isAxisStage_marking hline).birth_end x).toIsAxisModel _ (a := L.unop)
      (ContinuousMap.id _))).trans ((hR.isAxisStage_marking hline).sweep_one x).symm

/-- **It ends at the models at the marks.** -/
theorem packing_finish {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    (hR.isAxisStage_packing hline).sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      ((hR.birth_end x).marked (hR.birth_end x).injective_lineCoords).family (a := L.unop)
        (ContinuousMap.id _) :=
  ((hR.isAxisStage_packing hline).sweep_one x).trans (isAxisChange_packing_one.family_eq
    ((hR.isAxisStage_packing hline).birth_end x).toIsAxisModel _ (a := L.unop)
    (ContinuousMap.id _)).symm

end IsAxisStage

end CobordismGeneral.Generation
