import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisTranslate
import Canon.CobordismGeneral.Generation.Proofs.Legs.ZoomPosition

/-!
# Moving the positions of a model to marks

The positions of a model enter its conditions only as immersing coordinates which with the time
before the last determine the point.  They can be moved to the marks of linear coordinates of the
points: first to the marks in the even slots, then to the marks in the first ones, where the
injective linear maps between the two keep the models.  The intervals, times, frames and labels
stay, so models of births stay models of births, and models agreeing up to a change which keeps
the coordinates still do.

## Main definitions

* `CobordismGeneral.Generation.AxisModel.withPlace`: a model with other positions.
* `CobordismGeneral.Generation.AxisModel.marking`, `packing`, `marked`: the two moves and the end.

## Main results

* `CobordismGeneral.Generation.IsAxisBirth.marking`, `packing`, `marked`: they are models.
* `CobordismGeneral.Generation.IsAxisChange.marking`, `packing`: naturality.
* `CobordismGeneral.Generation.isAxisChange_marking_zero`, `isAxisChange_packing_zero`,
  `isAxisChange_packing_one`: the ends.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftStage moveStage)
open CobordismLow.Patches (padCoords markPoint)
open CobordismGeneral.Sites (evenCoords movedCoords markPosition)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ}
  {p : Fin (j + 2)}

/-- A model with other positions. -/
def AxisModel.withPlace (A : AxisModel P k m) (N : ℕ) (G : Coord (j + 2) × P → Fin N → ℝ) :
    AxisModel P k m :=
  { A with size := N, place := G }

namespace IsAxisModel

variable {A : AxisModel P k m} (h : IsAxisModel p A) {N : ℕ}
  {G : Coord (j + 2) × P → Fin N → ℝ}
include h

/-- Immersing positions which with the time before the last determine the point give a model. -/
theorem withPlace (hG : IsSmoothAlongFibres G univ)
    (hinj : ∀ s u u', A.axisTime p (u, s) = A.axisTime p (u', s) → G (u, s) = G (u', s) → u = u')
    (himm : ∀ q v, A.coords q.2 v p = 0 → fibreDeriv G q v = 0 → v = 0) :
    IsAxisModel p (A.withPlace N G) :=
  { h with smooth_place := hG, inj_place := hinj, imm_place := himm }

end IsAxisModel

namespace IsAxisBirth

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (h : IsAxisBirth p Q A) {N : ℕ}
  {G : Coord (j + 2) × P → Fin N → ℝ}
include h

/-- The positions do not enter the data. -/
theorem withPlace (hG : IsSmoothAlongFibres G univ)
    (hinj : ∀ s u u', A.axisTime p (u, s) = A.axisTime p (u', s) → G (u, s) = G (u', s) → u = u')
    (himm : ∀ q v, A.coords q.2 v p = 0 → fibreDeriv G q v = 0 → v = 0) :
    IsAxisBirth p Q (A.withPlace N G) where
  toIsAxisModel := h.toIsAxisModel.withPlace hG hinj himm
  coords_eq := h.coords_eq
  centre_eq := h.centre_eq
  data := h.data

end IsAxisBirth

namespace IsAxisChange

variable {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
  (hΨ : IsAxisChange p A A' Ψ)
include hΨ

/-- A change keeps other positions which it takes to each other. -/
theorem withPlace {N N' : ℕ} {G : Coord (j + 2) × P → Fin N → ℝ}
    {G' : Coord (j + 2) × P → Fin N' → ℝ}
    (hG : ∀ q t, inclLinear (j + 2) N' (G' (Ψ q, q.2), t) = inclLinear (j + 2) N (G q, t)) :
    IsAxisChange p (A.withPlace N G) (A'.withPlace N' G') Ψ :=
  { hΨ with place_eq := hG }

end IsAxisChange

/-- A model changes to itself by the identity. -/
theorem isAxisChange_refl (A : AxisModel P k m) : IsAxisChange p A A fun q ↦ q.1 where
  smooth := IsSmoothAlongFibres.of_contDiff (P := P) (U := univ) contDiff_id
  surjective _ := surjective_id
  grid_eq := rfl
  colour_eq := rfl
  profile_eq := rfl
  shift_eq := rfl
  label_eq := rfl
  time_eq _ := rfl
  row_eq _ _ _ := rfl
  form_eq _ := rfl
  place_eq _ _ := rfl
  frame_eq q i := by
    rw [show fibreDeriv (fun q : Coord (j + 2) × P ↦ q.1) q = ContinuousLinearMap.id ℝ _ from
      fderiv_fun_id]
    rfl

namespace AxisModel

variable (A : AxisModel P k m) (ℓ : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2)))

/-- The move of the positions to the marks of the coordinates `ℓ` in the even slots. -/
def marking : AxisModel (P × I) k m :=
  (A.comap ⟨Prod.fst, continuous_fst⟩).withPlace (2 * A.size + 3 + 2 * (j + 2 + 1)) fun q ↦
    movedCoords A.size 0
      (A.place (q.1, q.2.1), ℓ q.2.1 q.1, shiftStage q.2.2, moveStage q.2.2)

/-- The move of the marks from the even slots to the first ones. -/
def packing : AxisModel (P × I) k m :=
  (A.comap ⟨Prod.fst, continuous_fst⟩).withPlace (2 * (j + 2 + 1)) fun q ↦
    zoomPosition (j + 2) (q.2.2 : ℝ) (markPoint 0 (ℓ q.2.1 q.1))

/-- The model at the marks of the coordinates. -/
def marked : AxisModel P k m :=
  A.withPlace (j + 2 + 1) fun q ↦ markPoint 0 (ℓ q.2 q.1)

end AxisModel

/-- An injective linear map of the marks of independent coordinates immerses. -/
theorem eq_zero_of_fderiv_mark {N : ℕ} {L : (Fin (j + 2 + 1) → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hL : Injective L) {e : Coord (j + 2) →L[ℝ] Coord (j + 2)} (he : Injective e)
    {u v : Coord (j + 2)} (hv : fderiv ℝ (fun u ↦ L (markPoint 0 (e u))) u v = 0) : v = 0 := by
  rw [show fderiv ℝ (fun u ↦ L (markPoint 0 (e u))) u =
    L.comp ((fderiv ℝ (markPoint 0) (e u)).comp e) from (L.hasFDerivAt.comp u
      (((Patches.contDiff_markPoint 0).differentiable (by simp) (e u)).hasFDerivAt.comp u
        e.hasFDerivAt)).fderiv] at hv
  exact he (((Patches.injective_fderiv_markPoint 0 (e u))
    ((hL (hv.trans (map_zero L).symm)).trans (map_zero _).symm)).trans (map_zero e).symm)

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m}
  {ℓ : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2))}

/-- The coordinates of the marks are smooth along fibres. -/
theorem isSmoothAlongFibres_markCoords :
    IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦ ℓ q.2.1 q.1) univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z.2 z.1)
    (contDiff_snd.clm_apply contDiff_fst) (φ := fun w : P × I ↦ ℓ w.1)
    (ℓ.continuous.comp continuous_fst) univ

namespace IsAxisBirth

variable (h : IsAxisBirth p Q A) (hℓ : ∀ s, Injective (ℓ s))
include h hℓ

/-- **The move to the even slots is by models of births.** -/
theorem marking : IsAxisBirth p Q (A.marking ℓ) := by
  have hst : Continuous fun w : P × I ↦ (shiftStage w.2, moveStage w.2) := by
    unfold shiftStage moveStage
    fun_prop
  have hp : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦ A.place (q.1, q.2.1)) univ :=
    (h.smooth_place.pullback (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono
      fun _ _ ↦ trivial
  have hG : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦ movedCoords A.size 0
      (A.place (q.1, q.2.1), ℓ q.2.1 q.1, shiftStage q.2.2, moveStage q.2.2)) univ :=
    IsSmoothAlongFibres.comp_contDiff (Sites.contDiff_movedCoords A.size 0)
      (hp.prodMk ((isSmoothAlongFibres_markCoords (ℓ := ℓ)).prodMk
        (IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (j + 2) × ℝ × ℝ ↦ z.2)
          contDiff_snd (φ := fun w : P × I ↦ (shiftStage w.2, moveStage w.2)) hst univ)))
      isOpen_univ
  refine (h.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace hG
    (fun w u u' hu e ↦ ?_) fun q v hv e ↦ ?_
  · rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w.2).1 with hb | hb
    · simp only [movedCoords, ← hb, sub_zero, one_smul, zero_smul, add_zero] at e
      exact h.inj_place w.1 u u' hu
        (DimensionOne.shiftCoords_injective _ _ (Patches.padCoords_injective (by omega) e))
    · have hmark : markPoint 0 (ℓ w.1 u) = markPoint 0 (ℓ w.1 u') := funext fun r ↦ by
        have := congrFun e (⟨2 * r, by omega⟩ : Fin (2 * A.size + 3 + 2 * (j + 2 + 1)))
        simp only [DimensionOne.shiftStage_eq_one hb, Sites.movedCoords_even] at this
        exact mul_left_cancel₀ hb.ne' this
      exact hℓ w.1 (Patches.markPoint_eq_iff.1 hmark).2
  · obtain ⟨u, s, w⟩ := q
    rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
    · let L : (Fin A.size → ℝ) →L[ℝ] (Fin (2 * A.size + 3 + 2 * (j + 2 + 1)) → ℝ) :=
        (padCoords (2 * A.size + 3) _).comp
          ((1 - shiftStage w) • keepCoords A.size + shiftStage w • oddCoords A.size)
      have eg : (fun x ↦ movedCoords A.size 0
          (A.place (x, s), ℓ s x, shiftStage w, moveStage w)) = fun x ↦ L (A.place (x, s)) :=
        funext fun x ↦ by simp [movedCoords, shiftCoords, ← hb, L]
      have e₁ : fderiv ℝ (fun x ↦ L (A.place (x, s))) u v = 0 := eg ▸ e
      rw [show fderiv ℝ (fun x ↦ L (A.place (x, s))) u = L.comp (fibreDeriv A.place (u, s)) from
        (L.hasFDerivAt.comp u (h.smooth_place.hasFDerivAt (q := (u, s)) trivial)).fderiv] at e₁
      refine h.imm_place (u, s) v hv (DimensionOne.shiftCoords_injective A.size (shiftStage w)
        (Patches.padCoords_injective (show 2 * A.size + 3 ≤ 2 * A.size + 3 + 2 * (j + 2 + 1) by
          omega) ?_))
      simpa [L, shiftCoords] using e₁
    · let E : (Fin (2 * A.size + 3 + 2 * (j + 2 + 1)) → ℝ) →L[ℝ] (Fin (j + 2 + 1) → ℝ) :=
        ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.proj ⟨2 * r, by omega⟩
      have eg : (fun x ↦ E (movedCoords A.size 0
          (A.place (x, s), ℓ s x, shiftStage w, moveStage w))) =
          fun x ↦ (moveStage w • ContinuousLinearMap.id ℝ _) (markPoint 0 (ℓ s x)) :=
        funext fun x ↦ funext fun r ↦ by
          simp [E, DimensionOne.shiftStage_eq_one hb, Sites.movedCoords_even]
      have hg := hG.hasFDerivAt (q := (u, s, w)) trivial
      refine eq_zero_of_fderiv_mark (L := moveStage w • ContinuousLinearMap.id ℝ _)
        (fun x y hxy ↦ smul_right_injective _ hb.ne' (by simpa using hxy)) (hℓ s) (u := u) ?_
      rw [← eg]
      exact (DFunLike.congr_fun (E.hasFDerivAt.comp u hg).fderiv v).trans
        ((congrArg E e).trans (map_zero E))

/-- **The move to the first slots is by models of births.** -/
theorem packing : IsAxisBirth p Q (A.packing ℓ) := by
  have hL : Continuous fun b : P × I ↦ zoomPosition (j + 2) (b.2 : ℝ) := by
    unfold zoomPosition
    fun_prop
  have hG : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦
      zoomPosition (j + 2) (q.2.2 : ℝ) (markPoint 0 (ℓ q.2.1 q.1))) univ :=
    (((isSmoothAlongFibres_markCoords (ℓ := ℓ)).comp_contDiff (Patches.contDiff_markPoint 0)
      isOpen_univ).prodMk (IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord (j + 2) ×
          ((Fin (j + 2 + 1) → ℝ) →L[ℝ] (Fin (2 * (j + 2 + 1)) → ℝ)) ↦ z.2)
        contDiff_snd (φ := fun b : P × I ↦ zoomPosition (j + 2) (b.2 : ℝ)) hL univ)).comp_contDiff
      (g := fun z : (Fin (j + 2 + 1) → ℝ) ×
        ((Fin (j + 2 + 1) → ℝ) →L[ℝ] (Fin (2 * (j + 2 + 1)) → ℝ)) ↦ z.2 z.1)
      (contDiff_snd.clm_apply contDiff_fst) isOpen_univ
  refine (h.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace hG
    (fun w u u' _ e ↦ ?_) fun q v _ e ↦ ?_
  rotate_left
  · exact eq_zero_of_fderiv_mark (L := zoomPosition (j + 2) (q.2.2 : ℝ))
      (injective_zoomPosition _ _)
      (e := ℓ q.2.1) (hℓ q.2.1) (u := q.1) e
  exact hℓ w.1 (Patches.markPoint_eq_iff.1 (injective_zoomPosition _ _ e)).2

/-- **The model at the marks is a model of a birth.** -/
theorem marked : IsAxisBirth p Q (A.marked ℓ) := by
  refine h.withPlace (IsSmoothAlongFibres.comp_contDiff (Patches.contDiff_markPoint 0)
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z.2 z.1)
      (contDiff_snd.clm_apply contDiff_fst) ℓ.continuous univ) isOpen_univ)
    (fun s u u' _ e ↦ hℓ s (Patches.markPoint_eq_iff.1 e).2) fun q v _ e ↦ ?_
  exact eq_zero_of_fderiv_mark (L := ContinuousLinearMap.id ℝ _) injective_id (hℓ q.2) e

end IsAxisBirth

/-- At its end they are in the first slots. -/
theorem inclLinear_zoomPosition_one (u t : Coord (j + 2)) :
    inclLinear (j + 2) (2 * (j + 2 + 1)) (zoomPosition (j + 2) 1 (markPoint 0 u), t) =
      inclLinear (j + 2) (j + 2 + 1) (markPoint 0 u, t) := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  rw [Sites.inclLinear_fst, Sites.inclLinear_fst]
  by_cases hr : r < j + 2 + 1
  · rw [dif_pos hr, dif_pos (show r < 2 * (j + 2 + 1) by omega)]
    simp [zoomPosition,
      Patches.padCoords_apply_of_lt _ (⟨r, by omega⟩ : Fin (2 * (j + 2 + 1))) hr]
  · rw [dif_neg hr]
    split_ifs with hr'
    · simp [zoomPosition,
        Patches.padCoords_apply_of_le _ (⟨r, hr'⟩ : Fin (2 * (j + 2 + 1))) (not_lt.1 hr)]
    · rfl

/-- The move to the even slots starts at the model. -/
theorem isAxisChange_marking_zero : IsAxisChange p A
    ((A.marking ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))) fun q ↦ q.1 :=
  (isAxisChange_refl A).withPlace fun q t ↦ by
    obtain ⟨h₁, h₂, -⟩ := DimensionOne.stage_zero_one
    exact (Sites.inclLinear_movedCoords A.size 0 0 _ _ t).trans
      (Prod.ext (funext fun r ↦ by simp [Sites.movedPosition, h₁, h₂]) rfl)

/-- The move to the first slots starts where that to the even slots ends. -/
theorem isAxisChange_packing_zero : IsAxisChange p
    ((A.marking ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1)))
    ((A.packing ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))) fun q ↦ q.1 :=
  (isAxisChange_refl A).withPlace fun q t ↦ by
    obtain ⟨-, -, h⟩ := DimensionOne.stage_zero_one
    refine (inclLinear_zoomPosition_zero (ℓ q.2 q.1) t).trans
      (Eq.trans ?_ (Sites.inclLinear_movedCoords A.size 0 1 _ _ t).symm)
    refine Prod.ext (funext fun r ↦ ?_) rfl
    simp [Sites.movedPosition, h]

/-- The move to the first slots ends at the marks. -/
theorem isAxisChange_packing_one : IsAxisChange p
    ((A.packing ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1))) (A.marked ℓ)
      fun q ↦ q.1 :=
  (isAxisChange_refl A).withPlace fun q t ↦ (inclLinear_zoomPosition_one (ℓ q.2 q.1) t).symm

variable {A' : AxisModel P k m} {ℓ' : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2))}
  {Ψ : Coord (j + 2) × P → Coord (j + 2)}

/-- **Moves of models agreeing up to a change which keeps the coordinates agree up to it.** -/
theorem IsAxisChange.marking (hΨ : IsAxisChange p A A' Ψ)
    (hℓ : ∀ q, ℓ' q.2 (Ψ q) = ℓ q.2 q.1) :
    IsAxisChange p (A.marking ℓ) (A'.marking ℓ') fun q ↦ Ψ (q.1, q.2.1) :=
  (hΨ.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace fun q t ↦ by
    refine (Sites.inclLinear_movedCoords A'.size 0 q.2.2 _ _ t).trans
      (Eq.trans ?_ (Sites.inclLinear_movedCoords A.size 0 q.2.2 _ _ t).symm)
    change (Sites.movedPosition q.2.2 (inclLinear (j + 2) A'.size (A'.place (Ψ (q.1, q.2.1), q.2.1),
      t)).1 0 (ℓ' q.2.1 (Ψ (q.1, q.2.1))), t) = _
    rw [hℓ (q.1, q.2.1), hΨ.place_eq (q.1, q.2.1) t]

/-- The moves between the slots agree likewise. -/
theorem IsAxisChange.packing (hΨ : IsAxisChange p A A' Ψ)
    (hℓ : ∀ q, ℓ' q.2 (Ψ q) = ℓ q.2 q.1) :
    IsAxisChange p (A.packing ℓ) (A'.packing ℓ') fun q ↦ Ψ (q.1, q.2.1) :=
  (hΨ.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace fun q t ↦ by
    change inclLinear (j + 2) _
      (zoomPosition (j + 2) _ (markPoint 0 (ℓ' q.2.1 (Ψ (q.1, q.2.1)))), t) = _
    rw [hℓ (q.1, q.2.1)]

end CobordismGeneral.Generation
