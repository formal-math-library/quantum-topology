import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisBlow
import Canon.CobordismGeneral.Generation.Proofs.Legs.BlowPositions
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScaleProper

/-!
# Blowing up a star family across its axis

In a chart of a star family the stages from the family to its blow-up across the axis form one
patch: the positions of the difference to the axis divided by the scale, moved to their own
coordinates, with the times scaled across the axis.  It is an injective immersion at every stage,
with no condition on the positions of the family, as at scale zero the rows, the lower
times and the positions together see every direction across the axis.

## Main definitions

* `CobordismGeneral.Generation.BlowStage`: shifts, scales and factors over the parameters.
* `CobordismGeneral.Generation.blowParam`, `blowSpan`, `blowPatches`: the patches of the stages,
  one for each colour.

## Main results

* `CobordismGeneral.Generation.injOn_blowParam`, `injective_fibreDeriv_blowParam`.
* `CobordismGeneral.Generation.isPlaced_blowPatches`: it is placed over squeezed intervals.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {j N : ℕ}

/-- Stages of a blow-up over parameters: the stage of the move of the positions, the scale and the
factor, the scale being one until the positions have moved. -/
structure BlowStage (P Q : Type) [TopologicalSpace P] [TopologicalSpace Q] where
  /-- The parameter of the family. -/
  base : C(Q, P)
  /-- The stage of the move of the positions. -/
  shift : C(Q, ℝ)
  /-- The scale across the axis. -/
  scale : C(Q, ℝ)
  /-- The factor of the last time. -/
  factor : C(Q, ℝ)
  /-- The move of the positions goes from zero to one. -/
  shift_mem : ∀ q, shift q ∈ Icc (0 : ℝ) 1
  /-- The scales lie between zero and one. -/
  scale_mem : ∀ q, scale q ∈ Icc (0 : ℝ) 1
  /-- The factors are at least one. -/
  one_le_factor : ∀ q, 1 ≤ factor q
  /-- The scale is one until the positions have moved. -/
  shift_eq_one : ∀ q, scale q ≠ 1 → shift q = 1

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- The coordinates with the parameters of a stage. -/
def BlowStage.lift (S : BlowStage P Q) (z : Coord (j + 2) × Q) : Coord (j + 2) × P × ℝ × ℝ :=
  (z.1, S.base z.2, S.scale z.2, S.factor z.2)

variable (p : Fin (j + 2)) (φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2))
  (F : Coord (j + 2) × P → ℝ) (S : BlowStage P Q)

/-- The points of the stages: the blown positions with the scaled times. -/
def blowParam (z : Coord (j + 2) × Q) : (Fin (blowCoords j N) → ℝ) × Coord (j + 2) :=
  (blowPosition (S.shift z.2) (axisBlow p φ (z.1, S.base z.2, S.scale z.2))
      (φ (Pi.single p (z.1 p), S.base z.2)).1,
    scaledTimes p (fun q ↦ (φ q).2) F (S.lift z))

variable {m : ℕ} {k : Fin (j + 2) → ℕ}

/-- The points of the stages over squeezed intervals. -/
def blowSpan (D : MovingGrid P k) (dom : Set (Coord (j + 2) × P)) : Set (Coord (j + 2) × Q) :=
  {z | S.lift z ∈ scaledDom p dom ∧
    scaledTimes p (fun q ↦ (φ q).2) F (S.lift z) ∈ D.span (S.base z.2)}

/-- The patches of the stages over squeezed intervals, one for each colour of the scaled points,
with any frames. -/
abbrev blowPatches (D : MovingGrid P k) (dom : Set (Coord (j + 2) × P))
    (colour : Fin m → Set (Coord (j + 2) × P))
    (frame : Coord (j + 2) × Q → Fin (j + 2) → Coord (j + 2)) : Patches Q (j + 2) m where
  num := m
  coords := blowCoords j N
  label β := β
  dom β := blowSpan p φ F S D dom ∩
    {z | (axisScale p (S.scale z.2) z.1, S.base z.2) ∈ colour β}
  param _ := blowParam p φ F S
  frame _ := frame

variable {p φ F S}

/-- Times vanishing in every direction. -/
theorem eq_zero_of_directions {t : Coord (j + 2)} (hlast : t (Fin.last (j + 1)) = 0)
    (hpen : t (Fin.last j).castSucc = 0) (hlow : lowerPart j t = 0) : t = 0 := funext fun r ↦ by
  rcases lt_trichotomy (r : ℕ) j with h | h | h
  · simpa [lowerPart_apply, h] using congrFun hlow r
  · obtain rfl : r = (Fin.last j).castSucc := Fin.ext (by simpa using h)
    exact hpen
  · obtain rfl : r = Fin.last (j + 1) := Fin.ext (by simp; omega)
    exact hlast

variable {B D : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F) (hφ : IsSmoothAlongFibres φ dom)
  (himm : ∀ q ∈ dom, Injective (fibreDeriv φ q))
include h hφ

omit h in
/-- The times of the derivative of a patch. -/
theorem fibreDeriv_snd_apply {q : Coord (j + 2) × P} (hq : q ∈ dom) (v : Coord (j + 2))
    (r : Fin (j + 2)) :
    fibreDeriv (fun q ↦ (φ q).2) q v r = (fibreDeriv φ q v).2 r :=
  congrArg (fun L : Coord (j + 2) →L[ℝ] Coord (j + 2) ↦ L v r)
    ((hφ.comp_left (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (j + 2)))).hasFDerivAt hq
      |>.unique (hφ.hasFDerivAt hq).snd)

include himm in
/-- Across the axis a vector is seen by the lower times and the positions. -/
theorem eq_zero_of_blow {u v : Coord (j + 2)} {s : P} (ha : (Pi.single p (u p), s) ∈ dom)
    (hp : v p = 0)
    (h₁ : (fibreDeriv φ (Pi.single p (u p), s) v).1 = 0)
    (h₂ : lowerPart j (fibreDeriv φ (Pi.single p (u p), s) v).2 = 0) : v = 0 := by
  refine himm _ ha (Eq.trans (Prod.ext h₁ ?_) (map_zero _).symm)
  refine eq_zero_of_directions ?_ ?_ h₂
  · rw [← fibreDeriv_snd_apply hφ ha, h.fibreDeriv_last ha]
    exact (h.isAxisFunction s).axis (u p) v hp
  · rw [← fibreDeriv_snd_apply hφ ha, h.fibreDeriv_pen ha]
    exact hp

/-- The blown-up patch is smooth along fibres. -/
theorem isSmoothAlongFibres_blowParam :
    IsSmoothAlongFibres (blowParam p φ F S) {z | S.lift z ∈ scaledDom p dom} := by
  have hpar : Continuous fun w : Q ↦ (S.base w, S.scale w, S.factor w) := by fun_prop
  have hO : IsOpen {z : Coord (j + 2) × Q | S.lift z ∈ scaledDom p dom} :=
    h.isOpen_scaledDom.preimage (by unfold BlowStage.lift; fun_prop)
  have hT : IsSmoothAlongFibres
      (fun z : Coord (j + 2) × Q ↦ scaledTimes p (fun q ↦ (φ q).2) F (S.lift z))
      {z | S.lift z ∈ scaledDom p dom} :=
    h.isSmoothAlongFibres_scaledTimes.pullback hpar
  have hD : IsSmoothAlongFibres
      (fun z : Coord (j + 2) × Q ↦ axisBlow p φ (z.1, S.base z.2, S.scale z.2))
      {z | S.lift z ∈ scaledDom p dom} :=
    (isSmoothAlongFibres_axisBlow p h.isOpen hφ).pullback
      (by fun_prop : Continuous fun w : Q ↦ (S.base w, S.scale w))
  have ha : IsSmoothAlongFibres
      (fun z : Coord (j + 2) × Q ↦ (φ (Pi.single p (z.1 p), S.base z.2)).1)
      {z | S.lift z ∈ scaledDom p dom} :=
    ((hφ.comp_left (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2)))).pullback
      S.base.continuous).comp ((IsSmoothAlongFibres.of_contDiff (g := fun u : Coord (j + 2) ↦
        axisPart p u) (axisPart p).contDiff).congr hO fun z _ ↦ (axisPart_apply p z.1).symm)
      hO (h.isOpen.preimage (by fun_prop)) fun z hz ↦ hz.1
  have hl : IsSmoothAlongFibres (fun z : Coord (j + 2) × Q ↦ S.shift z.2)
      {z | S.lift z ∈ scaledDom p dom} :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (j + 2) × ℝ ↦ z.2) contDiff_snd
      S.shift.continuous _
  exact (IsSmoothAlongFibres.comp_contDiff
    (g := fun z : ℝ × ((Fin N → ℝ) × Coord (j + 2)) × (Fin N → ℝ) ↦
      blowPosition z.1 z.2.1 z.2.2) contDiff_blowPosition (hl.prodMk (hD.prodMk ha)) hO).prodMk
    hT

omit hφ in
/-- The scaled times determine the lower times of the scaled point, with the rows. -/
theorem lowerPart_time {u u' : Coord (j + 2)} {s : P} {l c : ℝ}
    (hu : (u, s, l, c) ∈ scaledDom p dom) (hu' : (u', s, l, c) ∈ scaledDom p dom)
    (e : scaledTimes p (fun q ↦ (φ q).2) F (u, s, l, c) =
      scaledTimes p (fun q ↦ (φ q).2) F (u', s, l, c)) :
    lowerPart j (φ (axisScale p l u, s)).2 = lowerPart j (φ (axisScale p l u', s)).2 := by
  funext r
  simp only [lowerPart_apply]
  split_ifs with hr
  · have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hr
    have e' := congrFun e r
    rw [IsAxisPatch.scaledTimes_of_ne hne, IsAxisPatch.scaledTimes_of_ne hne] at e'
    by_cases hrow : j ≤ (r : ℕ) + p
    · have hp : u p = u' p := by
        simpa [h.scaledTimes_pen hu, h.scaledTimes_pen hu'] using
          congrFun e (Fin.last j).castSucc
      have e'' := congrFun e r
      rw [h.scaledTimes_row hu hr hrow, h.scaledTimes_row hu' hr hrow] at e''
      dsimp only at e' e''
      rw [← hp] at e''
      simp only [add_left_inj] at e''
      rw [e''] at e'
      exact add_right_cancel e'
    · rw [rowPart_of_not p (fun e ↦ hrow e.2), rowPart_of_not p (fun e ↦ hrow e.2)] at e'
      simpa using e'
  · rfl

/-- **The stages are injective.** -/
theorem injOn_blowParam (hinj : InjOn (fun q : Coord (j + 2) × P ↦ (φ q, q.2)) dom)
    (himm : ∀ q ∈ dom, Injective (fibreDeriv φ q)) {w : Q} {u u' : Coord (j + 2)}
    (hu : S.lift (u, w) ∈ scaledDom p dom) (hu' : S.lift (u', w) ∈ scaledDom p dom)
    (e : blowParam p φ F S (u, w) = blowParam p φ F S (u', w)) : u = u' := by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  simp only [blowParam] at e₁ e₂
  have hpen : u p = u' p := by
    have := congrFun e₂ (Fin.last j).castSucc
    rwa [h.scaledTimes_pen hu, h.scaledTimes_pen hu'] at this
  rcases eq_or_ne (S.scale w) 0 with h0 | h0
  · rw [h0, S.shift_eq_one w (by rw [h0]; exact zero_ne_one), ← hpen] at e₁
    obtain ⟨hx, ht⟩ := blowPosition_one_injective e₁
    simp only [axisBlow_zero, ← hpen] at hx ht
    have hv := eq_zero_of_blow h hφ himm (u := u) (s := S.base w)
      (v := axisCross p u - axisCross p u') hu.1 (by simp)
      (by rw [map_sub, Prod.fst_sub, sub_eq_zero]; exact hx)
      (by rw [map_sub, Prod.snd_sub, map_sub, sub_eq_zero]; exact ht)
    rw [← single_add_axisCross p u, ← single_add_axisCross p u', hpen, sub_eq_zero.1 hv]
  · have ht : lowerPart j (axisBlow p φ (u, S.base w, S.scale w)).2 =
        lowerPart j (axisBlow p φ (u', S.base w, S.scale w)).2 := by
      have := lowerPart_time h hu hu' e₂
      rw [axisBlow_of_ne p h0, axisBlow_of_ne p h0, Prod.smul_snd, Prod.smul_snd, Prod.snd_sub,
        Prod.snd_sub, map_smul, map_smul, map_sub, map_sub, this, hpen]
    rw [← hpen] at e₁
    have hx := blowPosition_injective e₁ ht
    rw [axisBlow_of_ne p h0, axisBlow_of_ne p h0, ← hpen] at hx
    simp only [Prod.smul_fst, Prod.fst_sub] at hx
    have hc : (S.lift (u, w)).2.2.2 ≠ 0 := (zero_lt_one.trans_le (S.one_le_factor w)).ne'
    have hold : (φ (axisScale p (S.scale w) u, S.base w)).2 =
        (φ (axisScale p (S.scale w) u', S.base w)).2 := by
      have a := h.time_axisScale hu hc
      have b := h.time_axisScale hu' (zero_lt_one.trans_le (S.one_le_factor w)).ne'
      simp only [BlowStage.lift] at a b e₂
      rw [a, b, hpen, e₂]
    have key := hinj hu.2 hu'.2 (Prod.ext (Prod.ext
      (sub_left_injective (smul_right_injective _ (inv_ne_zero h0) hx)) hold) rfl)
    have := congrArg (axisScale p (S.scale w)⁻¹) (congrArg Prod.fst key)
    simpa [BlowStage.lift, axisScale_axisScale, inv_mul_cancel₀ h0] using this

/-- The times of the derivative of the stages. -/
theorem fibreDeriv_blowParam_snd {z : Coord (j + 2) × Q} (hz : S.lift z ∈ scaledDom p dom)
    (v : Coord (j + 2)) :
    (fibreDeriv (blowParam p φ F S) z v).2 =
      fibreDeriv (scaledTimes p (fun q ↦ (φ q).2) F) (S.lift z) v := by
  obtain ⟨u, w⟩ := z
  have h₁ := ((isSmoothAlongFibres_blowParam (S := S) h hφ).hasFDerivAt
    (q := (u, w)) hz).snd
  have h₂ : HasFDerivAt (fun e ↦ scaledTimes p (fun q ↦ (φ q).2) F
      (e, S.base w, S.scale w, S.factor w))
      (fibreDeriv (scaledTimes p (fun q ↦ (φ q).2) F) (S.lift (u, w))) u :=
    h.isSmoothAlongFibres_scaledTimes.hasFDerivAt (q := S.lift (u, w)) hz
  exact DFunLike.congr_fun (h₁.unique h₂) v

include himm in
/-- **The stages are immersions.** -/
theorem injective_fibreDeriv_blowParam {z : Coord (j + 2) × Q}
    (hz : S.lift z ∈ scaledDom p dom) : Injective (fibreDeriv (blowParam p φ F S) z) := by
  obtain ⟨u, w⟩ := z
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have ht : fibreDeriv (scaledTimes p (fun q ↦ (φ q).2) F) (S.lift (u, w)) v = 0 := by
    rw [← fibreDeriv_blowParam_snd h hφ hz, hv]
    rfl
  have hp : v p = 0 := by
    rw [← h.fibreDeriv_scaledTimes_pen (v := v) hz]
    exact congrFun ht _
  have hrow : rowPart p v = 0 := funext fun r ↦ by
    by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · have := congrFun ht r
      simp only [BlowStage.lift] at this
      rw [h.fibreDeriv_scaledTimes_row hz hr.1 hr.2, hp] at this
      simpa using this
    · exact rowPart_of_not p hr v
  have hA : (Pi.single p (u p), S.base w) ∈ dom := hz.1
  have hSu : (axisScale p (S.scale w) u, S.base w) ∈ dom := hz.2
  -- the derivative of the positions
  have hb : (u, S.base w, S.scale w) ∈ blowDom p dom := hz
  have hf := (isSmoothAlongFibres_axisBlow p h.isOpen hφ).hasFDerivAt hb
  have hg : HasFDerivAt (fun e ↦ (φ (Pi.single p (e p), S.base w)).1)
      (((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2))).comp
        (fibreDeriv φ (Pi.single p (u p), S.base w))).comp (axisPart p)) u := by
    have h₀ : HasFDerivAt (fun e ↦ (φ (e, S.base w)).1)
        ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2))).comp
          (fibreDeriv φ (Pi.single p (u p), S.base w))) (axisPart p u) := by
      rw [axisPart_apply]
      exact HasFDerivAt.comp (g := fun y ↦ y.1) (f := fun e ↦ φ (e, S.base w))
        (Pi.single p (u p) : Coord (j + 2))
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2))).hasFDerivAt
        (hφ.hasFDerivAt (q := (Pi.single p (u p), S.base w)) hA)
    exact (h₀.comp u (axisPart p).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun e ↦ by simp [axisPart_apply])
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_blowPosition (l := S.shift w) hf hg
  have hpos : blowPosition (S.shift w)
      (fibreDeriv (axisBlow p φ) (u, S.base w, S.scale w) v) (0 : Fin N → ℝ) = 0 := by
    have e := congrArg (fun L : Coord (j + 2) →L[ℝ] (Fin (blowCoords j N) → ℝ) ↦ L v)
      (((isSmoothAlongFibres_blowParam h hφ).hasFDerivAt hz).fst.unique hL)
    simp only [ContinuousLinearMap.coe_comp, comp_apply, hv,
      hLv, axisPart_apply, hp, Pi.single_zero, map_zero] at e
    exact e.symm
  have h00 : blowPosition (S.shift w) (0 : (Fin N → ℝ) × Coord (j + 2)) 0 = 0 := by
    simp [blowPosition, DimensionOne.shiftCoords]
  rcases eq_or_ne (S.scale w) 0 with h0 | h0
  · rw [h0, fibreDeriv_axisBlow_zero p h.isOpen hφ (by rw [← h0]; exact hb) hp] at hpos
    rw [S.shift_eq_one w (by rw [h0]; exact zero_ne_one)] at hpos h00
    obtain ⟨h₁, h₂⟩ := blowPosition_one_injective (hpos.trans h00.symm)
    exact eq_zero_of_blow h hφ himm hz.1 hp h₁ (h₂.trans (map_zero _))
  · rw [fibreDeriv_axisBlow_of_ne p h.isOpen hφ hb h0, hp] at hpos
    simp only [Pi.single_zero, map_zero, sub_zero] at hpos
    set z := fibreDeriv φ (axisScale p (S.scale w) u, S.base w) (axisScale p (S.scale w) v)
    have hrest : lowerPart j z.2 = 0 := funext fun r ↦ by
      simp only [lowerPart_apply]
      split_ifs with hr
      · have := congrFun ht r
        simp only [BlowStage.lift] at this
        rw [h.fibreDeriv_scaledTimes_of_ne hz (show r ≠ Fin.last (j + 1) from fun e ↦ by
            simp [e] at hr), congrFun hrow r, Pi.zero_apply, mul_zero, add_zero,
          fibreDeriv_snd_apply hφ hSu] at this
        exact this
      · rfl
    have hx : z.1 = 0 := by
      have := blowPosition_injective (hpos.trans h00.symm)
        (by rw [Prod.smul_snd, map_smul, hrest, smul_zero, Prod.snd_zero, map_zero])
      simpa [h0] using this
    have hz0 : z = 0 := Prod.ext hx <| eq_zero_of_directions ?_ ?_ hrest
    · have := himm _ hz.2 (hz0.trans (map_zero _).symm)
      simpa [axisScale_axisScale, inv_mul_cancel₀ h0] using
        congrArg (axisScale p (S.scale w)⁻¹) this
    · have := congrFun ht (Fin.last (j + 1))
      simp only [BlowStage.lift] at this
      rw [h.fibreDeriv_scaledTimes_last hz,
        fibreDeriv_axisZoom_of_ne p h.smooth_func h.isAxisFunction u (S.base w) h0, hp] at this
      rw [← fibreDeriv_snd_apply hφ hSu, h.fibreDeriv_last hSu]
      simpa [h0, (zero_lt_one.trans_le (S.one_le_factor w)).ne'] using this
    · rw [← fibreDeriv_snd_apply hφ hSu, h.fibreDeriv_pen hSu, axisScale_self, hp]

omit h hφ in
/-- The scaled points move continuously. -/
theorem continuous_scaledPoint :
    Continuous fun z : Coord (j + 2) × Q ↦ (axisScale p (S.scale z.2) z.1, S.base z.2) := by
  change Continuous fun z : Coord (j + 2) × Q ↦
    (axisPart p z.1 + S.scale z.2 • axisCross p z.1, S.base z.2)
  fun_prop

include hφ in
/-- The points over squeezed intervals form an open set. -/
theorem isOpen_blowSpan (D : MovingGrid P k) : IsOpen (blowSpan p φ F S D dom) := by
  have hspan : IsOpen {q : Coord (j + 2) × P | q.1 ∈ D.span q.2} := by
    change IsOpen {q : Coord (j + 2) × P |
      ∀ r, q.1 r ∈ Ioo (D.lo r 0 q.2) (D.hi r (Fin.last _) q.2)}
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun r ↦ ?_
    have hc : Continuous fun q : Coord (j + 2) × P ↦ q.1 r :=
      (continuous_apply r).comp continuous_fst
    exact (isOpen_lt ((D.lo r 0).continuous.comp continuous_snd) hc).inter
      (isOpen_lt hc ((D.hi r (Fin.last (k r))).continuous.comp continuous_snd))
  exact ((isSmoothAlongFibres_blowParam (S := S) h hφ).continuousOn.snd.prodMk
    (S.base.continuous.comp continuous_snd).continuousOn).isOpen_inter_preimage
      (h.isOpen_scaledDom.preimage (by unfold BlowStage.lift; fun_prop)) hspan

variable [T2Space P] [T2Space Q]

/-- **The stages are placed** over squeezed intervals, with independent frames and bounded
positions, at scale one or for large factors. -/
theorem isPlaced_blowPatches (hD : IsAxisSqueeze p B D dom F)
    (hinj : InjOn (fun q : Coord (j + 2) × P ↦ (φ q, q.2)) dom)
    (himm : ∀ q ∈ dom, Injective (fibreDeriv φ q))
    (hfac : ∀ w, S.scale w = 1 ∨
      IsScaleFactor p D (fun q ↦ (φ q).2) F (S.factor w) (S.base w))
    {colour : Fin m → Set (Coord (j + 2) × P)} (hcopen : ∀ β, IsOpen (colour β))
    (hcdisj : Pairwise (Function.onFun Disjoint colour)) (hcover : dom ⊆ ⋃ β, colour β)
    {frame : Coord (j + 2) × Q → Fin (j + 2) → Coord (j + 2)}
    (hframe : ContinuousOn frame (blowSpan p φ F S D dom))
    (hindep : ∀ z ∈ blowSpan p φ F S D dom, LinearIndependent ℝ (frame z))
    (hbound : Bornology.IsBounded ((fun z ↦ (blowParam p φ F S z).1) ''
      blowSpan p φ F S D dom)) :
    (blowPatches p φ F S D dom colour frame).IsPlaced (D.comap S.base) := by
  have hlift : Continuous fun z : Coord (j + 2) × Q ↦ S.lift z := by
    unfold BlowStage.lift
    fun_prop
  have hsm := isSmoothAlongFibres_blowParam (S := S) h hφ
  exact
    { isOpen := fun β ↦ (isOpen_blowSpan h hφ D).inter
        ((hcopen β).preimage continuous_scaledPoint)
      smooth := fun _ ↦ hsm.mono fun _ hz ↦ hz.1.1
      continuousOn_frame := fun _ ↦ hframe.mono inter_subset_left
      inj := fun {w i i' u u'} hu hu' e ↦ by
        obtain rfl := injOn_blowParam h hφ hinj himm hu.1.1 hu'.1.1 e
        exact ⟨hcdisj.eq (not_disjoint_iff.2 ⟨_, hu.2, hu'.2⟩), rfl⟩
      injective_deriv := fun hz ↦ injective_fibreDeriv_blowParam h hφ himm hz.1.1
      frame_indep := fun hz ↦ hindep _ hz.1
      mem_span := fun hz ↦ hz.1.2
      proper := fun β K hK hKD ↦ by
        let f : Coord (j + 2) × Q → Coord (j + 2) × P × ℝ × ℝ := fun z ↦ S.lift z
        have hC := h.isCompact_scaledTimes hD (hK.image (hlift : Continuous f))
          (forall_mem_image.2 fun z hz ↦ hKD z hz) (forall_mem_image.2 fun z _ ↦ S.scale_mem z.2)
          (forall_mem_image.2 fun z _ ↦ S.one_le_factor z.2)
        set C := {q | q ∈ scaledDom p dom ∧
          (scaledTimes p (fun q ↦ (φ q).2) F q, q.2) ∈ f '' K}
        have hE : IsClosed (f ⁻¹' C) := hC.isClosed.preimage hlift
        have hS : IsClosed (f ⁻¹' C ∩
            (fun z ↦ (scaledTimes p (fun q ↦ (φ q).2) F (f z), z.2)) ⁻¹' K) :=
          ((hsm.continuousOn.mono fun z (hz : z ∈ f ⁻¹' C) ↦ hz.1).snd.prodMk
            continuousOn_snd).preimage_isClosed_of_isClosed hE hK.isClosed
        -- the other colours are open
        have hO : IsOpen ((fun z : Coord (j + 2) × Q ↦
            (axisScale p (S.scale z.2) z.1, S.base z.2)) ⁻¹' ⋃ γ ∈ {γ | γ ≠ β}, colour γ) :=
          (isOpen_biUnion fun γ _ ↦ hcopen γ).preimage continuous_scaledPoint
        refine ((hC.image continuous_fst).prod (hK.image continuous_snd)).of_isClosed_subset
          ?_ fun z hz ↦ ⟨⟨S.lift z, ⟨hz.1.1.1, _, hz.2, rfl⟩, rfl⟩, _, hz.2, rfl⟩
        convert hS.sdiff hO using 1
        ext z
        refine ⟨fun hz ↦ ⟨⟨⟨hz.1.1.1, _, hz.2, rfl⟩, hz.2⟩, fun hm ↦ ?_⟩, fun hz ↦ ?_⟩
        · simp only [mem_preimage, mem_iUnion] at hm
          obtain ⟨γ, hγ, hm⟩ := hm
          exact disjoint_left.1 (hcdisj hγ) hm hz.1.2
        · refine ⟨⟨⟨hz.1.1.1, hKD _ hz.1.2⟩, ?_⟩, hz.1.2⟩
          obtain ⟨γ, hγ⟩ := mem_iUnion.1 (hcover hz.1.1.1.2)
          obtain rfl | hne := eq_or_ne γ β
          · exact hγ
          · exact absurd (mem_biUnion (x := γ) hne hγ) hz.2
      bounded := fun _ ↦ hbound.subset (image_mono inter_subset_left)
      regular := fun {i z} hz r l hl v ↦ by
        obtain ⟨x, hx⟩ := h.surjects_scaledTimes hz.1.1 hD (S.one_le_factor z.2) (S.scale_mem z.2)
          (hfac z.2) hz.1.2 r l hl v
        refine ⟨x, fun r' hr' ↦ ?_⟩
        change (fibreDeriv (blowParam p φ F S) z x).2 r' = _
        rw [fibreDeriv_blowParam_snd h hφ hz.1.1]
        exact hx r' hr' }

end CobordismGeneral.Generation
