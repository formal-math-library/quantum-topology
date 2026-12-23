import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkFamily
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarShrinkNatural
import Canon.CobordismProgram.Wall.Proofs.Transfer.Reposition

/-!
# Positions of a blown-up star across the wall

A star with its fold on the wall keeps the first position apart when it is blown up across its
axis: the first position of the blown difference, times the root of the factor of the last time,
stays in the first slot, and the other positions move as those of a blow-up in the slots after it.
Given the lower times, and at the last stage without them, these positions determine those of the
blow-up, so the stages stay placed.

## Main definitions

* `CobordismProgram.Transfer.collarPosition`: the positions.
* `CobordismProgram.Transfer.collarBlowPos`, `collarBlowPatches`: those of the stages, and the
  patches with them.

## Main results

* `CobordismProgram.Transfer.inclLinear_collarPosition_congr`: they do not see the number of
  coordinates.
* `CobordismProgram.Transfer.isPlaced_collarBlowPatches`: the stages are placed.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (Coord BlowStage BirthChart axisBlow axisScale axisCross axisPart
  blowPosition blowCoords blowParam blowSpan blowDom lowerPart scaledDom scaledTimes IsAxisPatch
  inclLinear_blowPosition_congr blowPosition_injective blowPosition_one_injective)
open CobordismGeneral.Sites (inclLinear_fst gridOf)
open CobordismLow.DimensionOne (shiftCoords keepCoords)
open CobordismLow.Patches (padCoords padCoords_apply_of_lt padCoords_apply_of_le)
open CobordismProgram.Collar (reposition isPlaced_reposition)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Transfer

variable {j N N' : ℕ}

/-! ### The slots -/

/-- The first position, zero when there is none. -/
def headCoord (N : ℕ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  if h : 0 < N then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨0, h⟩ else 0

/-- The positions after the first, moved down by one. -/
def tailCoords (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if h : (i : ℕ) + 1 < N then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨i + 1, h⟩
    else 0

/-- The first position in `ℝ^∞`. -/
theorem headCoord_eq (x : Fin N → ℝ) (t : Coord (j + 2)) :
    headCoord N x = (inclLinear (j + 2) N (x, t)).1 0 := by
  rw [inclLinear_fst]
  unfold headCoord
  split_ifs <;> rfl

/-- The other positions in `ℝ^∞`. -/
theorem inclLinear_tailCoords (x : Fin N → ℝ) (t : Coord (j + 2)) (i : ℕ) :
    (inclLinear (j + 2) N (tailCoords N x, t)).1 i = (inclLinear (j + 2) N (x, t)).1 (i + 1) := by
  simp only [inclLinear_fst, tailCoords, ContinuousLinearMap.coe_pi']
  split_ifs with h₁ h₂ h₃
  · rfl
  · rfl
  · exact absurd (Nat.lt_of_succ_lt h₃) h₁
  · rfl

/-- The two determine the positions. -/
theorem eq_of_headCoord_tailCoords {x x' : Fin N → ℝ} (h₀ : headCoord N x = headCoord N x')
    (h₁ : tailCoords N x = tailCoords N x') : x = x' := by
  refine funext fun ⟨i, hi⟩ ↦ ?_
  rcases i with _ | i
  · simpa [headCoord, hi] using h₀
  · simpa [tailCoords, hi] using congrFun h₁ ⟨i, Nat.lt_of_succ_lt hi⟩

/-! ### The positions -/

/-- The positions of the blown difference `D` over the point `a` of the axis at the stage `l` with
the factor `c`: the first position in the first slot, the others blown up after it. -/
def collarPosition (l c : ℝ) (D : (Fin N → ℝ) × Coord (j + 2)) (a : Fin N → ℝ) :
    Fin (blowCoords j N + 1) → ℝ :=
  Fin.cons (√c * headCoord N D.1) (blowPosition l (tailCoords N D.1, D.2) (tailCoords N a))

variable {D D' : (Fin N → ℝ) × Coord (j + 2)} {a : Fin N → ℝ} {l c : ℝ}

/-- They are smooth in the stage, the root of the factor and their other arguments. -/
theorem contDiff_collarPosition : ContDiff ℝ ∞
    fun z : (ℝ × ℝ) × ((Fin N → ℝ) × Coord (j + 2)) × (Fin N → ℝ) ↦
      (Fin.cons (z.1.2 * headCoord N z.2.1.1)
        (blowPosition z.1.1 (tailCoords N z.2.1.1, z.2.1.2) (tailCoords N z.2.2)) :
          Fin (blowCoords j N + 1) → ℝ) := by
  refine contDiff_pi.2 fun i ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.cons_zero]
    exact contDiff_fst.snd.mul ((headCoord N).contDiff.comp contDiff_snd.fst.fst)
  · simp only [Fin.cons_succ]
    exact (contDiff_apply ℝ ℝ i).comp (CobordismGeneral.Generation.contDiff_blowPosition.comp
      (contDiff_fst.fst.prodMk ((((tailCoords N).contDiff.comp contDiff_snd.fst.fst).prodMk
        contDiff_snd.fst.snd).prodMk ((tailCoords N).contDiff.comp contDiff_snd.snd))))

/-- **They determine the positions of the blow-up**, given the lower times or at the last
stage. -/
theorem blowPosition_eq_of_collarPosition_eq (hc : 0 < c)
    (h : collarPosition l c D a = collarPosition l c D' a)
    (ht : l = 1 ∨ lowerPart j D.2 = lowerPart j D'.2) :
    blowPosition l D a = blowPosition l D' a := by
  obtain ⟨h₀, h₁⟩ := Fin.cons_inj.1 h
  have key : tailCoords N D.1 = tailCoords N D'.1 ∧ lowerPart j D.2 = lowerPart j D'.2 := by
    rcases ht with rfl | ht
    · exact blowPosition_one_injective h₁
    · exact ⟨blowPosition_injective h₁ ht, ht⟩
  have hx : D.1 = D'.1 := eq_of_headCoord_tailCoords
    (mul_left_cancel₀ (Real.sqrt_pos.2 hc).ne' h₀) key.1
  simp [blowPosition, hx, key.2]

/-- They vanish with their arguments. -/
theorem collarPosition_zero :
    collarPosition (j := j) l c (0 : (Fin N → ℝ) × Coord (j + 2)) 0 = 0 := by
  refine funext fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i
  · simp [collarPosition]
  · simp [collarPosition, blowPosition, shiftCoords]

/-- The positions in `ℝ^∞`: the first. -/
theorem inclLinear_collarPosition_zero (t : Coord (j + 2)) :
    (inclLinear (j + 2) (blowCoords j N + 1) (collarPosition l c D a, t)).1 0 =
      √c * headCoord N D.1 := by
  rw [inclLinear_fst]
  simp [collarPosition]

/-- The positions in `ℝ^∞`: the others. -/
theorem inclLinear_collarPosition_succ (t : Coord (j + 2)) (i : ℕ) :
    (inclLinear (j + 2) (blowCoords j N + 1) (collarPosition l c D a, t)).1 (i + 1) =
      (inclLinear (j + 2) (blowCoords j N)
        (blowPosition l (tailCoords N D.1, D.2) (tailCoords N a), t)).1 i := by
  simp only [inclLinear_fst, collarPosition]
  by_cases h : i < blowCoords j N
  · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]
    exact Fin.cons_succ _ _ ⟨i, h⟩
  · rw [dif_neg h, dif_neg (mt Nat.lt_of_succ_lt_succ h)]

/-- **They do not see the number of coordinates.** -/
theorem inclLinear_collarPosition_congr {D' : (Fin N' → ℝ) × Coord (j + 2)} {a' : Fin N' → ℝ}
    {t : Coord (j + 2)} (hD : inclLinear (j + 2) N' D' = inclLinear (j + 2) N D)
    (ha : ∀ i, (inclLinear (j + 2) N' (a', t)).1 i = (inclLinear (j + 2) N (a, t)).1 i) :
    inclLinear (j + 2) (blowCoords j N' + 1) (collarPosition l c D' a', t) =
      inclLinear (j + 2) (blowCoords j N + 1) (collarPosition l c D a, t) := by
  have h₂ : D'.2 = D.2 := congrArg Prod.snd hD
  have h₁ : ∀ i, (inclLinear (j + 2) N' (D'.1, D'.2)).1 i =
      (inclLinear (j + 2) N (D.1, D.2)).1 i := fun i ↦ congrArg (fun e ↦ e.1 i) hD
  have hD' : inclLinear (j + 2) N' (tailCoords N' D'.1, D'.2) =
      inclLinear (j + 2) N (tailCoords N D.1, D.2) :=
    Prod.ext (funext fun i ↦ by rw [inclLinear_tailCoords, inclLinear_tailCoords, h₁]) h₂
  have e := inclLinear_blowPosition_congr hD' (a := tailCoords N a) (a' := tailCoords N' a')
    (t := t) (fun i ↦ by rw [inclLinear_tailCoords, inclLinear_tailCoords, ha]) l
  refine Prod.ext (funext fun i ↦ ?_) rfl
  rcases i with _ | i
  · rw [inclLinear_collarPosition_zero, inclLinear_collarPosition_zero,
      headCoord_eq D'.1 D'.2, headCoord_eq D.1 D.2, h₁]
  · rw [inclLinear_collarPosition_succ, inclLinear_collarPosition_succ, e]

/-- **At the start they are the positions of the point**, when the axis is on the wall. -/
theorem inclLinear_collarPosition_start {x : Fin N → ℝ} {t : Coord (j + 2)}
    (ha : headCoord N a = 0) (hD : D.1 = x - a) :
    inclLinear (j + 2) (blowCoords j N + 1) (collarPosition 0 1 D a, t) =
      inclLinear (j + 2) N (x, t) := by
  refine Prod.ext (funext fun i ↦ ?_) rfl
  rcases i with _ | i
  · rw [inclLinear_collarPosition_zero, hD, map_sub, ha, Real.sqrt_one, one_mul, sub_zero,
      headCoord_eq x t]
  · rw [inclLinear_collarPosition_succ, CobordismGeneral.Generation.inclLinear_blowPosition_fst,
      hD, ← inclLinear_tailCoords x t i, map_sub]
    simp only [inclLinear_fst]
    split_ifs <;> simp

/-! ### The stages -/

variable {P R : Type} [TopologicalSpace P] [TopologicalSpace R] {p : Fin (j + 2)}
  {φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}

variable (p φ) in
/-- The positions of the stages. -/
def collarBlowPos (S : BlowStage P R) (z : Coord (j + 2) × R) : Fin (blowCoords j N + 1) → ℝ :=
  collarPosition (S.shift z.2) (S.factor z.2) (axisBlow p φ (z.1, S.base z.2, S.scale z.2))
    (φ (Pi.single p (z.1 p), S.base z.2)).1

variable {S : BlowStage P R}
  {k : Fin (j + 2) → ℕ} {B : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  (h : IsAxisPatch p B dom (fun q ↦ (φ q).2) F) (hφ : IsSmoothAlongFibres φ dom)
include h hφ

/-- The positions are smooth along fibres. -/
theorem isSmoothAlongFibres_collarBlowPos :
    IsSmoothAlongFibres (collarBlowPos p φ S) {z | S.lift z ∈ scaledDom p dom} := by
  have hO : IsOpen {z : Coord (j + 2) × R | S.lift z ∈ scaledDom p dom} :=
    h.isOpen_scaledDom.preimage (by unfold BlowStage.lift; fun_prop)
  have hD : IsSmoothAlongFibres
      (fun z : Coord (j + 2) × R ↦ axisBlow p φ (z.1, S.base z.2, S.scale z.2))
      {z | S.lift z ∈ scaledDom p dom} :=
    (CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow p h.isOpen hφ).pullback
      (by fun_prop : Continuous fun w : R ↦ (S.base w, S.scale w))
  have ha : IsSmoothAlongFibres
      (fun z : Coord (j + 2) × R ↦ (φ (Pi.single p (z.1 p), S.base z.2)).1)
      {z | S.lift z ∈ scaledDom p dom} :=
    ((hφ.comp_left (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2)))).pullback
      S.base.continuous).comp ((IsSmoothAlongFibres.of_contDiff (g := fun u : Coord (j + 2) ↦
        axisPart p u) (axisPart p).contDiff).congr hO fun z _ ↦
          (CobordismGeneral.Generation.axisPart_apply p z.1).symm)
      hO (h.isOpen.preimage (by fun_prop)) fun z hz ↦ hz.1
  have hl : IsSmoothAlongFibres (fun z : Coord (j + 2) × R ↦ (S.shift z.2, √(S.factor z.2)))
      {z | S.lift z ∈ scaledDom p dom} :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (j + 2) × ℝ × ℝ ↦ z.2) contDiff_snd
      (S.shift.continuous.prodMk (Real.continuous_sqrt.comp S.factor.continuous)) _
  exact IsSmoothAlongFibres.comp_contDiff
    (g := fun z : (ℝ × ℝ) × ((Fin N → ℝ) × Coord (j + 2)) × (Fin N → ℝ) ↦
      (Fin.cons (z.1.2 * headCoord N z.2.1.1)
        (blowPosition z.1.1 (tailCoords N z.2.1.1, z.2.1.2) (tailCoords N z.2.2)) :
          Fin (blowCoords j N + 1) → ℝ)) contDiff_collarPosition (hl.prodMk (hD.prodMk ha)) hO

/-- Their changes. -/
theorem fibreDeriv_collarBlowPos {z : Coord (j + 2) × R} (hz : S.lift z ∈ scaledDom p dom)
    (v : Coord (j + 2)) :
    fibreDeriv (collarBlowPos p φ S) z v = collarPosition (S.shift z.2) (S.factor z.2)
      (fibreDeriv (axisBlow p φ) (z.1, S.base z.2, S.scale z.2) v)
      (fibreDeriv φ (Pi.single p (z.1 p), S.base z.2) (Pi.single p (v p))).1 := by
  obtain ⟨u, w⟩ := z
  have hD := (CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow p h.isOpen hφ).hasFDerivAt
    (q := (u, S.base w, S.scale w)) hz
  have ha : HasFDerivAt (fun e ↦ (φ (Pi.single p (e p), S.base w)).1)
      (((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Coord (j + 2))).comp
        (fibreDeriv φ (Pi.single p (u p), S.base w))).comp (axisPart p)) u := by
    have h₀ := (hφ.hasFDerivAt (q := (Pi.single p (u p), S.base w)) hz.1).fst
    rw [← CobordismGeneral.Generation.axisPart_apply] at h₀ ⊢
    exact (h₀.comp u (axisPart p).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun e ↦ by simp [CobordismGeneral.Generation.axisPart_apply])
  set D' := fibreDeriv (axisBlow p φ) (u, S.base w, S.scale w)
  obtain ⟨L, hL, hLv⟩ := CobordismGeneral.Generation.hasFDerivAt_blowPosition (l := S.shift w)
    (((tailCoords N).hasFDerivAt.comp u hD.fst).prodMk hD.snd)
    ((tailCoords N).hasFDerivAt.comp u ha)
  have h₀ := (((headCoord N).hasFDerivAt.comp u hD.fst).const_mul √(S.factor w))
  have hd := (HasFDerivAt.finCons (F' := fun _ : Fin (blowCoords j N + 1) ↦ ℝ) h₀ hL).fderiv
  refine (DFunLike.congr_fun hd v).trans (funext fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i)
  · simp [collarPosition]
  · simp [collarPosition, hLv, CobordismGeneral.Generation.axisPart_apply]

/-- The changes of the positions of the blow-up. -/
theorem fibreDeriv_blowParam_fst {z : Coord (j + 2) × R} (hz : S.lift z ∈ scaledDom p dom)
    (v : Coord (j + 2)) :
    (fibreDeriv (blowParam p φ F S) z v).1 = blowPosition (S.shift z.2)
      (fibreDeriv (axisBlow p φ) (z.1, S.base z.2, S.scale z.2) v)
      (fibreDeriv φ (Pi.single p (z.1 p), S.base z.2) (Pi.single p (v p))).1 := by
  obtain ⟨u, w⟩ := z
  have hD := (CobordismGeneral.Generation.isSmoothAlongFibres_axisBlow p h.isOpen hφ).hasFDerivAt
    (q := (u, S.base w, S.scale w)) hz
  have h₀ := (hφ.hasFDerivAt (q := (Pi.single p (u p), S.base w)) hz.1).fst
  rw [← CobordismGeneral.Generation.axisPart_apply] at h₀ ⊢
  obtain ⟨L, hL, hLv⟩ := CobordismGeneral.Generation.hasFDerivAt_blowPosition (l := S.shift w) hD
    ((h₀.comp u (axisPart p).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := fun e ↦ (φ (Pi.single p (e p), S.base w)).1)
      (.of_forall fun e ↦ by simp [CobordismGeneral.Generation.axisPart_apply]))
  have hd := ((CobordismGeneral.Generation.isSmoothAlongFibres_blowParam (S := S) h hφ).hasFDerivAt
    (q := (u, w)) hz).fst.unique hL
  refine (DFunLike.congr_fun hd v).trans ((hLv v).trans ?_)
  simp [CobordismGeneral.Generation.axisPart_apply]

omit h hφ

/-- The patches of the stages with the positions across the wall. -/
abbrev collarBlowPatches {m : ℕ} (φ : Coord (j + 2) × P → (Fin N → ℝ) × Coord (j + 2))
    (p : Fin (j + 2)) (F : Coord (j + 2) × P → ℝ) (S : BlowStage P R) (D : MovingGrid P k)
    (dom : Set (Coord (j + 2) × P)) (colour : Fin m → Set (Coord (j + 2) × P))
    (frame : Coord (j + 2) × R → Fin (j + 2) → Coord (j + 2)) : Patches R (j + 2) m :=
  reposition (CobordismGeneral.Generation.blowPatches p φ F S D dom colour frame)
    (blowCoords j N + 1) fun _ ↦ collarBlowPos p φ S

include h hφ

/-- **The stages with these positions are placed.** -/
theorem isPlaced_collarBlowPatches {m : ℕ} {colour : Fin m → Set (Coord (j + 2) × P)}
    {D : MovingGrid P k} {frame : Coord (j + 2) × R → Fin (j + 2) → Coord (j + 2)}
    (hA : (CobordismGeneral.Generation.blowPatches p φ F S D dom colour frame).IsPlaced
      (D.comap S.base))
    (hbd : Bornology.IsBounded (collarBlowPos p φ S '' blowSpan p φ F S D dom)) :
    (collarBlowPatches φ p F S D dom colour frame).IsPlaced (D.comap S.base) := by
  have hc : ∀ w, 0 < S.factor w := fun w ↦ zero_lt_one.trans_le (S.one_le_factor w)
  refine isPlaced_reposition hA (fun i ↦ (isSmoothAlongFibres_collarBlowPos h hφ).mono
      fun z hz ↦ hz.1.1) (fun {w i i' u u'} hu hu' e et ↦ ?_) (fun i z hz v hv hv' ↦ ?_)
    fun i ↦ hbd.subset (image_mono inter_subset_left)
  · refine hA.inj hu hu' (Prod.ext ?_ et)
    change blowPosition _ _ _ = blowPosition _ _ _
    have hpen : u p = u' p := by
      have := congrFun et (Fin.last j).castSucc
      change scaledTimes p (fun q ↦ (φ q).2) F (S.lift (u, w)) (Fin.last j).castSucc =
        scaledTimes p (fun q ↦ (φ q).2) F (S.lift (u', w)) (Fin.last j).castSucc at this
      rwa [h.scaledTimes_pen hu.1.1, h.scaledTimes_pen hu'.1.1] at this
    simp only [collarBlowPos, ← hpen] at e ⊢
    refine blowPosition_eq_of_collarPosition_eq (hc w) e ?_
    rcases eq_or_ne (S.scale w) 0 with h0 | h0
    · exact Or.inl (S.shift_eq_one w (by rw [h0]; exact zero_ne_one))
    · refine Or.inr ?_
      have ht := CobordismGeneral.Generation.lowerPart_time h hu.1.1 hu'.1.1 et
      rw [CobordismGeneral.Generation.axisBlow_of_ne p h0,
        CobordismGeneral.Generation.axisBlow_of_ne p h0, Prod.smul_snd, Prod.smul_snd,
        Prod.snd_sub, Prod.snd_sub, map_smul, map_smul, map_sub, map_sub, ht, hpen]
  · obtain ⟨u, w⟩ := z
    refine (injective_iff_map_eq_zero _).1 (hA.injective_deriv hz) v (Prod.ext ?_ hv')
    change (fibreDeriv (blowParam p φ F S) (u, w) v).1 = 0
    change (fibreDeriv (blowParam p φ F S) (u, w) v).2 = 0 at hv'
    rw [CobordismGeneral.Generation.fibreDeriv_blowParam_snd h hφ hz.1.1] at hv'
    have hp : v p = 0 := by
      rw [← h.fibreDeriv_scaledTimes_pen (v := v) hz.1.1]
      exact congrFun hv' _
    rw [fibreDeriv_blowParam_fst h hφ hz.1.1]
    rw [fibreDeriv_collarBlowPos h hφ hz.1.1] at hv
    simp only [hp, Pi.single_zero, map_zero, Prod.fst_zero] at hv ⊢
    have h0' : blowPosition (S.shift w) (0 : (Fin N → ℝ) × Coord (j + 2)) (0 : Fin N → ℝ) = 0 := by
      simp [blowPosition, shiftCoords]
    refine (blowPosition_eq_of_collarPosition_eq (hc w)
      (hv.trans collarPosition_zero.symm) ?_).trans h0'
    rcases eq_or_ne (S.scale w) 0 with h0 | h0
    · exact Or.inl (S.shift_eq_one w (by rw [h0]; exact zero_ne_one))
    refine Or.inr ?_
    have hb : (u, S.base w, S.scale w) ∈ blowDom p dom := hz.1.1
    rw [CobordismGeneral.Generation.fibreDeriv_axisBlow_of_ne p h.isOpen hφ hb h0, hp,
      Pi.single_zero, map_zero, sub_zero, Prod.snd_zero, map_zero, Prod.smul_snd, map_smul]
    refine smul_eq_zero_of_right _ (funext fun r ↦ ?_)
    rw [CobordismGeneral.Generation.lowerPart_apply]
    split_ifs with hr
    · have hne : r ≠ Fin.last (j + 1) := fun e ↦ by simp [e] at hr
      have hrow : CobordismGeneral.Generation.rowPart p v r = 0 := by
        by_cases hr' : j ≤ (r : ℕ) + p
        · have := congrFun hv' r
          simp only [BlowStage.lift] at this
          rw [h.fibreDeriv_scaledTimes_row hz.1.1 hr hr', hp] at this
          simpa using this
        · exact CobordismGeneral.Generation.rowPart_of_not p (fun e ↦ hr' e.2) v
      have := congrFun hv' r
      simp only [BlowStage.lift] at this
      rw [h.fibreDeriv_scaledTimes_of_ne hz.1.1 hne, hrow, mul_zero, add_zero,
        CobordismGeneral.Generation.fibreDeriv_snd_apply hφ hb.2] at this
      exact this
    · rfl

omit hφ in
/-- **The positions are bounded** where those of the blow-up are and the factors are bounded. -/
theorem isBounded_collarBlowPos {D : MovingGrid P k} {C : ℝ}
    (hC : ∀ w, S.factor w ≤ C) [CompactSpace P]
        (hx : Bornology.IsBounded ((fun q ↦ (φ q).1) '' dom))
    (hA : Bornology.IsBounded ((fun z ↦ (blowParam p φ F S z).1) '' blowSpan p φ F S D dom))
 :
    Bornology.IsBounded (collarBlowPos p φ S '' blowSpan p φ F S D dom) := by
  obtain ⟨M₀, hM₀⟩ := hx.exists_norm_le
  obtain ⟨M₁, hM₁⟩ := h.exists_norm_time_le
  obtain ⟨M₂, hM₂⟩ := hA.exists_norm_le
  -- at the last stage the positions determine what is read linearly
  let T : (Fin N → ℝ) × Coord (j + 2) →L[ℝ] (Fin N → ℝ) × Coord (j + 2) :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((lowerPart j).comp (ContinuousLinearMap.snd ℝ _ _))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ((Fin N → ℝ) × Coord (j + 2)) →L[ℝ] (Fin (blowCoords j N) → ℝ),
      ∀ D, Φ D = blowPosition 1 D 0 := by
    obtain ⟨Φ, -, hΦ⟩ := CobordismGeneral.Generation.hasFDerivAt_blowPosition (j := j) (N := N)
      (l := 1) (hasFDerivAt_id (0 : (Fin N → ℝ) × Coord (j + 2)))
      (hasFDerivAt_const (0 : Fin N → ℝ) (0 : (Fin N → ℝ) × Coord (j + 2)))
    exact ⟨Φ, fun D ↦ hΦ D⟩
  have hlow : ∀ t : Coord (j + 2), lowerPart j (lowerPart j t) = lowerPart j t := fun t ↦
    funext fun r ↦ by
      simp only [CobordismGeneral.Generation.lowerPart_apply]
      split_ifs <;> rfl
  have hΦT : ∀ D, Φ (T D) = Φ D := fun D ↦ by
    rw [hΦ, hΦ]
    simp [blowPosition, T, hlow]
  obtain ⟨U₀, hU₀⟩ :=
    (Φ.toLinearMap.comp (LinearMap.range T.toLinearMap).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ⟨_, D, hD⟩ e ↦ by
        subst hD
        refine Subtype.ext ?_
        change T D = 0
        have e' : blowPosition 1 (T D) 0 = blowPosition 1 (0 : (Fin N → ℝ) × Coord (j + 2)) 0 := by
          rw [← hΦ, ← hΦ, map_zero]
          exact e
        obtain ⟨h₁, h₂⟩ := blowPosition_one_injective e'
        exact Prod.ext h₁ ((hlow D.2).symm.trans (h₂.trans (map_zero _))))
  let U := (LinearMap.range T.toLinearMap).subtype.comp U₀
  have hU : ∀ D, U (Φ D) = T D := fun D ↦ by
    rw [← hΦT D]
    exact congrArg Subtype.val (DFunLike.congr_fun hU₀ ⟨T D, D, rfl⟩)
  let U' := U.toContinuousLinearMap
  set M := max M₀ 0 + max M₀ 0 + (max M₁ 0 + max M₁ 0) + ‖U'‖ * max M₂ 0
  let K : Set ((ℝ × ℝ) × ((Fin N → ℝ) × Coord (j + 2)) × (Fin N → ℝ)) :=
    (Icc 0 1 ×ˢ Icc 0 √C) ×ˢ (Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine (hK.image contDiff_collarPosition.continuous).isBounded.subset ?_
  rintro _ ⟨⟨u, w⟩, hz, rfl⟩
  set D := axisBlow p φ (u, S.base w, S.scale w)
  have hM : ∀ q ∈ dom, ‖(φ q).1‖ ≤ max M₀ 0 ∧ ‖(φ q).2‖ ≤ max M₁ 0 := fun q hq ↦
    ⟨(hM₀ _ ⟨q, hq, rfl⟩).trans (le_max_left _ _), (hM₁ q hq).trans (le_max_left _ _)⟩
  have ha : ‖(φ (Pi.single p (u p), S.base w)).1‖ ≤ M := by
    refine (hM _ hz.1.1).1.trans ?_
    simp only [M]
    nlinarith [le_max_right M₀ 0, le_max_right M₁ 0, le_max_right M₂ 0, norm_nonneg U']
  -- what is read of the difference is bounded
  have hT : ‖T D‖ ≤ M := by
    rcases eq_or_ne (S.scale w) 1 with h1 | h1
    · have hD : D = φ (u, S.base w) - φ (Pi.single p (u p), S.base w) := by
        simp only [D, h1, CobordismGeneral.Generation.axisBlow_one]
      have hu : (u, S.base w) ∈ dom := by simpa [BlowStage.lift, h1] using hz.1.2
      have hlow : ‖lowerPart j D.2‖ ≤ ‖D.2‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        fun r ↦ by
          rw [CobordismGeneral.Generation.lowerPart_apply]
          split_ifs
          · exact norm_le_pi_norm D.2 r
          · simp
      refine (Prod.norm_def (T D)).trans_le (max_le ?_ (hlow.trans ?_))
      · change ‖D.1‖ ≤ _
        rw [hD]
        refine (norm_sub_le _ _).trans ((add_le_add (hM _ hu).1 (hM _ hz.1.1).1).trans ?_)
        simp only [M]
        nlinarith [le_max_right M₁ 0, le_max_right M₂ 0, norm_nonneg U']
      · rw [hD]
        refine (norm_sub_le _ _).trans ((add_le_add (hM _ hu).2 (hM _ hz.1.1).2).trans ?_)
        simp only [M]
        nlinarith [le_max_right M₀ 0, le_max_right M₂ 0, norm_nonneg U']
    · have hl := S.shift_eq_one w h1
      have hpos : (blowParam p φ F S (u, w)).1 = Φ D := by
        rw [hΦ]
        simp [blowParam, hl, blowPosition, D]
      have e : T D = U' (Φ D) := (hU D).symm
      rw [e, ← hpos]
      refine (U'.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((hM₂ _ ⟨_, hz, rfl⟩).trans (le_max_left _ 0)) (norm_nonneg _)).trans ?_)
      simp only [M]
      nlinarith [le_max_right M₀ 0, le_max_right M₁ 0]
  refine ⟨((S.shift w, √(S.factor w)), T D, (φ (Pi.single p (u p), S.base w)).1),
    ⟨⟨S.shift_mem w, Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hC w)⟩,
      mem_closedBall_zero_iff.2 hT, mem_closedBall_zero_iff.2 ha⟩, ?_⟩
  simp [collarBlowPos, collarPosition, blowPosition, T, D, hlow]

end CobordismProgram.Transfer
