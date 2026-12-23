import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Moving the first time by a shear

The first time is written into one spare coordinate of the ambient space.  Then any function of
the coordinates and the last time, of any slope, may be added to the first time: the composite of
the two shears is a move.  It keeps the last time, so a frame chart of the moved member comes from
one of the member with the same Hessian, cubic term and label, and its slope changes by the
differential of the function.

## Main definitions

* `CobordismLow.DimensionTwo.Shear.move`: the moves.
* `CobordismLow.DimensionTwo.Shear.slopeShift`: the change of the slope at a point.
* `CobordismLow.DimensionTwo.Shear.IsWindow`: a function which moves points only inside a given
  set of times.

## Main results

* `CobordismLow.DimensionTwo.Shear.fits`: such functions give fitting moves.
* `CobordismLow.DimensionTwo.Shear.exists_isFrameChart_of_moveField`: the data at critical points.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Shear

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The coordinates read by the functions: the spatial ones and the last time. -/
abbrev Slot (N : ℕ) : Type := (Fin (N + 1) → ℝ) × ℝ

/-- The point of the slot space under a point: the first time, scaled, is added to the spare
coordinate. -/
def slot (a : ℝ) (e : (Fin (N + 1) → ℝ) × (Fin 2 → ℝ)) : Slot N :=
  (e.1 + (a * Real.arctan (e.2 0)) • Pi.single (Fin.last N) (1 : ℝ), e.2 1)

/-- The change of a point by the two shears. -/
def change (H : ι → Slot N → ℝ) (z : Coords (N + 1) × ℝ × (ι → ℝ)) :
    Coords (N + 1) :=
  ((z.2.1 * Real.arctan (z.1.2 0)) • Pi.single (Fin.last N) (1 : ℝ),
    (∑ i, z.2.2 i * H i (slot z.2.1 z.1)) • Pi.single 0 (1 : ℝ))

/-- A time, as a linear form on the coordinates. -/
abbrev timeForm (N : ℕ) (i : Fin 2) : Coords (N + 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) (Fin 2 → ℝ))

/-- The derivative of the scaled arc tangent of the first time. -/
abbrev spreadForm (a : ℝ) (e : Coords (N + 1)) : Coords (N + 1) →L[ℝ] ℝ :=
  (a / (1 + e.2 0 ^ 2)) • timeForm N 0

/-- The slot is smooth. -/
theorem contDiff_slot :
    ContDiff ℝ ∞ fun z : ℝ × Coords (N + 1) ↦ slot z.1 z.2 := by
  refine ((contDiff_fst.comp contDiff_snd).add ((contDiff_fst.mul (Real.contDiff_arctan.comp
    ((contDiff_apply ℝ ℝ 0).comp (contDiff_snd.comp contDiff_snd)))).smul contDiff_const)).prodMk
      ((contDiff_apply ℝ ℝ 1).comp (contDiff_snd.comp contDiff_snd))

/-- The change is smooth. -/
theorem contDiff_change {H : ι → Slot N → ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i)) :
    ContDiff ℝ ∞ (change H) := by
  have hsum : ContDiff ℝ ∞ fun z : Coords (N + 1) × ℝ × (ι → ℝ) ↦
      ∑ i, z.2.2 i * H i (slot z.2.1 z.1) := ContDiff.sum fun i _ ↦
    ((contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)).mul ((hH i).comp
      (contDiff_slot.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst)))
  exact (((contDiff_fst.comp contDiff_snd).mul (Real.contDiff_arctan.comp
    ((contDiff_apply ℝ ℝ 0).comp (contDiff_snd.comp contDiff_fst)))).smul
      contDiff_const).prodMk (hsum.smul contDiff_const)

/-- The derivative of the slot. -/
def slotDeriv (a : ℝ) (e : Coords (N + 1)) : Coords (N + 1) →L[ℝ] Slot N :=
  (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) (Fin 2 → ℝ) +
    (spreadForm a e).smulRight (Pi.single (Fin.last N) (1 : ℝ))).prod (timeForm N 1)

/-- The derivative of the scaled first time. -/
theorem hasFDerivAt_mul_arctan (a : ℝ) (e : Coords (N + 1)) :
    HasFDerivAt (fun x : Coords (N + 1) ↦ a * Real.arctan (x.2 0)) (spreadForm a e) e := by
  have h : HasFDerivAt (fun x : Coords (N + 1) ↦ x.2 0) (timeForm N 0) e :=
    (timeForm N 0).hasFDerivAt
  refine (h.arctan.const_mul a).congr_fderiv ?_
  rw [spreadForm, smul_smul]
  simp [div_eq_mul_inv]

/-- The derivative of the slot is the stated one. -/
theorem hasFDerivAt_slot (a : ℝ) (e : Coords (N + 1)) :
    HasFDerivAt (slot a) (slotDeriv a e) e :=
  (hasFDerivAt_fst.add ((hasFDerivAt_mul_arctan a e).smul_const
    (Pi.single (Fin.last N) (1 : ℝ)))).prodMk (timeForm N 1).hasFDerivAt

/-- The linear form by which the first time changes. -/
def timeShift (H : ι → Slot N → ℝ) (a : ℝ) (w : ι → ℝ)
    (e : (Fin (N + 1) → ℝ) × (Fin 2 → ℝ)) : Coords (N + 1) →L[ℝ] ℝ :=
  ∑ i, w i • (fderiv ℝ (H i) (slot a e)).comp (slotDeriv a e)

/-- The derivative of the change at a point. -/
theorem hasFDerivAt_change {H : ι → Slot N → ℝ} (hH : ∀ i, ContDiff ℝ ∞ (H i)) (a : ℝ)
    (w : ι → ℝ) (e : (Fin (N + 1) → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt (fun x ↦ change H (x, a, w))
      (((spreadForm a e).smulRight (Pi.single (Fin.last N) (1 : ℝ))).prod
        ((timeShift H a w e).smulRight (Pi.single (0 : Fin 2) (1 : ℝ)))) e := by
  refine ((hasFDerivAt_mul_arctan a e).smul_const _).prodMk (HasFDerivAt.smul_const ?_ _)
  exact HasFDerivAt.fun_sum fun i _ ↦
    ((((hH i).differentiable (by simp)) (slot a e)).hasFDerivAt.comp e
      (hasFDerivAt_slot a e)).const_mul (w i)

variable {P : Type} [TopologicalSpace P] {H : ι → Slot N → ℝ}

/-- The move by the shears with coefficients at the parameters. -/
def move (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i)) (a : C(P, ℝ))
    (ha : ∀ p, |a p| ≤ 1) (w : C(P, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1) :
    Generic.Move 2 (N + 1) P where
  change q := change H (q.1, a q.2, w q.2)
  isSmoothAlongFibres :=
    IsSmoothAlongFibres.of_contDiff_param (contDiff_change hH) (a.continuous.prodMk w.continuous) _
  injective s x y h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have e₁ : x.2 1 = y.2 1 := by simpa [change] using congrFun h₂ 1
    have hz : slot (a s) x = slot (a s) y := Prod.ext h₁ e₁
    have e₀ : x.2 0 = y.2 0 := by simpa [change, hz] using congrFun h₂ 0
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨e₀, e₁⟩))
    have h₁' := h₁
    simp only [change, Prod.fst_add, e₀] at h₁'
    exact add_right_cancel h₁'
  injective_fibreDeriv q := by
    have hd : fibreDeriv (fun q : _ × P ↦ change H (q.1, a q.2, w q.2)) q = _ :=
      (hasFDerivAt_change hH (a q.2) (w q.2) q.1).fderiv
    refine (injective_iff_map_eq_zero
      (ContinuousLinearMap.id ℝ _ + fibreDeriv (fun q : _ × P ↦ change H (q.1, a q.2, w q.2)) q :
        _ →L[ℝ] _)).2 fun v hv ↦ ?_
    rw [hd] at hv
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    have e₁ : v.2 1 = 0 := by simpa using congrFun h₂ 1
    have hz : slotDeriv (a q.2) q.1 v = 0 := Prod.ext (by simpa [slotDeriv] using h₁) e₁
    have e₀ : v.2 0 = 0 := by simpa [timeShift, hz] using congrFun h₂ 0
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨e₀, e₁⟩))
    simpa [e₀] using h₁
  bounded := by
    choose C hC using fun i ↦ (hH i).continuous.bounded_above_of_compact_support (hHs i)
    refine ⟨Real.pi + ∑ i, C i, fun q ↦ (max_le ?_ ?_ : max _ _ ≤ _)⟩
    · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ ↦
        (norm_nonneg _).trans (hC i 0))
      rw [change, norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans ?_
      rw [abs_le]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (q.1.2 0),
        Real.arctan_lt_pi_div_two (q.1.2 0), Real.pi_pos]
    · refine le_add_of_nonneg_of_le Real.pi_pos.le ?_
      rw [change, norm_smul, Pi.norm_single, norm_one, mul_one]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ i)).trans (hC i _)

/-- The times after the move. -/
theorem time_apply (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i))
    (a : C(P, ℝ)) (ha : ∀ p, |a p| ≤ 1) (w : C(P, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (p : Ambient 2 × P) :
    ((move hH hHs a ha w hw).apply p).1.2 =
      p.1.2 + (∑ i, w p.2 i * H i (slot (a p.2) (projLinear 2 (N + 1) p.1))) • Pi.single 0 1 :=
  (move hH hHs a ha w hw).time_apply p

section Family

variable {m : ℕ} {k : Fin 2 → ℕ} {l b : SimplexCategory}

/-- Over a set of parameters a function moves the points that it sees inside a set of times. -/
def IsWindow (σ : BordismFamily 2 m k b.len) (K : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len))
    (O : Set (TopologicalSimplex b.len)) (h : Slot N → ℝ) : Prop :=
  ∀ q ∈ σ.total, q.2 ∈ O → slot 1 (projLinear 2 (N + 1) q.1) ∈ tsupport h →
    ∀ θ ∈ Icc (0 : ℝ) 1,
      (q.1.2 + (θ * h (slot 1 (projLinear 2 (N + 1) q.1))) • Pi.single 0 1, q.2) ∈ K

/-- A combination with weights of sum at most one lies between zero and one of the terms. -/
theorem exists_mul_eq_sum {w h : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hne : ∑ i, w i * h i ≠ 0) :
    ∃ i, w i ≠ 0 ∧ h i ≠ 0 ∧ ∃ θ ∈ Icc (0 : ℝ) 1, θ * h i = ∑ j, w j * h j := by
  have key : ∀ g : ι → ℝ, 0 < ∑ j, w j * g j → ∃ i, w i ≠ 0 ∧ ∑ j, w j * g j ≤ g i := by
    intro g hg
    by_contra! hcon
    have hle : ∀ j, w j * g j ≤ w j * ∑ j, w j * g j := fun j ↦ by
      rcases eq_or_ne (w j) 0 with hj | hj
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left (hcon j hj).le (hw j)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg.ne'
    have hlt := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j, Finset.mem_univ _,
      mul_lt_mul_of_pos_left (hcon j (left_ne_zero_of_mul hj))
        ((hw j).lt_of_ne (left_ne_zero_of_mul hj).symm)⟩
    rw [← Finset.sum_mul] at hlt
    linarith [mul_le_of_le_one_left hg.le hsum]
  rcases lt_or_gt_of_ne hne with hn | hp
  · obtain ⟨i, hi, hle⟩ := key (fun j ↦ -h j) (by simpa using hn)
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hle
    have hh : h i < 0 := hle.trans_lt hn
    exact ⟨i, hi, hh.ne, _, ⟨div_nonneg_of_nonpos hn.le hh.le, (div_le_one_of_neg hh).2 hle⟩,
      div_mul_cancel₀ _ hh.ne⟩
  · obtain ⟨i, hi, hle⟩ := key h hp
    have hh : 0 < h i := hp.trans_le hle
    exact ⟨i, hi, hh.ne', _, ⟨div_nonneg hp.le hh.le, (div_le_one hh).2 hle⟩,
      div_mul_cancel₀ _ hh.ne'⟩

/-- **Windows give fitting moves.** Along a map of parameters the shears fit a family when each
function with nonzero weight is a window there, with the first time fully spread, and the weights
have sum at most one. -/
theorem fits {σ : BordismFamily 2 m k b.len} (hN : Generic.IsChartBound σ (N + 1))
    {K : Set ((Fin 2 → ℝ) × TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKbox : K ⊆ σ.intervals.box)
    (hKfree : ∀ z ∈ K, ∀ i j,
      z.1 i ∉ Icc ((σ.intervals i).lo j z.2) ((σ.intervals i).hi j z.2))
    {O : ι → Set (TopologicalSimplex b.len)} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hHs : ∀ i, HasCompactSupport (H i)) (hwin : ∀ i, IsWindow σ K (O i) (H i))
    (u : C(TopologicalSimplex l.len, TopologicalSimplex b.len))
    (a : C(TopologicalSimplex l.len, ℝ)) (ha : ∀ p, |a p| ≤ 1)
    (w : C(TopologicalSimplex l.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (hw0 : ∀ p i, 0 ≤ w p i) (hsum : ∀ p, ∑ i, w p i ≤ 1)
    (hsupp : ∀ p i, w p i ≠ 0 → a p = 1 ∧ u p ∈ O i) :
    (move hH hHs a ha w hw).Fits (DimensionOne.pullFamily u σ) := by
  have hdisp : ∀ q ∈ (DimensionOne.pullFamily u σ).total,
      ∑ i, w q.2 i * H i (slot (a q.2) (projLinear 2 (N + 1) q.1)) ≠ 0 →
      (q.1.2, u q.2) ∈ K ∧ (((move hH hHs a ha w hw).apply q).1.2, u q.2) ∈ K := by
    intro q hq hne
    obtain ⟨i, hi, hHi, θ, hθ, he⟩ := exists_mul_eq_sum (hw0 q.2) (hsum q.2) hne
    obtain ⟨ha1, hO⟩ := hsupp _ _ hi
    rw [time_apply, ← he, ha1]
    rw [ha1] at hHi
    have hmem := hwin i (q.1, u q.2) (DimensionOne.pullPoint u σ ⟨q, hq⟩).2 hO
      (subset_tsupport _ hHi)
    exact ⟨by simpa using hmem 0 ⟨le_rfl, zero_le_one⟩, hmem θ hθ⟩
  refine ⟨⟨((Prod.fst '' K) ×ˢ univ) ∩ Prod.map id u ⁻¹' K,
    ((hK.image continuous_fst).prod isCompact_univ).inter_right
      (hK.isClosed.preimage (continuous_id.prodMap u.continuous)),
    fun z hz i ↦ hKbox hz.2 i, fun q hq ↦ ?_⟩, fun β q hq i j hj ↦ ?_, hN.pull u⟩
  · by_cases hne : ∑ i, w q.2 i * H i (slot (a q.2) (projLinear 2 (N + 1) q.1)) = 0
    · exact Or.inl (by simp [move, change, hne])
    · obtain ⟨h₁, h₂⟩ := hdisp q hq hne
      rw [Generic.Move.time_apply] at h₂
      exact Or.inr ⟨⟨⟨⟨_, h₁, rfl⟩, trivial⟩, h₁⟩, ⟨⟨⟨_, h₂, rfl⟩, trivial⟩, h₂⟩⟩
  · have hq' : q ∈ (DimensionOne.pullFamily u σ).total := mem_iUnion.2 ⟨β, hq⟩
    -- a moved time in an interval is an old one, away from all windows
    have hzero : ∑ i, w q.2 i * H i (slot (a q.2) (projLinear 2 (N + 1) q.1)) = 0 := by
      by_contra hne
      exact hKfree _ (hdisp q hq' hne).2 i j hj
    rw [time_apply, hzero, zero_smul, add_zero] at hj
    have hflat : timeShift H (a q.2) (w q.2) (projLinear 2 (N + 1) q.1) = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rcases eq_or_ne (w q.2 i') 0 with h | h
      · rw [h, zero_smul]
      · obtain ⟨ha1, hO⟩ := hsupp _ _ h
        have hns : slot (a q.2) (projLinear 2 (N + 1) q.1) ∉ tsupport (H i') := by
          rw [ha1]
          intro hmem
          refine hKfree _ (hwin i' (q.1, u q.2) (DimensionOne.pullPoint u σ ⟨q, hq'⟩).2 hO hmem 0
            ⟨le_rfl, zero_le_one⟩) i j ?_
          simp only [zero_mul, zero_smul, add_zero]
          exact hj
        rw [fderiv_of_notMem_tsupport ℝ hns, ContinuousLinearMap.zero_comp, smul_zero]
    have hd : fibreDeriv (move hH hHs a ha w hw).change (projLinear 2 (N + 1) q.1, q.2) = _ :=
      (hasFDerivAt_change hH (a q.2) (w q.2) (projLinear 2 (N + 1) q.1)).fderiv
    intro v
    obtain ⟨e, he, hev⟩ := ((DimensionOne.pullFamily u σ).isBordismFamily β).submersive q hq i j
      hj v
    refine ⟨_, Submodule.mem_map_of_mem he, fun j' hj' ↦ ?_⟩
    rw [← hev j' hj']
    simp [Generic.Move.tangentMap, hd, hflat, inclLinear]

/-- The change of the slope at a point with a frame. -/
def slopeShift (H : ι → Slot N → ℝ) (a : ℝ) (w : ι → ℝ) (e : Ambient 2)
    (v : Fin 2 → Ambient 2) : ℝ × ℝ →L[ℝ] ℝ :=
  ((timeShift H a w (projLinear 2 (N + 1) e)).comp (projLinear 2 (N + 1))).comp (Framed.frameMap v)

/-- The slot of a point of the moved member. -/
def readSlot (e : Ambient 2) : Slot N :=
  ((projLinear 2 (N + 1) e).1, e.2 1)

/-- The first time of the point under a point of the moved member. -/
def oldTime (H : ι → Slot N → ℝ) (w : ι → ℝ) (e : Ambient 2) : ℝ :=
  e.2 0 - ∑ i, w i * H i (readSlot e)

/-- The point under a point of the moved member. -/
def backPoint (H : ι → Slot N → ℝ) (a : ℝ) (w : ι → ℝ) (e : Ambient 2) : Ambient 2 :=
  (fun j ↦ e.1 j - if j = N then a * Real.arctan (oldTime H w e) else 0, ![oldTime H w e, e.2 1])

/-- A point and the one under it have the same slot. -/
theorem slot_backPoint (a : ℝ) (w : ι → ℝ) (e : Ambient 2) :
    slot a (projLinear 2 (N + 1) (backPoint H a w e)) = readSlot e := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : (j : ℕ) = N
  · obtain rfl : j = Fin.last N := Fin.ext hj
    simp [slot, projLinear, backPoint, readSlot]
  · simp [slot, projLinear, backPoint, readSlot, hj, Pi.single_eq_of_ne
      (fun e : j = Fin.last N ↦ hj (congrArg Fin.val e))]

section Moved

variable (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i))
  (a : C(TopologicalSimplex b.len, ℝ)) (ha : ∀ p, |a p| ≤ 1)
  (w : C(TopologicalSimplex b.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
  {x : StructuredFamily (fieldStructure labelType) m k b}

/-- The move carries the point under a point to it. -/
theorem apply_backPoint (e : Ambient 2) (s : TopologicalSimplex b.len) :
    (move hH hHs a ha w hw).apply (backPoint H (a s) (w s) e, s) = (e, s) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) rfl
  · simp only [Generic.Move.apply, move, change, inclLinear, backPoint, Prod.fst_add,
      Pi.add_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
    by_cases hj : j = N
    · subst hj
      simp [projLinear, Fin.last]
    · by_cases hlt : j < N + 1
      · simp [hlt, hj, Pi.single_eq_of_ne
          (fun e : (⟨j, hlt⟩ : Fin (N + 1)) = Fin.last N ↦ hj (congrArg Fin.val e))]
      · simp [hlt, hj]
  · rw [time_apply]
    simp only [slot_backPoint]
    simp [backPoint, oldTime]
  · rw [time_apply]
    simp [backPoint]

variable (h : (move hH hHs a ha w hw).Fits x.family)
  (p : (Generic.Move.moveField x h).family.total)

/-- The parameter of the point under a point. -/
theorem oldPoint_snd : (h.oldPoint p).1.2 = p.1.2 :=
  (congrArg Prod.snd ((move hH hHs a ha w hw).homeo.apply_symm_apply p.1) :)

/-- The point under a point of the moved member is the stated one. -/
theorem backPoint_eq_oldPoint :
    backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) p.1.1 = (h.oldPoint p).1.1 := by
  let F := move hH hHs a ha w hw
  have hs := oldPoint_snd hH hHs a ha w hw h p
  have e : F.homeo (backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) p.1.1,
      (h.oldPoint p).1.2) = p.1 :=
    (apply_backPoint hH hHs a ha w hw p.1.1 _).trans (Prod.ext rfl hs)
  exact (congrArg Prod.fst (F.homeo.symm_apply_eq.2 e.symm)).symm

/-- The frame of the moved member, from the frame under it. -/
theorem tangentMap_frameMap (v : ℝ × ℝ) :
    (move hH hHs a ha w hw).tangentMap (h.oldPoint p).1
        (Framed.frameMap (value x (h.oldPoint p)).1 v) =
      Framed.frameMap (value x (h.oldPoint p)).1 v + inclLinear 2 (N + 1)
        (spreadForm (a (h.oldPoint p).1.2) (projLinear 2 (N + 1) (h.oldPoint p).1.1)
            (projLinear 2 (N + 1) (Framed.frameMap (value x (h.oldPoint p)).1 v)) •
              Pi.single (Fin.last N) (1 : ℝ),
          timeShift H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2)
            (projLinear 2 (N + 1) (h.oldPoint p).1.1)
            (projLinear 2 (N + 1) (Framed.frameMap (value x (h.oldPoint p)).1 v)) •
              Pi.single (0 : Fin 2) (1 : ℝ)) := by
  have hdF : fibreDeriv (move hH hHs a ha w hw).change
      (projLinear 2 (N + 1) (h.oldPoint p).1.1, (h.oldPoint p).1.2) = _ :=
    (hasFDerivAt_change hH (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2)
      (projLinear 2 (N + 1) (h.oldPoint p).1.1)).fderiv
  rw [Generic.Move.tangentMap, hdF]
  rfl

variable {c : ℝ × ℝ → Ambient 2}
  (hc : IsFrameChart (fibre (Generic.Move.moveField x h).family.total p.1.2) p.1.1
    (value (Generic.Move.moveField x h) p).1 c)

include hc

/-- The derivatives of a frame chart of the moved member. -/
theorem hasFDerivAt_chart :
    (∀ j, HasFDerivAt (fun ξ ↦ (c ξ).1 j)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ _ (Fin 2 → ℝ))).comp
          (((move hH hHs a ha w hw).tangentMap (h.oldPoint p).1).comp
            (Framed.frameMap (value x (h.oldPoint p)).1))) 0) ∧
      HasFDerivAt (fun ξ ↦ (c ξ).2) ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 2 → ℝ)).comp
        (((move hH hHs a ha w hw).tangentMap (h.oldPoint p).1).comp
          (Framed.frameMap (value x (h.oldPoint p)).1))) 0 := by
  have hv : ∀ i, (value (Generic.Move.moveField x h) p).1 i =
      (move hH hHs a ha w hw).tangentMap (h.oldPoint p).1 ((value x (h.oldPoint p)).1 i) :=
    fun i ↦ rfl
  refine ⟨fun j ↦ ?_, ?_⟩
  · refine ((hc.contDiffAt_fst j).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hc.fderiv_fst, hv, hv]
    simp [Framed.frameMap, map_smul]
  · refine (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hc.fderiv_snd, hv, hv]
    simp [Framed.frameMap, map_smul]

/-- Along a chart of the moved member the old first time is smooth, with differential the first
time of the frame under it. -/
theorem hasFDerivAt_oldTime :
    ContDiffAt ℝ ∞ (fun ξ ↦ oldTime H (w (h.oldPoint p).1.2) (c ξ)) 0 ∧
      HasFDerivAt (fun ξ ↦ oldTime H (w (h.oldPoint p).1.2) (c ξ))
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 2 → ℝ))).comp
            (Framed.frameMap (value x (h.oldPoint p)).1)) 0 := by
  obtain ⟨hd₁, hd₂⟩ := hasFDerivAt_chart hH hHs a ha w hw h p hc
  have hν := tangentMap_frameMap hH hHs a ha w hw h p
  set s := (h.oldPoint p).1.2
  set y := (h.oldPoint p).1.1
  set ν := Framed.frameMap (value x (h.oldPoint p)).1
  have hdz : HasFDerivAt (fun ξ ↦ (readSlot (c ξ) : Slot N))
      ((slotDeriv (a s) (projLinear 2 (N + 1) y)).comp ((projLinear 2 (N + 1)).comp ν)) 0 := by
    refine ((hasFDerivAt_pi.2 fun j : Fin (N + 1) ↦ hd₁ j).prodMk
      (hasFDerivAt_pi'.1 hd₂ 1)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    refine Prod.ext (funext fun j ↦ ?_) ?_ <;>
      simp [hν, inclLinear, projLinear, slotDeriv, Fin.is_le]
  have hcs : ContDiffAt ℝ ∞ (fun ξ ↦ (readSlot (c ξ) : Slot N)) 0 :=
    (contDiffAt_pi.2 fun j : Fin (N + 1) ↦ hc.contDiffAt_fst j).prodMk
      (contDiffAt_pi.1 hc.contDiffAt_snd 1)
  refine ⟨(contDiffAt_pi.1 hc.contDiffAt_snd 0).sub (ContDiffAt.sum fun i _ ↦
    contDiffAt_const.mul ((hH i).contDiffAt.comp 0 hcs)), ?_⟩
  have hsum : HasFDerivAt (fun ξ ↦ ∑ i, w s i * H i (readSlot (c ξ)))
      (∑ i, w s i • (fderiv ℝ (H i) (readSlot (c 0))).comp
        ((slotDeriv (a s) (projLinear 2 (N + 1) y)).comp ((projLinear 2 (N + 1)).comp ν))) 0 :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((((hH i).differentiable (by simp)) (readSlot (c 0))).hasFDerivAt.comp 0 hdz).const_mul
        (w s i)
  refine ((hasFDerivAt_pi'.1 hd₂ 0).sub hsum).congr_fderiv ?_
  rw [hc.apply_zero, ← slot_backPoint (a s) (w s), backPoint_eq_oldPoint]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [hν, inclLinear, timeShift, y]

/-- The points under a chart of the moved member form a frame chart. -/
theorem isFrameChart_backPoint :
    IsFrameChart (fibre x.family.total (h.oldPoint p).1.2) (h.oldPoint p).1.1
      (value x (h.oldPoint p)).1
      fun ξ ↦ backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) (c ξ) := by
  obtain ⟨hd₁, hd₂⟩ := hasFDerivAt_chart hH hHs a ha w hw h p hc
  obtain ⟨hTs, hdT⟩ := hasFDerivAt_oldTime hH hHs a ha w hw h p hc
  have hν := tangentMap_frameMap hH hHs a ha w hw h p
  have hq := backPoint_eq_oldPoint hH hHs a ha w hw h p
  have hs := oldPoint_snd hH hHs a ha w hw h p
  set s := (h.oldPoint p).1.2
  set y := (h.oldPoint p).1.1
  have hdA := hdT.arctan.const_mul (a s)
  have e₀ : oldTime H (w s) (c 0) = y.2 0 := by
    rw [hc.apply_zero, ← hq]
    simp [backPoint]
  refine {
    apply_zero := (congrArg (backPoint H (a s) (w s)) hc.apply_zero).trans hq
    eventually_mem := ?_
    contDiffAt_fst := fun j ↦ ?_
    contDiffAt_snd := contDiffAt_pi.2 (Fin.forall_fin_two.2
      ⟨hTs, contDiffAt_pi.1 hc.contDiffAt_snd 1⟩)
    fderiv_fst := fun j v ↦ ?_
    fderiv_snd := fun v ↦ ?_ }
  · refine hc.eventually_mem.mono fun ξ hξ ↦ ?_
    have e := (move hH hHs a ha w hw).homeo.symm_apply_eq.2
      ((Prod.ext rfl hs.symm : ((c ξ, p.1.2) : Point 2 b.len) = (c ξ, s)).trans
        (apply_backPoint hH hHs a ha w hw (c ξ) s).symm)
    have := (h.mem_total_moveFamily (c ξ, p.1.2)).1 hξ
    rwa [e] at this
  · by_cases hj : j = N
    · simpa [backPoint, hj] using (hc.contDiffAt_fst N).sub
        (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp 0 hTs))
    · simpa [backPoint, hj] using hc.contDiffAt_fst j
  · by_cases hj : j = N
    · subst hj
      simp only [backPoint, if_true]
      rw [((hd₁ j).fun_sub hdA).fderiv, e₀]
      simp [hν, inclLinear, projLinear, timeShift, Fin.last]
      simp [Framed.frameMap]
      ring
    · simp only [backPoint, hj, if_false, sub_zero]
      rw [(hd₁ j).fderiv]
      by_cases hlt : j < N + 1
      · simp [hν, inclLinear, Nat.lt_succ_iff.1 hlt, Pi.single_eq_of_ne
          (fun e : (⟨j, hlt⟩ : Fin (N + 1)) = Fin.last N ↦ hj (congrArg Fin.val e))]
        simp [Framed.frameMap]
      · simp [hν, inclLinear, mt Nat.lt_succ_iff.2 hlt]
        simp [Framed.frameMap]
  · have hd2 : HasFDerivAt (fun ξ ↦ (backPoint H (a s) (w s) (c ξ)).2)
        ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin 2 → ℝ)).comp
          (Framed.frameMap (value x (h.oldPoint p)).1)) 0 := by
      refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨hdT, ?_⟩)
      refine (hasFDerivAt_pi'.1 hd₂ 1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [hν, inclLinear]
    rw [hd2.fderiv]
    simp [Framed.frameMap]

end Moved

/-- **The data at the critical points of a moved member.** A frame chart at a critical point of a
moved family comes from one at the point under it, with the same Hessian, cubic term and label,
and the slope less the shift. -/
theorem exists_isFrameChart_of_moveField (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hHs : ∀ i, HasCompactSupport (H i)) (a : C(TopologicalSimplex b.len, ℝ))
    (ha : ∀ p, |a p| ≤ 1) (w : C(TopologicalSimplex b.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (x : StructuredFamily (fieldStructure labelType) m k b)
    (h : (move hH hHs a ha w hw).Fits x.family)
    (p : (Generic.Move.moveField x h).family.total) {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre (Generic.Move.moveField x h).family.total p.1.2) p.1.1
      (value (Generic.Move.moveField x h) p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    ∃ (q : x.family.total) (d : ℝ × ℝ → Ambient 2), q.1.2 = p.1.2 ∧
      IsFrameChart (fibre x.family.total q.1.2) q.1.1 (value x q).1 d ∧
      fderiv ℝ (fun ξ ↦ (d ξ).2 1) 0 = 0 ∧
      criticalData c (value (Generic.Move.moveField x h) p).2 =
        { criticalData d (value x q).2 with
          slope := fun v ↦ (criticalData d (value x q).2).slope v +
            slopeShift H (a q.1.2) (w q.1.2) q.1.1 (value x q).1 v } := by
  refine ⟨h.oldPoint p, _, oldPoint_snd hH hHs a ha w hw h p,
    isFrameChart_backPoint hH hHs a ha w hw h p hc, hcrit, ?_⟩
  have hl : (value (Generic.Move.moveField x h) p).2 = (value x (h.oldPoint p)).2 := rfl
  simp only [criticalData, hl, CriticalData.mk.injEq, and_true]
  refine ⟨rfl, rfl, funext fun v ↦ ?_⟩
  rw [(hasFDerivAt_pi'.1 (hasFDerivAt_chart hH hHs a ha w hw h p hc).2 0).fderiv]
  refine Eq.trans ?_ (congrArg (· + slopeShift H _ _ _ _ v) (DFunLike.congr_fun
    (hasFDerivAt_oldTime hH hHs a ha w hw h p hc).2.fderiv v).symm)
  simp [tangentMap_frameMap hH hHs a ha w hw h p, inclLinear, slopeShift]

end Family

end CobordismLow.DimensionTwo.Shear
