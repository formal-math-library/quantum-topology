import Canon.CobordismLow.DimensionOne.Proofs.Open.CutRadius
import Mathlib.Topology.UnitInterval
import Canon.CobordismLow.DimensionOne.Proofs.Setting

/-!
# Straightening arcs onto standard ones

Arcs are straightened in two steps: the coordinates of `ℝ^∞` are shifted to odd ones, then the
position moves linearly to the pair of the number of the arc and the parameter, in even
coordinates, while times and centres move linearly to those over a base parameter.  When times and
centres are on the same sides as over the base parameter this keeps arcs transversal to the
centres.

## Main definitions

* `CobordismLow.DimensionOne.Arcs.straighten`: arcs over the parameters and the interval.
* `CobordismLow.DimensionOne.Arcs.IsLike`: arcs on the same sides of the centres as over a base
  parameter.
-/

open Set Filter Topology Canon.Bordism
open scoped ContDiff unitInterval

namespace CobordismLow.DimensionOne

/-- The coordinates of `ℝ^N` kept among twice as many and three. -/
noncomputable def keepCoords (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin (2 * N + 3) → ℝ) :=
  ContinuousLinearMap.pi fun n ↦
    if h : (n : ℕ) < N then ContinuousLinearMap.proj ⟨n, h⟩ else 0

/-- The coordinates of `ℝ^N` moved to odd ones. -/
noncomputable def oddCoords (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin (2 * N + 3) → ℝ) :=
  ContinuousLinearMap.pi fun n ↦
    if h : (n : ℕ) % 2 = 1 ∧ (n : ℕ) / 2 < N then ContinuousLinearMap.proj ⟨n / 2, h.2⟩ else 0

/-- The coordinates part of the way to the odd ones. -/
noncomputable def shiftCoords (N : ℕ) (a : ℝ) (x : Fin N → ℝ) : Fin (2 * N + 3) → ℝ :=
  (1 - a) • keepCoords N x + a • oddCoords N x

/-- The position of a point of a standard arc: its parameter and number in even coordinates. -/
def standardPosition (N i : ℕ) (u : ℝ) : Fin (2 * N + 3) → ℝ :=
  Pi.single (0 : Fin (2 * N + 3)) u + Pi.single ⟨2, by omega⟩ (i : ℝ)

variable {N : ℕ}

/-- The coordinates on the way to the odd ones determine the original ones. -/
theorem shiftCoords_injective (N : ℕ) (a : ℝ) : Function.Injective (shiftCoords N a) := by
  intro x y h
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  rcases eq_or_ne a 0 with rfl | ha
  · have := congrFun h ⟨j, by omega⟩
    simp [shiftCoords, keepCoords] at this
    exact hj this
  · -- the highest coordinate where they differ
    obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j ↦ x j ≠ y j).exists_max_image
        (fun j ↦ (j : ℕ))
      ⟨j, by simpa using hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
    have := congrFun h ⟨2 * (j : ℕ) + 1, by omega⟩
    have e : (2 * (j : ℕ) + 1) / 2 = j := by omega
    have hd : ∀ z : Fin N → ℝ, oddCoords N z ⟨2 * (j : ℕ) + 1, by omega⟩ = z j := fun z ↦ by
      simp [oddCoords, e]
    simp only [shiftCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, keepCoords,
      ContinuousLinearMap.coe_pi'] at this
    by_cases hlt : 2 * (j : ℕ) + 1 < N
    · rw [dif_pos hlt] at this
      have hsame : x ⟨_, hlt⟩ = y ⟨_, hlt⟩ := by
        by_contra hd
        have := hmax _ hd
        simp at this
        omega
      simp only [ContinuousLinearMap.proj_apply, hsame, add_right_inj] at this
      exact hj (mul_left_cancel₀ ha this)
    · rw [dif_neg hlt] at this
      simp at this
      exact hj (this.resolve_right ha)

/-- Moved fully, the coordinates avoid the first and the third. -/
theorem shiftCoords_one (x : Fin N → ℝ) :
    shiftCoords N 1 x 0 = 0 ∧ shiftCoords N 1 x ⟨2, by omega⟩ = 0 := by
  constructor <;> simp [shiftCoords, oddCoords]

/-- The two coordinates of a standard position. -/
theorem standardPosition_apply (i : ℕ) (u : ℝ) :
    standardPosition N i u 0 = u ∧ standardPosition N i u ⟨2, by omega⟩ = (i : ℝ) := by
  constructor <;> simp [standardPosition, Fin.ext_iff]

/-- The extension by zero of the unmoved coordinates is that of the original ones. -/
theorem inclLinear_shiftCoords_zero (x : Fin N → ℝ) (t : Fin 1 → ℝ) :
    inclLinear 1 (2 * N + 3) (shiftCoords N 0 x, t) = inclLinear 1 N (x, t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases h : j < N
  · simp [inclLinear, shiftCoords, keepCoords, h, show j < 2 * N + 3 by omega]
  · by_cases h' : j < 2 * N + 3
    · simp [inclLinear, shiftCoords, keepCoords, h, h']
    · simp [inclLinear, h, h']

/-- The amount of the shift at a stage of straightening. -/
noncomputable def shiftStage (w : I) : ℝ := min (2 * (w : ℝ)) 1

/-- The amount of the linear motion at a stage of straightening. -/
noncomputable def moveStage (w : I) : ℝ := max (2 * (w : ℝ) - 1) 0

/-- The linear motion is between none and all. -/
theorem moveStage_mem (w : I) : moveStage w ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right _ _, max_le (by linarith [w.2.2]) zero_le_one⟩

/-- The linear motion begins after the shift ends. -/
theorem shiftStage_eq_one {w : I} (h : 0 < moveStage w) : shiftStage w = 1 := by
  refine min_eq_right ?_
  rcases lt_max_iff.1 h with h | h <;> linarith

/-- The stages at the two ends. -/
theorem stage_zero_one : shiftStage 0 = 0 ∧ moveStage 0 = 0 ∧ moveStage 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [shiftStage, moveStage]

/-- A convex combination of two numbers of one sign. -/
theorem combination_cases {x y b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hlt : x < 0 ↔ y < 0)
    (heq : x = 0 ↔ y = 0) :
    ((1 - b) * x + b * y < 0 ↔ x < 0) ∧ ((1 - b) * x + b * y = 0 ↔ x = 0) := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h' := hlt.1 h
    have : (1 - b) * x + b * y < 0 := by
      rcases hb.2.lt_or_eq with hb' | hb'
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hb') h,
            mul_nonpos_of_nonneg_of_nonpos hb.1 h'.le]
      · subst hb'; linarith
    exact ⟨iff_of_true this h, iff_of_false this.ne h.ne⟩
  · simp [h, heq.1 h]
  · have h' : 0 < y := lt_of_le_of_ne (not_lt.1 fun h' ↦ (hlt.2 h').not_gt h)
      fun h' ↦ h.ne' (heq.2 h'.symm)
    have : 0 < (1 - b) * x + b * y := by
      rcases hb.2.lt_or_eq with hb' | hb'
      · nlinarith [mul_pos (sub_pos.2 hb') h, mul_nonneg hb.1 h'.le]
      · subst hb'; linarith
    exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_false this.ne' h.ne'⟩

namespace IntervalData

variable {P : Type*} [TopologicalSpace P] {k : ℕ}

/-- The centres and the radius moving linearly to those over a base parameter. -/
noncomputable def straighten (D : IntervalData P k) (s₀ : P) : IntervalData (P × I) k where
  centre j := ⟨fun q ↦ (1 - moveStage q.2) * D.centre j q.1 + moveStage q.2 * D.centre j s₀,
    by unfold moveStage; fun_prop⟩
  radius := ⟨fun q ↦ (1 - moveStage q.2) * D.radius q.1 + moveStage q.2 * D.radius s₀,
    by unfold moveStage; fun_prop⟩
  monotone_centre q j j' h := by
    obtain ⟨h₀, h₁⟩ := moveStage_mem q.2
    exact add_le_add (mul_le_mul_of_nonneg_left (D.monotone_centre q.1 h) (sub_nonneg.2 h₁))
      (mul_le_mul_of_nonneg_left (D.monotone_centre s₀ h) h₀)
  radius_pos q := convex_Ioi (0 : ℝ) (D.radius_pos q.1) (D.radius_pos s₀)
    (sub_nonneg.2 (moveStage_mem q.2).2) (moveStage_mem q.2).1 (sub_add_cancel 1 _)

/-- A moving centre. -/
theorem straighten_centre (D : IntervalData P k) (s₀ : P) (j : Fin (k + 1)) (q : P × I) :
    (D.straighten s₀).centre j q =
      (1 - moveStage q.2) * D.centre j q.1 + moveStage q.2 * D.centre j s₀ :=
  rfl

end IntervalData

namespace Arcs

variable {P : Type*} [TopologicalSpace P] {m k : ℕ} (A : Arcs P m)

/-- The arcs straightened onto standard ones, their times onto those over a base parameter. -/
noncomputable def straighten (s₀ : P) : Arcs (P × I) m where
  num := A.num
  coords := 2 * A.coords + 3
  label := A.label
  stop := A.stop
  curve i q := ((1 - moveStage q.2.2) •
      shiftCoords A.coords (shiftStage q.2.2) (A.curve i (q.1, q.2.1)).1 +
        moveStage q.2.2 • standardPosition A.coords i q.1,
    fun _ ↦ (1 - moveStage q.2.2) * A.time i (q.1, q.2.1) + moveStage q.2.2 * A.time i (q.1, s₀))
  smooth i := by
    have h₁ : IsSmoothAlongFibres (fun q : ℝ × P × I ↦ A.curve i (q.1, q.2.1)) univ :=
      ((A.smooth i).pullback continuous_fst).mono fun _ _ ↦ mem_univ _
    have h₂ : IsSmoothAlongFibres (fun q : ℝ × P × I ↦ A.curve i (q.1, s₀)) univ :=
      IsSmoothAlongFibres.of_contDiff (g := fun u ↦ A.curve i (u, s₀))
        (contDiff_iff_contDiffAt.2 fun u ↦ (A.smooth i).1 (u, s₀) trivial)
    have h₃ : IsSmoothAlongFibres
        (fun q : ℝ × P × I ↦ (q.1, shiftStage q.2.2, moveStage q.2.2)) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ × ℝ ↦ x) contDiff_id
        (φ := fun p : P × I ↦ (shiftStage p.2, moveStage p.2))
        (by unfold shiftStage moveStage; fun_prop) _
    refine IsSmoothAlongFibres.comp_contDiff (f := fun q : ℝ × P × I ↦
        (A.curve i (q.1, q.2.1), A.curve i (q.1, s₀), q.1, shiftStage q.2.2, moveStage q.2.2))
      (g := fun x : ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) ×
          ((Fin A.coords → ℝ) × (Fin 1 → ℝ)) × ℝ × ℝ × ℝ ↦
              ((1 - x.2.2.2.2) • shiftCoords A.coords x.2.2.2.1 x.1.1 +
        x.2.2.2.2 • standardPosition A.coords i x.2.2.1,
          fun _ : Fin 1 ↦ (1 - x.2.2.2.2) * x.1.2 0 + x.2.2.2.2 * x.2.1.2 0))
      ?_ (h₁.prodMk (h₂.prodMk h₃)) isOpen_univ
    have hs : ContDiff ℝ ∞ (standardPosition A.coords i) := by
      refine contDiff_pi.2 fun n ↦ ?_
      by_cases h : n = 0
      · subst h; simp [standardPosition, Fin.ext_iff]; exact contDiff_id
      · simp [standardPosition, h, contDiff_const]
    unfold shiftCoords
    fun_prop
  speed i := ⟨fun q ↦ (1 - moveStage q.2.2) * A.speed i (q.1, q.2.1) + moveStage q.2.2,
    by unfold moveStage; fun_prop⟩
  speed_pos i q := by
    obtain ⟨h₀, h₁⟩ := moveStage_mem q.2.2
    have := A.speed_pos i (q.1, q.2.1)
    change 0 < (1 - moveStage q.2.2) * A.speed i (q.1, q.2.1) + moveStage q.2.2
    rcases h₁.lt_or_eq with h | h
    · nlinarith
    · rw [h]; norm_num

variable (s₀ : P)

/-- The time of a straightened arc. -/
theorem time_straighten (i : Fin A.num) (u : ℝ) (s : P) (w : I) :
    (A.straighten s₀).time i (u, s, w) =
      (1 - moveStage w) * A.time i (u, s) + moveStage w * A.time i (u, s₀) :=
  rfl

/-- The velocity of a straightened arc. -/
theorem velocity_straighten (i : Fin A.num) (u : ℝ) (s : P) (w : I) :
    (A.straighten s₀).velocity i (u, s, w) = ((1 - moveStage w) •
        shiftCoords A.coords (shiftStage w) (A.velocity i (u, s)).1 +
          moveStage w • Pi.single (0 : Fin (2 * A.coords + 3)) (1 : ℝ),
      fun _ ↦ (1 - moveStage w) * (A.velocity i (u, s)).2 0 +
        moveStage w * (A.velocity i (u, s₀)).2 0) := by
  refine ((A.straighten s₀).hasDerivAt_curve i u (s, w)).unique ?_
  have hc := A.hasDerivAt_curve i u s
  have hc₀ := A.hasDerivAt_curve i u s₀
  have hT : HasDerivAt (fun x ↦ shiftCoords A.coords (shiftStage w) (A.curve i (x, s)).1)
      (shiftCoords A.coords (shiftStage w) (A.velocity i (u, s)).1) u := by
    unfold shiftCoords
    exact (((keepCoords A.coords).hasFDerivAt.comp_hasDerivAt u hc.fst).const_smul
      (1 - shiftStage w)).add
      (((oddCoords A.coords).hasFDerivAt.comp_hasDerivAt u hc.fst).const_smul (shiftStage w))
  have hS : HasDerivAt (standardPosition A.coords i)
      (Pi.single (0 : Fin (2 * A.coords + 3)) (1 : ℝ)) u := by
    refine hasDerivAt_pi.2 fun n ↦ ?_
    by_cases h : n = 0
    · subst h; simpa [standardPosition, Fin.ext_iff] using hasDerivAt_id' u
    · simpa [standardPosition, h] using hasDerivAt_const u (Pi.single (M := fun _ ↦ ℝ)
        (⟨2, by omega⟩ : Fin (2 * A.coords + 3)) ((i : ℕ) : ℝ) n)
  have hP : HasDerivAt (fun x (_ : Fin 1) ↦ (1 - moveStage w) * A.time i (x, s) +
        moveStage w * A.time i (x, s₀))
      (fun _ ↦ (1 - moveStage w) * (A.velocity i (u, s)).2 0 +
        moveStage w * (A.velocity i (u, s₀)).2 0) u :=
    hasDerivAt_pi.2 fun _ ↦ ((hasDerivAt_pi.1 hc.snd 0).const_mul (1 - moveStage w)).add
      ((hasDerivAt_pi.1 hc₀.snd 0).const_mul (moveStage w))
  exact ((hT.const_smul (1 - moveStage w)).add (hS.const_smul (moveStage w))).prodMk hP

/-- The arcs and the centres are on the same sides as over the base parameter, and cross in the
same directions. -/
def IsLike (c : Fin (k + 1) → C(P, ℝ)) : Prop :=
  ∀ ⦃i u⦄, u ∈ Icc 0 (A.stop i) → ∀ s j,
    (A.time i (u, s) < c j s ↔ A.time i (u, s₀) < c j s₀) ∧
      (A.time i (u, s) = c j s ↔ A.time i (u, s₀) = c j s₀) ∧
      (A.time i (u, s) = c j s → 0 < (A.velocity i (u, s)).2 0 * (A.velocity i (u, s₀)).2 0)

variable {A s₀} {D : IntervalData P k}

/-- A straightened time against a moving centre. -/
theorem IsLike.straighten_cases (h : A.IsLike s₀ D.centre) {i : Fin A.num} {u : ℝ}
    (hu : u ∈ Icc 0 (A.stop i)) (s : P) (w : I) (j : Fin (k + 1)) :
    ((A.straighten s₀).time i (u, s, w) < (D.straighten s₀).centre j (s, w) ↔
        A.time i (u, s) < D.centre j s) ∧
      ((A.straighten s₀).time i (u, s, w) = (D.straighten s₀).centre j (s, w) ↔
        A.time i (u, s) = D.centre j s) := by
  obtain ⟨hlt, heq, -⟩ := h hu s j
  have := combination_cases (moveStage_mem w)
    (x := A.time i (u, s) - D.centre j s) (y := A.time i (u, s₀) - D.centre j s₀)
    (by simpa only [sub_neg] using hlt) (by simpa only [sub_eq_zero] using heq)
  have e : (A.straighten s₀).time i (u, s, w) - (D.straighten s₀).centre j (s, w) =
      (1 - moveStage w) * (A.time i (u, s) - D.centre j s) +
        moveStage w * (A.time i (u, s₀) - D.centre j s₀) := by
    rw [time_straighten, IntervalData.straighten_centre]
    ring
  rw [← e] at this
  simpa only [sub_neg, sub_eq_zero] using this

/-- Straightened arcs on the same sides are transversal to the moving centres. -/
theorem IsLike.isTransversal_straighten (hA : A.IsCut D) (hL : 0 ≤ A.stop)
    (h : A.IsLike s₀ D.centre) :
    (A.straighten s₀).IsTransversal (D.straighten s₀).centre := by
  constructor
  · rintro ⟨s, w⟩ (i : Fin A.num) (i' : Fin A.num) u u' hu hu' e
    obtain ⟨hb₀, hb₁⟩ := moveStage_mem w
    have e₁ : (1 - moveStage w) • shiftCoords A.coords (shiftStage w) (A.curve i (u, s)).1 +
          moveStage w • standardPosition A.coords i u =
        (1 - moveStage w) • shiftCoords A.coords (shiftStage w) (A.curve i' (u', s)).1 +
          moveStage w • standardPosition A.coords i' u' := congrArg Prod.fst e
    have e₂ : (fun _ : Fin 1 ↦ (1 - moveStage w) * A.time i (u, s) +
          moveStage w * A.time i (u, s₀)) =
        fun _ : Fin 1 ↦ (1 - moveStage w) * A.time i' (u', s) +
          moveStage w * A.time i' (u', s₀) := congrArg Prod.snd e
    rcases hb₀.lt_or_eq with hb | hb
    · have h₀ := congrFun e₁ 0
      have h₂ := congrFun e₁ ⟨2, by omega⟩
      simp only [shiftStage_eq_one hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (shiftCoords_one _).1, (shiftCoords_one _).2, (standardPosition_apply _ _).1,
        (standardPosition_apply _ _).2, mul_zero, zero_add] at h₀ h₂
      exact ⟨Fin.ext (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hb.ne' h₂)),
        mul_left_cancel₀ hb.ne' h₀⟩
    · have he₁ : shiftCoords A.coords (shiftStage w) (A.curve i (u, s)).1 =
          shiftCoords A.coords (shiftStage w) (A.curve i' (u', s)).1 := by
        simpa [← hb] using e₁
      have he₂ : A.time i (u, s) = A.time i' (u', s) := by
        simpa [← hb] using congrFun e₂ 0
      exact hA.inj hu hu' (Prod.ext (shiftCoords_injective _ _ he₁)
        (funext fun n ↦ by rw [Fin.fin_one_eq_zero n]; exact he₂))
  · intro (i : Fin A.num) u ⟨s, w⟩ hu e
    replace e := (velocity_straighten A s₀ i u s w).symm.trans e
    obtain ⟨hb₀, hb₁⟩ := moveStage_mem w
    have e₁ : (1 - moveStage w) • shiftCoords A.coords (shiftStage w) (A.velocity i (u, s)).1 +
        moveStage w • Pi.single (0 : Fin (2 * A.coords + 3)) (1 : ℝ) = 0 := congrArg Prod.fst e
    have e₂ : (fun _ : Fin 1 ↦ (1 - moveStage w) * (A.velocity i (u, s)).2 0 +
        moveStage w * (A.velocity i (u, s₀)).2 0) = 0 := congrArg Prod.snd e
    rcases hb₀.lt_or_eq with hb | hb
    · have h₀ := congrFun e₁ 0
      simp [shiftStage_eq_one hb, (shiftCoords_one _).1] at h₀
      exact hb.ne' h₀
    · refine hA.velocity_ne_zero hu (Prod.ext (shiftCoords_injective _ (shiftStage w) ?_)
        (funext fun n ↦ by
          rw [Fin.fin_one_eq_zero n]
          simpa [← hb] using congrFun e₂ 0))
      simpa [← hb, shiftCoords] using e₁
  · rintro i ⟨s, w⟩ hmem
    have hu : (0 : ℝ) ∈ Icc 0 (A.stop i) := ⟨le_rfl, hL i⟩
    refine hA.start_notMem i s ⟨(sub_le_self _ (D.radius_pos s).le).trans
      (not_lt.1 ((h.straighten_cases hu s w 0).1.not.1 (not_lt.2 hmem.1))),
      le_trans (not_lt.1 fun hgt ↦ ?_) (le_add_of_nonneg_right (D.radius_pos s).le)⟩
    rcases (hmem.2 : (A.straighten s₀).time i (0, s, w) ≤ (D.straighten s₀).centre
        (Fin.last k) (s, w)).lt_or_eq with h' | h'
    · exact lt_asymm hgt ((h.straighten_cases hu s w (Fin.last k)).1.1 h')
    · exact hgt.ne' ((h.straighten_cases hu s w (Fin.last k)).2.1 h')
  · rintro i ⟨s, w⟩ hmem
    have hu : A.stop i ∈ Icc 0 (A.stop i) := ⟨hL i, le_rfl⟩
    refine hA.stop_notMem i s ⟨(sub_le_self _ (D.radius_pos s).le).trans
      (not_lt.1 ((h.straighten_cases hu s w 0).1.not.1 (not_lt.2 hmem.1))),
      le_trans (not_lt.1 fun hgt ↦ ?_) (le_add_of_nonneg_right (D.radius_pos s).le)⟩
    rcases (hmem.2 : (A.straighten s₀).time i (A.stop i, s, w) ≤ (D.straighten s₀).centre
        (Fin.last k) (s, w)).lt_or_eq with h' | h'
    · exact lt_asymm hgt ((h.straighten_cases hu s w (Fin.last k)).1.1 h')
    · exact hgt.ne' ((h.straighten_cases hu s w (Fin.last k)).2.1 h')
  · intro (i : Fin A.num) u ⟨s, w⟩ hu j e
    have e' := (h.straighten_cases hu s w j).2.1 e
    have hd := (h hu s j).2.2 e'
    rw [show (A.straighten s₀).velocity i (u, s, w) = _ from velocity_straighten A s₀ i u s w]
    obtain ⟨hb₀, hb₁⟩ := moveStage_mem w
    intro hz
    rcases hb₁.lt_or_eq with hb | hb
    · rcases mul_pos_iff.1 hd with ⟨p, q⟩ | ⟨p, q⟩
      · nlinarith [mul_pos (sub_pos.2 hb) p, mul_nonneg hb₀ q.le]
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hb) p, mul_nonpos_of_nonneg_of_nonpos hb₀ q.le]
    · exact (mul_ne_zero_iff.1 hd.ne').2 (by simpa [hb] using hz)

end Arcs

end CobordismLow.DimensionOne
