import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval

/-!
# Transport along a path of projections

Two projections at distance less than `1` have ranges that the second carries injectively onto
each other.  So a continuous path of projections is transported from its beginning to its end by
composing the projections at finitely many times close enough to each other.  The times are the
multiples of a step that is read off from the path continuously: half of
`min (|s - t| + max 0 (1/2 - ‖γ s - γ t‖))`.  As further times equal to `1` change nothing, the
transport depends continuously on the path.

## Main definitions and results

* `ProjectionPath.transport γ`: the transport along the path `γ`.
* `ProjectionPath.transport_eq_zero`: it is injective on the range of the initial projection.
* `ProjectionPath.continuous_transport`: it is continuous in a parameter of the path.
* `ProjectionPath.transport_conj`: it commutes with linear isometric embeddings.
-/

open ContinuousLinearMap

namespace ProjectionPath

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The least value of `|s - t| + max 0 (1/2 - ‖γ s - γ t‖)`: times closer than it have values
closer than `1/2`. -/
noncomputable def gap (γ : unitInterval → V →L[ℝ] V) : ℝ :=
  sInf ((fun p : unitInterval × unitInterval =>
    |(p.1 : ℝ) - p.2| + max 0 (1 / 2 - ‖γ p.1 - γ p.2‖)) '' Set.univ)

/-- The multiples of a step, capped at `1`. -/
noncomputable def time (h : ℝ) (i : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (i * h)

/-- The composite of the projections at the first `i + 1` times. -/
noncomputable def step (γ : unitInterval → V →L[ℝ] V) : ℕ → V →L[ℝ] V
  | 0 => γ 0
  | i + 1 => (γ (time (gap γ / 2) (i + 1))).comp (step γ i)

/-- The transport along a path of projections: the composite of the projections at the times
`0, h, 2 h, …` up to `1`, with `h` half of the gap of the path. -/
noncomputable def transport (γ : unitInterval → V →L[ℝ] V) : V →L[ℝ] V :=
  step γ ⌈2 / gap γ⌉₊

variable {γ : unitInterval → V →L[ℝ] V}

/-- The gap is positive. -/
theorem gap_pos (hγ : Continuous γ) : 0 < gap γ := by
  obtain ⟨⟨s, t⟩, -, hst⟩ : gap γ ∈ (fun p : unitInterval × unitInterval =>
      |(p.1 : ℝ) - p.2| + max 0 (1 / 2 - ‖γ p.1 - γ p.2‖)) '' Set.univ :=
    (isCompact_univ.image (by fun_prop)).sInf_mem (Set.univ_nonempty.image _)
  simp only at hst
  rw [← hst]
  rcases eq_or_ne s t with rfl | h
  · norm_num
  · exact add_pos_of_pos_of_nonneg (abs_pos.2 (sub_ne_zero.2 fun e => h (Subtype.ext e)))
      (le_max_left _ _)

/-- Times closer than the gap have values closer than `1`. -/
theorem norm_sub_lt_one (hγ : Continuous γ) {s t : unitInterval}
    (h : |(s : ℝ) - t| < gap γ) : ‖γ s - γ t‖ < 1 := by
  have h1 : gap γ ≤ |(s : ℝ) - t| + max 0 (1 / 2 - ‖γ s - γ t‖) :=
    csInf_le (isCompact_univ.image (by fun_prop)).bddBelow ⟨(s, t), trivial, rfl⟩
  rcases le_total (1 / 2 - ‖γ s - γ t‖) 0 with h2 | h2
  · rw [max_eq_left h2, add_zero] at h1
    linarith
  · linarith

/-- The zeroth time is `0`. -/
theorem time_zero (h : ℝ) : time h 0 = 0 := by
  simp [time]

/-- From `1 / h` on the times are `1`. -/
theorem time_eq_one {h : ℝ} {i : ℕ} (hi : 1 ≤ i * h) : time h i = 1 :=
  Set.projIcc_of_right_le _ hi

/-- The value at a time fixes the composite up to that time. -/
theorem apply_step (hP : ∀ t, IsIdempotentElem (γ t)) (i : ℕ) :
    (γ (time (gap γ / 2) i)).comp (step γ i) = step γ i := by
  cases i with
  | zero => rw [time_zero]; exact hP 0
  | succ i =>
    change (γ _).comp ((γ _).comp (step γ i)) = _
    rw [← ContinuousLinearMap.comp_assoc]
    exact congrArg (fun A => A.comp (step γ i)) (hP _)

/-- Beyond the times that are enough to reach `1` the composite is stationary. -/
theorem step_eq_transport (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t)) {i : ℕ}
    (hi : 2 / gap γ ≤ i) : step γ i = transport γ := by
  have h1 : ∀ j : ℕ, 2 / gap γ ≤ j → time (gap γ / 2) j = 1 := fun j hj => time_eq_one (by
    rw [div_le_iff₀ (gap_pos hγ)] at hj
    linarith)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.ceil_le.2 hi)
  induction j with
  | zero => rfl
  | succ j ih =>
    have hle : 2 / gap γ ≤ (⌈2 / gap γ⌉₊ + j : ℕ) := (Nat.le_ceil _).trans (by simp)
    rw [← ih hle, ← Nat.add_assoc]
    change (γ _).comp _ = _
    rw [h1 (⌈2 / gap γ⌉₊ + j + 1) (hle.trans (by simp)), ← h1 _ hle, apply_step hP]

/-- The projection at time `1` fixes the transport. -/
theorem apply_transport (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t)) (v : V) :
    γ 1 (transport γ v) = transport γ v := by
  have h : time (gap γ / 2) ⌈2 / gap γ⌉₊ = 1 := time_eq_one (by
    have := (div_le_iff₀ (gap_pos hγ)).1 (Nat.le_ceil (2 / gap γ))
    linarith)
  rw [← h]
  exact DFunLike.congr_fun (apply_step hP _) v

/-- The transport is injective on the range of the projection at time `0`. -/
theorem transport_eq_zero (hγ : Continuous γ) (hP : ∀ t, IsIdempotentElem (γ t)) {v : V}
    (hv : γ 0 v = v) (h : transport γ v = 0) : v = 0 := by
  have key : ∀ i, step γ i v = 0 → v = 0 := by
    intro i
    induction i with
    | zero => exact fun h => hv.symm.trans h
    | succ i ih =>
      intro h
      apply ih
      have hfix : γ (time (gap γ / 2) i) (step γ i v) = step γ i v :=
        DFunLike.congr_fun (apply_step hP i) v
      have h' : γ (time (gap γ / 2) (i + 1)) (step γ i v) = 0 := h
      have hd : |(time (gap γ / 2) i : ℝ) - time (gap γ / 2) (i + 1)| < gap γ := by
        refine (Set.abs_projIcc_sub_projIcc zero_le_one).trans_lt ?_
        push_cast
        have := gap_pos hγ
        rw [abs_lt]
        constructor <;> linarith
      have hle := (γ (time (gap γ / 2) i) - γ (time (gap γ / 2) (i + 1))).le_opNorm (step γ i v)
      rw [sub_apply, hfix, h', sub_zero] at hle
      by_contra hne
      nlinarith [norm_sub_lt_one hγ hd, norm_pos_iff.2 hne]
  exact key _ h

/-- A constant path transports by its value. -/
theorem transport_const {P : V →L[ℝ] V} (hP : IsIdempotentElem P) :
    transport (fun _ => P) = P := by
  have : ∀ i, step (fun _ : unitInterval => P) i = P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => change P.comp (step _ i) = P; rw [ih]; exact hP
  exact this _

/-- The gap is continuous in a parameter of the path. -/
theorem continuous_gap {X : Type*} [TopologicalSpace X] {Γ : X → unitInterval → V →L[ℝ] V}
    (hΓ : Continuous ↿Γ) : Continuous fun x => gap (Γ x) := by
  have h : ∀ i : X × (unitInterval × unitInterval) → unitInterval, Continuous i →
      Continuous fun q => Γ q.1 (i q) := fun i hi => hΓ.comp (continuous_fst.prodMk hi)
  refine isCompact_univ.continuous_sInf ((Continuous.add ?_ ?_))
  · exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).abs
  · exact continuous_const.max (continuous_const.sub
      ((h _ (continuous_fst.comp continuous_snd)).sub
        (h _ (continuous_snd.comp continuous_snd))).norm)

/-- The transport is continuous in a parameter of the path. -/
theorem continuous_transport {X : Type*} [TopologicalSpace X]
    {Γ : X → unitInterval → V →L[ℝ] V} (hΓ : Continuous ↿Γ)
    (hP : ∀ x t, IsIdempotentElem (Γ x t)) : Continuous fun x => transport (Γ x) := by
  have hc : ∀ x, Continuous (Γ x) := fun x =>
    hΓ.comp (continuous_const.prodMk continuous_id)
  have hstep : ∀ i, Continuous fun x => step (Γ x) i := by
    intro i
    induction i with
    | zero => exact hΓ.comp (continuous_id.prodMk continuous_const)
    | succ i ih =>
      have ht : Continuous fun x => time (gap (Γ x) / 2) (i + 1) :=
        continuous_projIcc.comp (continuous_const.mul ((continuous_gap hΓ).div_const 2))
      exact (hΓ.comp (continuous_id.prodMk ht)).clm_comp ih
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine (hstep ⌈4 / gap (Γ x₀)⌉₊).continuousAt.congr ?_
  have hpos := gap_pos (hc x₀)
  filter_upwards [(continuous_gap hΓ).continuousAt.eventually
    (lt_mem_nhds (half_lt_self hpos))] with x hx
  refine step_eq_transport (hc x) (hP x) ?_
  refine le_trans ?_ (Nat.le_ceil _)
  rw [div_le_div_iff₀ (gap_pos (hc x)) hpos]
  linarith

section Conj

variable [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [CompleteSpace W]

/-- The operator `φ A φ*` of an operator `A`, for a linear isometric embedding `φ`. -/
noncomputable def conj (φ : V →ₗᵢ[ℝ] W) (A : V →L[ℝ] V) : W →L[ℝ] W :=
  φ.toContinuousLinearMap.comp (A.comp (adjoint φ.toContinuousLinearMap))

/-- The adjoint of a linear isometric embedding is a left inverse. -/
theorem adjoint_apply_apply (φ : V →ₗᵢ[ℝ] W) (v : V) :
    adjoint φ.toContinuousLinearMap (φ v) = v :=
  ext_inner_right ℝ fun w => by
    rw [adjoint_inner_left]
    exact φ.inner_map_map v w

/-- Conjugation by an isometric embedding keeps the operator norm. -/
theorem norm_conj (φ : V →ₗᵢ[ℝ] W) (A : V →L[ℝ] V) : ‖conj φ A‖ = ‖A‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun w => ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
  · refine (φ.norm_map _).trans_le ((A.le_opNorm _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((adjoint φ.toContinuousLinearMap).le_opNorm w).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) φ.norm_toContinuousLinearMap_le
  · have h : conj φ A (φ v) = φ (A v) := congrArg (fun z => φ (A z)) (adjoint_apply_apply φ v)
    have h' := (conj φ A).le_opNorm (φ v)
    rwa [h, φ.norm_map, φ.norm_map] at h'

/-- The transport commutes with conjugation by an isometric embedding. -/
theorem transport_conj (φ : V →ₗᵢ[ℝ] W) (γ : unitInterval → V →L[ℝ] V) :
    transport (fun t => conj φ (γ t)) = conj φ (transport γ) := by
  have hsub : ∀ A B, conj φ A - conj φ B = conj φ (A - B) := fun A B => by
    ext w
    simp [conj]
  have hgap : gap (fun t => conj φ (γ t)) = gap γ := by
    unfold gap
    simp only [hsub, norm_conj]
  have hcomp : ∀ A B, (conj φ A).comp (conj φ B) = conj φ (A.comp B) := fun A B => by
    ext w
    simp [conj, adjoint_apply_apply]
  have hstep : ∀ i, step (fun t => conj φ (γ t)) i = conj φ (step γ i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change (conj φ _).comp (step _ i) = conj φ ((γ _).comp _)
      rw [ih, hgap, hcomp]
  rw [transport, hstep, hgap]
  rfl

end Conj

end ProjectionPath
