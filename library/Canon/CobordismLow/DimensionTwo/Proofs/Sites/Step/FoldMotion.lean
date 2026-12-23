import Canon.CobordismLow.DimensionOne.Proofs.Open.Straighten
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model
import Mathlib.Analysis.Convex.Deriv

/-!
# Moving a saddle to standard positions

The positions of a patch are shifted to odd coordinates and then moved linearly to the standard
position of the point of the plane, which records the number of the patch; the point of the ambient
space this gives does not depend on the number of coordinates used, and the first coordinate with
the moved position determines the patch and the point.  The region over a box of a strictly concave
fold of sign one is contracted onto the critical point by moving the first time linearly and keeping
the last time between its linear motion and the fold.

## Main definitions

* `CobordismLow.Sites.movedCoords`, `movedPosition`: the moved positions.
* `CobordismLow.Sites.foldContraction`: the contraction of the region.

## Main results

* `CobordismLow.Sites.inclLinear_movedCoords`, `movedCoords_injective`.
* `CobordismLow.Sites.foldTimes_foldContraction_mem_span`, `continuous_foldContraction`.
-/

open Set Filter Function Canon.Bordism
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftStage moveStage)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

/-- The moved position in `ℝ^(2 N + 3)`: shifted, then moved to the standard one in patch `i`.
Coordinate `1` holds a shifted coordinate and the mark of `u 0`, so positions with different `u 0`
may meet; the patches moved have `u 0` as their first time, which stays: `movedCoords_injective`. -/
def movedCoords (N i : ℕ) (w : I) (x : Fin N → ℝ) (u : Fin 2 → ℝ) : Fin (2 * N + 3) → ℝ :=
  (1 - moveStage w) • shiftCoords N (shiftStage w) x +
    moveStage w • Patches.padCoords 3 (2 * N + 3) (Patches.markPoint i u)

/-- The moved position in `ℝ^∞`, of a position there; it separates points as `movedCoords` does. -/
def movedPosition (i : ℕ) (w : I) (e : ℕ → ℝ) (u : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  (1 - moveStage w) * ((1 - shiftStage w) * e j +
      shiftStage w * if j % 2 = 1 then e (j / 2) else 0) +
    moveStage w * if h : j < 3 then Patches.markPoint i u ⟨j, h⟩ else 0

/-- A position read in `ℝ^∞`. -/
theorem inclLinear_fst_apply {N : ℕ} (x : Fin N → ℝ) (t : Fin 2 → ℝ) (j : ℕ) :
    (inclLinear 2 N (x, t)).1 j = if h : j < N then x ⟨j, h⟩ else 0 := by
  by_cases h : j < N <;> simp [inclLinear, h]

/-- The moved point of the ambient space does not depend on the number of coordinates. -/
theorem inclLinear_movedCoords (N i : ℕ) (w : I) (x : Fin N → ℝ) (u t : Fin 2 → ℝ) :
    inclLinear 2 (2 * N + 3) (movedCoords N i w x u, t) =
      (movedPosition i w (inclLinear 2 N (x, t)).1 u, t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < 2 * N + 3
  · have hkeep : keepCoords N x ⟨j, hj⟩ = if h : j < N then x ⟨j, h⟩ else 0 := by
      by_cases h : j < N <;> simp [keepCoords, h]
    have hodd : oddCoords N x ⟨j, hj⟩ =
        if j % 2 = 1 then (if h : j / 2 < N then x ⟨j / 2, h⟩ else 0) else 0 := by
      by_cases h : j % 2 = 1 <;> by_cases h' : j / 2 < N <;> simp [oddCoords, h, h']
    have hpad : Patches.padCoords 3 (2 * N + 3) (Patches.markPoint i u) ⟨j, hj⟩ =
        if h : j < 3 then Patches.markPoint i u ⟨j, h⟩ else 0 := by
      by_cases h : j < 3
      · simp [h, Patches.padCoords_apply_of_lt]
      · simp [h, Patches.padCoords_apply_of_le, not_lt.1 h]
    rw [inclLinear_fst_apply, dif_pos hj]
    simp [inclLinear_fst_apply, movedPosition, movedCoords, shiftCoords, hkeep, hodd, hpad]
    split_ifs <;> ring
  · rw [inclLinear_fst_apply, dif_neg hj]
    simp [movedPosition, inclLinear_fst_apply, show ¬ j < N by omega, show ¬ j < 3 by omega,
      show ¬ j / 2 < N by omega]

/-- Unmoved, the point of the ambient space is the original one. -/
theorem inclLinear_movedCoords_zero (N i : ℕ) (x : Fin N → ℝ) (u t : Fin 2 → ℝ) :
    inclLinear 2 (2 * N + 3) (movedCoords N i 0 x u, t) = inclLinear 2 N (x, t) := by
  rw [inclLinear_movedCoords]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  obtain ⟨h₁, h₂, -⟩ := DimensionOne.stage_zero_one
  simp [movedPosition, h₁, h₂]

/-- Moved fully, it is the standard one. -/
theorem inclLinear_movedCoords_one (N i : ℕ) (x : Fin N → ℝ) (u t : Fin 2 → ℝ) :
    inclLinear 2 (2 * N + 3) (movedCoords N i 1 x u, t) =
      inclLinear 2 3 (Patches.markPoint i u, t) := by
  rw [inclLinear_movedCoords]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  obtain ⟨-, -, h⟩ := DimensionOne.stage_zero_one
  simp [movedPosition, h, inclLinear_fst_apply]

/-- The coordinates which separate after the shift. -/
theorem movedCoords_apply (N i : ℕ) (w : I) (h : 0 < moveStage w) (x : Fin N → ℝ) (u : Fin 2 → ℝ) :
    movedCoords N i w x u 0 = moveStage w * i ∧
      movedCoords N i w x u ⟨2, by omega⟩ = moveStage w * Real.arctan (u 1) := by
  obtain ⟨h₁, h₂⟩ := DimensionOne.shiftCoords_one x
  have h₃ : Patches.padCoords 3 (2 * N + 3) (Patches.markPoint i u) 0 = i := by
    rw [Patches.padCoords_apply_of_lt _ _ (by simp)]; rfl
  have h₄ : Patches.padCoords 3 (2 * N + 3) (Patches.markPoint i u) ⟨2, by omega⟩ =
    Real.arctan (u 1) := by rw [Patches.padCoords_apply_of_lt _ _ (by simp)]; rfl
  constructor <;> simp [movedCoords, DimensionOne.shiftStage_eq_one h, h₁, h₂, h₃, h₄]

/-- The moved position and the first coordinate determine the patch and the point. -/
theorem movedCoords_injective {N i i' : ℕ} {w : I} {x x' : Fin N → ℝ} {u u' : Fin 2 → ℝ}
    (h : movedCoords N i w x u = movedCoords N i' w x' u') (h₀ : u 0 = u' 0) :
    i = i' ∧ u = u' ∨ x = x' := by
  rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
  · simp only [movedCoords, ← hb, sub_zero, one_smul, zero_smul, add_zero] at h
    exact Or.inr (DimensionOne.shiftCoords_injective N _ h)
  · obtain ⟨h₁, h₂⟩ := movedCoords_apply N i w hb x u
    obtain ⟨h₃, h₄⟩ := movedCoords_apply N i' w hb x' u'
    exact Or.inl ⟨Nat.cast_injective (mul_left_cancel₀ hb.ne' (h₁ ▸ h₃ ▸ congrFun h _)),
      funext (Fin.forall_fin_two.2 ⟨h₀, Real.arctan_strictMono.injective
        (mul_left_cancel₀ hb.ne' (h₂ ▸ h₄ ▸ congrFun h _))⟩)⟩

/-- The moved positions are smooth. -/
theorem contDiff_movedCoords (N i : ℕ) :
    ContDiff ℝ ∞ fun z : (Fin N → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
      (1 - z.2.2.2) • shiftCoords N z.2.2.1 z.1 +
        z.2.2.2 • Patches.padCoords 3 (2 * N + 3) (Patches.markPoint i z.2.1) := by
  have h := Patches.contDiff_markPoint (n := 2) i
  unfold shiftCoords
  fun_prop

/-- The derivative of a moved position along a curve of coordinates. -/
def movedVelocity (N i : ℕ) (w : I) (u : Fin 2 → ℝ) :
    (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] Fin (2 * N + 3) → ℝ :=
  ((1 - moveStage w) • ((1 - shiftStage w) • keepCoords N + shiftStage w • oddCoords N)).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    (moveStage w • (Patches.padCoords 3 (2 * N + 3)).comp (fderiv ℝ (Patches.markPoint i) u)).comp
      (ContinuousLinearMap.snd ℝ _ _)

/-- It is the derivative. -/
theorem hasFDerivAt_movedCoords {N : ℕ} (i : ℕ) (w : I) {f : (Fin 2 → ℝ) → Fin N → ℝ}
    {f' : (Fin 2 → ℝ) →L[ℝ] Fin N → ℝ} {u : Fin 2 → ℝ} (hf : HasFDerivAt f f' u) :
    HasFDerivAt (fun v ↦ movedCoords N i w (f v) v)
      ((movedVelocity N i w u).comp (f'.prod (ContinuousLinearMap.id ℝ _))) u := by
  have h₁ : HasFDerivAt (fun v ↦ shiftCoords N (shiftStage w) (f v))
      (((1 - shiftStage w) • keepCoords N + shiftStage w • oddCoords N).comp f') u := by
    unfold shiftCoords
    exact ((((1 - shiftStage w) • keepCoords N + shiftStage w • oddCoords N).hasFDerivAt.comp u
      hf).congr_of_eventuallyEq (.of_forall fun v ↦ by simp))
  have h₂ : HasFDerivAt (fun v ↦ Patches.padCoords 3 (2 * N + 3) (Patches.markPoint i v))
      ((Patches.padCoords 3 (2 * N + 3)).comp (fderiv ℝ (Patches.markPoint i) u)) u :=
    (Patches.padCoords 3 (2 * N + 3)).hasFDerivAt.comp u
      (((Patches.contDiff_markPoint i).differentiable (by simp)) u).hasFDerivAt
  exact ((h₁.const_smul (1 - moveStage w)).add (h₂.const_smul (moveStage w))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [movedVelocity])

/-- On vectors without first coordinate it sees the vector or that of the position. -/
theorem movedVelocity_injective {N i : ℕ} {w : I} {u : Fin 2 → ℝ} {dx : Fin N → ℝ}
    {du : Fin 2 → ℝ} (h : movedVelocity N i w u (dx, du) = 0) (h₀ : du 0 = 0) :
    du = 0 ∨ dx = 0 := by
  rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
  · right
    refine DimensionOne.shiftCoords_injective N (shiftStage w) ?_
    have h' := h
    simp [movedVelocity, ← hb] at h'
    simp [shiftCoords, h']
  · left
    have h' := congrFun h ⟨2, by omega⟩
    have hk := (DimensionOne.shiftCoords_one dx).2
    have hd : fderiv ℝ (Patches.markPoint i) u du 2 = (1 / (1 + u 1 ^ 2)) * du 1 := by
      have e : (fun v : Fin 2 → ℝ ↦ Patches.markPoint i v 2) = fun v ↦ Real.arctan (v 1) :=
        funext fun v ↦ Fin.cons_succ (α := fun _ ↦ ℝ) (i : ℝ)
          (fun r ↦ Real.arctan (v r)) (1 : Fin 2)
      have hp : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
          (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) u := hasFDerivAt_apply 1 u
      have h₁ := (hasFDerivAt_pi'.1
        ((Patches.contDiff_markPoint i).differentiable (by simp) u).hasFDerivAt) 2
      rw [e] at h₁
      have h₂ : HasFDerivAt (fun v : Fin 2 → ℝ ↦ Real.arctan (v 1))
          ((1 / (1 + u 1 ^ 2)) • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) u :=
        (Real.hasDerivAt_arctan (u 1)).comp_hasFDerivAt (f := fun x : Fin 2 → ℝ ↦ x 1) u hp
      have := h₁.unique h₂
      simpa using congrArg (fun L ↦ L du) this
    simp only [shiftCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_self, zero_mul,
      one_mul, zero_add] at hk
    simp [movedVelocity, DimensionOne.shiftStage_eq_one hb, hk,
      Patches.padCoords_apply_of_lt _ (⟨2, by omega⟩ : Fin (2 * N + 3)) (by simp : (2 : ℕ) < 3),
      hb.ne'] at h'
    have h'' : fderiv ℝ (Patches.markPoint i) u du 2 = 0 := h'
    rw [hd] at h''
    have : du 1 = 0 := (mul_eq_zero.1 h'').resolve_left (by positivity)
    exact funext (Fin.forall_fin_two.2 ⟨h₀, this⟩)

/-! ### The contraction -/

variable {P : Type} [TopologicalSpace P]

/-- The first time contracted towards the critical point. -/
def contractedFirst (c : P → ℝ) (w : I) (q : (Fin 2 → ℝ) × P) : ℝ :=
  c q.2 + (1 - (w : ℝ)) * (q.1 0 - c q.2)

/-- The height over the fold of the contracted last time. -/
def contractedHeight (μ : ℝ × P → ℝ) (c : P → ℝ) (w : I) (q : (Fin 2 → ℝ) × P) : ℝ :=
  (1 - (w : ℝ)) * (μ (q.1 0, q.2) + q.1 1 ^ 2) + w * μ (c q.2, q.2) -
    μ (contractedFirst c w q, q.2)

/-- The contraction of the region of a concave fold onto its critical point. -/
def foldContraction (μ : ℝ × P → ℝ) (c : P → ℝ) (w : I) (q : (Fin 2 → ℝ) × P) : Fin 2 → ℝ :=
  ![contractedFirst c w q,
    if 0 ≤ q.1 1 then Real.sqrt (contractedHeight μ c w q)
    else -Real.sqrt (contractedHeight μ c w q)]

variable {μ : ℝ × P → ℝ} {c : P → ℝ} (hμ : IsSmoothAlongFibres μ univ)
  (hconc : ∀ p, IsConcave fun x ↦ μ (x, p))

omit [TopologicalSpace P] in
/-- Unmoved, the contraction is the identity. -/
theorem foldContraction_zero (μ : ℝ × P → ℝ) (c : P → ℝ) (q : (Fin 2 → ℝ) × P) :
    foldContraction μ c 0 q = q.1 := by
  have h : contractedHeight μ c 0 q = q.1 1 ^ 2 := by
    simp [contractedHeight, contractedFirst]
  refine funext (Fin.forall_fin_two.2 ⟨by simp [foldContraction, contractedFirst], ?_⟩)
  simp only [foldContraction, Matrix.cons_val_one, Matrix.cons_val_fin_one, h, Real.sqrt_sq_eq_abs]
  split_ifs with hy
  · exact abs_of_nonneg hy
  · rw [abs_of_neg (not_le.1 hy), neg_neg]

omit [TopologicalSpace P] in
/-- The critical point stays. -/
theorem foldContraction_centre (μ : ℝ × P → ℝ) (c : P → ℝ) (w : I) (p : P) :
    foldContraction μ c w (![c p, 0], p) = ![c p, 0] := by
  have h : contractedHeight μ c w (![c p, 0], p) = 0 := by
    simp [contractedHeight, contractedFirst]
    ring
  refine funext (Fin.forall_fin_two.2 ⟨by simp [foldContraction, contractedFirst], ?_⟩)
  simp [foldContraction, h]

omit [TopologicalSpace P] in
/-- Moved fully, it is the critical point. -/
theorem foldContraction_one (μ : ℝ × P → ℝ) (c : P → ℝ) (q : (Fin 2 → ℝ) × P) :
    foldContraction μ c 1 q = ![c q.2, 0] := by
  simp [foldContraction, contractedHeight, contractedFirst]

include hμ hconc

omit [TopologicalSpace P] hμ in
/-- The derivative of the critical values decreases. -/
theorem strictAnti_deriv_profile (p : P) : StrictAnti (deriv fun x ↦ μ (x, p)) :=
  strictAnti_of_deriv_neg fun x ↦ by
    simpa [iteratedDeriv_succ] using hconc p x

/-- The critical values are concave. -/
theorem concaveOn_profile (p : P) : ConcaveOn ℝ univ fun x ↦ μ (x, p) :=
  (StrictAnti.strictConcaveOn_univ_of_deriv (f := fun x ↦ μ (x, p))
    ((continuousOn_univ.1 hμ.continuousOn).comp (Continuous.prodMk_left p))
    (strictAnti_deriv_profile hconc p)).concaveOn

/-- Along the fold the contracted last time stays under it. -/
theorem contractedHeight_nonpos (w : I) {q : (Fin 2 → ℝ) × P} (hq : q.1 1 = 0) :
    contractedHeight μ c w q ≤ 0 := by
  have h := (concaveOn_profile hμ hconc q.2).2 (mem_univ (q.1 0)) (mem_univ (c q.2))
    (sub_nonneg.2 w.2.2) w.2.1 (sub_add_cancel 1 (w : ℝ))
  simp only [smul_eq_mul] at h
  rw [contractedHeight, contractedFirst, hq,
    show c q.2 + (1 - (w : ℝ)) * (q.1 0 - c q.2) = (1 - (w : ℝ)) * q.1 0 + w * c q.2 by ring]
  linarith

/-- The contraction is continuous. -/
theorem continuous_foldContraction (hc : Continuous c) :
    Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦ foldContraction μ c z.2 z.1 := by
  have hμc : Continuous μ := continuousOn_univ.1 hμ.continuousOn
  have hX : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦ contractedFirst c z.2 z.1 := by
    unfold contractedFirst
    fun_prop
  have hR : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦ contractedHeight μ c z.2 z.1 := by
    unfold contractedHeight
    fun_prop
  refine continuous_pi (Fin.forall_fin_two.2 ⟨hX, ?_⟩)
  refine Continuous.if (fun z hz ↦ ?_) hR.sqrt hR.sqrt.neg
  have h0 : (0 : ℝ) = z.1.1 1 := frontier_le_subset_eq (by fun_prop) (by fun_prop) hz
  rw [Real.sqrt_eq_zero'.2 (contractedHeight_nonpos hμ hconc z.2 h0.symm), neg_zero]

/-- The contraction stays in the region over a box which contains the critical times. -/
theorem foldTimes_foldContraction_mem_span {k : Fin 2 → ℕ} {D : MovingGrid P k}
    {q : (Fin 2 → ℝ) × P} (hd : deriv (fun x ↦ μ (x, q.2)) (c q.2) = 0)
    (hc : ![c q.2, μ (c q.2, q.2)] ∈ D.span q.2) (hq : foldTimes 1 μ q ∈ D.span q.2) (w : I) :
    foldTimes 1 μ (foldContraction μ c w q, q.2) ∈ D.span q.2 := by
  have hmax : ∀ x, μ (x, q.2) ≤ μ (c q.2, q.2) := fun x ↦ by
    have hcont : Continuous fun x ↦ μ (x, q.2) :=
      (continuousOn_univ.1 hμ.continuousOn).comp (Continuous.prodMk_left q.2)
    have hanti := strictAnti_deriv_profile hconc q.2
    rcases le_total x (c q.2) with hx | hx
    · exact (strictMonoOn_of_deriv_pos (convex_Iic (c q.2)) hcont.continuousOn fun y hy ↦ by
        rw [interior_Iic] at hy
        exact hd ▸ hanti hy).monotoneOn hx (mem_Iic.2 le_rfl) hx
    · exact (strictAntiOn_of_deriv_neg (convex_Ici (c q.2)) hcont.continuousOn fun y hy ↦ by
        rw [interior_Ici] at hy
        exact hd ▸ hanti hy).antitoneOn (mem_Ici.2 le_rfl) hx hx
  have hmix : ∀ r,
      (1 - (w : ℝ)) * foldTimes 1 μ q r + w * (![c q.2, μ (c q.2, q.2)] : Fin 2 → ℝ) r ∈
      Ioo (D.lo r 0 q.2) (D.hi r (Fin.last _) q.2) := fun r ↦
    convex_Ioo _ _ (hq r) (hc r) (sub_nonneg.2 w.2.2) w.2.1 (sub_add_cancel 1 (w : ℝ))
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h := hmix 0
    rw [show (1 - (w : ℝ)) * foldTimes 1 μ q 0 + w * (![c q.2, μ (c q.2, q.2)] : Fin 2 → ℝ) 0 =
      contractedFirst c w q by simp [foldTimes, contractedFirst]; ring] at h
    simpa [foldTimes, foldContraction] using h
  · have h := hmix 1
    set t := (1 - (w : ℝ)) * foldTimes 1 μ q 1 + w * (![c q.2, μ (c q.2, q.2)] : Fin 2 → ℝ) 1
      with ht
    have hR : contractedHeight μ c w q = t - μ (contractedFirst c w q, q.2) := by
      simp [contractedHeight, ht, foldTimes]
    have hsq : foldContraction μ c w q 1 ^ 2 = max 0 (contractedHeight μ c w q) := by
      rcases le_total (contractedHeight μ c w q) 0 with h₀ | h₀
      · simp only [foldContraction, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        split_ifs <;> simp [max_eq_left h₀, Real.sqrt_eq_zero'.2 h₀]
      · simp only [foldContraction, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        split_ifs <;> simp [max_eq_right h₀, Real.sq_sqrt h₀]
    show μ (foldContraction μ c w q 0, q.2) + 1 * foldContraction μ c w q 1 ^ 2 ∈ Ioo _ _
    rw [one_mul, hsq, show foldContraction μ c w q 0 = contractedFirst c w q from rfl, hR]
    have h₁ := (hc 1).2
    refine ⟨h.1.trans_le ?_, lt_of_eq_of_lt ?_ (max_lt ((hmax (contractedFirst c w q)).trans_lt
      (by simpa using h₁)) h.2)⟩
    · linarith [le_max_right (0 : ℝ) (t - μ (contractedFirst c w q, q.2))]
    · rw [← max_add_add_left]
      simp

end CobordismLow.Sites
