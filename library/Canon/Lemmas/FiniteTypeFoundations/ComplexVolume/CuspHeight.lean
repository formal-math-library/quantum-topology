/-
The height of a point in the horoballs of the cusps, and cut-off functions made from it.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.MovedPoint
import Canon.Lemmas.Hyperbolic.CuspRegion
import Canon.Hyperbolic.SimplexSign
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The height in the cusps

For coordinates of the cusps of an oriented structure every point in a translate of a horoball of
height one has a height in the coordinate of that horoball, and it does not depend on the
translate. Cut-off functions of this height are smooth and invariant.

## Main definitions and results

* `FiniteTypeFoundations.cuspHeight`, `cuspCutoff`.
* `FiniteTypeFoundations.cuspHeight_eq`: the height in a coordinate.
* `FiniteTypeFoundations.eventually_cuspHeight_le_two`: outside the horoballs it stays small.
* `FiniteTypeFoundations.eventually_cuspCutoff_eq`: the cut-off near a point of a horoball.
* `FiniteTypeFoundations.exists_isCompact_cuspCutoff_eq_one`: it is one outside a compact set
  modulo the group.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
  (g : Fin k → SL(2, ℂ))

open Classical in
/-- The height of a point in a translate of a horoball of the cusps, zero outside them. -/
def cuspHeight (p : UpperHalfSpace) : ℝ :=
  if h : ∃ x : Fin k × SL(2, ℂ) × UpperHalfSpace,
      moebius x.2.1 ∈ S.Γ ∧ 1 < x.2.2.t ∧ (x.2.1 * g x.1) • x.2.2 = p
  then h.choose.2.2.t else 0

/-- The function that rises from `0` to `1` as the height in the cusps goes from `T` to `2T`, in
coordinates. -/
def cuspCutoff (T : ℝ) (x : ℂ × ℝ) : ℂ :=
  if h : 0 < x.2 then
    (Real.smoothTransition (cuspHeight S g (UpperHalfSpace.mk x.1 x.2 h) / T - 1) : ℂ)
  else 0

/-- The cut-off at a point. -/
theorem cuspCutoff_coords (T : ℝ) (p : UpperHalfSpace) :
    cuspCutoff S g T (coords p) = (Real.smoothTransition (cuspHeight S g p / T - 1) : ℂ) :=
  dif_pos p.t_pos

variable {S g} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- The height is that of any coordinate in which it is above one. -/
theorem cuspHeight_eq (h : S.IsCuspCoordinates m l g a b) {A : SL(2, ℂ)}
    (hA : moebius A ∈ S.Γ) (i : Fin k) {q : UpperHalfSpace} (hq : 1 < q.t) :
    cuspHeight S g ((A * g i) • q) = q.t := by
  have he : ∃ x : Fin k × SL(2, ℂ) × UpperHalfSpace, moebius x.2.1 ∈ S.Γ ∧ 1 < x.2.2.t ∧
      (x.2.1 * g x.1) • x.2.2 = (A * g i) • q := ⟨(i, A, q), hA, hq, rfl⟩
  rw [cuspHeight, dif_pos he]
  obtain ⟨hB, hr, e⟩ := he.choose_spec
  generalize he.choose = x at hB hr e ⊢
  obtain ⟨j, B, r⟩ := x
  rw [mul_smul, mul_smul] at e
  have e' : ((moebius A)⁻¹ * moebius B) (g j • r) = g i • q :=
    (congrArg (moebius A).symm e).trans ((moebius A).symm_apply_apply _)
  obtain ⟨rfl, hmem⟩ := h.eq_of_apply_eq (S.Γ.mul_mem (S.Γ.inv_mem hA) hB) hr hq e'
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian j) (h.shift_longitude j) hmem
  have e'' : g j • UpperHalfSpace.shift w r = g j • q := (hw r).symm.trans e'
  show r.t = q.t
  exact (congrArg UpperHalfSpace.t (smul_left_cancel (g j) e'') : _)

/-- Outside the translates of the horoballs of height one the height is zero. -/
theorem cuspHeight_eq_zero {p : UpperHalfSpace}
    (hp : ¬∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p) : cuspHeight S g p = 0 :=
  dif_neg fun ⟨x, hx⟩ => hp ⟨x.1, x.2.1, x.2.2, hx⟩

/-- Near a point outside the horoballs of height one the height is at most two. -/
theorem eventually_cuspHeight_le_two (h : S.IsCuspCoordinates m l g a b) {p : UpperHalfSpace}
    (hp : ¬∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p) :
    ∀ᶠ r in 𝓝 p, cuspHeight S g r ≤ 2 := by
  filter_upwards [Metric.ball_mem_nhds p (Real.log_pos one_lt_two)] with r hr
  by_cases hd : ∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = r
  · obtain ⟨i, A, q, hA, hq, rfl⟩ := hd
    rw [cuspHeight_eq h hA i hq]
    by_contra hlt
    refine hp ⟨i, A, (A * g i)⁻¹ • p, hA, ?_, smul_inv_smul _ _⟩
    have hd : dist q ((A * g i)⁻¹ • p) < Real.log 2 := by
      rw [← dist_smul (A * g i), smul_inv_smul]
      exact Metric.mem_ball.1 hr
    have h1 := t_le_mul_exp_dist q ((A * g i)⁻¹ • p)
    have h2 : Real.exp (dist q ((A * g i)⁻¹ • p)) < 2 :=
      (Real.exp_lt_exp.2 hd).trans_le (Real.exp_log two_pos).le
    nlinarith [((A * g i)⁻¹ • p).t_pos, lt_of_not_ge hlt]
  · rw [cuspHeight_eq_zero hd]
    exact zero_le_two

/-- The height is invariant. -/
theorem cuspHeight_apply (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (p : UpperHalfSpace) :
    cuspHeight S g (γ p) = cuspHeight S g p := by
  obtain ⟨M, rfl⟩ := hΓ hγ
  by_cases hp : ∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p
  · obtain ⟨i, A, q, hA, hq, rfl⟩ := hp
    rw [show moebius M ((A * g i) • q) = ((M * A) * g i) • q from
      (smul_smul M (A * g i) q).trans (by rw [mul_assoc]), cuspHeight_eq h hA i hq,
      cuspHeight_eq h (by rw [map_mul]; exact S.Γ.mul_mem hγ hA) i hq]
  · rw [cuspHeight_eq_zero hp, cuspHeight_eq_zero]
    rintro ⟨i, A, q, hA, hq, e⟩
    refine hp ⟨i, M⁻¹ * A, q, by rw [map_mul, map_inv]; exact S.Γ.mul_mem (S.Γ.inv_mem hγ) hA,
      hq, ?_⟩
    rw [mul_assoc, mul_smul, e]
    exact inv_smul_smul M p

/-- Near a point of a horoball the height is the height of the coordinate. -/
theorem eventually_cuspHeight_eq (h : S.IsCuspCoordinates m l g a b) {A : SL(2, ℂ)}
    (hA : moebius A ∈ S.Γ) (i : Fin k) {q : UpperHalfSpace} (hq : 1 < q.t) :
    ∀ᶠ r in 𝓝 ((A * g i) • q), 1 < ((A * g i)⁻¹ • r).t ∧
      cuspHeight S g r = ((A * g i)⁻¹ • r).t := by
  have hc : Continuous fun r : UpperHalfSpace => ((A * g i)⁻¹ • r).t :=
    (continuous_snd.comp continuous_coords).comp (moebius (A * g i)⁻¹).continuous
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 1 < _ by
    simpa only [inv_smul_smul] using hq))] with r hr
  exact ⟨hr, by conv_lhs => rw [← smul_inv_smul (A * g i) r, cuspHeight_eq h hA i hr]⟩

/-- The cut-off near a point of a horoball. -/
theorem eventually_cuspCutoff_eq (h : S.IsCuspCoordinates m l g a b) {A : SL(2, ℂ)}
    (hA : moebius A ∈ S.Γ) (i : Fin k) {q : UpperHalfSpace} (hq : 1 < q.t) (T : ℝ) :
    cuspCutoff S g T =ᶠ[𝓝 (coords ((A * g i) • q))] fun y =>
      (Real.smoothTransition (movedHeight (fun _ => A * g i) y / T - 1) : ℂ) :=
  eventually_nhds_coords ((eventually_cuspHeight_eq h hA i hq).mono fun r hr => by
    simp only [cuspCutoff_coords, movedHeight_coords, hr.2]
    rfl)

/-- Near a point outside the horoballs the cut-off is zero. -/
theorem eventually_cuspCutoff_eq_zero (h : S.IsCuspCoordinates m l g a b) {p : UpperHalfSpace}
    (hp : ¬∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p) {T : ℝ} (hT : 2 ≤ T) :
    cuspCutoff S g T =ᶠ[𝓝 (coords p)] fun _ => 0 :=
  eventually_nhds_coords ((eventually_cuspHeight_le_two h hp).mono fun r hr => by
    rw [cuspCutoff_coords, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
    rw [sub_nonpos, div_le_one (two_pos.trans_le hT)]
    exact hr.trans hT)

/-- The entries of a constant map are smooth. -/
theorem contDiffOn_matrixEntries_const {n : ℕ} (B : SL(n, ℂ)) {e : WithTop ℕ∞} :
    ContDiffOn ℝ e (matrixEntries fun _ => B) {x | 0 < x.2} :=
  (contDiffOn_const (c := fun i j => B i j)).congr fun _ hx => dif_pos hx

/-- The cut-off is smooth. -/
theorem contDiffOn_cuspCutoff (h : S.IsCuspCoordinates m l g a b) {T : ℝ} (hT : 2 ≤ T)
    {e : ℕ∞} : ContDiffOn ℝ e (cuspCutoff S g T) {x | 0 < x.2} := fun x hx => by
  obtain ⟨p, rfl⟩ := exists_coords_eq hx
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hp : ∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p
  · obtain ⟨i, A, q, hA, hq, rfl⟩ := hp
    refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_cuspCutoff_eq h hA i hq T)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (Real.smoothTransition.contDiff.contDiffAt.comp _ (((contDiffAt_movedHeight
        (contDiffOn_matrixEntries_const _) ((A * g i) • q).t_pos).div_const T).sub
          contDiffAt_const))
  · exact contDiffAt_const.congr_of_eventuallyEq (eventually_cuspCutoff_eq_zero h hp hT)

/-- The cut-off is invariant. -/
theorem cuspCutoff_apply (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (T : ℝ) :
    ∀ γ ∈ S.Γ, ∀ p, cuspCutoff S g T (coords (γ p)) = cuspCutoff S g T (coords p) :=
  fun γ hγ p => by rw [cuspCutoff_coords, cuspCutoff_coords, cuspHeight_apply hΓ h hγ]

/-- Points without translates in a compact set are high in the cusps. -/
theorem exists_isCompact_forall_exists_lt_t (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (T : ℝ) :
    ∃ K, IsCompact K ∧ ∀ p, (∀ γ ∈ S.Γ, γ p ∉ K) → ∃ (i : Fin k) (A : SL(2, ℂ))
      (q : UpperHalfSpace), moebius A ∈ S.Γ ∧ T < q.t ∧ (A * g i) • q = p := by
  obtain ⟨K, hK, hsub⟩ :=
    S.exists_isCompact_subset_proj_image (h.isCompact_compl_iUnion_deepCusp T)
  refine ⟨K, hK, fun p hp => ?_⟩
  by_cases hx : S.proj p ∈ (⋃ i, S.deepCusp (g i) T)ᶜ
  · obtain ⟨r, hr, e⟩ := hsub hx
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 e.symm
    exact absurd hr (hp γ hγ)
  · rw [Set.notMem_compl_iff, Set.mem_iUnion] at hx
    obtain ⟨i, _, ⟨q, hq, rfl⟩, e⟩ := hx
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 e
    obtain ⟨A, rfl⟩ := hΓ hγ
    exact ⟨i, A, q, hγ, hq, (smul_smul A (g i) q).symm⟩

/-- Outside the translates of a compact set the cut-off is one. -/
theorem exists_isCompact_cuspCutoff_eq_one (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) {T : ℝ} (hT : 1 ≤ T) :
    ∃ K, IsCompact K ∧ ∀ p, (∀ γ ∈ S.Γ, γ p ∉ K) → cuspCutoff S g T (coords p) = 1 := by
  obtain ⟨K, hK, hK'⟩ := exists_isCompact_forall_exists_lt_t hΓ h (2 * T)
  refine ⟨K, hK, fun p hp => ?_⟩
  obtain ⟨i, A, q, hA, hq, rfl⟩ := hK' p hp
  rw [cuspCutoff_coords, cuspHeight_eq h hA i (by linarith), Real.smoothTransition.one_of_one_le,
    Complex.ofReal_one]
  rw [le_sub_iff_add_le, le_div_iff₀ (one_pos.trans_le hT)]
  linarith

end FiniteTypeFoundations

end
