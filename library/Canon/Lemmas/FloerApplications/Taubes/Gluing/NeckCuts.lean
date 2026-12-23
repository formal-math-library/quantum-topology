/-
Slow cut-offs on the necks of a punctured surface, and functions that are cut there into pieces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.Cuts
import Canon.Lemmas.FloerApplications.Taubes.Gluing.Necks
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceFredholm

/-!
# Cutting at the necks

Functions on a punctured surface are cut slowly in the middle of the necks, at the heights `τ k`.
The parts far out become functions on cylinders, in the coordinates of the ends, moved by `τ k`.

## Main definitions

* `FarFloer.Taubes.neckSin`, `FarFloer.Taubes.neckCos`: the cut-offs.
* `FarFloer.Taubes.AreNecks.cuts`: the transfers.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {κ : Type*} {e : κ → v.Domain} {K : κ → Set v.Domain}
  {H : κ → v.Domain → ℝ} {R t : ℝ} {τ : κ → ℝ} {k : κ} {z : v.Domain}

variable (v e H) in
open Classical in
/-- A function that is zero off the neck `k` and grows slowly to one there. -/
def neckSin (k : κ) (t : ℝ) (z : v.Domain) : ℝ :=
  if z ∈ v.punctures then if z = e k then 1 else 0 else slowSin t (H k z)

theorem neckSin_of_mem_interior (hz : z ∈ v.interior) :
    neckSin v e H k t z = slowSin t (H k z) := if_neg hz

variable (v H) in
/-- A function that is one off the necks and falls slowly to zero there. -/
def neckCos [Fintype κ] (τ : κ → ℝ) (z : v.Domain) : ℝ := 1 + ∑ k, (slowCos (τ k) (H k z) - 1)

/-- The operator at a point depends on the function near the point. -/
theorem surfaceOperator_congr {T : v.Domain → ℂ →L[ℝ] ℂ} {f g : v.Domain → ℂ} (h : f =ᶠ[𝓝 z] g) :
    surfaceOperator v X T f z = surfaceOperator v X T g z := by
  simp only [surfaceOperator, h.mfderiv_eq, h.eq_of_nhds]

namespace AreNecks

variable (hN : AreNecks σ l X e K H R)
include hN

theorem neckSin_eq_zero (ht : 3 * R < t) (hz : z ∉ K k) : neckSin v e H k t z = 0 := by
  by_cases h : z ∈ v.punctures
  · rw [neckSin, if_pos h, if_neg]
    rintro rfl
    exact hz (mem_of_mem_nhds (hN.mem_nhds k))
  · rw [neckSin_of_mem_interior h, slowSin_of_le (by linarith [hN.pos])]
    by_contra h1
    exact hz (hN.far k h (by linarith)).1

variable [T1Space v.Domain]

theorem contMDiff_neckSin (ht : 3 * R < t) (k : κ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (neckSin v e H k t) := fun z => by
  have ht0 : 0 < t := by linarith [hN.pos]
  by_cases hz : z ∈ v.punctures
  · refine (contMDiffAt_const (c := neckSin v e H k t z)).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝[≠] z, neckSin v e H k t y = neckSin v e H k t z := by
      rw [neckSin, if_pos hz]
      split_ifs with h
      · subst h
        filter_upwards [(hN.tendsto k).eventually_ge_atTop t, eventually_mem_interior (e k)]
          with y hy hi
        rw [neckSin_of_mem_interior hi, slowSin_of_ge ht0 (by linarith)]
      · filter_upwards [hN.eventually_eq_zero k hz h, eventually_mem_interior z] with y hy hi
        rw [neckSin_of_mem_interior hi, hy, slowSin_of_le ht0 (by linarith)]
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with y hy
    by_cases h : y = z
    · rw [h]
    · exact hy h
  · refine ((contDiff_slowSin t).contMDiff.contMDiffAt.comp z ((hN.contMDiffOn k).contMDiffAt
      (isOpen_punctured.mem_nhds hz))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_punctured.mem_nhds hz] with y hy
    exact neckSin_of_mem_interior hy

/-- The derivative of a function of the height of a neck. -/
theorem norm_surfaceOperator_comp_le (hz : z ∈ v.interior) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h : deriv φ (H k z) ≠ 0 → R < H k z) :
    ‖surfaceOperator v X 0 (fun z => (φ (H k z) : ℂ)) z‖ ≤ |deriv φ (H k z)| := by
  rw [surfaceOperator_comp hz (((hN.contMDiffOn k).contMDiffAt
    (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp))
    (hφ.differentiable (by simp) (H k z)).hasDerivAt, norm_mul, norm_real, Real.norm_eq_abs]
  by_cases h1 : deriv φ (H k z) = 0
  · rw [h1, abs_zero, zero_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) (hN.far k hz (h h1)).2.2.2

/-- Near each point at most one of the cut-offs changes. -/
theorem eventually_neckCos [Fintype κ] (hτ : ∀ k, 3 * R < τ k) (hz : z ∈ v.interior) :
    (∀ᶠ y in 𝓝 z, neckCos v H τ y = 1 ∧ ∀ k, neckSin v e H k (τ k) y = 0) ∨
      ∃ k, R < H k z ∧ ∀ᶠ y in 𝓝 z, neckCos v H τ y = slowCos (τ k) (H k y) ∧
        neckSin v e H k (τ k) y = slowSin (τ k) (H k y) ∧
        ∀ j ≠ k, neckSin v e H j (τ j) y = 0 := by
  have h1 (j : κ) (hj : H j z ≤ R) : ∀ᶠ y in 𝓝 z, slowCos (τ j) (H j y) - 1 = 0 ∧
      neckSin v e H j (τ j) y = 0 := by
    filter_upwards [((hN.contMDiffOn j).continuousOn.continuousAt
      (isOpen_punctured.mem_nhds hz)).eventually_lt_const (hj.trans_lt (by
        linarith [hτ j] : R < τ j / 3)), isOpen_punctured.mem_nhds hz] with y hy hi
    rw [neckSin_of_mem_interior hi, slowCos_of_le (by linarith [hN.pos, hτ j]) (by linarith),
      slowSin_of_le (by linarith [hN.pos, hτ j]) (by linarith), sub_self]
    exact ⟨rfl, rfl⟩
  by_cases h : ∃ k, R < H k z
  · obtain ⟨k, hk⟩ := h
    refine .inr ⟨k, hk, ?_⟩
    have h2 : ∀ᶠ y in 𝓝 z, ∀ j, j ≠ k → slowCos (τ j) (H j y) - 1 = 0 ∧
        neckSin v e H j (τ j) y = 0 := eventually_all.2 fun j => by
      by_cases hj : j = k
      · exact .of_forall fun y h => absurd hj h
      · exact (h1 j (not_lt.1 fun h => hj (hN.eq_of_lt hz h hk))).mono fun y hy _ => hy
    filter_upwards [h2, isOpen_punctured.mem_nhds hz] with y hy hi
    refine ⟨?_, neckSin_of_mem_interior hi, fun j hj => (hy j hj).2⟩
    rw [neckCos, Finset.sum_eq_single k (fun j _ hj => (hy j hj).1)
      fun h => (h (Finset.mem_univ k)).elim, add_sub_cancel]
  · refine .inl ?_
    filter_upwards [eventually_all.2 fun j => h1 j (not_lt.1 (not_exists.1 h j))] with y hy
    exact ⟨by rw [neckCos, Finset.sum_eq_zero fun j _ => (hy j).1, add_zero], fun k => (hy k).2⟩

omit [T1Space v.Domain] in
theorem contMDiffOn_neckCos [Fintype κ] (τ : κ → ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (neckCos v H τ) v.interior :=
  contMDiffOn_const.add (contMDiffOn_finsetSum fun k _ =>
    ((contDiff_slowCos (τ k)).contMDiff.comp_contMDiffOn (hN.contMDiffOn k)).sub contMDiffOn_const)

/-- **The derivatives of the cut-offs** are small if the necks are long. -/
theorem norm_surfaceOperator_neck_le [Fintype κ] {C ε : ℝ} (hC : ∀ T > 0, ∀ x,
      |deriv (slowCos T) x| ≤ C / T ∧ |deriv (slowSin T) x| ≤ C / T) (hτ : ∀ k, 3 * R < τ k)
    (hε : 0 ≤ ε) (h : ∀ k, C / τ k ≤ ε) (z : v.Domain) :
    ‖surfaceOperator v X 0 (fun z => (neckCos v H τ z : ℂ)) z‖ ≤ ε ∧
      ∀ k, ‖surfaceOperator v X 0 (fun z => (neckSin v e H k (τ k) z : ℂ)) z‖ ≤ ε := by
  by_cases hz : z ∈ v.punctures
  · simp only [surfaceOperator_of_mem_punctures hz, norm_zero]
    exact ⟨hε, fun _ => hε⟩
  have h0 {f : v.Domain → ℝ} {c : ℝ} (hf : ∀ᶠ y in 𝓝 z, f y = c) :
      ‖surfaceOperator v X 0 (fun z => (f z : ℂ)) z‖ ≤ ε := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (f z : ℂ)) z (0 : ℂ →L[ℝ] ℂ) :=
      (hasMFDerivAt_const (c : ℂ) z).congr_of_eventuallyEq (hf.mono fun y hy => congrArg _ hy)
    rw [surfaceOperator_eq hz h1]
    simpa using hε
  have hd (k : κ) {φ : ℝ → ℝ} (hφ : ∀ x, 3 * x < τ k → deriv φ x = 0) (h : deriv φ (H k z) ≠ 0) :
      R < H k z := by
    by_contra h1
    exact h (hφ _ (by linarith [hτ k]))
  have ht (k : κ) : 0 < τ k := by linarith [hτ k, hN.pos]
  have hs (k : κ) : ‖surfaceOperator v X 0 (fun z => (slowSin (τ k) (H k z) : ℂ)) z‖ ≤ ε :=
    (hN.norm_surfaceOperator_comp_le hz (contDiff_slowSin _) (hd k fun x hx =>
      (deriv_slow_eq_zero (ht k) (.inl hx)).2)).trans ((hC _ (ht k) _).2.trans (h k))
  have hc (k : κ) : ‖surfaceOperator v X 0 (fun z => (slowCos (τ k) (H k z) : ℂ)) z‖ ≤ ε :=
    (hN.norm_surfaceOperator_comp_le hz (contDiff_slowCos _) (hd k fun x hx =>
      (deriv_slow_eq_zero (ht k) (.inl hx)).1)).trans ((hC _ (ht k) _).1.trans (h k))
  rcases hN.eventually_neckCos hτ hz with h1 | ⟨k, -, h1⟩
  · exact ⟨h0 (h1.mono fun y hy => hy.1), fun k => h0 (h1.mono fun y hy => hy.2 k)⟩
  · refine ⟨?_, fun j => ?_⟩
    · rw [surfaceOperator_congr (h1.mono fun y hy => congrArg ofReal hy.1)]
      exact hc k
    · by_cases hj : j = k
      · subst hj
        rw [surfaceOperator_congr (h1.mono fun y hy => congrArg ofReal hy.2.1)]
        exact hs j
      · exact h0 (h1.mono fun y hy => hy.2.2 j hj)

end AreNecks

theorem abs_neckCos_le [Fintype κ] (τ : κ → ℝ) (z : v.Domain) :
    |neckCos v H τ z| ≤ 1 + 2 * Fintype.card κ := by
  refine (abs_add_le _ _).trans (add_le_add abs_one.le ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 2 fun k _ => ?_).trans_eq ?_)))
  · linarith [abs_sub (slowCos (τ k) (H k z)) 1, abs_slowCos_le (τ k) (H k z), abs_one (α := ℝ)]
  · rw [Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem abs_neckSin_le (k : κ) (t : ℝ) (z : v.Domain) : |neckSin v e H k t z| ≤ 1 := by
  rw [neckSin]
  split_ifs
  · simp
  · simp
  · exact abs_slowSin_le _ _

namespace AreNecks

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X) (hN : AreNecks σ l X e K H R)

/-- Cutting at the neck `k`, at the height `t`. -/
def cut (ht : 3 * R < t) (k : κ) : TestSpace.Transfer (testSpace hX) cylinderSpace :=
  (hN.isTube k).cut hX (hN.contMDiff_neckSin ht k) fun _ hz => hN.neckSin_eq_zero ht hz

/-- Gluing at the neck `k`, at the height `t`. -/
def glue (ht : 3 * R < t) (k : κ) : TestSpace.Transfer cylinderSpace (testSpace hX) :=
  (hN.isTube k).glue hX (hN.contMDiff_neckSin ht k) fun _ hz => hN.neckSin_eq_zero ht hz

theorem glue_cut_apply (ht : 3 * R < t) (k : κ) {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v)
    (z : v.Domain) :
    (hN.glue hX ht k).m z ((hN.cut hX ht k).m ((hN.glue hX ht k).map z)
        (f ((hN.cut hX ht k).map ((hN.glue hX ht k).map z)))) =
      neckSin v e H k t z * (neckSin v e H k t z * f z) ∧
    (hN.glue hX ht k).n z ((hN.cut hX ht k).n ((hN.glue hX ht k).map z)
        (f ((hN.cut hX ht k).map ((hN.glue hX ht k).map z)))) =
      neckSin v e H k t z * (neckSin v e H k t z * f z) :=
  (hN.isTube k).glue_cut_apply hX (hN.contMDiff_neckSin ht k) _ (hN.contMDiff_neckSin ht k) _ hf z

variable [Fintype κ] (hτ : ∀ k, 3 * R < τ k)

omit [CompactSpace v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
include hN hτ in
/-- The squares of the cut-offs add up to one. -/
private theorem sum_neck_mul {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) (z : v.Domain) :
    (neckCos v H τ z : ℂ) * (neckCos v H τ z * f z) +
      ∑ k, (neckSin v e H k (τ k) z : ℂ) * (neckSin v e H k (τ k) z * f z) = f z := by
  by_cases hz : z ∈ v.punctures
  · have h : f z = 0 := (hf.2 z hz).self_of_nhds
    simp [h]
  · rcases hN.eventually_neckCos hτ hz with h | ⟨k, -, h⟩
    · obtain ⟨h1, h2⟩ := h.self_of_nhds
      simp [h1, h2]
    · obtain ⟨h1, h2, h3⟩ := h.self_of_nhds
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [h3 j hj]; simp)
        fun h => (h (Finset.mem_univ k)).elim, h1, h2]
      have h4 := congrArg ofReal (slowCos_sq_add_slowSin_sq (τ k) (H k z))
      push_cast at h4
      linear_combination f z * h4

/-- **Cutting at the necks**, at the heights `τ`. -/
def cuts : (testSpace hX).Cuts cylinderSpace κ where
  keep := productTransfer hX (hN.contMDiffOn_neckCos τ) ⟨_, abs_neckCos_le τ⟩ (by
    obtain ⟨C, hC0, hC⟩ := exists_abs_deriv_slow_le
    exact ⟨C / (3 * R), fun z => (hN.norm_surfaceOperator_neck_le hC hτ
      (div_nonneg hC0 (by linarith [hN.pos])) (fun k => div_le_div_of_nonneg_left hC0
        (by linarith [hN.pos]) (hτ k).le) z).1⟩)
  cut k := (motionTransfer (σ (e k)) (τ k)).comp (hN.cut hX (hτ k) k)
  glue k := (hN.glue hX (hτ k) k).comp (motionTransfer (σ (e k)) (-((σ (e k) : ℤ) * τ k)))
  sum_m {f} hf z := by
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_)) (hN.sum_neck_mul hτ hf z)
    refine Eq.trans ?_ (hN.glue_cut_apply hX (hτ k) k hf z).1
    rw [(comp_motionTransfer_apply ..).1, (motionTransfer_comp_apply ..).1]
    exact congrArg (fun q => (hN.glue hX (hτ k) k).m z ((hN.cut hX (hτ k) k).m q
      (f ((hN.cut hX (hτ k) k).map q)))) (endMotion_endMotion ..)
  sum_n {f} hf z := by
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_)) (hN.sum_neck_mul hτ hf z)
    refine Eq.trans ?_ (hN.glue_cut_apply hX (hτ k) k hf z).2
    rw [(comp_motionTransfer_apply ..).2.1, (motionTransfer_comp_apply ..).2.1, units_mul_units_mul]
    exact congrArg (fun q => (hN.glue hX (hτ k) k).n z ((hN.cut hX (hτ k) k).n q
      (f ((hN.cut hX (hτ k) k).map q)))) (endMotion_endMotion ..)

end AreNecks

end FarFloer.Taubes
