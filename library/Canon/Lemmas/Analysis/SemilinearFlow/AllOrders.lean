/-
Flow lines of semilinear equations in every order of a scale.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothFlowLines
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Canon.Lemmas.SpectralFlow.RegularScale.RegularSolutions

/-!
# Flow lines are smooth

Let a vector field be smooth in every order of the scale of a solvable operator `T`.  The flow lines
of the sum of `- T` and the field then lie in every order, where they are bounded with all
derivatives in the time and have limits.

## Main definition

* `SemilinearFlow.IsScaleField hT b lam U N`: vector fields on the scale.

## Main results

* `SemilinearFlow.IsScaleField.isFlowLine`: the flow line in an order.
* `SemilinearFlow.IsScaleField.isBddFieldPath`: its derivatives in the time.
* `SemilinearFlow.IsScaleField.exists_isCompact`: it stays in compact sets.
* `SemilinearFlow.IsScaleField.exists_limits`: its limits are smooth.
-/

open Filter Topology Set UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (HasSmoothCore)
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {ι : Type*}

/-- The maps `N n` on the open set `U` are one vector field in the orders of the scale of `T`, with
a basis of eigenvectors of `T`. -/
structure IsScaleField (hT : SolvableOperator T) (b : HilbertBasis ι ℝ (Completion S))
    (lam : ι → ℝ) (U : Set (Completion S)) (N : ℕ → Completion S → Completion S) : Prop where
  exists_eigenvector (k : ι) : ∃ v : S, b k = v ∧ T v = -lam k • v
  isOpen : IsOpen U
  inclusion_mem_iff (x : Completion S) : hT.inclusion x ∈ U ↔ x ∈ U
  contDiffOn (n : ℕ) : ContDiffOn ℝ ∞ (N n) U
  inclusion_apply (n : ℕ) {x : Completion S} (hx : x ∈ U) :
    hT.inclusion (N (n + 1) x) = N n (hT.inclusion x)

variable {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}
  {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}

/-- The inclusion of the orders is diagonal in a basis of eigenvectors. -/
theorem inner_inclusion_basis (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v) (k : ι)
    (x : Completion S) : (-lam k - hT.shiftConst) * ⟪b k, hT.inclusion x⟫ = ⟪b k, x⟫ := by
  obtain ⟨v, hv, hTv⟩ := hb k
  have h1 : hT.inclusion ((hT.shiftEquiv v : S) : Completion S) = v := by
    rw [SolvableOperator.inclusion_coe, LinearEquiv.symm_apply_apply]
  rw [SolvableOperator.shiftEquiv_apply, hTv, ← sub_smul, Completion.coe_smul, map_smul] at h1
  rw [← inner_inclusion hT, ← real_inner_smul_left, hv, h1]

namespace IsScaleField

variable (h : IsScaleField hT b lam U N) {m : ℕ} {v : ℝ → S} {x x' : Completion S}
  (hv : IsFlowLine b lam (N 0) x x' fun t => hT.embed m (v t)) (hU : ∀ t, hT.embed m (v t) ∈ U)
  (hx : x ∈ U) (hx' : x' ∈ U)

include h hv hU hx hx'

/-- **Flow lines in an order** are bounded with all derivatives in the time. -/
theorem isFlowLine (n : ℕ) : ∃ z ∈ U, ∃ z' ∈ U, (hT.inclusion ^ n) z = x ∧
    (hT.inclusion ^ n) z' = x' ∧ (∀ t, hT.embed (m + n) (v t) ∈ U) ∧
      IsFlowLine b lam (N n) z z' (fun t => hT.embed (m + n) (v t)) ∧
        ∀ j, IsBddSmooth j fun t => hT.embed (m + n) (v t) := by
  set c := hT.shiftConst
  have h0 (k : ι) : -lam k - c ≠ 0 := fun h0 => by
    have h1 := inner_inclusion_basis (hT := hT) h.exists_eigenvector k (b k)
    rw [h0, zero_mul, real_inner_self_eq_norm_sq, b.orthonormal.1] at h1
    norm_num at h1
  have hR (k : ι) (y : Completion S) : ⟪b k, hT.inclusion y⟫ = (-lam k - c)⁻¹ * ⟪b k, y⟫ := by
    rw [← inner_inclusion_basis h.exists_eigenvector k y, inv_mul_cancel_left₀ (h0 k)]
  have hρ (k : ι) : (1 + |c|)⁻¹ ≤ |(-lam k - c)⁻¹| * (1 + |lam k|) := by
    rw [abs_inv, inv_mul_eq_div, le_div_iff₀ (abs_pos.2 (h0 k)), inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    have h1 := abs_sub (-lam k) c
    rw [abs_neg] at h1
    nlinarith [abs_nonneg (lam k), abs_nonneg c]
  obtain ⟨z, hz, z', hz', w, h1, h2, h3, h4, h5, h6⟩ := hv.exists_smooth_lift
    (M := -hT.baseMap) hR (by positivity) hρ (fun k y => by
      rw [SolvableOperator.baseMap_eq, neg_apply, add_apply, smul_apply, inner_neg_right,
        inner_add_right, inner_smul_right, ContinuousLinearMap.id_apply,
        ← inner_inclusion_basis (hT := hT) h.exists_eigenvector k y]
      ring) h.isOpen h.inclusion_mem_iff h.contDiffOn (fun n y hy => h.inclusion_apply n hy) hU hx
    hx' n
  obtain rfl : w = fun t => hT.embed (m + n) (v t) := funext fun t =>
    hT.injective_inclusion_pow n ((h3 t).trans (hT.inclusion_pow_embed m n (v t)).symm)
  exact ⟨z, hz, z', hz', h1, h2, h4, h5, h6⟩

/-- **Flow lines stay in compact sets** of every order. -/
theorem exists_isCompact (n : ℕ) : ∃ K ⊆ U, IsCompact K ∧ ∀ t, hT.embed (m + n) (v t) ∈ K := by
  obtain ⟨z, hz, z', hz', -, -, h1, h2, -⟩ := h.isFlowLine hv hU hx hx' n
  exact h2.exists_isCompact h1 hz hz'

/-- **Flow lines are bounded with all derivatives** in the time, in every order. -/
theorem isBddFieldPath : IsBddFieldPath hT v := fun n j => by
  obtain ⟨-, -, -, -, -, -, -, -, h1⟩ := h.isFlowLine hv hU hx hx' n
  have h2 := (h1 j).map (hT.inclusion ^ m)
  simp only [add_comm m n, hT.inclusion_pow_embed] at h2
  exact h2

/-- **The limits of a flow line** are smooth, and they are its limits in every order. -/
theorem exists_limits (hc : HasSmoothCore hT) : ∃ w w' : S, hT.embed m w = x ∧ hT.embed m w' = x' ∧
    ∀ n, Tendsto (fun t => hT.embed n (v t)) atBot (𝓝 (hT.embed n w)) ∧
      Tendsto (fun t => hT.embed n (v t)) atTop (𝓝 (hT.embed n w')) := by
  choose z _ z' _ hz hz' _ hn _ using h.isFlowLine hv hU hx hx'
  have h1 {x : Completion S} {z : ℕ → Completion S} (hz : ∀ n, (hT.inclusion ^ n) (z n) = x) :
      ∃ w : S, hT.embed m w = x ∧ ∀ n, hT.embed (m + n) w = z n := by
    obtain ⟨s, rfl⟩ := hc x fun n => ⟨z n, hz n⟩
    obtain ⟨w, rfl⟩ := (hT.shiftEquiv ^ m).surjective s
    exact ⟨w, rfl, fun n => hT.injective_inclusion_pow n (by
      rw [hT.inclusion_pow_embed, hz]
      rfl)⟩
  have h2 {l : Filter ℝ} {w : S} {z : ℕ → Completion S} (hw : ∀ n, hT.embed (m + n) w = z n)
      (hl : ∀ n, Tendsto (fun t => hT.embed (m + n) (v t)) l (𝓝 (z n))) (n : ℕ) :
      Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n w)) := by
    have h3 := ((hT.inclusion ^ m).continuous.tendsto _).comp (hl n)
    simp only [← hw, Function.comp_def, add_comm m n, hT.inclusion_pow_embed] at h3
    exact h3
  obtain ⟨w, hwx, hw⟩ := h1 hz
  obtain ⟨w', hwx', hw'⟩ := h1 hz'
  exact ⟨w, w', hwx, hwx', fun n => ⟨h2 hw (fun n => (hn n).tendsto_atBot) n,
    h2 hw' (fun n => (hn n).tendsto_atTop) n⟩⟩

end IsScaleField

end SemilinearFlow
