import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Linear maps cut off around centres

A linear map times a bump around a centre is a change of space that is linear near the centre,
vanishes away from it, and has a Lipschitz constant proportional to the norm of the map, however
small the bump is.  Sums over separated centres keep these properties.  They depend smoothly on
the point, continuously on the maps and centres.

## Main definitions

* `HigherFusion.Bead.bumpWeight δ b y`: the bump of radius `δ` around `b`.
* `HigherFusion.Bead.bumpSum δ B A y`: the sum of the cut off maps.

## Main results

* `HigherFusion.Bead.exists_bumpSum_lipschitz`: the Lipschitz constant.
* `HigherFusion.Bead.bumpSum_eq_near`: near a centre the sum is linear.
* `HigherFusion.Bead.isSmoothAlongFibres_of_forall_exists_subtype`: smoothness along fibres is
  local in the parameter.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology ContDiff NNReal

noncomputable section

namespace HigherFusion.Bead

variable {E : Type} [NormedAddCommGroup E]

/-- The centres are separated by more than twice the radius. -/
def IsSeparated (δ : ℝ) (B : Finset E) : Prop :=
  ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 2 * δ < ‖b - b'‖

/-- At most one centre is within the radius of a point. -/
theorem IsSeparated.eq {δ : ℝ} {B : Finset E} (h : IsSeparated δ B)
    {b b' y : E} (hb : b ∈ B) (hb' : b' ∈ B) (hy : ‖y - b‖ ≤ δ) (hy' : ‖y - b'‖ ≤ δ) : b = b' := by
  by_contra hne
  refine (h b hb b' hb' hne).not_ge ((norm_sub_le_norm_sub_add_norm_sub b y b').trans ?_)
  rw [norm_sub_rev b y]
  linarith

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The bump one on the ball of radius one half and zero outside that of radius one. -/
def unitBump (E : Type) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, one_half_pos, one_half_lt_one⟩

/-- The bump of radius `δ` around a centre. -/
def bumpWeight (δ : ℝ) (b y : E) : ℝ :=
  (unitBump E) (δ⁻¹ • (y - b))

/-- It is zero outside the ball. -/
theorem bumpWeight_eq_zero {δ : ℝ} (hδ : 0 < δ) {b y : E} (h : δ ≤ ‖y - b‖) :
    bumpWeight δ b y = 0 := by
  refine ContDiffBump.zero_of_le_dist _ ?_
  change (1 : ℝ) ≤ dist (δ⁻¹ • (y - b)) 0
  rwa [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, le_inv_mul_iff₀ hδ, mul_one]

/-- It is one at the centre, and near it. -/
theorem eventually_bumpWeight_eq_one (δ : ℝ) (b : E) :
    ∀ᶠ y in 𝓝 b, bumpWeight δ b y = 1 := by
  have hc : Continuous fun y ↦ δ⁻¹ • (y - b) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (t := Metric.closedBall (0 : E) (1 / 2))
    (by simpa using Metric.closedBall_mem_nhds (0 : E) one_half_pos)] with y hy
  exact ContDiffBump.one_of_mem_closedBall _ (show δ⁻¹ • (y - b) ∈ _ from hy)

/-- It depends smoothly on the point and the centre. -/
theorem contDiff_bumpWeight (δ : ℝ) :
    ContDiff ℝ ∞ fun p : E × E ↦ bumpWeight δ p.1 p.2 :=
  (ContDiffBump.contDiff (unitBump E)).comp
    ((contDiff_snd.sub contDiff_fst).const_smul δ⁻¹)

/-- The sum over the centres of the maps cut off around them. -/
def bumpSum (δ : ℝ) (B : Finset E) (A : E → E →L[ℝ] E) (y : E) : E :=
  ∑ b ∈ B, A b (bumpWeight δ b y • (y - b))

/-- The sum at a point over the one centre within the radius. -/
theorem bumpSum_eq {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (h : IsSeparated δ B) {b y : E}
    (hb : b ∈ B) (hy : ‖y - b‖ ≤ δ) (A : E → E →L[ℝ] E) :
    bumpSum δ B A y = A b (bumpWeight δ b y • (y - b)) := by
  refine Finset.sum_eq_single b (fun b' hb' hne ↦ ?_) fun h' ↦ absurd hb h'
  rw [bumpWeight_eq_zero hδ (not_le.1 fun hle ↦ hne (h.eq hb' hb hle hy)).le, zero_smul, map_zero]

/-- It is zero at the centres. -/
theorem bumpSum_centre {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (h : IsSeparated δ B) {b : E}
    (hb : b ∈ B) (A : E → E →L[ℝ] E) : bumpSum δ B A b = 0 := by
  rw [bumpSum_eq hδ h hb (by rw [sub_self, norm_zero]; exact hδ.le), sub_self, smul_zero, map_zero]

/-- Near a centre it is its map. -/
theorem bumpSum_eq_near {δ : ℝ} (hδ : 0 < δ) {B : Finset E} (h : IsSeparated δ B) {b : E}
    (hb : b ∈ B) (A : E → E →L[ℝ] E) :
    (fun y ↦ bumpSum δ B A y) =ᶠ[𝓝 b] fun y ↦ A b (y - b) := by
  filter_upwards [eventually_bumpWeight_eq_one δ b, Metric.closedBall_mem_nhds b hδ] with y h₁ h₂
  rw [bumpSum_eq hδ h hb (by rwa [← dist_eq_norm]) A, h₁, one_smul]

/-- Away from the centres it vanishes. -/
theorem bumpSum_eq_zero {δ : ℝ} (hδ : 0 < δ) {B : Finset E} {y : E}
    (h : ∀ b ∈ B, δ ≤ ‖y - b‖) (A : E → E →L[ℝ] E) : bumpSum δ B A y = 0 :=
  Finset.sum_eq_zero fun b hb ↦ by rw [bumpWeight_eq_zero hδ (h b hb), zero_smul, map_zero]

/-- It is bounded by the maps times the radius. -/
theorem norm_bumpSum_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) {B : Finset E} (h : IsSeparated δ B)
    {A : E → E →L[ℝ] E} (hA : ∀ b ∈ B, ‖A b‖ ≤ η) (y : E) : ‖bumpSum δ B A y‖ ≤ η * δ := by
  by_cases hy : ∃ b ∈ B, ‖y - b‖ ≤ δ
  · obtain ⟨b, hb, hby⟩ := hy
    rw [bumpSum_eq hδ h hb hby]
    refine ((A b).le_of_opNorm_le (hA b hb) _).trans (mul_le_mul_of_nonneg_left ?_ hη)
    rw [norm_smul, bumpWeight, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContDiffBump.le_one _)).trans hby
  · rw [bumpSum_eq_zero hδ fun b hb ↦ (not_le.1 fun hle ↦ hy ⟨b, hb, hle⟩).le, norm_zero]
    positivity

/-- **The Lipschitz constant** does not depend on the radius. -/
theorem exists_bumpSum_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ {δ η : ℝ}, 0 < δ → 0 ≤ η →
    ∀ {B : Finset E}, IsSeparated δ B → ∀ {A : E → E →L[ℝ] E}, (∀ b ∈ B, ‖A b‖ ≤ η) →
      ∀ y y', ‖bumpSum δ B A y - bumpSum δ B A y'‖ ≤ L * η * ‖y - y'‖ := by
  classical
  obtain ⟨L, hL⟩ := ((unitBump E).contDiff.smul (contDiff_id (𝕜 := ℝ)
    (n := ∞))).lipschitzWith_of_hasCompactSupport ((unitBump E).hasCompactSupport.smul_right)
      (by simp)
  refine ⟨2 * L, by positivity, fun {δ η} hδ hη {B} h {A} hA y y' ↦ ?_⟩
  have hterm : ∀ b : E, ‖bumpWeight δ b y • (y - b) - bumpWeight δ b y' • (y' - b)‖ ≤
      L * ‖y - y'‖ := fun b ↦ by
    have hs : ∀ z : E, bumpWeight δ b z • (z - b) =
        δ • ((unitBump E) (δ⁻¹ • (z - b)) • δ⁻¹ • (z - b)) := fun z ↦ by
      rw [smul_comm δ, smul_inv_smul₀ hδ.ne']
      rfl
    rw [hs, hs, ← smul_sub, norm_smul, Real.norm_of_nonneg hδ.le]
    refine (mul_le_mul_of_nonneg_left (hL.norm_sub_le (δ⁻¹ • (y - b)) (δ⁻¹ • (y' - b)))
      hδ.le).trans_eq ?_
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, sub_sub_sub_cancel_right]
    field_simp
  let N : E → Finset E := fun z ↦ B.filter fun b ↦ ‖z - b‖ < δ
  have hN : ∀ z, (N z).card ≤ 1 := fun z ↦ Finset.card_le_one.2 fun b hb b' hb' ↦ by
    simp only [N, Finset.mem_filter] at hb hb'
    exact h.eq hb.1 hb'.1 hb.2.le hb'.2.le
  have hsum : bumpSum δ B A y - bumpSum δ B A y' = ∑ b ∈ N y ∪ N y',
      A b (bumpWeight δ b y • (y - b) - bumpWeight δ b y' • (y' - b)) := by
    simp only [bumpSum, ← Finset.sum_sub_distrib, ← map_sub]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun b hb hb' ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_lt] at hb'
    rw [bumpWeight_eq_zero hδ (hb'.1 hb), bumpWeight_eq_zero hδ (hb'.2 hb)]
    simp
  rw [hsum]
  refine (norm_sum_le_of_le _ fun b hb ↦ (A b).le_of_opNorm_le (hA b ?_) _ |>.trans
    (mul_le_mul_of_nonneg_left (hterm b) hη)).trans ?_
  · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) hb
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((N y ∪ N y').card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add (hN y) (hN y'))
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

/-- **Smoothness along fibres is local in the parameter.** -/
theorem isSmoothAlongFibres_of_forall_exists_subtype {V W : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Type} [TopologicalSpace P]
    {f : V × P → W} (h : ∀ s, ∃ U : Set P, IsOpen U ∧ s ∈ U ∧
      IsSmoothAlongFibres (fun q : V × U ↦ f (q.1, (q.2 : P))) univ) :
    IsSmoothAlongFibres f univ := by
  refine ⟨fun q _ ↦ ?_, fun i ↦ continuousOn_univ.2 (continuous_iff_continuousAt.2 fun q ↦ ?_)⟩
  · obtain ⟨U, -, hqU, hU⟩ := h q.2
    exact hU.1 (q.1, ⟨q.2, hqU⟩) trivial
  · obtain ⟨U, hUo, hqU, hU⟩ := h q.2
    have hc := (continuousOn_univ.1 (hU.2 i)).continuousAt (x := (q.1, (⟨q.2, hqU⟩ : U)))
    exact ((Topology.IsOpenEmbedding.id.prodMap hUo.isOpenEmbedding_subtypeVal).continuousAt_iff
      (g := fun p : V × P ↦ iteratedFDeriv ℝ i (fun e ↦ f (e, p.2)) p.1)).1 hc

end HigherFusion.Bead

end
