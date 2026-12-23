/-
Thin tubes round polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Prism
import Canon.Lemmas.Reidemeister.Polygon
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Thin tubes round a configuration of polygons

At every vertex three offsets span a triangle in a plane that both edges cross in the same
direction.  When the two triangles of every edge look nearly alike across it, the prisms with
offsets scaled by a small factor are injectively parametrised: two points agree only with the same
edge and the same parameters.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.IsTubeFrame`, `LowDimensionalTopology.Tower.Tube.tubePoint`.

## Main results

* `LowDimensionalTopology.Tower.Tube.tubePoint_one`: the prisms meet in their triangles.
* `LowDimensionalTopology.Tower.Tube.eventually_tubePoint_inj`: thin tubes are embedded.
-/

open Set Filter Reidemeister
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Offsets for a tube: flat in planes crossed forwards by both edges, and nearly alike across
every edge. -/
structure IsTubeFrame (next : ι → ι) (v : ι → E) (n : ι → E →ₗ[ℝ] ℝ) (o : ι → Fin 3 → E) :
    Prop where
  /-- The offsets lie in the planes. -/
  flat : ∀ a i, n a (o a i) = 0
  /-- The outgoing edge crosses the plane forwards. -/
  out : ∀ a, 0 < n a (v (next a) - v a)
  /-- The incoming edge crosses the plane forwards. -/
  into : ∀ a, 0 < n (next a) (v (next a) - v a)
  /-- Across an edge both triangles are nearly the reference triangle. -/
  across : ∀ a, ∃ (α : E →ₗ[ℝ] ℝ) (π : E →ₗ[ℝ] ℝ × ℝ), α (v (next a) - v a) = 1 ∧
    π (v (next a) - v a) = 0 ∧
    ∀ i, π (o a i) = refTriangle i ∧ ‖π (o (next a) i) - refTriangle i‖ ≤ 1 / 500

/-- The point of the tube of thickness `ε` with the given parameters over an edge. -/
def tubePoint (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι)
    (p : ℝ × (Fin 3 → ℝ)) : E :=
  prismPoint (v a) (v (next a) - v a) (fun i => ε • o a i) (fun i => ε • o (next a) i) p

/-- At height zero nothing goes up. -/
theorem upperShare_zero {w : Fin 3 → ℝ} (hw : w ∈ weightSet) (i : Fin 3) :
    upperShare (0, w) i = 0 := by
  have h := hw.1
  have hr : shareRest (0, w) i ≤ 0 := by
    have := h 1
    have := h 2
    fin_cases i <;> simp [shareRest] <;> linarith
  rw [upperShare, max_eq_left hr]
  exact min_eq_right (h i)

/-- At height one everything goes up. -/
theorem upperShare_one {w : Fin 3 → ℝ} (hw : w ∈ weightSet) (i : Fin 3) :
    upperShare (1, w) i = w i := by
  obtain ⟨h, hsum, -⟩ := hw
  have hr : w i ≤ shareRest (1, w) i := by
    have := h 0
    have := h 1
    have := h 2
    fin_cases i <;> simp [shareRest] <;> linarith
  exact min_eq_left (hr.trans (le_max_right _ _))

/-- **Consecutive prisms meet in their triangle.** -/
theorem tubePoint_one (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι)
    {w : Fin 3 → ℝ} (hw : w ∈ weightSet) :
    tubePoint next v o ε a (1, w) = tubePoint next v o ε (next a) (0, w) := by
  simp [tubePoint, prismPoint, upperShare_one hw, upperShare_zero hw]

/-- The middle of the tube is the polygon. -/
theorem tubePoint_centre (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι) (s : ℝ) :
    tubePoint next v o ε a (s, 0) = edgePoint next v a s := by
  have h : ∀ i, upperShare (s, (0 : Fin 3 → ℝ)) i = 0 := fun i =>
    le_antisymm (min_le_left _ _) (le_min le_rfl (le_max_left _ _))
  simp [tubePoint, prismPoint, h, edgePoint_eq_add]

/-- A point of the tube is near the point of the edge at its height. -/
theorem norm_tubePoint_sub_le (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι)
    {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) :
    ‖tubePoint next v o ε a p - edgePoint next v a p.1‖ ≤
      |ε| * ∑ i, (‖o a i‖ + ‖o (next a) i‖) := by
  rw [edgePoint_eq_add, tubePoint, prismPoint, add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨h0, h1⟩ := upperShare_mem hp i
  have hw : p.2 i ≤ 1 := by
    have := hp.2.1 0
    have := hp.2.1 1
    have := hp.2.1 2
    have := hp.2.2.1
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> linarith
  refine (norm_add_le _ _).trans ?_
  rw [smul_smul, smul_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_mul, mul_add]
  gcongr
  · exact mul_le_of_le_one_left (abs_nonneg ε) (abs_le.2 ⟨by linarith, by linarith⟩)
  · exact mul_le_of_le_one_left (abs_nonneg ε) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A small multiple is small. -/
theorem eventually_mul_lt {c K : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε| * K < c := by
  have h : Continuous fun ε : ℝ => |ε| * K := by fun_prop
  exact nhdsWithin_le_nhds ((h.tendsto 0).eventually_lt_const (by simpa using hc))

variable [Finite ι]

/-- **Thin tubes are embedded.** -/
theorem eventually_tubePoint_inj {next : ι → ι} (hnext : Function.Injective next) {v : ι → E}
    (hv : IsEmbedded next v) {n : ι → E →ₗ[ℝ] ℝ} {o : ι → Fin 3 → E}
    (hfr : IsTubeFrame next v n o) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, ∀ p ∈ PrismParam, ∀ q ∈ PrismParam, p.1 < 1 → q.1 < 1 →
      tubePoint next v o ε a p = tubePoint next v o ε b q → a = b ∧ p = q := by
  classical
  -- one prism
  have hself : ∀ a, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      InjOn (tubePoint next v o ε a) PrismParam := fun a => by
    obtain ⟨α, π, hα, hπ, hπo⟩ := hfr.across a
    have h₁ := fun i => eventually_mul_lt (K := |α (o a i)|) (show (0 : ℝ) < 1 / 500 by norm_num)
    have h₂ := fun i => eventually_mul_lt (K := |α (o (next a) i)|)
      (show (0 : ℝ) < 1 / 500 by norm_num)
    filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂, self_mem_nhdsWithin]
      with ε hε₁ hε₂ hε
    have hε0 : ε ≠ 0 := (mem_Ioi.1 hε).ne'
    exact prismPoint_injOn (π := ε⁻¹ • π) hα (by simp [hπ]) le_rfl
      (fun i => by simpa [abs_mul] using (hε₁ i).le) (fun i => by simpa [abs_mul] using (hε₂ i).le)
      (fun i => by simp [smul_smul, mul_inv_cancel₀ hε0, (hπo i).1])
      fun i => by simpa [smul_smul, mul_inv_cancel₀ hε0] using (hπo i).2
  -- consecutive prisms are on the two sides of their plane
  have hnext' : ∀ a, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ PrismParam, ∀ q ∈ PrismParam, p.1 < 1 →
      tubePoint next v o ε a p ≠ tubePoint next v o ε (next a) q := fun a => by
    have h₁ := fun i => eventually_mul_lt (K := |n (next a) (o a i)|) (hfr.into a)
    have h₂ := fun i => eventually_mul_lt (K := |n (next a) (o (next (next a)) i)|)
      (hfr.out (next a))
    filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂] with ε hε₁ hε₂ p hp q hq hp1 heq
    obtain ⟨K, hK, hK'⟩ : ∃ K, (∀ i, |n (next a) (ε • o a i)| ≤ K) ∧
        K < n (next a) (v (next a) - v a) := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i => |n (next a) (ε • o a i)|,
        fun i => Finset.le_sup' (fun i => |n (next a) (ε • o a i)|) (Finset.mem_univ i),
        (Finset.sup'_lt_iff _).2 fun i _ => ?_⟩
      simpa [abs_mul] using hε₁ i
    obtain ⟨L, hL, hL'⟩ : ∃ L, (∀ i, |n (next a) (ε • o (next (next a)) i)| ≤ L) ∧
        L < n (next a) (v (next (next a)) - v (next a)) := by
      refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i =>
          |n (next a) (ε • o (next (next a)) i)|,
        fun i => Finset.le_sup' (fun i => |n (next a) (ε • o (next (next a)) i)|)
          (Finset.mem_univ i), (Finset.sup'_lt_iff _).2 fun i _ => ?_⟩
      simpa [abs_mul] using hε₂ i
    have hlo := map_prismPoint_le (q := v a) (d := v (next a) - v a)
      (o' := fun i => ε • o (next a) i) hK (fun i => by simp [hfr.flat]) hp
    have hup := le_map_prismPoint (q := v (next a)) (d := v (next (next a)) - v (next a))
      (o := fun i => ε • o (next a) i) (fun i => by simp [hfr.flat]) hL hq
    rw [add_sub_cancel] at hlo
    simp only [tubePoint] at heq
    rw [heq] at hlo
    have := mul_pos (sub_pos.2 hp1) (sub_pos.2 hK')
    have := mul_nonneg hq.1.1 (sub_pos.2 hL').le
    linarith
  -- other prisms are apart
  have hfar : ∀ a b, a ≠ b → next a ≠ b → next b ≠ a → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ p ∈ PrismParam, ∀ q ∈ PrismParam,
        tubePoint next v o ε a p ≠ tubePoint next v o ε b q := fun a b h h₁ h₂ => by
    have hc : ∀ c, IsCompact (segment ℝ (v c) (v (next c))) := fun c => by
      rw [← convexHull_pair]
      exact (toFinite _).isCompact_convexHull ℝ
    obtain ⟨δ, hδ, hdist⟩ := Metric.exists_pos_forall_lt_edist (hc a) (hc b).isClosed
      (((isEmbedded_iff hnext v).1 hv).2.1 a b h h₁ h₂)
    filter_upwards [eventually_mul_lt (K := (∑ i, (‖o a i‖ + ‖o (next a) i‖)) +
      ∑ i, (‖o b i‖ + ‖o (next b) i‖)) (NNReal.coe_pos.2 hδ)] with ε hε p hp q hq heq
    have hd := hdist _ (edgePoint_mem_segment next v a hp.1) _
      (edgePoint_mem_segment next v b hq.1)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg δ.coe_nonneg, dist_eq_norm] at hd
    have hA := norm_tubePoint_sub_le next v o ε a hp
    have hB := norm_tubePoint_sub_le next v o ε b hq
    rw [heq] at hA
    rw [norm_sub_rev] at hA
    have := norm_sub_le_norm_sub_add_norm_sub (edgePoint next v a p.1)
      (tubePoint next v o ε b q) (edgePoint next v b q.1)
    rw [mul_add] at hε
    linarith
  have hfar' : ∀ a b, ∀ᶠ ε in 𝓝[>] (0 : ℝ), a ≠ b → next a ≠ b → next b ≠ a →
      ∀ p ∈ PrismParam, ∀ q ∈ PrismParam,
        tubePoint next v o ε a p ≠ tubePoint next v o ε b q := fun a b => by
    by_cases h : a ≠ b ∧ next a ≠ b ∧ next b ≠ a
    · exact (hfar a b h.1 h.2.1 h.2.2).mono fun ε hε _ _ _ => hε
    · exact Eventually.of_forall fun ε h₀ h₁ h₂ => absurd ⟨h₀, h₁, h₂⟩ h
  filter_upwards [eventually_all.2 hself, eventually_all.2 hnext',
    eventually_all.2 fun a => eventually_all.2 (hfar' a)]
    with ε h1 h2 h3 a b p hp q hq hp1 hq1 heq
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, h1 a hp hq heq⟩
  by_cases hb : next a = b
  · subst hb
    exact absurd heq (h2 a p hp q hq hp1)
  by_cases ha : next b = a
  · subst ha
    exact absurd heq.symm (h2 b q hq p hp hq1)
  exact absurd heq (h3 a b hab hb ha p hp q hq)

end LowDimensionalTopology.Tower.Tube
