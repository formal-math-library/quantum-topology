/-
The parallels of the cores along the edges of their integer polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreCurves
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.StillEdges

/-!
# Parallels along their edges

A parallel of a core is the core moved by a multiple of the field.  In fine units it follows the
shifted integer polygon: it is straight between the turns and near a vertex during one, and on the
edges off the moved bore, as at the ends of the passages, the map of the profiles moves nothing.

## Main definitions and results

* `FarFloer.HaydenSundberg.coreParallel`, `FarFloer.HaydenSundberg.exists_parallel_breaks`.
* `FarFloer.HaydenSundberg.profilePlace_eventuallyEq_of_not_moved`.
-/

open Set Filter Knot.PolygonChain
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The core moved by `h` times the field. -/
def coreParallel (h : ℤ) (i : Fin 2) (t : ℝ) : E3 :=
  pairCore i t + (h : ℝ) • pairCoreField

/-- The parallels are smooth. -/
theorem contDiff_coreParallel (h : ℤ) (i : Fin 2) : ContDiff ℝ ∞ (coreParallel h i) :=
  (contDiff_pairCore i).add contDiff_const

/-- They are closed. -/
theorem periodic_coreParallel (h : ℤ) (i : Fin 2) :
    Function.Periodic (coreParallel h i) (2 * Real.pi) := fun t => by
  rw [coreParallel, coreParallel, periodic_pairCore i t]

/-- They move as the cores do. -/
theorem deriv_coreParallel (h : ℤ) (i : Fin 2) (t : ℝ) :
    deriv (coreParallel h i) t = deriv (pairCore i) t :=
  deriv_add_const _

/-- They lie in the region that is placed. -/
theorem coreParallel_mem_region {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1]) (i : Fin 2) (t : ℝ) :
    coreParallel h i t ∈ pairSheet.modelRegion := by
  refine pairCore_mem_region i t ?_
  rcases List.mem_pair.1 hh with rfl | rfl <;> norm_num

/-- The time on the scale of the edges. -/
def edgeTime (i : Fin 2) (t : ℝ) : ℝ :=
  t * (pairCorePolygons i).length / (2 * Real.pi)

/-- The time at which the scale of the edges shows `x`. -/
def timeOfEdge (i : Fin 2) (x : ℝ) : ℝ :=
  x * (2 * Real.pi) / (pairCorePolygons i).length

/-- The two scales are inverse to each other. -/
theorem edgeTime_timeOfEdge (i : Fin 2) (x : ℝ) : edgeTime i (timeOfEdge i x) = x := by
  have : ((pairCorePolygons i).length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (length_pairCorePolygons_pos i).ne'
  rw [edgeTime, timeOfEdge]
  field_simp

/-- The two scales increase together. -/
theorem edgeTime_le_iff {i : Fin 2} {t t' : ℝ} : edgeTime i t ≤ edgeTime i t' ↔ t ≤ t' := by
  have : (0 : ℝ) < (pairCorePolygons i).length := Nat.cast_pos.2 (length_pairCorePolygons_pos i)
  rw [edgeTime, edgeTime, div_le_div_iff_of_pos_right Real.two_pi_pos, mul_le_mul_iff_left₀ this]

/-- The same, strictly. -/
theorem edgeTime_lt_iff {i : Fin 2} {t t' : ℝ} : edgeTime i t < edgeTime i t' ↔ t < t' := by
  rw [← not_le, edgeTime_le_iff, not_le]

/-- The vertices of a shifted core in space. -/
theorem coreVertex_add_field {h : ℤ} {i : Fin 2} (k : ℕ) :
    coreVertex i k + (h : ℝ) • pairCoreField =
      point (1/4000000000)
        ((shiftedCore h i).getD (k % (pairCorePolygons i).length) (0, 0, 0)) := by
  have hk := Nat.mod_lt k (length_pairCorePolygons_pos i)
  rw [coreVertex, cyclicPoint, ← Int.natCast_emod, Int.toNat_natCast, shiftedCore,
    List.getD_eq_getElem _ _ hk,
    List.getD_eq_getElem _ _ (show _ < (List.map _ _).length by rwa [List.length_map]),
    List.getElem_map]
  ext j
  fin_cases j <;> simp [pairCoreField, point] <;> ring

/-- The ends of an edge in space. -/
theorem coreVertex_edge {h : ℤ} {i : Fin 2} {k : ℕ} (hk : k < (pairCorePolygons i).length) :
    coreVertex i k + (h : ℝ) • pairCoreField = point (1/4000000000) (edgeStart h i k) ∧
      coreVertex i ((k : ℤ) + 1) + (h : ℝ) • pairCoreField =
        point (1/4000000000) (edgeEnd h i k) := by
  have hlen : (shiftedCore h i).length = (pairCorePolygons i).length := List.length_map _
  refine ⟨by rw [coreVertex_add_field, Nat.mod_eq_of_lt hk, edgeStart], ?_⟩
  rw [← Nat.cast_one, ← Nat.cast_add, coreVertex_add_field, edgeEnd, hlen]

/-- An edge in space, as the difference of its ends. -/
theorem coreVertex_sub {h : ℤ} {i : Fin 2} {k : ℕ} (hk : k < (pairCorePolygons i).length) :
    coreVertex i ((k : ℤ) + 1) - coreVertex i k =
      point (1/4000000000) (edgeEnd h i k) - point (1/4000000000) (edgeStart h i k) := by
  rw [← (coreVertex_edge (h := h) hk).1, ← (coreVertex_edge (h := h) hk).2]
  abel

/-- **Breaks of a parallel**: within less than the radius of the vertices, near the edge between
two, and with a direction that advances on two edges in a row and on the velocity between three
breaks. -/
theorem exists_parallel_breaks : ∃ e : Fin 2 → ℤ → ℝ, (∀ i k, e i k < e i (k + 1)) ∧
    (∀ i k, e i (k + (pairCorePolygons i).length) = e i k + 2 * Real.pi) ∧
    (∀ i k, |edgeTime i (e i k) - k| < pairRounding) ∧
    (∀ (h : ℤ) (i : Fin 2) (k : ℕ), k < (pairCorePolygons i).length →
      ∀ t ∈ Icc (e i k) (e i (k + 1)), ∃ x ∈ segment ℝ (point (1/4000000000) (edgeStart h i k))
        (point (1/4000000000) (edgeEnd h i k)), ‖coreParallel h i t - x‖ ≤ 1/10000000) ∧
    ∀ (h : ℤ) (i : Fin 2) (k : ℤ), ∃ w : E3, 0 < ⟪coreVertex i (k + 1) - coreVertex i k, w⟫_ℝ ∧
      0 < ⟪coreVertex i (k + 2) - coreVertex i (k + 1), w⟫_ℝ ∧
      ∀ t ∈ Icc (e i k) (e i (k + 2)), 0 < ⟪deriv (coreParallel h i) t, w⟫_ℝ := by
  obtain ⟨e, hlt, hper, hnear, -, hturn, hρ⟩ := exists_pairCore_breaks
  refine ⟨e, hlt, hper, hρ, fun h i k hk t ht => ?_, fun h i k => ?_⟩
  · obtain ⟨x, hx, hd⟩ := hnear i k t ht
    refine ⟨x + (h : ℝ) • pairCoreField, ?_, by rwa [coreParallel, add_sub_add_right_eq_sub]⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← (coreVertex_edge hk).1, ← (coreVertex_edge hk).2]
    conv_rhs => rw [← one_smul ℝ ((h : ℝ) • pairCoreField), ← hab]
    module
  · obtain ⟨w, -, h₁, h₂, hw⟩ := hturn i k
    exact ⟨w, h₁, h₂, fun t ht => by rw [deriv_coreParallel]; exact hw t ht⟩

/-- Between two turns a parallel is straight. -/
theorem coreParallel_eq_line {h : ℤ} {i : Fin 2} {k : ℕ} (hk : k < (pairCorePolygons i).length)
    {t : ℝ} (ht : edgeTime i t ∈ Icc (k + pairRounding) (k + 1 - pairRounding)) :
    coreParallel h i t = point (1/4000000000) (edgeStart h i k) + (edgeTime i t - k) •
      (point (1/4000000000) (edgeEnd h i k) - point (1/4000000000) (edgeStart h i k)) := by
  rw [coreParallel, pairCore_eq_line i k (by exact_mod_cast ht), coreVertex_sub (h := h) hk,
    ← (coreVertex_edge hk).1, edgeTime]
  push_cast
  abel

/-- During a turn a parallel is near its vertex. -/
theorem norm_coreParallel_sub_vertex_le (h : ℤ) (i : Fin 2) (k : ℤ) {t : ℝ}
    (ht : |edgeTime i t - k| ≤ pairRounding) :
    ‖coreParallel h i t - (coreVertex i k + (h : ℝ) • pairCoreField)‖ ≤ 1/10000000 := by
  obtain ⟨hρ, hρ4⟩ := pairRounding_mem
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  rw [coreParallel, add_sub_add_right_eq_sub, pairCore, ← edgeTime,
    cornerRun_eq_piece hρ hρ4 (k := k) (ht.trans_lt (by linarith)), cornerPiece]
  obtain ⟨a₀, a₁⟩ := softRamp_mem hρ (s := edgeTime i t - k) h₂
  obtain ⟨b₀, b₁⟩ := softRamp_mem hρ (s := (k : ℝ) - edgeTime i t) (by linarith)
  rw [add_sub_assoc, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg a₀, Real.norm_of_nonneg b₀]
  have hk := norm_coreVertex_sub_le i (k - 1)
  rw [sub_add_cancel] at hk
  have hr : pairRounding = 1/1000000000000 := rfl
  linarith [mul_le_mul a₁ (norm_coreVertex_sub_le i k) (norm_nonneg _) hρ.le,
    mul_le_mul b₁ hk (norm_nonneg _) hρ.le, hr]

/-- **Near an edge off the moved bore the map of the profiles moves nothing.** -/
theorem profilePlace_eventuallyEq_of_not_moved {s i : Fin 2} {h : ℤ} (hh : h ∈ [(-1 : ℤ), 1])
    {k : ℕ} (hk : k < (pairCorePolygons i).length) (hmv : k ∉ movedPassages s i) {p q : E3}
    (hq : q ∈ segment ℝ (point (1/4000000000) (edgeStart h i k))
      (point (1/4000000000) (edgeEnd h i k)))
    (hp : ‖p - q‖ ≤ 1/10000000) : profilePlace s =ᶠ[𝓝 p] id :=
  (((stillEdge_shiftedCore s i h hh ⟨k, by rwa [shiftedCore, List.length_map]⟩).resolve_left
    hmv).profilePlace_eventuallyEq hq (hp.trans (by norm_num)))

end FarFloer.HaydenSundberg

end
