/-
Edges of the cores near which the map of the profiles moves nothing.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygons
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairBores
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairBundles
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Still edges

The map of the profiles of a side moves only the points of one bore that are less than one from the
sheet.  An edge whose ends lie together beside that bore, or beside the middle of the sweep of the
sheet far enough from it, keeps the points near it still; this is decided by comparisons of
integers, and it holds for all edges of the shifted cores but the passages.

## Main definitions and results

* `FarFloer.HaydenSundberg.StillEdge`,
  `FarFloer.HaydenSundberg.StillEdge.profilePlace_eventuallyEq`.
* `FarFloer.HaydenSundberg.stillEdge_shiftedCore`.
-/

open Set Filter Knot.PolygonChain
open scoped Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The two ends of an edge, in fine units, lie together beside the moving bore: before or after it
along `y`, beyond the sweep of the sheet in `x`, above or below it, or beside the middle of the
sweep on a side of the centre away from the sheet. -/
def StillEdge (s : Fin 2) (A B : Point) : Prop :=
  let U := fineUnit
  let c : ℤ := ![3250, 3550] s
  (A.2.1 ≤ (c - 5) * U ∧ B.2.1 ≤ (c - 5) * U) ∨ ((c + 5) * U ≤ A.2.1 ∧ (c + 5) * U ≤ B.2.1) ∨
    (A.1 ≤ ![331, -52] s * U ∧ B.1 ≤ ![331, -52] s * U) ∨
    (![472, 552] s * U ≤ A.1 ∧ ![472, 552] s * U ≤ B.1) ∨
    (2 * U ≤ A.2.2 ∧ 2 * U ≤ B.2.2) ∨ (A.2.2 ≤ -2 * U ∧ B.2.2 ≤ -2 * U) ∨
    ((20 * A.1 ≤ ![7990, 4961] s * U ∧ 20 * B.1 ≤ ![7990, 4961] s * U) ∧
      (1000 * c - 3) * U ≤ 1000 * A.2.1 ∧ (1000 * c - 3) * U ≤ 1000 * B.2.1) ∨
    ((![8070, 5039] s * U ≤ 20 * A.1 ∧ ![8070, 5039] s * U ≤ 20 * B.1) ∧
      1000 * A.2.1 ≤ (1000 * c + 3) * U ∧ 1000 * B.2.1 ≤ (1000 * c + 3) * U)

instance (s : Fin 2) (A B : Point) : Decidable (StillEdge s A B) := by
  unfold StillEdge
  infer_instance

set_option maxRecDepth 100000 in
/-- The edges off the moved passages are still, checked in one pass over each core. -/
private theorem stillEdge_edgesOf : ∀ (s i : Fin 2), ∀ h ∈ [(-1 : ℤ), 1],
    ((edgesOf (shiftedCore h i)).zipIdx.all fun e =>
      decide (e.2 ∈ movedPassages s i ∨ StillEdge s e.1.1 e.1.2)) = true := by
  decide +kernel

/-- **The edges of the shifted cores other than the moved passages are still.** -/
theorem stillEdge_shiftedCore (s i : Fin 2) (h : ℤ) (hh : h ∈ [(-1 : ℤ), 1])
    (e : Fin (shiftedCore h i).length) : (e : ℕ) ∈ movedPassages s i ∨
      StillEdge s ((shiftedCore h i).getD e (0, 0, 0))
        ((shiftedCore h i).getD ((e + 1) % (shiftedCore h i).length) (0, 0, 0)) := by
  have he : (e : ℕ) < (edgesOf (shiftedCore h i)).zipIdx.length := by simp [edgesOf]
  have := List.all_eq_true.1 (stillEdge_edgesOf s i h hh) _ (List.getElem_mem he)
  rw [List.getD_eq_getElem _ _ e.2, List.getD_eq_getElem _ _ (Nat.mod_lt _ e.pos)]
  simpa [edgesOf, List.getElem_rotate] using this

/-- A bound on both ends in fine units holds near the segment up to the distance. -/
private theorem fine_bound {A B : Point} {p q : E3} {r : ℝ}
    (hq : q ∈ segment ℝ (point (1/4000000000) A) (point (1/4000000000) B)) (hp : ‖p - q‖ ≤ r)
    (i : Fin 3) {d m : ℤ} (hd : 0 < d) :
    (d * (![A.1, A.2.1, A.2.2] i) ≤ m * fineUnit ∧ d * (![B.1, B.2.1, B.2.2] i) ≤ m * fineUnit →
        p i ≤ (m : ℝ) / d + r) ∧
      (m * fineUnit ≤ d * (![A.1, A.2.1, A.2.2] i) ∧ m * fineUnit ≤ d * (![B.1, B.2.1, B.2.2] i) →
        (m : ℝ) / d - r ≤ p i) := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := hq
  have hh := (PiLp.norm_apply_le (p - (α • point (1/4000000000) A + β • point (1/4000000000) B))
    i).trans hp
  rw [PiLp.sub_apply, Real.norm_eq_abs] at hh
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  have hd' : (0 : ℝ) < d := Int.cast_pos.2 hd
  have he : (α • point (1/4000000000) A + β • point (1/4000000000) B) i =
      (α * (![A.1, A.2.1, A.2.2] i : ℤ) + β * (![B.1, B.2.1, B.2.2] i : ℤ)) / 4000000000 := by
    fin_cases i <;> simp [point] <;> ring
  rw [he] at h₁ h₂
  have e : α * ((m : ℝ) * 4000000000) + β * ((m : ℝ) * 4000000000) = m * 4000000000 := by
    rw [← add_mul, hsum, one_mul]
  constructor <;> rintro ⟨a, b⟩ <;> simp only [fineUnit] at a b
  · have a := (Int.cast_le (R := ℝ)).2 a
    have b := (Int.cast_le (R := ℝ)).2 b
    push_cast at a b
    have : (α * (![A.1, A.2.1, A.2.2] i : ℤ) + β * (![B.1, B.2.1, B.2.2] i : ℤ)) / (4000000000 : ℝ)
        ≤ (m : ℝ) / d := by
      rw [div_le_div_iff₀ (by norm_num) hd']
      nlinarith [mul_le_mul_of_nonneg_left a hα, mul_le_mul_of_nonneg_left b hβ]
    linarith
  · have a := (Int.cast_le (R := ℝ)).2 a
    have b := (Int.cast_le (R := ℝ)).2 b
    push_cast at a b
    have : (m : ℝ) / d ≤
        (α * (![A.1, A.2.1, A.2.2] i : ℤ) + β * (![B.1, B.2.1, B.2.2] i : ℤ)) /
          (4000000000 : ℝ) := by
      rw [div_le_div_iff₀ hd' (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left a hα, mul_le_mul_of_nonneg_left b hβ]
    linarith

namespace StillEdge

variable {s : Fin 2} {A B : Point} (h : StillEdge s A B)

include h in
/-- **Near a still edge the map of the profiles moves nothing.** -/
theorem profilePlace_eq {p q : E3}
    (hq : q ∈ segment ℝ (point (1/4000000000) A) (point (1/4000000000) B))
    (hp : ‖p - q‖ ≤ 1/10000) : profilePlace s p = p := by
  by_cases hb : p ∈ pairSheet.boreSet (movingBore s)
  swap
  · exact bundlePlace_of_notMem hb
  rw [← bundlePlace_secondStep_one, bundlePlace_of_mem hb]
  refine (isBundle_secondStep s).bundleMove_eq_self ((one_le_sq_iff_one_le_abs _).2 ?_)
  have hyz : |p 1 - ![3250, 3550] s| < 4 ∧ |p 2| < 1 := by
    have := near_of_holeQ_lt (i := SheetData.boreHole (movingBore s)) hb
    fin_cases s <;>
      simp [pairSheet, movingBore, SheetData.boreHole, sheetPlane_apply] at this ⊢ <;>
      norm_num at this ⊢ <;> exact this
  obtain ⟨hy, hz⟩ := hyz
  rw [abs_lt] at hy hz
  simp only [SheetData.across, pairSheet, div_one, le_abs]
  have c := fun i {d m : ℤ} (hd : 0 < d) => fine_bound (d := d) (m := m) hq hp i hd
  simp only [StillEdge] at h
  rcases h with h | h | h | h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := (c 1 (d := 1) one_pos).1 (by simpa using h)
    fin_cases s <;> norm_num at this hy <;> linarith
  · have := (c 1 (d := 1) one_pos).2 (by simpa using h)
    fin_cases s <;> norm_num at this hy <;> linarith
  · have := (c 0 (d := 1) one_pos).1 (by simpa using h)
    refine Or.inr ?_
    fin_cases s <;> norm_num at this hy ⊢
    · rw [pairX_band (by linarith [hy.1]) (by linarith [hy.2])]
      linarith [rise_mem 3245 3255 (p 1)]
    · rw [pairX_arch (by linarith [hy.1])]
      linarith [rise_mem 3545 3555 (p 1)]
  · have := (c 0 (d := 1) one_pos).2 (by simpa using h)
    refine Or.inl ?_
    fin_cases s <;> norm_num at this hy ⊢
    · rw [pairX_band (by linarith [hy.1]) (by linarith [hy.2])]
      linarith [rise_mem 3245 3255 (p 1)]
    · rw [pairX_arch (by linarith [hy.1])]
      linarith [rise_mem 3545 3555 (p 1)]
  · have := (c 2 (d := 1) (m := 2) one_pos).2 (by simpa using h)
    norm_num at this
    linarith
  · have := (c 2 (d := 1) (m := -2) one_pos).1 (by simpa using h)
    norm_num at this
    linarith
  · have hx := (c 0 (d := 20) (by norm_num)).1 (by simpa using h)
    have hy' := (c 1 (d := 1000) (by norm_num)).2 (by simpa using h')
    refine Or.inr ?_
    fin_cases s <;> norm_num at hx hy' hy ⊢
    · rw [pairX_band (by linarith [hy.1]) (by linarith [hy.2])]
      linarith [(rise_centre (a := 3245) (b := 3255) (t := p 1) (by norm_num)).2 (by linarith)]
    · rw [pairX_arch (by linarith [hy.1])]
      linarith [(rise_centre (a := 3545) (b := 3555) (t := p 1) (by norm_num)).2 (by linarith)]
  · have hx := (c 0 (d := 20) (by norm_num)).2 (by simpa using h)
    have hy' := (c 1 (d := 1000) (by norm_num)).1 (by simpa using h')
    refine Or.inl ?_
    fin_cases s <;> norm_num at hx hy' hy ⊢
    · rw [pairX_band (by linarith [hy.1]) (by linarith [hy.2])]
      linarith [(rise_centre (a := 3245) (b := 3255) (t := p 1) (by norm_num)).1 (by linarith)]
    · rw [pairX_arch (by linarith [hy.1])]
      linarith [(rise_centre (a := 3545) (b := 3555) (t := p 1) (by norm_num)).1 (by linarith)]

include h in
/-- It moves nothing on a neighbourhood of a point near such an edge. -/
theorem profilePlace_eventuallyEq {p q : E3}
    (hq : q ∈ segment ℝ (point (1/4000000000) A) (point (1/4000000000) B))
    (hp : ‖p - q‖ ≤ 1/20000) : profilePlace s =ᶠ[𝓝 p] id := by
  filter_upwards [Metric.ball_mem_nhds p (show (0 : ℝ) < 1/20000 by norm_num)] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact h.profilePlace_eq hq (by linarith [norm_sub_le_norm_sub_add_norm_sub x p q])

end StillEdge

end FarFloer.HaydenSundberg

end
