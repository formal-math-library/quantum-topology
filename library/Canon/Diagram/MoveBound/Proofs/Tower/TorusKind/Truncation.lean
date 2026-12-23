/-
A truncation of the coned space that holds all middles of the gaps of flat coordinates.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedCollapse
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.EdgePoints
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary

/-!
# The truncation for flat coordinates

Cut the coned space off so high at the apexes that every point with all corner levels a half or
more lies below.  Along a collar it is then the manifold, and the part strictly below goes to the
interior, so that product sides in the manifold become product sides below the cut.

* `LowDimensionalTopology.Tower.exists_apexWeight_lt_of_cornerLevel`: a cut above all middles of gaps.
* `LowDimensionalTopology.Tower.exists_interiorHomeomorph`: below a cut is the interior.
-/

open Set NormalSurfaces NormalSurface
open Port (IsPLManifoldSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- Points with all corner levels a half or more keep away from the apexes. -/
theorem exists_apexWeight_lt_of_cornerLevel (x : Fin (conedTets hK).card × Fin 10 → ℕ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ t (y : stdSimplex ℝ (Fin 4)),
      (∀ a, 1 / 2 ≤ cornerLevel x t a y) →
        apexWeight hK hX (Quot.mk _ ⟨t, y⟩) < b := by
  classical
  obtain ⟨N, hN⟩ := (Set.finite_range fun p : Fin (conedTets hK).card × Fin 4 × Fin 4 =>
    edgeGaps x p.1 p.2.1 p.2.2).bddAbove
  have hpos : (0 : ℝ) < 2 * N + 2 := by positivity
  refine ⟨1 - 1 / (2 * N + 2), ?_, by linarith [one_div_pos.2 hpos], fun t y hy => ?_⟩
  · rw [sub_pos, div_lt_one hpos]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  show ∑ i, (y : Fin 4 → ℝ) i • (conedVertex hK hX t i).elim (1 : ℝ) (fun _ => 0) < _
  have h1 : (0 : ℝ) < 1 - 1 / (2 * N + 2) := by
    rw [sub_pos, div_lt_one hpos]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  by_cases hn : ∃ i, conedVertex hK hX t i = none
  · obtain ⟨i, hi⟩ := hn
    rw [Finset.sum_eq_single i (fun b _ hb => by
      cases h : conedVertex hK hX t b with
      | none => exact absurd (conedVertex_injective hK hX t (h.trans hi.symm)) hb
      | some a => simp) (by simp), hi]
    refine (mul_one _).trans_lt ?_
    have hle : cornerLevel x t i y ≤ (1 - (y : Fin 4 → ℝ) i) * N := by
      rw [cornerLevel, ← coord_sum y, sub_mul, Finset.sum_mul, ← Finset.sum_erase_eq_sub
        (Finset.mem_univ i), ← Finset.sum_erase Finset.univ (a := i)
          (f := fun b => (y : Fin 4 → ℝ) b * edgeGaps x t i b) (by simp [edgeGaps_self])]
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (coord_nonneg y b)
      exact Nat.cast_le.2 (hN (mem_range_self (t, i, b)))
    by_contra hlt
    have h2 : 1 - (y : Fin 4 → ℝ) i ≤ 1 / (2 * N + 2) := by linarith [not_lt.1 hlt]
    have h3 : (1 / (2 * (N : ℝ) + 2)) * N < 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hpos]
      linarith
    have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) N)
    linarith [hy i]
  · refine lt_of_eq_of_lt (Finset.sum_eq_zero fun i _ => ?_) h1
    cases h : conedVertex hK hX t i with
    | none => exact absurd ⟨i, h⟩ hn
    | some a => simp

variable {hK hX} in
/-- **The part strictly below the cut is the interior.** -/
theorem exists_interiorHomeomorph {b : ℝ} (e : {z // apexWeight hK hX z ≤ b} ≃ₜ K.space)
    (hfr : ∀ z, (e z : EuclideanSpace ℝ (Fin 3)) ∈ frontier K.space ↔
      apexWeight hK hX z = b) :
    ∃ e' : {z | apexWeight hK hX z < b} ≃ₜ Canon.manifoldInterior 3 K.space,
      ∀ z : {z | apexWeight hK hX z < b}, (e' z : K.space) = e ⟨z.1, le_of_lt z.2⟩ := by
  have hint : ∀ z, e z ∈ Canon.manifoldInterior 3 K.space ↔ apexWeight hK hX z < b := fun z => by
    have hcl : IsClosed K.space :=
      hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
    rw [← not_iff_not, not_lt, le_iff_eq_or_lt, eq_comm, or_iff_left z.2.not_gt, ← hfr z,
      ← Canon.image_manifoldBoundary_eq_frontier (n := 3) (by simp) hcl,
      Subtype.val_injective.mem_set_image]
    exact Iff.rfl
  exact ⟨{
    toFun := fun z => ⟨e ⟨z.1, le_of_lt z.2⟩, (hint _).2 z.2⟩
    invFun := fun p => ⟨(e.symm p.1).1, (hint _).1 (by rw [e.apply_symm_apply]; exact p.2)⟩
    left_inv := fun z => Subtype.ext (by simp)
    right_inv := fun p => Subtype.ext (by simp)
    continuous_toFun := (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _ },
    fun z => rfl⟩

end LowDimensionalTopology.Tower

end
