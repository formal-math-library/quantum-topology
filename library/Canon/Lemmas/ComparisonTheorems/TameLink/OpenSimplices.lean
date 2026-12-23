/-
Homeomorphisms that preserve the simplices of a triangulation.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Basic

/-!
# Points of one open simplex

Two inner points of a simplex of a triangulation correspond to one another under a homeomorphism of
the whole space that preserves every simplex: multiply barycentric coordinates by positive weights
and divide them by their sum.

## Main results

* `ComparisonTheorems.TameLink.exists_homeomorph_of_forall_eq_zero_iff`: the homeomorphism.
-/

open Set AbstractSimplicialComplex

namespace ComparisonTheorems.TameLink

section Weights

variable {ι : Type*} [Fintype ι] {w x : ι → ℝ} {s : Finset ι}

/-- The vector with the coordinates `w i * x i`, divided by their sum. -/
noncomputable def reweigh (w x : ι → ℝ) : ι → ℝ := (∑ j, w j * x j)⁻¹ • (w * x)

/-- The weighted sum of the coordinates of a point of the standard simplex is positive. -/
theorem sum_mul_pos (hw : ∀ i, 0 < w i) (hx : x ∈ stdSimplex ℝ ι) : 0 < ∑ j, w j * x j := by
  refine (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (hx.1 j)).lt_of_ne' fun h => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j).le (hx.1 j)] at h
  refine one_ne_zero (hx.2.symm.trans (Finset.sum_eq_zero fun j hj => ?_))
  exact (mul_eq_zero.1 (h j hj)).resolve_left (hw j).ne'

/-- Weights do not change which coordinates are zero. -/
theorem reweigh_eq_zero_iff (hw : ∀ i, 0 < w i) (hx : x ∈ stdSimplex ℝ ι) {i : ι} :
    reweigh w x i = 0 ↔ x i = 0 := by
  simp [reweigh, (sum_mul_pos hw hx).ne', (hw i).ne']

/-- Weights preserve the closed faces of the standard simplex. -/
theorem reweigh_mem_closedFace (hw : ∀ i, 0 < w i) (hx : x ∈ closedFace s) :
    reweigh w x ∈ closedFace s := by
  have hs := sum_mul_pos hw hx.1
  refine ⟨⟨fun i => mul_nonneg (inv_pos.2 hs).le (mul_nonneg (hw i).le (hx.1.1 i)), ?_⟩,
    fun i hi => (reweigh_eq_zero_iff hw hx.1).2 (hx.2 i hi)⟩
  simp only [reweigh, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']

/-- The inverse weights undo the weights. -/
theorem reweigh_inv_reweigh (hw : ∀ i, 0 < w i) (hx : x ∈ stdSimplex ℝ ι) :
    reweigh w⁻¹ (reweigh w x) = x := by
  have hs := (sum_mul_pos hw hx).ne'
  have h (i : ι) : w⁻¹ i * reweigh w x i = (∑ j, w j * x j)⁻¹ * x i := by
    simp only [reweigh, Pi.smul_apply, Pi.mul_apply, Pi.inv_apply, smul_eq_mul]
    field_simp [(hw i).ne']
  ext i
  rw [reweigh, Pi.smul_apply, Pi.mul_apply, h, Finset.sum_congr rfl fun j _ => h j,
    ← Finset.mul_sum, hx.2, mul_one, inv_inv, smul_eq_mul, mul_inv_cancel_left₀ hs]

end Weights

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- Positive weights give a homeomorphism that preserves every simplex. -/
theorem exists_homeomorph_reweigh {w : Fin T.numVertices → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ g : X ≃ₜ X, (∀ x, (T.toHomeomorph.symm (g x)).1 = reweigh w (T.toHomeomorph.symm x).1) ∧
      ∀ s, g '' T.simplex s = T.simplex s := by
  let R : Set (Fin T.numVertices → ℝ) := ⋃ s ∈ T.faces, closedFace s
  have hR {w : Fin T.numVertices → ℝ} (hw : ∀ i, 0 < w i) (y : R) : reweigh w y.1 ∈ R := by
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    exact mem_iUnion₂.2 ⟨s, hs, reweigh_mem_closedFace hw hy⟩
  have hstd (y : R) := T.complex.realization_subset_stdSimplex y.2
  have hc {w : Fin T.numVertices → ℝ} (hw : ∀ i, 0 < w i) :
      Continuous fun y : R => reweigh w y.1 :=
    ((continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp
      continuous_subtype_val)).inv₀ fun y => (sum_mul_pos hw (hstd y)).ne').smul
      (continuous_const.mul continuous_subtype_val)
  have hw' (i) : 0 < w⁻¹ i := inv_pos.2 (hw i)
  let H : R ≃ₜ R :=
    { toFun := fun y => ⟨_, hR hw y⟩
      invFun := fun y => ⟨_, hR hw' y⟩
      left_inv := fun y => Subtype.ext (reweigh_inv_reweigh hw (hstd y))
      right_inv := fun y => Subtype.ext (by simpa using reweigh_inv_reweigh hw' (hstd y))
      continuous_toFun := (hc hw).subtype_mk _
      continuous_invFun := (hc hw').subtype_mk _ }
  refine ⟨T.toHomeomorph.symm.trans (H.trans T.toHomeomorph), fun x => by simp [H],
    fun s => subset_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨H y, reweigh_mem_closedFace hw hy, by simp⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨H.symm y, reweigh_mem_closedFace hw' hy, rfl⟩, by simp⟩

/-- **Inner points of one simplex.** Two points with the same nonzero barycentric coordinates
correspond under a homeomorphism of the space that preserves every simplex. -/
theorem exists_homeomorph_of_forall_eq_zero_iff {x y : X}
    (h : ∀ i, (T.toHomeomorph.symm x).1 i = 0 ↔ (T.toHomeomorph.symm y).1 i = 0) :
    ∃ g : X ≃ₜ X, g x = y ∧ ∀ s, g '' T.simplex s = T.simplex s := by
  set a := T.toHomeomorph.symm x
  set b := T.toHomeomorph.symm y
  have ha := T.complex.realization_subset_stdSimplex a.2
  have hb := T.complex.realization_subset_stdSimplex b.2
  let w (i : Fin T.numVertices) : ℝ := if a.1 i = 0 then 1 else b.1 i / a.1 i
  have hw (i) : 0 < w i := by
    by_cases hi : a.1 i = 0
    · simp [w, hi]
    · simp only [w, hi, if_false]
      exact div_pos ((hb.1 i).lt_of_ne' fun h' => hi ((h i).2 h')) ((ha.1 i).lt_of_ne' hi)
  have hwa (i) : w i * a.1 i = b.1 i := by
    by_cases hi : a.1 i = 0
    · rw [hi, mul_zero, (h i).1 hi]
    · simp only [w, hi, if_false]
      exact div_mul_cancel₀ _ hi
  obtain ⟨g, hg, hs⟩ := exists_homeomorph_reweigh (T := T) hw
  refine ⟨g, T.toHomeomorph.symm.injective (Subtype.ext ?_), hs⟩
  rw [hg]
  ext i
  simp [reweigh, hwa, hb.2, a, b]

end ComparisonTheorems.TameLink
