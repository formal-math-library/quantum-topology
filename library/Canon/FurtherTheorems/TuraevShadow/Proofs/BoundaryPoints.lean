/-
Boundary points of piecewise-linear manifolds.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.LevelBoundary
import Canon.Lemmas.StatementNotions.PLManifold.Boundary

/-!
# Boundary points of piecewise-linear manifolds

The points that a piecewise-linear chart sends to the hyperplane that bounds the half-space are the
boundary points of the underlying topological manifold.

## Main results

* `FurtherTheorems.ShadowExistence.plBoundary_eq_boundarySet`
-/

open Set Topology Filter Canon PLBlob

namespace FurtherTheorems.ShadowExistence

/-- The boundary points of a half-space. -/
theorem mem_boundarySet_halfSpace_iff {n : ℕ} [NeZero n] {y : Fin n → ℝ} (hy : 0 ≤ y 0) :
    y ∈ boundarySet n {z : Fin n → ℝ | 0 ≤ z 0} ↔ y 0 = 0 := by
  let a : Fin n → ℝ := Function.update (fun i => y i - 1) 0 0
  let b : Fin n → ℝ := fun i => y i + 1
  have ha (i : Fin n) (hi : i ≠ 0) : a i = y i - 1 := Function.update_of_ne hi _ _
  have ha0 : a 0 = 0 := Function.update_self ..
  have hab (i) : a i < b i := by
    by_cases hi : i = 0
    · subst hi
      simp only [ha0, b]
      linarith
    · simp only [ha i hi, b]
      linarith
  have hyI : y ∈ Icc a b := by
    refine ⟨fun i => ?_, fun i => (lt_add_one (y i)).le⟩
    by_cases hi : i = 0
    · subst hi
      exact ha0.trans_le hy
    · exact (ha i hi).trans_le (sub_one_lt (y i)).le
  have hN : Icc a b ∈ 𝓝[{z : Fin n → ℝ | 0 ≤ z 0}] y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds y one_pos)] with z (hz : 0 ≤ z 0) hzy
    have h (i) : |z i - y i| < 1 := (norm_le_pi_norm (z - y) i).trans_lt (mem_ball_iff_norm.1 hzy)
    refine ⟨fun i => ?_, fun i => by linarith [(abs_lt.1 (h i)).2]⟩
    by_cases hi : i = 0
    · subst hi
      exact ha0.trans_le hz
    · exact (ha i hi).trans_le (by linarith [(abs_lt.1 (h i)).1])
  have hsub : Icc a b ⊆ {z : Fin n → ℝ | 0 ≤ z 0} := fun z hz => ha0.symm.trans_le (hz.1 0)
  refine (mem_boundarySet_iff_of_germ hsub subset_rfl (.refl _) ⟨y, hyI⟩ hN
    self_mem_nhdsWithin).trans ((mem_boundarySet_Icc_iff hab hyI).trans
      ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨0, .inl ?_⟩⟩)
  · by_contra h0
    rcases hi with hi | hi
    · by_cases h' : i = 0
      · subst h'
        exact h0 (hi.trans ha0)
      · linarith [hi.trans (ha i h')]
    · linarith [hi.trans (show b i = y i + 1 from rfl)]
  · rw [h, ha0]

/-- The boundary points of a piecewise-linear manifold are those that a chart sends to the
hyperplane. -/
theorem plBoundary_eq_boundarySet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    [NeZero n] {X : Set E} (hX : IsPLManifoldSet n X) : plBoundary n X = boundarySet n X := by
  have key {U : Set E} {f : E → Fin n → ℝ} (hf : IsPLChartOn n X U f) {x : E} (hx : x ∈ X)
      (hxU : x ∈ U) : x ∈ boundarySet n X ↔ f x 0 = 0 := by
    obtain ⟨W, hW, hfW⟩ := hf.exists_isOpen
    have hm : ∀ z ∈ X ∩ U, f z ∈ W ∩ {y | 0 ≤ y 0} := fun z hz => hfW.le (mem_image_of_mem f hz)
    let e := hf.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr ((range_domRestrict f _).trans hfW))
    rw [mem_boundarySet_iff_of_germ inter_subset_left inter_subset_right e ⟨x, hx, hxU⟩
      (inter_mem_nhdsWithin X (hf.isOpen.mem_nhds hxU))
      (mem_nhdsWithin.2 ⟨W, hW, (hm x ⟨hx, hxU⟩).1, subset_rfl⟩)]
    exact mem_boundarySet_halfSpace_iff (hm x ⟨hx, hxU⟩).2
  ext x
  refine ⟨fun ⟨hx, U, f, hf, hxU, h⟩ => (key hf hx hxU).2 h, fun h => ?_⟩
  have hx := boundarySet_subset X h
  obtain ⟨U, f, hf, hxU⟩ := hX x hx
  exact ⟨hx, U, f, hf, hxU, (key hf hx hxU).1 h⟩

end FurtherTheorems.ShadowExistence
