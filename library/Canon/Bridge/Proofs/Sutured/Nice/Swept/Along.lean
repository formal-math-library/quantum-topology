/-
Diffeomorphisms that move every point along the trajectory of a field through it.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Path
import Canon.Lemmas.Bordism.FlowLine

/-!
# Moving along trajectories

A diffeomorphism moves points along a field when it fixes the boundary, takes each point to one on
the same curve of the field and the field to a positive multiple of itself.  Its inverse does so
too and it keeps the trajectories through each point of the middle level.

## Main definitions

* `Sutured.Nice.MovesAlong w g`.

## Main results

* `Sutured.Nice.mem_path_trans`, `Sutured.Nice.mem_path_symm`: the points on one curve.
* `Sutured.Nice.MovesAlong.symm`, `Sutured.Nice.MovesAlong.mem_path_image`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {X : Type*}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Being on one curve of the field is symmetric, with the opposite time. -/
theorem mem_path_symm {q q' : M} {t : ℝ} (hq : (t, q') ∈ path w id q) :
    (-t, q) ∈ path w id q' := by
  obtain ⟨c, hc, h0, h1⟩ := hq
  have h2 := mem_path_of_curve (ι := id) (p := q') hc (s := t) (t := 0)
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩ h1
  rwa [zero_sub, h0, id] at h2

/-- Two curves of the field that meet are pieces of one. -/
theorem exists_curve_union [T2Space M] (h : IsHeightField w f) {c d : ℝ → M} {a b a' b' s : ℝ}
    (hc : IsMIntegralCurveOn c w (Icc a b)) (hd : IsMIntegralCurveOn d w (Icc a' b'))
    (hs : s ∈ Icc a b) (hs' : s ∈ Icc a' b') (he : c s = d s) :
    ∃ e : ℝ → M, IsMIntegralCurveOn e w (Icc (min a a') (max b b')) ∧ EqOn e c (Icc a b) ∧
      EqOn e d (Icc a' b') := by
  obtain ⟨l, hl, hls⟩ : ∃ l : ℝ → M, IsMIntegralCurveOn l w (Icc (min a a') s) ∧ l s = c s := by
    rcases le_total a a' with h1 | h1
    · exact ⟨c, (min_eq_left h1).symm ▸ hc.mono (Icc_subset_Icc_right hs.2), rfl⟩
    · exact ⟨d, (min_eq_right h1).symm ▸ hd.mono (Icc_subset_Icc_right hs'.2), he.symm⟩
  obtain ⟨r, hr, hrs⟩ : ∃ r : ℝ → M, IsMIntegralCurveOn r w (Icc s (max b b')) ∧ r s = c s := by
    rcases le_total b b' with h1 | h1
    · exact ⟨d, (max_eq_right h1).symm ▸ hd.mono (Icc_subset_Icc_left hs'.1), he.symm⟩
    · exact ⟨c, (max_eq_left h1).symm ▸ hc.mono (Icc_subset_Icc_left hs.1), rfl⟩
  have hconc := Manifold.IsMIntegralCurveOn.concat (le_trans (min_le_left _ _) hs.1)
    (hs.2.trans (le_max_left _ _)) hl hr (hls.trans hrs.symm)
  refine ⟨_, hconc, h.eqOn_of_eq (hconc.mono (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))
    hc hs (by simp [hls]), h.eqOn_of_eq
    (hconc.mono (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))) hd hs' (by simp [hls, he])⟩

/-- Times along one curve of the field add up. -/
theorem mem_path_trans [T2Space M] (h : IsHeightField w f) {ι : X → M} {p : X} {q q' : M}
    {t t' : ℝ} (hq : (t, q) ∈ path w ι p) (hq' : (t', q') ∈ path w id q) :
    (t + t', q') ∈ path w ι p := by
  obtain ⟨c, hc, h0, h1⟩ := hq
  obtain ⟨d, hd, hd0, hd1⟩ := hq'
  have hd' : IsMIntegralCurveOn (fun r => d (r + -t)) w (Icc (min t (t + t')) (max t (t + t'))) :=
    (hd.comp_add (-t)).mono fun r hr => by
      show r + -t ∈ uIcc 0 t'
      rcases le_total 0 t' with h2 | h2
      · rw [uIcc_of_le h2]
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hr
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [uIcc_of_ge h2]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hr
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨e, he, hec, hed⟩ := exists_curve_union h hc hd' (s := t)
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    (by simp only [add_neg_cancel]; exact h1.trans hd0.symm)
  refine ⟨e, he.mono fun r hr => ?_, (hec left_mem_uIcc).trans h0, (hed ?_).trans ?_⟩
  · exact ⟨le_trans (le_min ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) hr.1, hr.2.trans (max_le
        ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _)))⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · simpa using hd1

/-- The diffeomorphism moves points along the field: it fixes the boundary, takes every point to
one on its curve and the field to a positive multiple of itself. -/
structure MovesAlong (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) : Prop where
  /-- It fixes the boundary. -/
  eq_of_boundary : ∀ z ∈ (𝓡∂ 3).boundary M, g z = z
  /-- It takes a point to one on the same curve. -/
  mem_path : ∀ z, ∃ t, (t, g z) ∈ path w id z
  /-- It takes the field to a positive multiple of the field. -/
  exists_smul : ∀ z ∈ (𝓡∂ 3).interior M, ∃ r : ℝ, 0 < r ∧
    mfderiv (𝓡∂ 3) (𝓡∂ 3) g z (w z) = r • w (g z)

namespace MovesAlong

variable {g : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hg : MovesAlong w g)

include hg

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- It keeps the interior. -/
theorem mem_interior_iff (z : M) : g z ∈ (𝓡∂ 3).interior M ↔ z ∈ (𝓡∂ 3).interior M := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_compl_iff, not_iff_not]
  exact ⟨fun hb => (g.injective (hg.eq_of_boundary _ hb) : g z = z) ▸ hb,
    fun hb => (hg.eq_of_boundary z hb).symm ▸ hb⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The inverse moves points along the field as well. -/
theorem symm : MovesAlong w g.symm where
  eq_of_boundary z hz := by
    have := congrArg g.symm (hg.eq_of_boundary z hz)
    rw [g.symm_apply_apply] at this
    exact this.symm
  mem_path z := by
    obtain ⟨t, ht⟩ := hg.mem_path (g.symm z)
    rw [g.apply_symm_apply] at ht
    exact ⟨-t, mem_path_symm ht⟩
  exists_smul z hz := by
    have hy : g.symm z ∈ (𝓡∂ 3).interior M := by
      rw [← hg.mem_interior_iff, g.apply_symm_apply]
      exact hz
    obtain ⟨r, hr, he⟩ := hg.exists_smul _ hy
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    have hid : (⇑g.symm ∘ ⇑g) = id := funext g.symm_apply_apply
    have hchain := mfderiv_comp (I := 𝓡∂ 3) (I' := 𝓡∂ 3) (I'' := 𝓡∂ 3) (g.symm z)
      (g.symm.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) _)
    rw [hid, mfderiv_id] at hchain
    have h1 : (show EuclideanSpace ℝ (Fin 3) from w (g.symm z)) =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) g.symm (g (g.symm z))
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) g (g.symm z) (w (g.symm z))) :=
      DFunLike.congr_fun hchain (w (g.symm z))
    erw [he, map_smul, g.apply_symm_apply] at h1
    exact ((inv_smul_eq_iff₀ hr.ne').2 h1).symm

variable [T2Space M] (h : IsHeightField w f)

include h in
/-- It keeps the trajectory through a point of the level. -/
theorem mem_path_image {ι : X → M} {p : X} {t : ℝ} {q : M} (hq : (t, q) ∈ path w ι p) :
    ∃ t', (t', g q) ∈ path w ι p := by
  obtain ⟨t', ht'⟩ := hg.mem_path q
  exact ⟨t + t', mem_path_trans h hq ht'⟩

end MovesAlong

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Moving along the reversed field is moving along the field. -/
theorem MovesAlong.of_neg {g : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hg : MovesAlong (fun q => -w q) g) :
    MovesAlong w g where
  eq_of_boundary := hg.eq_of_boundary
  mem_path z := by
    obtain ⟨t, ht⟩ := hg.mem_path z
    exact ⟨-t, mem_path_neg.1 ht⟩
  exists_smul z hz := by
    obtain ⟨r, hr, he⟩ := hg.exists_smul z hz
    refine ⟨r, hr, ?_⟩
    rw [map_neg, smul_neg] at he
    exact neg_injective he

end Sutured.Nice
