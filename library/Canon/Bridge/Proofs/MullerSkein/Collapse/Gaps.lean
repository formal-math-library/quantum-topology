/-
Boundary edges contain no arc between their points.
-/
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Canon.Skein.BoundaryEdgeSurface

/-!
# An ideal arc leaves the boundary edges

When each boundary edge holds one marked point, an ideal arc between marked points has a point
off the boundary edges: an arc inside an edge would be a loop in an interval.

## Main results

* `Canon.IdealArc.exists_notMem_sUnion`.
-/

open Set
open scoped Manifold

namespace Canon.IdealArc

/-- An ideal arc has an inner point outside the boundary edges when no component of their union
has two marked points. -/
theorem exists_notMem_sUnion {M : MarkedSurface} {A : Set (Set M.carrier)}
    (MS : _root_.Skein.BoundaryEdgeSurface M.carrier A)
    (hsub : (M.marked : Set M.carrier) ⊆ ⋃₀ A)
    (hsep : ∀ p ∈ M.marked, ∀ q ∈ M.marked, q ∈ connectedComponentIn (⋃₀ A) p → q = p)
    (a : IdealArc M) : ∃ t ∈ Ioo (0 : ℝ) 1, a.toFun t ∉ ⋃₀ A := by
  by_contra! h
  have h01 : ∀ t ∈ Icc (0 : ℝ) 1, a.toFun t ∈ ⋃₀ A := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [hsub a.zero_mem, hsub a.one_mem, h t ht']
  have himg : IsPreconnected (a.toFun '' Icc 0 1) := isPreconnected_Icc.image _ a.continuousOn
  have hloop : a.toFun 1 = a.toFun 0 := hsep _ a.zero_mem _ a.one_mem
    (himg.subset_connectedComponentIn (F := ⋃₀ A)
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (image_subset_iff.2 fun t ht => h01 t ht)
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
  choose ψ hψ hpar using MS.isOrientedEmbedding_param
  have hc : ∀ b : A, Continuous (MS.param b) := fun b => by
    rw [funext (hpar b)]
    refine (hψ b).1.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  have hi : ∀ b : A, Function.Injective (MS.param b) := fun b s t hst => by
    rw [hpar, hpar] at hst
    have hmem : ∀ r : unitInterval, (⟨!₂[0, -(r : ℝ)], by simp⟩ : EuclideanHalfSpace 2) ∈
        _root_.Skein.standardHalfDisc := fun r k => by
      have h0 := r.2.1
      have h1 := r.2.2
      fin_cases k
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_neg,
          abs_of_nonneg h0]
        linarith
    have e := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1)
      ((hψ b).2.2.1 (hmem s) (hmem t) hst)
    simpa [Subtype.ext_iff] using e
  have := MS.finite.to_subtype
  obtain ⟨b, hb⟩ := TangleB.exists_subset_of_isPreconnected himg
    ((nonempty_Icc.2 zero_le_one).image _) (C := fun b : A => (b : Set M.carrier))
    (fun b => by rw [← MS.range_param b]; exact (isCompact_range (hc b)).isClosed)
    (fun b b' hne => MS.pairwiseDisjoint b.2 b'.2 fun e => hne (Subtype.ext e))
    (by rw [← sUnion_eq_iUnion]; exact image_subset_iff.2 fun t ht => h01 t ht)
  have hemb : Topology.IsEmbedding (MS.param b) := ((hc b).isClosedEmbedding (hi b)).isEmbedding
  let e := hemb.toHomeomorph
  have hr : ∀ t : Icc (0 : ℝ) 1, a.toFun t ∈ range (MS.param b) := fun t => by
    rw [MS.range_param]
    exact hb (mem_image_of_mem _ t.2)
  -- the arc read in the interval: a loop that is injective inside
  let f : ℝ → ℝ := fun t => (e.symm ⟨a.toFun (projIcc 0 1 zero_le_one t), hr _⟩ : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp <| e.symm.continuous.comp <|
    (a.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc 0 1 zero_le_one t).2).subtype_mk _
  have hfi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = f t → a.toFun s = a.toFun t :=
    fun s hs t ht hst => by
    simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using e.symm.injective (Subtype.ext hst)
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hne : f 0 ≠ f (1 / 2) := fun he => a.notMem_marked (1 / 2) (by norm_num)
    (hfi 0 (left_mem_Icc.2 zero_le_one) _ hm he ▸ a.zero_mem)
  have hf1 : f 1 = f 0 := by
    simp [f, hloop]
  -- the value half way between is taken in both halves
  have hc0 : (f 0 + f (1 / 2)) / 2 ∈ uIcc (f 0) (f (1 / 2)) := by
    rw [mem_uIcc]
    rcases le_total (f 0) (f (1 / 2)) with h' | h' <;> [left; right] <;> constructor <;> linarith
  have hne0 : (f 0 + f (1 / 2)) / 2 ≠ f 0 := fun he => hne (by linarith)
  have hne1 : (f 0 + f (1 / 2)) / 2 ≠ f (1 / 2) := fun he => hne (by linarith)
  obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc hf.continuousOn hc0
  obtain ⟨t, ht, htv⟩ := intermediate_value_uIcc hf.continuousOn
    (show (f 0 + f (1 / 2)) / 2 ∈ uIcc (f (1 / 2)) (f 1) by rw [hf1, uIcc_comm]; exact hc0)
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
  have hs0 : 0 < s := hs.1.lt_of_ne fun h' => hne0 (by rw [← hsv, ← h'])
  have hs1 : s < 1 / 2 := hs.2.lt_of_ne fun h' => hne1 (by rw [← hsv, h'])
  have ht0 : 1 / 2 < t := ht.1.lt_of_ne fun h' => hne1 (by rw [← htv, ← h'])
  have ht1 : t < 1 := ht.2.lt_of_ne fun h' => hne0 (by rw [← htv, h', hf1])
  exact (hs1.trans ht0).ne (a.injOn ⟨hs0, by linarith⟩ ⟨by linarith, ht1⟩
    (hfi s ⟨hs0.le, by linarith⟩ t ⟨by linarith, ht1.le⟩ (hsv.trans htv.symm)))

end Canon.IdealArc
