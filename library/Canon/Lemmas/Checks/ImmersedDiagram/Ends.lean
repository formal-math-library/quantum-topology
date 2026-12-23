/-
Different ends of immersed intervals lie over different ends of arcs.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Image
import Canon.Lemmas.SurfaceDiagram.LocalModels

/-!
# The ends of immersed intervals

Where the image of immersed circles and intervals is the end of one arc on the boundary of the
surface, only one end of an interval lies over the point:
`Checks.ImmersedDiagram.IsImmersed.eq_of_isEndAt`.  Two short arcs that start at the point would
meet again.
-/

open Set Topology
open Skein.SurfaceDiagram hiding image_inter_source_eq_iff
open scoped Manifold

namespace Checks.ImmersedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K M : Set F}
  {n m : ℕ}

/-- Two arcs in `K` that start at an end point of `K` meet again. -/
private theorem exists_eq_of_isEndAt {p : F} (h : IsEndAt K p) {c c' : unitInterval → F}
    (hc : Continuous c) (hc' : Continuous c') (h0 : c 0 = p) (h0' : c' 0 = p)
    (hK : ∀ t, c t ∈ K) (hK' : ∀ t, c' t ∈ K) (hp : ∀ t, c t = p → t = 0)
    (hp' : ∀ t, c' t = p → t = 0) : ∃ s t, s ≠ 0 ∧ c s = c' t := by
  obtain ⟨e, -, hpe, hp0, hKe⟩ := isEndAt_iff.1 h
  have hnhds : c ⁻¹' e.source ∩ c' ⁻¹' e.source ∈ 𝓝 (0 : unitInterval) :=
    Filter.inter_mem (hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (h0 ▸ hpe)))
      (hc'.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (h0' ▸ hpe)))
  obtain ⟨a, ha, hsub⟩ : ∃ a : unitInterval, 0 < a ∧
      Icc 0 a ⊆ c ⁻¹' e.source ∩ c' ⁻¹' e.source := by
    obtain ⟨b, hb, hsub⟩ := nhds_bot_basis.mem_iff.1 hnhds
    obtain ⟨a, ha, hab⟩ := exists_between hb
    exact ⟨a, ha, fun t ht => hsub (ht.2.trans_lt hab)⟩
  have hpos : ∀ q ∈ e.source, q ∈ K → q ≠ p → 0 < (e q).1 0 := fun q hq hqK hqp => by
    refine lt_of_le_of_ne (e q).2 fun h1 => hqp (e.injOn hq hpe (hp0.symm ▸ Subtype.ext ?_))
    ext i
    fin_cases i
    exacts [h1.symm, (hKe q hq).1 hqK]
  have hf : ∀ {d : unitInterval → F}, Continuous d → (∀ t ∈ Icc 0 a, d t ∈ e.source) →
      ContinuousOn (fun t => (e (d t)).1 0) (Icc 0 a) := fun hd hs =>
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (e.continuousOn.comp hd.continuousOn hs))
  have hval : (e p).1 0 = 0 := by rw [hp0]; rfl
  have haa : a ∈ Icc 0 a := right_mem_Icc.2 ha.le
  obtain ⟨v, hv, hv1, hv2⟩ : ∃ v, 0 < v ∧ v ≤ (e (c a)).1 0 ∧ v ≤ (e (c' a)).1 0 :=
    ⟨min ((e (c a)).1 0) ((e (c' a)).1 0), lt_min
      (hpos _ (hsub haa).1 (hK a) fun h => ha.ne' (hp a h))
      (hpos _ (hsub haa).2 (hK' a) fun h => ha.ne' (hp' a h)), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc ha.le (hf hc fun t ht => (hsub ht).1)
    (show v ∈ Icc ((e (c 0)).1 0) ((e (c a)).1 0) from ⟨by rw [h0, hval]; exact hv.le, hv1⟩)
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc ha.le (hf hc' fun t ht => (hsub ht).2)
    (show v ∈ Icc ((e (c' 0)).1 0) ((e (c' a)).1 0) from ⟨by rw [h0', hval]; exact hv.le, hv2⟩)
  refine ⟨s, t, ?_, e.injOn (hsub hs).1 (hsub ht).2 (Subtype.ext ?_)⟩
  · rintro rfl
    simp only [h0, hval] at hsv
    exact hv.ne hsv
  · ext i
    fin_cases i
    exacts [hsv.trans htv.symm, ((hKe _ (hsub hs).1).1 (hK s)).trans
      ((hKe _ (hsub ht).2).1 (hK' t)).symm]

/-- Over the end of an arc on the boundary lies only one end of an interval. -/
theorem IsImmersed.eq_of_isEndAt [T2Space F] {φ : Curves n m → F} (hφ : IsImmersed M φ)
    {x y : Curves n m} (hx : x ∈ ends n m) (h : IsEndAt (range φ) (φ x)) (hxy : φ y = φ x) :
    y = x := by
  by_contra hne
  have hxM := (hφ.mem_iff x).2 hx
  have hy : y ∈ ends n m := (hφ.mem_iff y).1 (hxy ▸ hxM)
  -- two short arcs that start at the two ends
  obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation hne
  have hends : ∀ z, φ z = φ x → (ends n m \ {z})ᶜ ∩
      φ ⁻¹' {p | p ∉ M ∧ ∃ x y, x ≠ y ∧ φ x = p ∧ φ y = p}ᶜ ∈ 𝓝 z := fun z hz =>
    Filter.inter_mem (((finite_ends n m).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl) (hφ.continuous.continuousAt.preimage_mem_nhds
        (hφ.finite.isClosed.isOpen_compl.mem_nhds fun h => h.1 (hz ▸ hxM)))
  obtain ⟨c, hc, hci, hc0, hcN, -⟩ := exists_ray hx
    (Filter.inter_mem (hV.mem_nhds hxV) (hends x rfl))
  obtain ⟨c', hc', hci', hc0', hcN', -⟩ := exists_ray hy
    (Filter.inter_mem (hU.mem_nhds hyU) (hends y hxy))
  have hce : ∀ t, c t ∈ ends n m → t = 0 := fun t ht => hci (by
    rw [hc0]
    by_contra h
    exact (hcN (mem_range_self t)).2.1 ⟨ht, h⟩)
  have hce' : ∀ t, c' t ∈ ends n m → t = 0 := fun t ht => hci' (by
    rw [hc0']
    by_contra h
    exact (hcN' (mem_range_self t)).2.1 ⟨ht, h⟩)
  obtain ⟨s, t, hs, hst⟩ := exists_eq_of_isEndAt h (hφ.continuous.comp hc)
    (hφ.continuous.comp hc') (congrArg φ hc0) ((congrArg φ hc0').trans hxy)
    (fun t => mem_range_self _) (fun t => mem_range_self _)
    (fun t ht => hce t ((hφ.mem_iff _).1 (mem_of_eq_of_mem ht hxM)))
    (fun t ht => hce' t ((hφ.mem_iff _).1 (mem_of_eq_of_mem ht hxM)))
  refine (hcN (mem_range_self s)).2.2 ⟨fun h1 => hs (hce s ((hφ.mem_iff _).1 h1)), c s, c' t,
    fun h1 => ?_, rfl, hst.symm⟩
  exact disjoint_left.1 hUV (hcN' (mem_range_self t)).1 (h1 ▸ (hcN (mem_range_self s)).1)

end Checks.ImmersedDiagram
