/-
Charts of the lifted boundary at the lifted rim of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Incidence
import Canon.Bridge.Proofs.Manifold3.Lifted.Rim
import Mathlib.Topology.Order.IntermediateValue

/-!
# The lifted boundary at the lifted rim

Near a point of a lifted rim the lifted boundary has a chart in which the rim is the line where the
second coordinate is zero, and the two half planes lie in the pieces at the two ends of the edge.
So two arcs in the rim from one point that share nothing else cover a neighbourhood of it there.

## Main results

* `Canon.TwoSidedCut.exists_rim_chart`: the chart.
* `Canon.TwoSidedCut.union_arcs_mem_nhdsWithin_rim`: two arcs at a point of the rim.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

/-- A continuous function that is injective on a closed interval takes all values of a one-sided
neighbourhood of its value at the left end. -/
theorem ContinuousOn.exists_side_image {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) :
    (∃ ε > 0, Icc (f 0) (f 0 + ε) ⊆ f '' Icc 0 1) ∨
      ∃ ε > 0, Icc (f 0 - ε) (f 0) ⊆ f '' Icc 0 1 := by
  have hne : f 0 ≠ f 1 := fun h =>
    zero_ne_one (hi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  rcases hne.lt_or_gt with h | h
  · exact .inl ⟨f 1 - f 0, sub_pos.2 h, by
      rw [add_sub_cancel]; exact intermediate_value_Icc zero_le_one hf⟩
  · exact .inr ⟨f 0 - f 1, sub_pos.2 h, by
      rw [sub_sub_cancel]; exact intermediate_value_Icc' zero_le_one hf⟩

namespace Canon.TwoSidedCut

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] [T2Space X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] {p : W → X}
  (C : TwoSidedCut X) (hp : IsUniversalCover p) (w₀ : W)
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (hS : IsTopologicalManifold 2 C.surface)

include hloc hS

/-- **The lifted boundary at the lifted rim.** -/
theorem exists_rim_chart (z : ↥(p ⁻¹' boundary 3 X)) {e : Piece (p w₀) C.surface}
    (hz : (z : W) ∈ hp.pieceSet w₀ e) {O : Set ↥(p ⁻¹' boundary 3 X)} (hO : O ∈ 𝓝 z) :
    ∃ φ : OpenPartialHomeomorph ↥(p ⁻¹' boundary 3 X) (EuclideanSpace ℝ (Fin 1) × ℝ),
      z ∈ φ.source ∧ φ.source ⊆ O ∧ (φ z).2 = 0 ∧ ∀ y ∈ φ.source,
        (p y ∈ C.surface ↔ (φ y).2 = 0) ∧ ((φ y).2 = 0 → (y : W) ∈ hp.pieceSet w₀ e) ∧
        (0 < (φ y).2 → (y : W) ∈ hp.pieceSet w₀ (C.minus e)) ∧
        ((φ y).2 < 0 → (y : W) ∈ hp.pieceSet w₀ (C.plus e)) := by
  obtain ⟨hzS, rfl⟩ := hz
  set e := hp.pieceAt w₀ C.surface z hzS
  have hzmem : (z : W) ∈ hp.pieceSet w₀ e := ⟨hzS, rfl⟩
  have hne := C.minus_ne_plus_self (x₀ := p w₀) hloc
  have hzm : (z : W) ∈ C.region hp w₀ (C.minus e) := C.pieceSet_subset_region hp w₀ (.inl rfl) hzmem
  obtain ⟨φ₀, hzφ, h0, hP⟩ :=
    Manifold3.IsSplitting.isFlatSideAt_region_boundary hp w₀ hS (C.minus e) hne z hzm hzS
  set N : Set ↥(p ⁻¹' boundary 3 X) := interior O ∩ Subtype.val ⁻¹'
    (interior {y | ∀ v, y ∈ C.region hp w₀ v → (z : W) ∈ C.region hp w₀ v} ∩ C.slab hp w₀ e)
  have hN : IsOpen N := isOpen_interior.inter
    ((isOpen_interior.inter (C.isOpen_slab hp w₀ e)).preimage continuous_subtype_val)
  refine ⟨φ₀.restrOpen N hN, ⟨hzφ, mem_interior_iff_mem_nhds.2 hO,
    mem_interior_iff_mem_nhds.2 (C.eventually_mem_region hp w₀ z), C.surface_subset_range hzS,
    C.edgeOver_of_mem hp w₀ hzS⟩, fun y hy => interior_subset hy.2.1, h0, ?_⟩
  rintro y ⟨hyφ, -, hyr, hyslab⟩
  replace hyr := interior_subset hyr
  show (p y ∈ C.surface ↔ (φ₀ y).2 = 0) ∧ ((φ₀ y).2 = 0 → _) ∧ (0 < (φ₀ y).2 → _) ∧
    ((φ₀ y).2 < 0 → _)
  have hpiece : p y ∈ C.surface → (y : W) ∈ hp.pieceSet w₀ e := fun hyS => by
    obtain ⟨hy, he⟩ := hyslab
    exact ⟨hyS, (C.edgeOver_of_mem hp w₀ hyS).symm.trans he⟩
  have hfr : (φ₀ y).2 = 0 ↔ y ∈ frontier (Subtype.val ⁻¹' C.region hp w₀ (C.minus e)) := by
    rw [← hP.frontier hyφ, setOf_le_snd, frontier_univ_prod_eq, frontier_Ici]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  have hiff : p y ∈ C.surface ↔ (φ₀ y).2 = 0 :=
    ⟨fun hyS => hfr.2 (Manifold3.IsSplitting.isFlatSideAt_region_boundary hp w₀ hS (C.minus e) hne y
      (C.pieceSet_subset_region hp w₀ (.inl rfl) (hpiece hyS)) hyS).mem_frontier,
      fun h => (Manifold3.IsSplitting.mem_surface_of_mem_frontier_region hp w₀ _ (hfr.1 h)).2⟩
  have hoff : (φ₀ y).2 ≠ 0 → ∀ v, (y : W) ∈ C.region hp w₀ v → (y : W) ∈ hp.pieceSet w₀ v :=
    fun hy0 v hv => hv.resolve_right fun ⟨h, _⟩ => hy0 (hiff.1 h)
  refine ⟨hiff, fun h => hpiece (hiff.2 h), fun h => hoff h.ne' _ ((hP hyφ).1 h.le), fun h => ?_⟩
  obtain ⟨v, hv⟩ := C.exists_mem_region hp w₀ y
  rcases (C.mem_region_iff hp w₀).1 (hyr v hv) with ⟨h', -⟩ | ⟨e', he', hve⟩
  · exact absurd hzS h'
  obtain rfl : e' = e := he'.2.symm.trans rfl
  rcases hve with rfl | rfl
  · exact absurd ((hP hyφ).2 hv) (not_le.2 h)
  · exact hoff h.ne _ hv

/-- **Two arcs in the rim from one point** that share nothing else cover a neighbourhood of it in
the rim. -/
theorem union_arcs_mem_nhdsWithin_rim (z : ↥(p ⁻¹' boundary 3 X)) {e : Piece (p w₀) C.surface}
    (hz : (z : W) ∈ hp.pieceSet w₀ e) {f g : ℝ → ↥(p ⁻¹' boundary 3 X)}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hfi : InjOn f (Icc 0 1))
    (hgi : InjOn g (Icc 0 1)) (hf0 : f 0 = z) (hg0 : g 0 = z)
    (hfS : ∀ t ∈ Icc (0 : ℝ) 1, p (f t) ∈ C.surface)
    (hgS : ∀ t ∈ Icc (0 : ℝ) 1, p (g t) ∈ C.surface)
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, f s ≠ g t) :
    f '' Icc 0 1 ∪ g '' Icc 0 1 ∈
      𝓝[{y : ↥(p ⁻¹' boundary 3 X) | p y ∈ C.surface}] z := by
  obtain ⟨φ, hzφ, -, hφ0, hφ⟩ := C.exists_rim_chart hp w₀ hloc hS z hz univ_mem
  set crd : ↥(p ⁻¹' boundary 3 X) → ℝ := fun y => (φ y).1 0
  have hcrd : ∀ {y y'}, y ∈ φ.source → y' ∈ φ.source → p y ∈ C.surface → p y' ∈ C.surface →
      crd y = crd y' → y = y' := fun hy hy' hyS hy'S h => by
    refine φ.injOn hy hy' (Prod.ext (PiLp.ext fun i => ?_) ?_)
    · rw [Subsingleton.elim i 0]; exact h
    · rw [(hφ _ hy).1.1 hyS, (hφ _ hy').1.1 hy'S]
  have hgerm : ∀ {h : ℝ → ↥(p ⁻¹' boundary 3 X)}, ContinuousOn h (Icc 0 1) →
      InjOn h (Icc 0 1) → h 0 = z → (∀ t ∈ Icc (0 : ℝ) 1, p (h t) ∈ C.surface) →
      ∃ δ ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 δ, h t ∈ φ.source) ∧
        ((∃ ε > 0, Icc (crd z) (crd z + ε) ⊆ crd '' (h '' Icc 0 δ)) ∨
          ∃ ε > 0, Icc (crd z - ε) (crd z) ⊆ crd '' (h '' Icc 0 δ)) := by
    intro h hh hinj h0' hhS
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hh 0 h01).preimage_mem_nhdsWithin (φ.open_source.mem_nhds (show h 0 ∈ φ.source from h0' ▸ hzφ)))
    set δ := min (δ₀ / 2) 1
    have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hδ₀) one_pos, min_le_right _ _⟩
    have hsub : ∀ t ∈ Icc 0 δ, h t ∈ φ.source := fun t ht => hball
      ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀),
        ht.1, ht.2.trans hδ.2⟩
    refine ⟨δ, hδ, hsub, ?_⟩
    have hsI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → δ * t ∈ Icc 0 δ := fun {t} ht =>
      ⟨mul_nonneg hδ.1.le ht.1, mul_le_of_le_one_right hδ.1.le ht.2⟩
    have hsI' : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → δ * t ∈ Icc (0 : ℝ) 1 := fun ht =>
      ⟨(hsI ht).1, (hsI ht).2.trans hδ.2⟩
    let k : ℝ → ℝ := fun t => crd (h (δ * t))
    have hk : ContinuousOn k (Icc 0 1) :=
      (show Continuous fun v : EuclideanSpace ℝ (Fin 1) × ℝ => v.1 0 by fun_prop).comp_continuousOn
        (φ.continuousOn.comp ((hh.comp (by fun_prop) fun t ht => hsI' ht))
          fun t ht => hsub _ (hsI ht))
    have hki : InjOn k (Icc 0 1) := fun s hs t ht hst => mul_left_cancel₀ hδ.1.ne'
      (hinj (hsI' hs) (hsI' ht) (hcrd (hsub _ (hsI hs)) (hsub _ (hsI ht)) (hhS _ (hsI' hs))
        (hhS _ (hsI' ht)) hst))
    have hk0 : k 0 = crd z := by simp only [k, mul_zero, h0']
    have himg : k '' Icc 0 1 ⊆ crd '' (h '' Icc 0 δ) := image_subset_iff.2 fun t ht =>
      ⟨_, ⟨_, hsI ht, rfl⟩, rfl⟩
    rw [← hk0]
    exact (hk.exists_side_image hki).imp (fun ⟨ε, hε, hs⟩ => ⟨ε, hε, hs.trans himg⟩)
      fun ⟨ε, hε, hs⟩ => ⟨ε, hε, hs.trans himg⟩
  obtain ⟨δ, hδ, hfδ, hfside⟩ := hgerm hf hfi hf0 hfS
  obtain ⟨δ', hδ', hgδ, hgside⟩ := hgerm hg hgi hg0 hgS
  have hsame : ∀ {a}, a ≠ crd z → a ∈ crd '' (f '' Icc 0 δ) → a ∈ crd '' (g '' Icc 0 δ') →
      False := by
    rintro _ hne ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, hst⟩
    have heq : g t = f s := hcrd (hgδ t ht) (hfδ s hs) (hgS t ⟨ht.1, ht.2.trans hδ'.2⟩)
      (hfS s ⟨hs.1, hs.2.trans hδ.2⟩) hst
    have hs0 : 0 < s := hs.1.lt_of_ne fun e => hne (by rw [← e, hf0])
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => hne (by rw [← heq, ← e, hg0])
    exact hd s ⟨hs0, hs.2.trans hδ.2⟩ t ⟨ht0, ht.2.trans hδ'.2⟩ heq.symm
  obtain ⟨ε, hε, hcov⟩ : ∃ ε > 0, Icc (crd z - ε) (crd z + ε) ⊆
      crd '' (f '' Icc 0 δ) ∪ crd '' (g '' Icc 0 δ') := by
    rcases hfside with ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩ <;> rcases hgside with ⟨b, hb, hgb⟩ | ⟨b, hb, hgb⟩
    · have := lt_min ha hb
      exact (hsame (a := crd z + min a b) (by linarith) (hfa ⟨by linarith, by
        linarith [min_le_left a b]⟩) (hgb ⟨by linarith, by linarith [min_le_right a b]⟩)).elim
    · refine ⟨min a b, lt_min ha hb, fun r hr => ?_⟩
      rcases le_total (crd z) r with h | h
      · exact .inl (hfa ⟨h, hr.2.trans (by linarith [min_le_left a b])⟩)
      · exact .inr (hgb ⟨le_trans (by linarith [min_le_right a b]) hr.1, h⟩)
    · refine ⟨min a b, lt_min ha hb, fun r hr => ?_⟩
      rcases le_total (crd z) r with h | h
      · exact .inr (hgb ⟨h, hr.2.trans (by linarith [min_le_right a b])⟩)
      · exact .inl (hfa ⟨le_trans (by linarith [min_le_left a b]) hr.1, h⟩)
    · have := lt_min ha hb
      exact (hsame (a := crd z - min a b) (by linarith) (hfa ⟨by
        linarith [min_le_left a b], by linarith⟩) (hgb ⟨by linarith [min_le_right a b],
          by linarith⟩)).elim
  have hnear : φ.source ∩ crd ⁻¹' Ioo (crd z - ε) (crd z + ε) ∈ 𝓝 z := by
    refine inter_mem (φ.open_source.mem_nhds hzφ) ?_
    have hc : ContinuousAt crd z :=
      (show Continuous fun v : EuclideanSpace ℝ (Fin 1) × ℝ => v.1 0 by fun_prop).continuousAt.comp
        (φ.continuousAt hzφ)
    exact hc.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hnear, ?_⟩
  rintro y ⟨⟨hy, hyr⟩, hyS⟩
  rcases hcov (Ioo_subset_Icc_self hyr) with ⟨_, ⟨t, ht, rfl⟩, hty⟩ | ⟨_, ⟨t, ht, rfl⟩, hty⟩
  · exact .inl ⟨t, ⟨ht.1, ht.2.trans hδ.2⟩,
      hcrd (hfδ t ht) hy (hfS t ⟨ht.1, ht.2.trans hδ.2⟩) hyS hty⟩
  · exact .inr ⟨t, ⟨ht.1, ht.2.trans hδ'.2⟩,
      hcrd (hgδ t ht) hy (hgS t ⟨ht.1, ht.2.trans hδ'.2⟩) hyS hty⟩

end Canon.TwoSidedCut

end
