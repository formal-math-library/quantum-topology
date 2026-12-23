/-
The image of immersed circles and intervals is a curve diagram.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Parametrisation
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The image of immersed curves

The image of an immersion of circles and intervals with simple transverse crossings is a curve
diagram: near a simple point it is an arc, and arcs of a surface are locally flat; near a marked
point it is a union of arcs that meet there only, which the cone lemma straightens to radii.  So
the diagrams by local models are the images of the diagrams of Thurston's Definition 2.2.

* `Checks.ImmersedDiagram.IsImmersed.isCurveDiagram`
* `Checks.ImmersedDiagram.isCurveDiagram_iff`
-/

open Set Topology Filter MarkedSurface
open scoped Manifold

namespace Checks.ImmersedDiagram

variable {n m : ℕ} {x : Curves n m} {N : Set (Curves n m)}

/-- The copies of a space in its product with a discrete space are open. -/
theorem isOpenEmbedding_mk {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (i : ι) : IsOpenEmbedding (Prod.mk i : X → ι × X) := by
  refine ⟨isEmbedding_prodMkRight i, ?_⟩
  have h1 : range (Prod.mk i : X → ι × X) = {i} ×ˢ univ := by
    ext ⟨j, y⟩
    simp [eq_comm]
  rw [h1]
  exact (isOpen_discrete _).prod isOpen_univ

/-- Through every interior point of the circles and intervals runs a short arc, which covers a
neighbourhood of the point. -/
theorem exists_path (hx : x ∉ ends n m) (hN : N ∈ 𝓝 x) :
    ∃ c : ℝ → Curves n m, Continuous c ∧ InjOn c (Icc (-1) 1) ∧ c 0 = x ∧
      c '' Icc (-1) 1 ⊆ N ∧ c '' Icc (-1) 1 ∈ 𝓝 x := by
  obtain ⟨f, hf, s, rfl⟩ : ∃ f : ℝ → Curves n m, IsLocalHomeomorph f ∧ x ∈ range f := by
    rcases x with ⟨i, z⟩ | ⟨i, t⟩
    · exact ⟨fun s => .inl (i, Circle.exp s), (IsOpenEmbedding.inl.comp
        (isOpenEmbedding_mk i)).isLocalHomeomorph.comp isLocalHomeomorph_circleExp,
        Complex.arg z, congrArg (fun z => Sum.inl (i, z)) (Circle.exp_arg z)⟩
    · have h1 : t ∈ range unitInterval.sigmoid := by
        rw [unitInterval.range_sigmoid]
        rw [inr_mem_ends, not_or] at hx
        exact ⟨unitInterval.pos_iff_ne_zero.2 hx.1, unitInterval.lt_one_iff_ne_one.2 hx.2⟩
      obtain ⟨s, rfl⟩ := h1
      have h2 : IsOpenEmbedding unitInterval.sigmoid :=
        ⟨isEmbedding_sigmoid, unitInterval.range_sigmoid ▸ isOpen_Ioo⟩
      exact ⟨fun s => .inr (i, unitInterval.sigmoid s), ((IsOpenEmbedding.inr.comp
        (isOpenEmbedding_mk i)).comp h2).isLocalHomeomorph, s, rfl⟩
  have hfc := hf.continuous
  obtain ⟨e, hse, rfl⟩ := hf s
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (e.open_source.mem_nhds hse) (hfc.continuousAt.preimage_mem_nhds hN))
  have himg : (fun t => s + δ * t) '' Icc (-1) 1 = Metric.closedBall s δ := by
    rw [← image_image (s + ·) (δ * ·), image_mul_left_Icc' hδ, image_const_add_Icc,
      Real.closedBall_eq_Icc]
    congr 1 <;> ring
  have h1 : (fun t => e (s + δ * t)) '' Icc (-1) 1 = e '' Metric.closedBall s δ := by
    rw [← himg, image_image]
  refine ⟨fun t => e (s + δ * t), hfc.comp (by fun_prop), fun t ht t' ht' h => ?_, by simp, ?_, ?_⟩
  · have h2 := e.injOn (hsub (himg ▸ mem_image_of_mem _ ht)).1
      (hsub (himg ▸ mem_image_of_mem _ ht')).1 h
    exact mul_left_cancel₀ hδ.ne' (add_left_cancel h2)
  · rw [h1, image_subset_iff]
    exact fun t ht => (hsub ht).2
  · rw [h1]
    exact e.image_mem_nhds hse (Metric.closedBall_mem_nhds s hδ)

/-- At every end of an interval starts a short arc, which covers a neighbourhood of the end. -/
theorem exists_ray (hx : x ∈ ends n m) (hN : N ∈ 𝓝 x) :
    ∃ c : unitInterval → Curves n m, Continuous c ∧ Function.Injective c ∧ c 0 = x ∧
      range c ⊆ N ∧ range c ∈ 𝓝 x := by
  obtain ⟨g, hg, rfl⟩ : ∃ g : unitInterval → Curves n m, IsOpenEmbedding g ∧ g 0 = x := by
    obtain ⟨i, rfl | rfl⟩ := hx
    · exact ⟨fun t => .inr (i, t), IsOpenEmbedding.inr.comp (isOpenEmbedding_mk i), rfl⟩
    · exact ⟨fun t => .inr (i, unitInterval.symm t), (IsOpenEmbedding.inr.comp
        (isOpenEmbedding_mk i)).comp unitInterval.symmHomeomorph.isOpenEmbedding, by simp⟩
  have h1 : g ⁻¹' N ∈ 𝓝 0 := hg.continuous.continuousAt.preimage_mem_nhds hN
  obtain ⟨a, ha, hsub⟩ : ∃ a : unitInterval, 0 < a ∧ Iic a ⊆ g ⁻¹' N := by
    obtain ⟨b, hb, hsub⟩ := nhds_bot_basis.mem_iff.1 h1
    obtain ⟨a, ha, hab⟩ := exists_between hb
    exact ⟨a, ha, (Iic_subset_Iio.2 hab).trans hsub⟩
  have himg : range (a * ·) = Iic a := by
    refine subset_antisymm (range_subset_iff.2 fun t => unitInterval.mul_le_left) fun t ht => ?_
    exact ⟨⟨t / a, unitInterval.div_mem t.2.1 a.2.1 ht⟩, Subtype.ext
      (mul_div_cancel₀ _ (unitInterval.coe_ne_zero.2 ha.ne'))⟩
  have h2 : range (fun t => g (a * t)) = g '' Iic a := by
    rw [← himg, ← range_comp]
    rfl
  refine ⟨fun t => g (a * t), hg.continuous.comp (by fun_prop), fun t t' h => ?_, by simp, ?_, ?_⟩
  · exact mul_left_cancel₀ ha.ne' (hg.injective h)
  · rwa [h2, image_subset_iff]
  · rw [h2]
    exact hg.isOpenMap.image_mem_nhds (Iic_mem_nhds ha)

/-- A real function that is continuous and injective near an interior point of the circles and
intervals takes there all values near its value at the point. -/
theorem image_mem_nhds (hx : x ∉ ends n m) (hN : N ∈ 𝓝 x) {g : Curves n m → ℝ}
    (hg : ContinuousOn g N) (hi : InjOn g N) : g '' N ∈ 𝓝 (g x) := by
  obtain ⟨c, hc, hci, rfl, hcN, -⟩ := exists_path hx hN
  have hm : MapsTo c (Icc (-1) 1) N := fun t ht => hcN (mem_image_of_mem c ht)
  have h1 : ContinuousOn (g ∘ c) (Icc (-1) 1) := hg.comp hc.continuousOn hm
  have hsub : (g ∘ c) '' Icc (-1) 1 ⊆ g '' N := by
    rw [image_comp]
    exact image_mono hcN
  refine mem_of_superset ?_ hsub
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases h1.strictMonoOn_of_injOn_Icc' (by norm_num) (hi.comp hci hm) with h2 | h2
  · exact mem_of_superset (Icc_mem_nhds (h2 hl h0 (by norm_num)) (h2 h0 hr (by norm_num)))
      (intermediate_value_Icc (by norm_num) h1)
  · exact mem_of_superset (Icc_mem_nhds (h2 h0 hr (by norm_num)) (h2 hl h0 (by norm_num)))
      (intermediate_value_Icc' (by norm_num) h1)

namespace IsImmersed

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Set S} {φ : Curves n m → S} (h : IsImmersed M φ)
include h

/-- Near an interior point with one preimage the image is a line. -/
theorem planarAt_line (hx : x ∉ ends n m) (hs : ∀ y, φ y = φ x → y = x) :
    PlanarAt (range φ) (φ x) {z | z.im = 0} := by
  obtain ⟨E, hE, -⟩ := exists_planarChart_of_notMem_boundary (h.notMem_boundary x hx)
  obtain ⟨U, hU, hinj⟩ := h.injOn_nhds x
  obtain ⟨c, hc, hci, rfl, hcU, hcx⟩ := exists_path hx hU
  have hi : InjOn (φ ∘ c) (Icc (-1) 1) := hinj.comp hci fun t ht => hcU (mem_image_of_mem c ht)
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine (planarAt_of_isArc_of_mem_source E (Jordan.IsArc.of_Icc (by norm_num : (-1 : ℝ) < 1)
    (h.continuous.comp hc).continuousOn hi) (mem_image_of_mem _ h0)
    (fun h1 => absurd (hi h0 hl h1) (by norm_num)) (fun h1 => absurd (hi h0 hr h1) (by norm_num))
    hE).congr_of_eventually ?_
  filter_upwards [h.continuous.isClosedMap.eventually_nhds_fiber (φ (c 0))
    (fun y hy => hs y hy ▸ hcx)] with q hq
  constructor
  · rintro ⟨t, -, rfl⟩
    exact mem_range_self _
  · rintro ⟨y, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hq y rfl
    exact mem_image_of_mem _ ht

omit [T2Space S] in
/-- A strand through the centre of a chart that runs along an axis covers the axis near the
centre.  The other coordinate is `g`. -/
theorem eventually_mem_range (hx : x ∉ ends n m) {e : OpenPartialHomeomorph S ℂ}
    (hxe : φ x ∈ e.source) {f g : ℂ → ℝ} (hg : Continuous g)
    (hfg : ∀ z w, f z = f w → g z = g w → z = w) (hf : ∀ᶠ z in 𝓝 x, f (e (φ z)) = 0) :
    ∀ᶠ q in 𝓝 (φ x), f (e q) = 0 → q ∈ range φ := by
  obtain ⟨U, hU, hinj⟩ := h.injOn_nhds x
  have hN : U ∩ (φ ⁻¹' e.source ∩ {z | f (e (φ z)) = 0}) ∈ 𝓝 x := inter_mem hU
    (inter_mem (h.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)) hf)
  have h1 := image_mem_nhds hx hN (g := fun z => g (e (φ z)))
    (hg.comp_continuousOn (e.continuousOn.comp h.continuous.continuousOn fun z hz => hz.2.1))
    fun z hz w hw hzw => hinj hz.1 hw.1 (e.injOn hz.2.1 hw.2.1
      (hfg _ _ (hz.2.2.trans hw.2.2.symm) hzw))
  filter_upwards [e.open_source.mem_nhds hxe,
    (hg.continuousAt.comp (e.continuousAt hxe)).preimage_mem_nhds h1] with q hqe hq h0
  obtain ⟨z, hz, hzq⟩ := hq
  exact ⟨z, e.injOn hz.2.1 hqe (hfg _ _ (hz.2.2.trans h0.symm) hzq)⟩

/-- Near an interior point with two preimages the image is a cross. -/
theorem planarAt_cross {y : Curves n m} (hx : x ∉ ends n m) (hyx : y ≠ x) (hy : φ y = φ x) :
    PlanarAt (range φ) (φ x) cross := by
  obtain ⟨hxy, e, hxe, h0, him, hre⟩ := h.crossing x hx y hyx hy
  have hye : y ∉ ends n m := fun hye => hx ((h.mem_iff x).1 (hy ▸ (h.mem_iff y).2 hye))
  have h1 : PlanarAt (e.source ∩ e ⁻¹' cross) (φ x) cross :=
    ⟨e, hxe, h0, (image_inter_source_eq_iff e).2 fun q hq => and_iff_right hq⟩
  have h2 := h.eventually_mem_range hx hxe Complex.continuous_re
    (fun z w h1 h2 => Complex.ext h2 h1) him
  have h3 := h.eventually_mem_range hye (hy ▸ hxe) Complex.continuous_im
    (fun z w h1 h2 => Complex.ext h1 h2) hre
  rw [hy] at h3
  refine h1.congr_of_eventually ?_
  filter_upwards [e.open_source.mem_nhds hxe, h2, h3,
    h.continuous.isClosedMap.eventually_nhds_fiber (p := fun z => e (φ z) ∈ cross) (φ x)
      fun z hz => (hxy z hz).elim (fun h => h ▸ him.mono fun w hw => Or.inr hw)
        fun h => h ▸ hre.mono fun w hw => Or.inl hw] with q hqe h2 h3 h4
  refine ⟨fun hq => hq.2.elim h3 h2, ?_⟩
  rintro ⟨z, rfl⟩
  exact ⟨hqe, h4 z rfl⟩

/-- Near a marked point the image is a union of rays. -/
theorem exists_star (hx : φ x ∈ M) : ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
    (PlanarAt (range φ) (φ x) (MarkedSurface.star dirs) ∨
      ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (range φ) (φ x) (MarkedSurface.star dirs))) := by
  have hends : {y | φ y = φ x} ⊆ ends n m := fun y hy => (h.mem_iff y).1 (hy ▸ hx)
  have hfin := (finite_ends n m).subset hends
  have : Finite {y | φ y = φ x} := hfin
  obtain ⟨N, hN, hdisj⟩ := hfin.t2_separation
  -- short rays from the ends over the marked point
  have hray : ∀ y : {y | φ y = φ x}, ∃ c : unitInterval → Curves n m, Continuous c ∧
      Function.Injective c ∧ c 0 = y ∧ range c ⊆ N y ∩ ((ends n m \ {y.1})ᶜ ∩
        φ ⁻¹' {p | p ∉ M ∧ ∃ x y, x ≠ y ∧ φ x = p ∧ φ y = p}ᶜ) ∧ range c ∈ 𝓝 y.1 := fun y =>
    exists_ray (hends y.2) (inter_mem ((hN y).2.mem_nhds (hN y).1) (inter_mem
      (((finite_ends n m).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
      (h.continuous.continuousAt.preimage_mem_nhds (h.finite.isClosed.isOpen_compl.mem_nhds
        fun h => h.1 (mem_of_eq_of_mem y.2 hx)))))
  choose c hc hci hc0 hcN hcx using hray
  have hend : ∀ y t, c y t ∈ ends n m → t = 0 := fun y t ht => by
    have h1 := (hcN y (mem_range_self t)).2.1
    have h2 : c y t = y := by
      by_contra h2
      exact h1 ⟨ht, h2⟩
    exact hci y (h2.trans (hc0 y).symm)
  have hmeet : ∀ y z s t, φ (c y s) = φ (c z t) → c y s = c z t ∨ (s = 0 ∧ t = 0) :=
    fun y z s t hst => by
      refine or_iff_not_imp_left.2 fun hne => ?_
      have h1 : φ (c y s) ∈ M := by
        by_contra h1
        exact (hcN y (mem_range_self s)).2.2 ⟨h1, _, _, hne, rfl, hst.symm⟩
      exact ⟨hend y s ((h.mem_iff _).1 h1), hend z t ((h.mem_iff _).1 (hst ▸ h1))⟩
  have hp : ∀ y, φ (c y 0) = φ x := fun y => (congrArg φ (hc0 y)).trans y.2
  have hpair : ∀ y z, y ≠ z → (range fun t => φ (c y t)) ∩ range (fun t => φ (c z t)) ⊆ {φ x} := by
    rintro y z hyz _ ⟨⟨s, rfl⟩, t, hst⟩
    rcases hmeet y z s t hst.symm with h1 | ⟨rfl, -⟩
    · exact absurd (hcN z (mem_range_self t)).1 (disjoint_left.1 (hdisj y.2 z.2
        fun h => hyz (Subtype.ext h)) (h1 ▸ (hcN y (mem_range_self s)).1))
    · exact hp y
  obtain ⟨dirs, hne, hnorm, hch⟩ := planarAt_star_or_halfPlanarAt_star_iUnion (M := {φ x})
    (p := φ x) (γ := fun y t => φ (c y t)) (fun y => h.continuous.comp (hc y))
    (fun y s t hst => (hmeet y y s t hst).elim (fun h => Or.inl (hci y h))
      fun h => Or.inl (h.1.trans h.2.symm))
    (fun y t ht _ => ⟨fun h1 => ht (hend y t ((h.mem_iff _).1 (mem_of_eq_of_mem h1 hx))),
      h.notMem_boundary _ fun h1 => ht (hend y t h1)⟩)
    hpair rfl (mem_iUnion.2 ⟨⟨x, rfl⟩, 0, hp _⟩)
  -- they cover the image near the marked point
  obtain ⟨U, hUc, hU, hxU⟩ := eventually_nhds_iff.1
    (h.continuous.isClosedMap.eventually_nhds_fiber (p := fun z => ∃ y, z ∈ range (c y)) (φ x)
      fun z hz => mem_of_superset (hcx ⟨z, hz⟩) fun w hw => ⟨_, hw⟩)
  have heq : (⋃ y, range fun t => φ (c y t)) ∩ U = range φ ∩ U := by
    ext q
    refine and_congr_left fun hq => ⟨fun h1 => ?_, ?_⟩
    · obtain ⟨y, t, rfl⟩ := mem_iUnion.1 h1
      exact mem_range_self _
    · rintro ⟨z, rfl⟩
      obtain ⟨y, t, rfl⟩ := hUc _ hq z rfl
      exact mem_iUnion.2 ⟨y, t, rfl⟩
  exact ⟨dirs, hne, hnorm, hch.imp (fun h' => h'.of_inter_eq hU hxU heq)
    fun h' => ⟨h'.1, h'.2.of_inter_eq hU hxU heq⟩⟩

/-- **The image of an immersion** of circles and intervals with simple transverse crossings is a
curve diagram. -/
theorem isCurveDiagram : IsCurveDiagram M (range φ) where
  isCompact := isCompact_range h.continuous
  unmarked := by
    rintro _ ⟨x, rfl⟩ hx
    have hxe : x ∉ ends n m := fun hxe => hx ((h.mem_iff x).2 hxe)
    by_cases hs : ∀ y, φ y = φ x → y = x
    · exact Or.inl (h.planarAt_line hxe hs)
    · push Not at hs
      obtain ⟨y, hy, hyx⟩ := hs
      exact Or.inr (h.planarAt_cross hxe hyx hy)
  marked := by
    rintro _ ⟨x, rfl⟩ hx
    exact h.exists_star hx
  finite_marked := by
    refine ((finite_ends n m).image φ).subset ?_
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact mem_image_of_mem φ ((h.mem_iff x).1 hx)

end IsImmersed

/-- **The diagrams by local models are the images of immersed curves.** -/
theorem isCurveDiagram_iff {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {M K : Set S} :
    IsCurveDiagram M K ↔ ∃ (n m : ℕ) (φ : Curves n m → S), IsImmersed M φ ∧ range φ = K :=
  ⟨exists_isImmersed, fun ⟨_, _, _, h, hK⟩ => hK ▸ h.isCurveDiagram⟩

end Checks.ImmersedDiagram
