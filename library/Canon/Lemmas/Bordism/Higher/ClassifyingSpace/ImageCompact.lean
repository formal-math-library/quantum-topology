/-
The image of a family of bordisms under a reembedding is compact over compact sets.
-/
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.LocalExtension
import Canon.Lemmas.Bordism.Torus.ModelSimplex

/-!
# Compactness of the images of families of bordisms

The heights over the outer intervals are kept by a reembedding.  So the points of a family that it
takes over a compact part of the boxes lie over a compact part of the boxes, and form a compact set.
As a consequence, a reembedding is a homeomorphism onto its image.

## Main results

* `HigherBord.IsReembedding.isCompact_inter`: compactness.
* `HigherBord.IsReembedding.eventually_mem_image`: points near the image of a point are images of
  points near the point.
-/

open Filter Topology Set

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

namespace IsReembedding

variable {σ : PBordSimplex r n d k l} {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}

/-- The image of a family lies over its boxes. -/
theorem mem_boxFamily (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) :
    ((φ x).2, x.2.2) ∈ boxFamily σ.I := fun a => by
  obtain ⟨ha, hb⟩ := σ.subset_box x hx a
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge ((σ.I a).b 0 x.2.2) (x.2.1 a) with h' | h'
    · exact ((σ.I a).lt 0 _).trans (h.above a 0 x hx h')
    · exact ha.trans_eq (h.cut a 0 x hx ha.le h' a le_rfl).1.symm
  · rcases lt_or_ge (x.2.1 a) ((σ.I a).a (Fin.last _) x.2.2) with h' | h'
    · exact (h.below a _ x hx h').trans ((σ.I a).lt _ _)
    · exact (h.cut a _ x hx h' hb.le a le_rfl).1.trans_lt hb

/-- A height is at least the smaller one of its image and the end of the first interval. -/
theorem min_le (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) (a : Fin d) :
    min ((φ x).2 a) ((σ.I a).b 0 x.2.2) ≤ x.2.1 a := by
  rcases lt_or_ge ((σ.I a).b 0 x.2.2) (x.2.1 a) with h' | h'
  · exact (min_le_right _ _).trans h'.le
  · exact (min_le_left _ _).trans (h.cut a 0 x hx (σ.subset_box x hx a).1.le h' a le_rfl).1.le

/-- A height is at most the larger one of its image and the start of the last interval. -/
theorem le_max (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) (a : Fin d) :
    x.2.1 a ≤ max ((φ x).2 a) ((σ.I a).a (Fin.last _) x.2.2) := by
  rcases lt_or_ge (x.2.1 a) ((σ.I a).a (Fin.last _) x.2.2) with h' | h'
  · exact h'.le.trans (le_max_right _ _)
  · exact (h.cut a _ x hx h' (σ.subset_box x hx a).2.le a le_rfl).1.ge.trans (le_max_left _ _)

/-- The points of a family that are taken over a compact part of the boxes lie over a compact part
of the boxes. -/
theorem exists_isCompact (h : IsReembedding σ φ φ') {K : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hKI : K ⊆ boxFamily σ.I) (hK : IsCompact K) :
    ∃ K' ⊆ boxFamily σ.I, IsCompact K' ∧ ∀ x ∈ σ.M, ((φ x).2, x.2.2) ∈ K → x.2 ∈ K' := by
  let lo : (Fin d → ℝ) × ExtSimplex l → Fin d → ℝ := fun q a => min (q.1 a) ((σ.I a).b 0 q.2)
  let hi : (Fin d → ℝ) × ExtSimplex l → Fin d → ℝ := fun q a =>
    max (q.1 a) ((σ.I a).a (Fin.last _) q.2)
  let g : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) → (Fin d → ℝ) × ExtSimplex l := fun p =>
    (fun a => lo p.1 a + p.2 a * (hi p.1 a - lo p.1 a), p.1.2)
  have ht : ∀ a, Continuous fun q : (Fin d → ℝ) × ExtSimplex l => q.1 a := fun a =>
    (continuous_apply a).comp continuous_fst
  have hlo : Continuous lo := continuous_pi fun a =>
    (ht a).min (((σ.I a).continuous_b 0).comp continuous_snd)
  have hhi : Continuous hi := continuous_pi fun a =>
    (ht a).max (((σ.I a).continuous_a _).comp continuous_snd)
  have hg : Continuous g := by
    refine (continuous_pi fun a => ?_).prodMk (continuous_snd.comp continuous_fst)
    have h₁ : Continuous fun p : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) => lo p.1 a :=
      (continuous_apply a).comp (hlo.comp continuous_fst)
    have h₂ : Continuous fun p : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) => hi p.1 a :=
      (continuous_apply a).comp (hhi.comp continuous_fst)
    exact h₁.add (((continuous_apply a).comp continuous_snd).mul (h₂.sub h₁))
  have hlh : ∀ q a, lo q a ≤ hi q a := fun q a => (min_le_left _ _).trans (le_max_left _ _)
  refine ⟨g '' K ×ˢ Set.pi univ fun _ => Icc 0 1, ?_,
    (hK.prod (isCompact_univ_pi fun _ => isCompact_Icc)).image hg, fun x hx hxK => ?_⟩
  · rintro _ ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ a
    obtain ⟨h₁, h₂⟩ := hKI hq a
    obtain ⟨hu₀, hu₁⟩ := hu a trivial
    have h₃ : (σ.I a).a 0 q.2 < lo q a := lt_min h₁ ((σ.I a).lt 0 _)
    have h₄ : hi q a < (σ.I a).b (Fin.last _) q.2 := max_lt h₂ ((σ.I a).lt _ _)
    have h₅ := hlh q a
    refine ⟨h₃.trans_le ?_, lt_of_le_of_lt ?_ h₄⟩
    · exact le_add_of_nonneg_right (mul_nonneg hu₀ (sub_nonneg.2 h₅))
    · change lo q a + u a * (hi q a - lo q a) ≤ hi q a
      nlinarith
  · have h₁ := h.min_le hx
    have h₂ := h.le_max hx
    refine ⟨((((φ x).2, x.2.2) : (Fin d → ℝ) × ExtSimplex l), fun a =>
      (x.2.1 a - lo ((φ x).2, x.2.2) a) / (hi ((φ x).2, x.2.2) a - lo ((φ x).2, x.2.2) a)),
      ⟨hxK, fun a _ => ⟨?_, ?_⟩⟩, Prod.ext (funext fun a => ?_) rfl⟩
    · exact div_nonneg (sub_nonneg.2 (h₁ a)) (sub_nonneg.2 (hlh _ a))
    · exact div_le_one_of_le₀ (sub_le_sub_right (h₂ a) _) (sub_nonneg.2 (hlh _ a))
    · change lo ((φ x).2, x.2.2) a + _ * _ = x.2.1 a
      rcases eq_or_ne (hi ((φ x).2, x.2.2) a - lo ((φ x).2, x.2.2) a) 0 with h₃ | h₃
      · rw [h₃, mul_zero, add_zero]
        exact le_antisymm (h₁ a) ((h₂ a).trans (sub_eq_zero.1 h₃).le)
      · rw [div_mul_cancel₀ _ h₃]
        exact add_sub_cancel _ _

/-- The heights of the image are continuous. -/
theorem continuousOn_snd (h : IsReembedding σ φ φ') :
    ContinuousOn (fun x => ((φ x).2, x.2.2)) σ.M :=
  (continuousOn_pi.2 fun a => (h.smooth_snd a).continuousOn).prodMk
    (continuous_snd.comp continuous_snd).continuousOn

/-- The first coordinates of a reembedding are continuous. -/
theorem continuousOn_imageMap (h : IsReembedding σ φ φ') (R : ℕ) :
    ContinuousOn (imageMap R φ) σ.M :=
  (continuousOn_pi.2 fun i : Fin R => (h.smooth_fst i).continuousOn).prodMk h.continuousOn_snd

/-- The points of a family that are taken over a compact part of the boxes form a compact set. -/
theorem isCompact_inter (h : IsReembedding σ φ φ') {K : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hKI : K ⊆ boxFamily σ.I) (hK : IsCompact K) :
    IsCompact (σ.M ∩ {x | ((φ x).2, x.2.2) ∈ K}) := by
  obtain ⟨K', hK'I, hK', h'⟩ := h.exists_isCompact hKI hK
  have hC := σ.proper K' hK'I hK'
  have : σ.M ∩ {x | ((φ x).2, x.2.2) ∈ K} =
      (σ.M ∩ Prod.snd ⁻¹' K') ∩ (fun x => ((φ x).2, x.2.2)) ⁻¹' K :=
    Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, h' x hx.1 hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [this]
  have hc := h.continuousOn_snd.mono (inter_subset_left (s := σ.M) (t := Prod.snd ⁻¹' K'))
  exact hC.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hC.isClosed hK.isClosed)
    inter_subset_left

/-- Points near the image of a point are images of points near the point. -/
theorem eventually_mem_image (h : IsReembedding σ φ φ') {R : ℕ}
    (hR : ∀ i, R ≤ i → ∀ x ∈ σ.M, (φ x).1 i = 0) {x : Total r d l} (hx : x ∈ σ.M)
    {W : Set (Total r d l)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (imageMap R φ x), z ∈ imageMap R φ '' σ.M → z ∈ imageMap R φ '' (σ.M ∩ W) := by
  have : LocallyCompactSpace (ExtSimplex l) :=
    (ExtendedSimplex.chart l).isClosedEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hxK, hKI⟩ := exists_compact_subset (isOpen_boxFamily σ.I) (h.mem_boxFamily hx)
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.1 hW
  have hC : IsCompact ((σ.M ∩ {y | ((φ y).2, y.2.2) ∈ K}) \ O) := (h.isCompact_inter hKI hK).diff hO
  have hC' := hC.image_of_continuousOn
    ((h.continuousOn_imageMap R).mono (sdiff_subset.trans inter_subset_left))
  have hnot : imageMap R φ x ∉ imageMap R φ '' ((σ.M ∩ {y | ((φ y).2, y.2.2) ∈ K}) \ O) := by
    rintro ⟨y, ⟨⟨hy, -⟩, hyO⟩, hyx⟩
    refine hyO ?_
    have hs : y.2.2 = x.2.2 := congrArg (fun z => z.2.2) hyx
    have hφ : φ y = φ x := by
      refine Prod.ext (funext fun i => ?_) (congrArg (fun z => z.2.1) hyx)
      by_cases hi : i < R
      · exact congrFun (congrArg Prod.fst hyx) ⟨i, hi⟩
      · rw [hR i (not_lt.1 hi) y hy, hR i (not_lt.1 hi) x hx]
    exact h.injective y hy x hx hs hφ ▸ hxO
  have hK' : ∀ᶠ z in 𝓝 (imageMap R φ x), z.2 ∈ interior K :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hxK)
  filter_upwards [hC'.isClosed.isOpen_compl.mem_nhds hnot, hK'] with z hz hzK
  rintro ⟨y, hy, rfl⟩
  refine ⟨y, ⟨hy, hOW ?_⟩, rfl⟩
  by_contra hyO
  exact hz ⟨y, ⟨⟨hy, show _ ∈ K from interior_subset hzK⟩, hyO⟩, rfl⟩

end IsReembedding

end HigherBord
