/-
The book decomposition of the complement of a closed braid in the 3-sphere.
-/
import Canon.Lemmas.Braid.BookRegionsCharts
import Canon.Lemmas.Braid.BookRegionsContractible
import Canon.Lemmas.Knot.SphereRegions
import Canon.Lemmas.Knot.Stereographic

/-!
# The book decomposition of the complement of a closed braid

The complement of a closed braid in the 3-sphere is covered by the images of the two charts of
the product of the page and a circle, by the tube around the axis and by a cap around the pole.
This file shows that these four open sets form a book decomposition in the sense of
`CyclicCovering.IsBookDecomposition`: the charts are page-like and meet in two page-like strips,
the tube and the cap are contractible and meet in the two contractible ends of the tube, and all
the intersections of a chart or a strip with the tube, the cap or an end are contractible.

## Main definitions

* `Braid.Straighten.IsBookChart C χ I`: the map `χ` of the product of the page and the line is,
  on the depths of `I`, a chart of the complement of `C` that carries open contractible parts of
  the page to open contractible sets and meets the tube around the axis, the far region and the
  two ends of the tube in the images of the corresponding parts of the page.

## Main results

* `Knot.sphereLift_inter`, `Knot.sphereLift_union`, `Knot.sphereLift_iUnion`,
  `Knot.disjoint_sphereLift`, `Knot.sphereLift_inter_sphereCap`: the algebra of the images in the
  3-sphere of sets of space.
* `Braid.Straighten.IsBookChart.isPageLike`: the image of a chart is page-like.
* `Braid.Straighten.isBookChart_wordChart`, `Braid.Straighten.isBookChart_seamChart`: the two
  charts of the complement of a closed braid.
* `Braid.IsClosedBraid.isBookDecomposition`: the book decomposition of the complement of a closed
  braid in the 3-sphere.
-/

open Set Metric Knot
open scoped Manifold

namespace Knot

variable {C P Q : Set (EuclideanSpace ℝ (Fin 3))}

/-- The image in the 3-sphere of an intersection is the intersection of the images. -/
theorem sphereLift_inter : sphereLift C (P ∩ Q) = sphereLift C P ∩ sphereLift C Q := by
  rw [sphereLift, image_inter stereoInv_injective]
  rfl

/-- The image in the 3-sphere of a union is the union of the images. -/
theorem sphereLift_union : sphereLift C (P ∪ Q) = sphereLift C P ∪ sphereLift C Q := by
  rw [sphereLift, image_union]
  rfl

/-- The image in the 3-sphere of a union of a family is the union of the images. -/
theorem sphereLift_iUnion {ι : Sort*} (P : ι → Set (EuclideanSpace ℝ (Fin 3))) :
    sphereLift C (⋃ i, P i) = ⋃ i, sphereLift C (P i) := by
  simp only [sphereLift, image_iUnion, preimage_iUnion]

/-- The images in the 3-sphere of disjoint sets are disjoint. -/
theorem disjoint_sphereLift (h : Disjoint P Q) : Disjoint (sphereLift C P) (sphereLift C Q) :=
  ((disjoint_image_iff stereoInv_injective).2 h).preimage _

/-- The part in the cap around the pole of the image of a set of space is the image of its points
at distance more than `R` from the origin. -/
theorem sphereLift_inter_sphereCap (R : ℝ) :
    sphereLift C P ∩ sphereCap C R = sphereLift C (P ∩ {x | R < ‖x‖}) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    by_contra hR
    exact hy ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hR), hxy⟩
  · rintro ⟨x, ⟨hx, hR⟩, hxy⟩
    refine ⟨⟨x, hx, hxy⟩, ?_⟩
    rintro ⟨x', hx', hxy'⟩
    rw [stereoInv_injective (hxy'.trans hxy.symm)] at hx'
    exact not_le.2 hR (mem_closedBall_zero_iff.1 hx')

end Knot

namespace Braid

namespace Straighten

variable {n : ℕ}

/-- A chart of the complement of a set `C` of space for a book decomposition: the map `χ` of the
product of the page and the line is injective on the depths of `I`, its image there does not
meet `C`, it carries the product of an open, respectively contractible, part of the page and `I`
to an open, respectively contractible, set, and its image meets the tube around the axis, the
far region and the two ends of the tube in the images of the collar, of the far part and of the
two far parts of the collar of the page. -/
structure IsBookChart (C : Set (EuclideanSpace ℝ (Fin 3)))
    (χ : ↥(page n) × ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop where
  injOn : InjOn χ (univ ×ˢ I)
  disjoint : Disjoint (χ '' (univ ×ˢ I)) C
  isOpen_image : ∀ A : Set ↥(page n), IsOpen A → IsOpen (χ '' (A ×ˢ I))
  contractibleSpace_image : ∀ A : Set ↥(page n), ContractibleSpace ↥A →
    ContractibleSpace ↥(χ '' (A ×ˢ I))
  axisTube_inter : axisTube ∩ χ '' (univ ×ˢ I) = χ '' (pageCollar n ×ˢ I)
  farRegion_inter : farRegion n ∩ χ '' (univ ×ˢ I) = χ '' (pageFar n ×ˢ I)
  upperEnd_inter : upperEnd n ∩ χ '' (univ ×ˢ I) = χ '' (pageEndUpper n ×ˢ I)
  lowerEnd_inter : lowerEnd n ∩ χ '' (univ ×ˢ I) = χ '' (pageEndLower n ×ˢ I)

namespace IsBookChart

variable {C : Set (EuclideanSpace ℝ (Fin 3))} {χ : ↥(page n) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {I : Set ℝ}

/-- A chart carries the intersection of two parts of the page to the intersection of their
images. -/
theorem image_inter (h : IsBookChart C χ I) (A B : Set ↥(page n)) :
    χ '' (A ×ˢ I) ∩ χ '' (B ×ˢ I) = χ '' ((A ∩ B) ×ˢ I) := by
  rw [inter_prod]
  exact (h.injOn.image_inter (prod_mono (subset_univ _) subset_rfl)
    (prod_mono (subset_univ _) subset_rfl)).symm

/-- A chart carries disjoint parts of the page to disjoint sets. -/
theorem disjoint_image (h : IsBookChart C χ I) {A B : Set ↥(page n)} (hAB : Disjoint A B) :
    Disjoint (χ '' (A ×ˢ I)) (χ '' (B ×ˢ I)) := by
  rw [disjoint_iff_inter_eq_empty, h.image_inter, disjoint_iff_inter_eq_empty.1 hAB, empty_prod,
    image_empty]

/-- The image in the 3-sphere of the image under a chart of an open contractible part of the
page is open and contractible. -/
theorem isSimpleOpen (h : IsBookChart C χ I) {A : Set ↥(page n)} (hA : IsOpen A)
    (hc : ContractibleSpace ↥A) :
    CyclicCovering.IsSimpleOpen (sphereLift C (χ '' (A ×ˢ I))) :=
  isSimpleOpen_sphereLift (h.isOpen_image A hA)
    (h.disjoint.mono_left (image_mono (prod_mono (subset_univ _) subset_rfl)))
    (h.contractibleSpace_image A hc)

/-- **The image of a chart is page-like**: it is the union of the image of the cut page, which is
contractible, and of the images of the strips around the rays of the cut, which are contractible,
pairwise disjoint and meet the image of the cut page in the images of their two halves. -/
theorem isPageLike (h : IsBookChart C χ I) :
    CyclicCovering.IsPageLike (sphereLift C (χ '' (univ ×ˢ I))) := by
  refine ⟨n, sphereLift C (χ '' ((Subtype.val ⁻¹' pageCut n) ×ˢ I)),
    fun k => sphereLift C (χ '' ((Subtype.val ⁻¹' sheet n k) ×ˢ I)),
    fun k => sphereLift C
      (χ '' ((Subtype.val ⁻¹' (sheet n k ∩ {p : ℂ | p.re < (k.val : ℝ)})) ×ˢ I)),
    fun k => sphereLift C
      (χ '' ((Subtype.val ⁻¹' (sheet n k ∩ {p : ℂ | (k.val : ℝ) < p.re})) ×ˢ I)),
    ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun j k hjk => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · exact h.isSimpleOpen ((isOpen_pageCut n).preimage continuous_subtype_val)
      (contractibleSpace_val_preimage_pageCut n)
  · exact h.isSimpleOpen ((isOpen_sheet k).preimage continuous_subtype_val)
      (contractibleSpace_val_preimage_sheet k)
  · exact h.isSimpleOpen (((isOpen_sheet k).inter
      (isOpen_lt Complex.continuous_re continuous_const)).preimage continuous_subtype_val)
      (contractibleSpace_val_preimage_sheet_left k)
  · exact h.isSimpleOpen (((isOpen_sheet k).inter
      (isOpen_lt continuous_const Complex.continuous_re)).preimage continuous_subtype_val)
      (contractibleSpace_val_preimage_sheet_right k)
  · exact disjoint_sphereLift (h.disjoint_image ((disjoint_sheet hjk).preimage _))
  · rw [← sphereLift_inter, h.image_inter, ← preimage_inter, inter_comm (pageCut n),
      sheet_inter_pageCut, preimage_union, union_prod, image_union, sphereLift_union, union_comm]
  · refine disjoint_sphereLift (h.disjoint_image (Disjoint.preimage _ ?_))
    exact disjoint_left.2 fun p hp hp' => lt_asymm (show p.re < (k.val : ℝ) from hp.2) hp'.2
  · rw [← sphereLift_iUnion, ← sphereLift_union, ← image_iUnion, ← image_union,
      ← iUnion_prod_const, ← union_prod, ← preimage_iUnion, ← preimage_union, pageCut_union_sheet,
      Subtype.coe_preimage_self]

/-- The image of a chart meets the tube around the axis, the cap around the pole and the two ends
of the tube in open contractible sets. -/
theorem isSimpleOpen_inter (h : IsBookChart C χ I) :
    ∀ B ∈ ({sphereLift C axisTube, sphereCap C ((n : ℝ) + 2), sphereLift C (upperEnd n),
      sphereLift C (lowerEnd n)} :
        Set (Set ↥((stereoInv '' C)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))),
      CyclicCovering.IsSimpleOpen (sphereLift C (χ '' (univ ×ˢ I)) ∩ B) := by
  have h₁ : IsOpen (pageCollar n) :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have h₂ : IsOpen (pageFar n) := isOpen_lt continuous_const (by fun_prop)
  rintro B (rfl | rfl | rfl | rfl)
  · rw [← sphereLift_inter, inter_comm, h.axisTube_inter]
    exact h.isSimpleOpen h₁ (contractibleSpace_pageCollar n)
  · rw [sphereLift_inter_sphereCap, inter_comm]
    change CyclicCovering.IsSimpleOpen (sphereLift C (farRegion n ∩ χ '' (univ ×ˢ I)))
    rw [h.farRegion_inter]
    exact h.isSimpleOpen h₂ (contractibleSpace_pageFar n)
  · rw [← sphereLift_inter, inter_comm, h.upperEnd_inter]
    exact h.isSimpleOpen ((h₁.inter h₂).inter
      (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const))
      (contractibleSpace_pageEndUpper n)
  · rw [← sphereLift_inter, inter_comm, h.lowerEnd_inter]
    exact h.isSimpleOpen ((h₁.inter h₂).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)))
      (contractibleSpace_pageEndLower n)

end IsBookChart

/-- The chart away from the seam of the complement of a closed braid is a chart for a book
decomposition on every open interval of depths between `0` and the length of the word. -/
theorem isBookChart_wordChart {m : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ w.length) :
    IsBookChart L.carrier (wordChart w) (Ioo a b) where
  injOn := by
    rintro ⟨q, s⟩ ⟨-, hs⟩ ⟨q', s'⟩ ⟨-, hs'⟩ e
    have h := (isOpenEmbedding_wordChart hw).injective
      (a₁ := (q, ⟨s, ha.trans_lt hs.1, hs.2.trans_le hb⟩))
      (a₂ := (q', ⟨s', ha.trans_lt hs'.1, hs'.2.trans_le hb⟩)) e
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, Subtype.mk.inj h2]
  disjoint := disjoint_compl_left.mono_left ((image_mono (prod_mono subset_rfl
    (Ioo_subset_Ioo ha hb))).trans (hL.image_wordChart_subset_compl_carrier hw))
  isOpen_image _ hA := isOpen_image_wordChart_prod hw hA ha hb
  contractibleSpace_image _ hA := contractibleSpace_image_wordChart_prod hw hA ha hab hb
  axisTube_inter := axisTube_inter_image_wordChart w _
  farRegion_inter := farRegion_inter_image_wordChart w _
  upperEnd_inter := upperEnd_inter_image_wordChart w _
  lowerEnd_inter := lowerEnd_inter_image_wordChart w _

/-- The chart around the seam of the complement of a closed braid is a chart for a book
decomposition on the depths between `-1 / 2` and `1 / 2`. -/
theorem isBookChart_seamChart {m : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    IsBookChart L.carrier (seamChart w) (Ioo (-1 / 2 : ℝ) (1 / 2)) where
  injOn := by
    rintro ⟨q, s⟩ ⟨-, hs⟩ ⟨q', s'⟩ ⟨-, hs'⟩ e
    have h := (isOpenEmbedding_seamChart hw).injective (a₁ := (q, ⟨s, hs⟩))
      (a₂ := (q', ⟨s', hs'⟩)) e
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, Subtype.mk.inj h2]
  disjoint := disjoint_compl_left.mono_left (hL.image_seamChart_subset_compl_carrier hw)
  isOpen_image _ hA := isOpen_image_seamChart_prod hw hA le_rfl le_rfl
  contractibleSpace_image _ hA :=
    contractibleSpace_image_seamChart_prod hw hA le_rfl (by norm_num) le_rfl
  axisTube_inter := axisTube_inter_image_seamChart w _
  farRegion_inter := farRegion_inter_image_seamChart w _
  upperEnd_inter := upperEnd_inter_image_seamChart w _
  lowerEnd_inter := lowerEnd_inter_image_seamChart w _

/-- **The complement of a closed braid in the 3-sphere has a book decomposition**: the
two charts of the product of the page and a circle, their two overlaps, the tube around the axis
and the cap around the pole, which meet in the two ends of the tube. -/
theorem _root_.Braid.IsClosedBraid.isBookDecomposition {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    CyclicCovering.IsBookDecomposition
      (sphereLift L.carrier (wordChart w '' (univ ×ˢ Ioo (0 : ℝ) w.length)))
      (sphereLift L.carrier (seamChart w '' (univ ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2))))
      (sphereLift L.carrier (wordChart w '' (univ ×ˢ Ioo (0 : ℝ) (1 / 2))))
      (sphereLift L.carrier (wordChart w '' (univ ×ˢ Ioo ((w.length : ℝ) - 1 / 2) w.length)))
      (sphereLift L.carrier axisTube) (sphereCap L.carrier ((n : ℝ) + 2))
      (sphereLift L.carrier (upperEnd n)) (sphereLift L.carrier (lowerEnd n)) := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have h₁ := isBookChart_wordChart hw hL (a := 0) (b := w.length) le_rfl (by linarith) le_rfl
  have h₂ := isBookChart_seamChart hw hL
  have h₃ := isBookChart_wordChart hw hL (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by linarith)
  have h₄ := isBookChart_wordChart hw hL (a := (w.length : ℝ) - 1 / 2) (b := w.length)
    (by linarith) (by linarith) le_rfl
  have hN : Disjoint axisTube L.carrier :=
    disjoint_compl_left.mono_left (hL.axisTube_subset_compl_carrier hw)
  have hfar : IsOpen (farRegion n) := isOpen_lt continuous_const continuous_norm
  exact
    { isPageLike_left := h₁.isPageLike
      isPageLike_right := h₂.isPageLike
      isPageLike_inter := h₃.isPageLike
      isPageLike_inter' := h₄.isPageLike
      inter_eq := by
        rw [← sphereLift_inter, image_wordChart_inter_image_seamChart hw, sphereLift_union]
      disjoint_inter := disjoint_sphereLift (disjoint_image_wordChart_strips hw)
      isSimpleOpen_N := isSimpleOpen_sphereLift isOpen_axisTube hN contractibleSpace_axisTube
      isSimpleOpen_B := isSimpleOpen_sphereCap (by positivity) (hL.carrier_subset_closedBall hw)
      isSimpleOpen_T := isSimpleOpen_sphereLift
        ((isOpen_axisTube.inter hfar).inter (isOpen_lt continuous_const (by fun_prop)))
        (hN.mono_left fun _ hx => hx.1.1) (contractibleSpace_upperEnd n)
      isSimpleOpen_T' := isSimpleOpen_sphereLift
        ((isOpen_axisTube.inter hfar).inter (isOpen_lt (by fun_prop) continuous_const))
        (hN.mono_left fun _ hx => hx.1.1) (contractibleSpace_lowerEnd n)
      inter_binding := by
        rw [sphereLift_inter_sphereCap, ← sphereLift_union, ← axisTube_inter_farRegion]
        rfl
      disjoint_binding := disjoint_sphereLift (disjoint_upperEnd_lowerEnd n)
      isSimpleOpen_inter := by
        rintro W (rfl | rfl | rfl | rfl) B hB
        exacts [h₁.isSimpleOpen_inter B hB, h₂.isSimpleOpen_inter B hB,
          h₃.isSimpleOpen_inter B hB, h₄.isSimpleOpen_inter B hB]
      union_eq := by
        refine eq_univ_of_forall fun y => ?_
        by_cases hy : y.1 ∈ range stereoInv
        · obtain ⟨x, hx⟩ := hy
          have hxL : x ∈ L.carrierᶜ := fun hxL => y.2 ⟨x, hxL, hx⟩
          rw [hL.compl_carrier_eq hw] at hxL
          rcases hxL with (h | h) | (h | h)
          · exact Or.inr (Or.inl ⟨x, h, hx⟩)
          · exact Or.inl (Or.inl ⟨x, h, hx⟩)
          · exact Or.inr (Or.inl ⟨x, h, hx⟩)
          · exact Or.inl (Or.inr ⟨x, h, hx⟩)
        · exact Or.inr (Or.inr fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩) }

end Straighten

end Braid
