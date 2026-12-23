/-
The two charts of the complement of a closed braid, the tube around the axis and the far region:
set identities in space.
-/
import Canon.Lemmas.Braid.BookRegions

/-!
# The regions of a closed braid complement in the two charts

The two charts `Braid.Straighten.wordChart w` and `Braid.Straighten.seamChart w` of the
complement of the closed braid of a word `w` on `n` strands carry the far part of the page to
the far region of space, and the two far parts of the collar of the page to the two ends of the
tube around the axis. The closed braid lies in the closed ball of radius `n + 2`, and the images
under the charts of the products of an open contractible part of the page and an open interval
of depths are open and contractible.

## Main results

* `Braid.Straighten.norm_cylMap`: the distance from the origin of a point of the winding map.
* `Braid.Straighten.wordMap_of_lt_norm`, `Braid.Straighten.seam_of_lt_norm`: the maps that follow
  the braid fix the points of the plane at distance more than `n + 2` from the point `n`.
* `Braid.Straighten.farRegion_inter_image_wordChart`,
  `Braid.Straighten.upperEnd_inter_image_wordChart`,
  `Braid.Straighten.lowerEnd_inter_image_wordChart`, and the same for `seamChart`: the parts of
  the images of the charts in the far region and in the two ends of the tube.
* `Braid.Straighten.axisTube_inter_farRegion`: the far part of the tube consists of its two ends.
* `Braid.IsClosedBraid.carrier_subset_closedBall`: a closed braid on `n` strands lies in the
  closed ball of radius `n + 2`.
* `Braid.Straighten.isOpen_image_wordChart_prod`,
  `Braid.Straighten.contractibleSpace_image_wordChart_prod`, and the same for `seamChart`: images
  of products under the charts.
-/

open Set Metric
open scoped Manifold

namespace Braid

namespace Straighten

variable {n : ℕ}

/-! ### The winding map and the far points of the plane -/

/-- The height of a point of the winding map is minus the imaginary part of the point of the
plane. -/
theorem cylMap_apply_two (n : ℕ) (m : ℝ) (p : ℂ) (s : ℝ) : cylMap n m (p, s) 2 = -p.im :=
  rfl

/-- The distance from the origin of a point of the winding map is the distance of the point of
the plane from the point `n` of the axis. -/
theorem norm_cylMap (n : ℕ) (m : ℝ) (p : ℂ) (s : ℝ) : ‖cylMap n m (p, s)‖ = ‖p - n‖ := by
  have h : ‖cylMap n m (p, s)‖ ^ 2 = ‖p - n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [cylMap_sq_add_sq, cylMap_apply_two]
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The twist of a letter fixes the points at distance more than `n + 2` from the point `n`. -/
theorem letterMap_of_lt_norm (a : Fin (n - 1) × Bool) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) + 2 < ‖p - n‖) : letterMap a s p = p := by
  apply twist_of_le
  have hi : (a.1.val : ℝ) + 2 ≤ n := by
    have h1 : a.1.val + 2 ≤ n := by have := a.1.isLt; omega
    exact_mod_cast h1
  have h1 : ‖(n : ℂ) - centre a‖ = (n : ℝ) - a.1.val - 1 / 2 := by
    have : (n : ℂ) - centre a = (((n : ℝ) - a.1.val - 1 / 2 : ℝ) : ℂ) := by
      simp [centre]
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h2 : ‖p - n‖ ≤ ‖p - centre a‖ + ‖(n : ℂ) - centre a‖ := by
    have := norm_sub_le (p - centre a) ((n : ℂ) - centre a)
    rwa [sub_sub_sub_cancel_right] at this
  have h3 : (0 : ℝ) ≤ a.1.val := Nat.cast_nonneg _
  linarith

/-- The map of a word fixes the points at distance more than `n + 2` from the point `n`. -/
theorem wordMap_of_lt_norm (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) + 2 < ‖p - n‖) : wordMap w s p = p := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change wordMap w (s - 1) (letterMap a s p) = p
    rw [letterMap_of_lt_norm a s hp, ih]

/-- The inverse of the map of a word fixes the points at distance more than `n + 2` from the
point `n`. -/
theorem wordInv_of_lt_norm (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) + 2 < ‖p - n‖) : wordInv w s p = p := by
  conv_lhs => rw [← wordMap_of_lt_norm w s hp]
  exact wordInv_wordMap w s p

/-- The maps near the seam fix the points at distance more than `n + 2` from the point `n`. -/
theorem seam_of_lt_norm (w : List (Fin (n - 1) × Bool)) (s : ℝ) {p : ℂ}
    (hp : (n : ℝ) + 2 < ‖p - n‖) : seam w s p = p := by
  rw [seam, wordInv_of_lt_norm w _ hp, wordMap_of_lt_norm w _ hp, wordMap_of_lt_norm w _ hp]

/-! ### The regions in a chart -/

/-- If a point of a chart lies in a set of space exactly when its point of the page lies in a
set of the page, then the part of the image of the chart in the set of space is the image of the
set of the page. -/
private theorem inter_image_prod_eq {X E : Type*} {f : X × ℝ → E} {S : Set E} {A : Set X}
    (h : ∀ q s, f (q, s) ∈ S ↔ q ∈ A) (I : Set ℝ) :
    S ∩ f '' (univ ×ˢ I) = f '' (A ×ˢ I) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨q, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(q, s), ⟨(h q s).1 hx, hs⟩, rfl⟩
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
    exact ⟨(h q s).2 hq, (q, s), ⟨mem_univ _, hs⟩, rfl⟩

/-- A point of a family of maps of the page that fix the points of real part at least
`n - 1 / 2`, wound around the axis, lies in the tube around the axis exactly when the point of
the page lies in the collar. -/
private theorem cylMap_comp_mem_axisTube_iff {m : ℝ} {Φ : ℝ → ℂ → ℂ}
    (hinj : ∀ s, Function.Injective (Φ s))
    (hfix : ∀ s p, (n : ℝ) - 1 / 2 ≤ p.re → Φ s p = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) (q : ↥(page n)) (s : ℝ) :
    cylMap n m (Φ s q, s) ∈ axisTube ↔ q ∈ pageCollar n := by
  constructor
  · intro hx
    have hx' : ((n : ℝ) - (Φ s q).re) ^ 2 < 1 / 4 := by
      rw [← cylMap_sq_add_sq m _ s]
      exact hx
    have h1 : (Φ s q).re < n := (hre s q).2 q.2.1
    have h2 : (n : ℝ) - 1 / 2 < (Φ s q).re := by nlinarith
    have h4 : Φ s q = q := hinj s (hfix s _ h2.le)
    change (n : ℝ) - 1 / 2 < (q : ℂ).re
    rw [h4] at h2
    exact h2
  · intro hq
    have hq' : (n : ℝ) - 1 / 2 < (q : ℂ).re := hq
    have hq'' : (q : ℂ).re < n := q.2.1
    change cylMap n m (Φ s q, s) 0 ^ 2 + cylMap n m (Φ s q, s) 1 ^ 2 < 1 / 4
    rw [cylMap_sq_add_sq, hfix s q hq'.le]
    nlinarith

/-- A point of a family of maps of the page that fix the points at distance more than `n + 2`
from the point `n`, wound around the axis, lies in the far region exactly when the point of the
page is far. -/
private theorem cylMap_comp_mem_farRegion_iff {m : ℝ} {Φ : ℝ → ℂ → ℂ}
    (hinj : ∀ s, Function.Injective (Φ s))
    (hfar : ∀ s (p : ℂ), (n : ℝ) + 2 < ‖p - n‖ → Φ s p = p) (q : ↥(page n)) (s : ℝ) :
    cylMap n m (Φ s q, s) ∈ farRegion n ↔ q ∈ pageFar n := by
  constructor
  · intro hx
    have hx' : (n : ℝ) + 2 < ‖Φ s q - n‖ := by
      rw [← norm_cylMap n m _ s]
      exact hx
    have h : Φ s q = q := hinj s (hfar s _ hx')
    change (n : ℝ) + 2 < ‖(q : ℂ) - n‖
    rw [h] at hx'
    exact hx'
  · intro hq
    have hq' : (n : ℝ) + 2 < ‖(q : ℂ) - n‖ := hq
    change (n : ℝ) + 2 < ‖cylMap n m (Φ s q, s)‖
    rw [norm_cylMap, hfar s q hq']
    exact hq'

/-- A point of a family of maps of the page that fix the points of real part at least
`n - 1 / 2` and the far points, wound around the axis, lies in the upper end of the tube around
the axis exactly when the point of the page is a far point of the collar of negative imaginary
part. -/
private theorem cylMap_comp_mem_upperEnd_iff {m : ℝ} {Φ : ℝ → ℂ → ℂ}
    (hinj : ∀ s, Function.Injective (Φ s))
    (hfix : ∀ s p, (n : ℝ) - 1 / 2 ≤ p.re → Φ s p = p)
    (hfar : ∀ s (p : ℂ), (n : ℝ) + 2 < ‖p - n‖ → Φ s p = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) (q : ↥(page n)) (s : ℝ) :
    cylMap n m (Φ s q, s) ∈ upperEnd n ↔ q ∈ pageEndUpper n := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hq : q ∈ pageFar n := (cylMap_comp_mem_farRegion_iff hinj hfar q s).1 h2
    refine ⟨⟨(cylMap_comp_mem_axisTube_iff hinj hfix hre q s).1 h1, hq⟩, ?_⟩
    have h4 : 0 < cylMap n m (Φ s q, s) 2 := h3
    rw [hfar s q hq, cylMap_apply_two] at h4
    change (q : ℂ).im < 0
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨(cylMap_comp_mem_axisTube_iff hinj hfix hre q s).2 h1,
      (cylMap_comp_mem_farRegion_iff hinj hfar q s).2 h2⟩, ?_⟩
    have h4 : (q : ℂ).im < 0 := h3
    change 0 < cylMap n m (Φ s q, s) 2
    rw [hfar s q h2, cylMap_apply_two]
    linarith

/-- A point of a family of maps of the page that fix the points of real part at least
`n - 1 / 2` and the far points, wound around the axis, lies in the lower end of the tube around
the axis exactly when the point of the page is a far point of the collar of positive imaginary
part. -/
private theorem cylMap_comp_mem_lowerEnd_iff {m : ℝ} {Φ : ℝ → ℂ → ℂ}
    (hinj : ∀ s, Function.Injective (Φ s))
    (hfix : ∀ s p, (n : ℝ) - 1 / 2 ≤ p.re → Φ s p = p)
    (hfar : ∀ s (p : ℂ), (n : ℝ) + 2 < ‖p - n‖ → Φ s p = p)
    (hre : ∀ s p, (Φ s p).re < n ↔ p.re < n) (q : ↥(page n)) (s : ℝ) :
    cylMap n m (Φ s q, s) ∈ lowerEnd n ↔ q ∈ pageEndLower n := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hq : q ∈ pageFar n := (cylMap_comp_mem_farRegion_iff hinj hfar q s).1 h2
    refine ⟨⟨(cylMap_comp_mem_axisTube_iff hinj hfix hre q s).1 h1, hq⟩, ?_⟩
    have h4 : cylMap n m (Φ s q, s) 2 < 0 := h3
    rw [hfar s q hq, cylMap_apply_two] at h4
    change 0 < (q : ℂ).im
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨(cylMap_comp_mem_axisTube_iff hinj hfix hre q s).2 h1,
      (cylMap_comp_mem_farRegion_iff hinj hfar q s).2 h2⟩, ?_⟩
    have h4 : 0 < (q : ℂ).im := h3
    change cylMap n m (Φ s q, s) 2 < 0
    rw [hfar s q h2, cylMap_apply_two]
    linarith

/-- The part of the image of the chart away from the seam in the far region is the image of the
far part of the page. -/
theorem farRegion_inter_image_wordChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    farRegion n ∩ wordChart w '' (univ ×ˢ I) = wordChart w '' (pageFar n ×ˢ I) :=
  inter_image_prod_eq (fun q s => cylMap_comp_mem_farRegion_iff (wordMap_injective w)
    (fun s _ hp => wordMap_of_lt_norm w s hp) q s) I

/-- The part of the image of the chart around the seam in the far region is the image of the
far part of the page. -/
theorem farRegion_inter_image_seamChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    farRegion n ∩ seamChart w '' (univ ×ˢ I) = seamChart w '' (pageFar n ×ˢ I) :=
  inter_image_prod_eq (fun q s => cylMap_comp_mem_farRegion_iff (seam_injective w)
    (fun s _ hp => seam_of_lt_norm w s hp) q s) I

/-- The part of the image of the chart away from the seam in the upper end of the tube around
the axis is the image of the far part of the collar of the page of negative imaginary part. -/
theorem upperEnd_inter_image_wordChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    upperEnd n ∩ wordChart w '' (univ ×ˢ I) = wordChart w '' (pageEndUpper n ×ˢ I) :=
  inter_image_prod_eq (fun q s => cylMap_comp_mem_upperEnd_iff (wordMap_injective w)
    (fun s _ hp => wordMap_of_le_re w s hp) (fun s _ hp => wordMap_of_lt_norm w s hp)
    (fun s p => wordMap_re_lt_iff w s p n (by linarith)) q s) I

/-- The part of the image of the chart around the seam in the upper end of the tube around the
axis is the image of the far part of the collar of the page of negative imaginary part. -/
theorem upperEnd_inter_image_seamChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    upperEnd n ∩ seamChart w '' (univ ×ˢ I) = seamChart w '' (pageEndUpper n ×ˢ I) :=
  inter_image_prod_eq (fun q s => cylMap_comp_mem_upperEnd_iff (seam_injective w)
    (fun s _ hp => seam_of_le_re w s hp) (fun s _ hp => seam_of_lt_norm w s hp)
    (fun s p => seam_re_lt_iff w s p n (by linarith)) q s) I

/-- The part of the image of the chart away from the seam in the lower end of the tube around
the axis is the image of the far part of the collar of the page of positive imaginary part. -/
theorem lowerEnd_inter_image_wordChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    lowerEnd n ∩ wordChart w '' (univ ×ˢ I) = wordChart w '' (pageEndLower n ×ˢ I) :=
  inter_image_prod_eq (fun q s => cylMap_comp_mem_lowerEnd_iff (wordMap_injective w)
    (fun s _ hp => wordMap_of_le_re w s hp) (fun s _ hp => wordMap_of_lt_norm w s hp)
    (fun s p => wordMap_re_lt_iff w s p n (by linarith)) q s) I

/-- The part of the image of the chart around the seam in the lower end of the tube around the
axis is the image of the far part of the collar of the page of positive imaginary part. -/
theorem lowerEnd_inter_image_seamChart (w : List (Fin (n - 1) × Bool)) (I : Set ℝ) :
    lowerEnd n ∩ seamChart w '' (univ ×ˢ I) = seamChart w '' (pageEndLower n ×ˢ I) :=
  inter_image_prod_eq (fun q s => cylMap_comp_mem_lowerEnd_iff (seam_injective w)
    (fun s _ hp => seam_of_le_re w s hp) (fun s _ hp => seam_of_lt_norm w s hp)
    (fun s p => seam_re_lt_iff w s p n (by linarith)) q s) I

/-! ### The ends of the tube and the ball of the braid -/

/-- The far part of the tube around the axis consists of its upper end and its lower end. -/
theorem axisTube_inter_farRegion (n : ℕ) : axisTube ∩ farRegion n = upperEnd n ∪ lowerEnd n := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : x 0 ^ 2 + x 1 ^ 2 < 1 / 4 := h1
    have h2' : (n : ℝ) + 2 < ‖x‖ := h2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have h4 : x 2 ≠ 0 := by
      intro h0
      rw [h0] at h3
      nlinarith [norm_nonneg x]
    rcases lt_or_gt_of_ne h4 with h5 | h5
    · exact Or.inr ⟨⟨h1, h2⟩, h5⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h5⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- The upper end and the lower end of the tube around the axis are disjoint. -/
theorem disjoint_upperEnd_lowerEnd (n : ℕ) : Disjoint (upperEnd n) (lowerEnd n) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, h1⟩ ⟨-, h2⟩
  have h1' : 0 < x 2 := h1
  have h2' : x 2 < 0 := h2
  linarith

/-- A closed braid on `n` strands lies in the closed ball of radius `n + 2` about the origin. -/
theorem _root_.Braid.IsClosedBraid.carrier_subset_closedBall {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) :
    L.carrier ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ((n : ℝ) + 2) := by
  rw [hL.carrier_eq_image_cylMap hw]
  rintro x ⟨k, s, -, -, rfl⟩
  rw [mem_closedBall, dist_zero_right, norm_cylMap]
  have h1 := strand_re_mem w k s
  have h2 := abs_le.1 (strand_abs_im_le w k s)
  have h3 : ‖strand w k s - n‖ ≤ |(strand w k s - n).re| + |(strand w k s - n).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have h4 : |(strand w k s - n).re| ≤ n := by
    rw [Complex.sub_re, Complex.natCast_re, abs_le]
    constructor <;> linarith
  have h5 : |(strand w k s - n).im| ≤ 1 / 2 := by
    rw [Complex.sub_im, Complex.natCast_im, sub_zero]
    exact strand_abs_im_le w k s
  linarith

/-- The images under the chart away from the seam of the depths just after the seam and of the
depths just before the seam are disjoint. -/
theorem disjoint_image_wordChart_strips {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) :
    Disjoint (wordChart w '' (univ ×ˢ Ioo (0 : ℝ) (1 / 2)))
      (wordChart w '' (univ ×ˢ Ioo ((w.length : ℝ) - 1 / 2) w.length)) := by
  have hlen : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  rw [Set.disjoint_left]
  rintro x ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩ ⟨⟨q', s'⟩, ⟨-, hs'⟩, h⟩
  have hq : (wordMap w s q).re < n := (wordMap_re_lt_iff w s q n (by linarith)).2 q.2.1
  have hq' : (wordMap w s' q').re < n := (wordMap_re_lt_iff w s' q' n (by linarith)).2 q'.2.1
  obtain ⟨-, j, hj⟩ := (cylMap_eq_iff (by linarith) hq' hq).1 h
  have hj' : s = s' + j * w.length := hj
  have hs1 : (0 : ℝ) < s ∧ s < 1 / 2 := hs
  have hs2 : (w.length : ℝ) - 1 / 2 < s' ∧ s' < w.length := hs'
  rcases lt_or_ge j 0 with hj0 | hj0
  · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj0
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - j) (by linarith : (0 : ℝ) ≤ w.length)]
  · have hj1 : (0 : ℝ) ≤ j := by exact_mod_cast hj0
    nlinarith [mul_nonneg hj1 (by linarith : (0 : ℝ) ≤ w.length)]

/-! ### Images of products under the charts -/

/-- The image of the product of an open set and an open interval under a map that is an open
embedding on the product with a larger open interval is open. -/
private theorem isOpen_image_prod_of_isOpenEmbedding {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {f : X × ℝ → E} {c d : ℝ}
    (hf : Topology.IsOpenEmbedding fun x : X × Ioo c d => f (x.1, x.2)) {A : Set X}
    (hA : IsOpen A) {a b : ℝ} (ha : c ≤ a) (hb : b ≤ d) : IsOpen (f '' (A ×ˢ Ioo a b)) := by
  have h : f '' (A ×ˢ Ioo a b) =
      (fun x : X × Ioo c d => f (x.1, x.2)) '' (A ×ˢ (Subtype.val ⁻¹' Ioo a b)) := by
    ext y
    constructor
    · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
      exact ⟨(q, ⟨s, lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩), ⟨hq, hs⟩, rfl⟩
    · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
      exact ⟨(q, s), ⟨hq, hs⟩, rfl⟩
  rw [h]
  exact hf.isOpenMap _ (hA.prod (isOpen_Ioo.preimage continuous_subtype_val))

/-- The image of the product of a contractible set and a nonempty open interval under a map that
is an embedding on the product with a larger open interval is contractible. -/
private theorem contractibleSpace_image_prod_of_isEmbedding {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {f : X × ℝ → E} {c d : ℝ}
    (hf : Topology.IsEmbedding fun x : X × Ioo c d => f (x.1, x.2)) {A : Set X}
    (hA : ContractibleSpace ↥A) {a b : ℝ} (ha : c ≤ a) (hab : a < b) (hb : b ≤ d) :
    ContractibleSpace ↥(f '' (A ×ˢ Ioo a b)) := by
  have hsub : Ioo a b ⊆ Ioo c d := Ioo_subset_Ioo ha hb
  have hι : Topology.IsEmbedding
      (Prod.map (Subtype.val : ↥A → X) (inclusion hsub)) :=
    Topology.IsEmbedding.subtypeVal.prodMap (.inclusion hsub)
  have hg : Topology.IsEmbedding fun x : ↥A × ↥(Ioo a b) => f ((x.1 : X), (x.2 : ℝ)) :=
    hf.comp hι
  have hrange : range (fun x : ↥A × ↥(Ioo a b) => f ((x.1 : X), (x.2 : ℝ))) =
      f '' (A ×ˢ Ioo a b) := by
    ext y
    constructor
    · rintro ⟨⟨q, s⟩, rfl⟩
      exact ⟨(q, s), ⟨q.2, s.2⟩, rfl⟩
    · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
      exact ⟨(⟨q, hq⟩, ⟨s, hs⟩), rfl⟩
  have hI : ContractibleSpace ↥(Ioo a b) :=
    (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  rw [← hrange]
  exact hg.toHomeomorph.symm.contractibleSpace

/-- The image under the chart away from the seam of the product of an open part of the page and
an open interval of depths between `0` and the length of the word is open. -/
theorem isOpen_image_wordChart_prod {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {A : Set ↥(page n)} (hA : IsOpen A) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ w.length) :
    IsOpen (wordChart w '' (A ×ˢ Ioo a b)) :=
  isOpen_image_prod_of_isOpenEmbedding (isOpenEmbedding_wordChart hw) hA ha hb

/-- The image under the chart away from the seam of the product of a contractible part of the
page and a nonempty open interval of depths between `0` and the length of the word is
contractible. -/
theorem contractibleSpace_image_wordChart_prod {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {A : Set ↥(page n)} (hA : ContractibleSpace ↥A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ w.length) : ContractibleSpace ↥(wordChart w '' (A ×ˢ Ioo a b)) :=
  contractibleSpace_image_prod_of_isEmbedding (isOpenEmbedding_wordChart hw).isEmbedding hA ha
    hab hb

/-- The image under the chart around the seam of the product of an open part of the page and an
open interval of depths between `-1 / 2` and `1 / 2` is open. -/
theorem isOpen_image_seamChart_prod {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {A : Set ↥(page n)} (hA : IsOpen A) {a b : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ 1 / 2) :
    IsOpen (seamChart w '' (A ×ˢ Ioo a b)) :=
  isOpen_image_prod_of_isOpenEmbedding (isOpenEmbedding_seamChart hw) hA ha hb

/-- The image under the chart around the seam of the product of a contractible part of the page
and a nonempty open interval of depths between `-1 / 2` and `1 / 2` is contractible. -/
theorem contractibleSpace_image_seamChart_prod {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {A : Set ↥(page n)} (hA : ContractibleSpace ↥A) {a b : ℝ} (ha : -1 / 2 ≤ a) (hab : a < b)
    (hb : b ≤ 1 / 2) : ContractibleSpace ↥(seamChart w '' (A ×ˢ Ioo a b)) :=
  contractibleSpace_image_prod_of_isEmbedding (isOpenEmbedding_seamChart hw).isEmbedding hA ha
    hab hb

end Straighten

end Braid
