/-
Merging a circle with a strand in different windows.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Interchange
import Canon.Lemmas.BarNatan.DiskCob3.ReversedStates
import Canon.Lemmas.BarNatan.DiskCob3l.Splits

/-!
# Merging in different windows

The surface by which a circle merges with the strand on the left of a window depends only on the
part of the window between this strand and the circle.

## Main definitions

* `BarNatan.DiskCob3.leftPart`: a part of the plane that contains the square and meets the left one
  of the two lines of a window.

## Main results

* `BarNatan.DiskCob3.AddsDisc.merge_congr`, `BarNatan.DiskCob3.AddsDisc.merge_comp_conj`: two
  windows that agree there, or up to a reflection, give the same cobordism.
* `BarNatan.DiskCob3.AddsDisc.move_merge`: a homeomorphism of the disc carries the cobordism to the
  cobordism in the moved window.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

/-! ### The left part of a window -/

/-- Coordinates in which the left line of a window is the real axis. -/
def leftMap (w : ℂ) : ℂ := ⟨-2 + 7 / 2 * w.im, 2 * w.re⟩

/-- A part of the plane that contains the square and meets the left line of a window. -/
def leftPart : Set ℂ := leftMap '' closedBall 0 1

theorem mem_leftPart_iff {z : ℂ} :
    z ∈ leftPart ↔ (2 / 7 * (z.re + 2)) ^ 2 + (z.im / 2) ^ 2 ≤ 1 := by
  have h1 : ∀ w : ℂ, w ∈ closedBall (0 : ℂ) 1 ↔ w.im ^ 2 + w.re ^ 2 ≤ 1 := fun w => by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, add_comm, sq, sq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h2 : 2 / 7 * ((leftMap w).re + 2) = w.im ∧ (leftMap w).im / 2 = w.re := by
      simp only [leftMap]
      constructor <;> ring
    rw [h2.1, h2.2]
    exact (h1 w).1 hw
  · exact fun h => ⟨⟨z.im / 2, 2 / 7 * (z.re + 2)⟩, (h1 _).2 h,
      Complex.ext (by simp only [leftMap]; ring) (by simp only [leftMap]; ring)⟩

theorem mem_leftPart {z : ℂ} (h : z.re ∈ Icc (-3) 1) (h' : z.im ∈ Icc (-1) 1) : z ∈ leftPart := by
  rw [mem_leftPart_iff]
  nlinarith [h.1, h.2, h'.1, h'.2]

theorem square_subset_leftPart : square ⊆ leftPart := fun _ hz =>
  mem_leftPart ⟨by linarith [hz.1.1], hz.1.2⟩ hz.2

theorem continuous_leftMap : Continuous leftMap := by
  have : leftMap = fun w => (-2 + 7 / 2 * w.im : ℝ) + (2 * w.re : ℝ) * Complex.I :=
    funext fun w => Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

theorem injective_leftMap : leftMap.Injective := fun w w' h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [leftMap] at h1 h2
  exact Complex.ext (by linarith) (by linarith)

theorem isClosed_leftPart : IsClosed leftPart :=
  ((isCompact_closedBall 0 1).image continuous_leftMap).isClosed

/-! ### Surfaces in two windows -/

section Surface

variable {S D D' P : Set ℂ} {φ φ' : ℂ → ℂ} {V : Set (ℂ × ℝ)}

/-- A homeomorphism carries a surface in a window to the surface in the moved window. -/
theorem image_windowSurface (k : ℂ ≃ₜ ℂ) :
    k.prodCongr (Homeomorph.refl ℝ) '' windowSurface S φ V = windowSurface (k '' S) (k ∘ φ) V := by
  ext ⟨z, t⟩
  obtain ⟨z, rfl⟩ := k.surjective z
  refine ((k.prodCongr (Homeomorph.refl ℝ)).injective.mem_set_image (a := (z, t))).trans
    (and_congr_right' (or_congr ?_ (exists_congr fun w => and_congr_left' k.injective.eq_iff.symm)))
  rw [range_comp, k.injective.mem_set_image, k.injective.mem_set_image]

/-- Off a part of the window off which the solid consists of the two sides, the surface is the
curtain. -/
theorem IsWindow.mem_windowSurface_of_notMem_image (hφ : IsWindow S D φ) (hP : IsClosed P)
    (hV : ∀ w ∉ P, ∀ t, (w, t) ∈ V ↔ w ∈ sides) {z : ℂ} (hz : z ∉ φ '' P) (t : ℝ) :
    (z, t) ∈ windowSurface S φ V ↔ t ∈ Icc (0 : ℝ) 1 ∧ z ∈ S := by
  by_cases hzφ : z ∈ range φ
  · obtain ⟨w, rfl⟩ := hzφ
    have hw : w ∉ P := fun h => hz (mem_image_of_mem φ h)
    rw [apply_mem_windowSurface hφ.injective, hφ.mem_iff, mem_frontier_congr (W := sides ×ˢ univ)
      (hP.isOpen_compl.preimage continuous_fst) (fun x hx => (hV x.1 hx x.2).trans
        (and_iff_left trivial).symm) hw, frontier_prod_univ_eq, mem_prod, mem_frontier_sides,
      and_iff_left (mem_univ _)]
  · exact mem_windowSurface_of_notMem hzφ

/-- The surface depends only on the part of the window where the solid is more than the two
sides. -/
theorem IsWindow.windowSurface_congr_left (hφ : IsWindow S D φ) (hφ' : IsWindow S D' φ')
    (hP : IsClosed P) (hV : ∀ w ∉ P, ∀ t, (w, t) ∈ V ↔ w ∈ sides) (h : EqOn φ φ' P) :
    windowSurface S φ V = windowSurface S φ' V := by
  ext ⟨z, t⟩
  by_cases hz : z ∈ φ '' P
  · obtain ⟨w, hw, rfl⟩ := hz
    rw [apply_mem_windowSurface hφ.injective, h hw, apply_mem_windowSurface hφ'.injective]
  · rw [hφ.mem_windowSurface_of_notMem_image hP hV hz,
      hφ'.mem_windowSurface_of_notMem_image hP hV (h.image_eq ▸ hz)]

/-- A surface in a reflected window. -/
theorem windowSurface_comp (c : ℂ ≃ₜ ℂ) (hc : ∀ w t, (c w, t) ∈ V ↔ (w, t) ∈ V) :
    windowSurface S (φ ∘ c) V = windowSurface S φ V := by
  have h1 : ∀ w t, (c w, t) ∈ frontier V ↔ (w, t) ∈ frontier V := fun w t => by
    have h2 : c.prodCongr (Homeomorph.refl ℝ) ⁻¹' V = V := ext fun x => hc x.1 x.2
    conv_rhs => rw [← h2, ← (c.prodCongr (Homeomorph.refl ℝ)).preimage_frontier]
    rfl
  ext ⟨z, t⟩
  refine and_congr_right' (or_congr (by rw [c.surjective.range_comp]) ?_)
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact ⟨c w, rfl, (h1 w t).2 hw⟩
  · rintro ⟨w, rfl, hw⟩
    obtain ⟨w, rfl⟩ := c.surjective w
    exact ⟨w, rfl, (h1 w t).1 hw⟩

/-- The reflection of a window that exchanges its upper and its lower half. -/
theorem IsWindow.comp_conj (hφ : IsWindow S D φ) : IsWindow S D (φ ∘ Complex.conjCLE) where
  isOpenEmbedding := hφ.isOpenEmbedding.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding
  range_subset := (range_comp_subset_range _ _).trans hφ.range_subset
  image_square := by
    have h : ∀ z ∈ square, Complex.conjCLE z ∈ square := fun z hz =>
      ⟨hz.1, neg_le_neg hz.2.2, neg_le.1 hz.2.1⟩
    rw [image_comp, ← hφ.image_square]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 h) fun z hz => ⟨_, h z hz, Complex.conj_conj z⟩
  mem_iff z := (hφ.mem_iff _).trans (by rw [show (Complex.conjCLE z).re = z.re from rfl])

end Surface

/-! ### Merging -/

variable {B : Set ℂ} {S T S' T' : DiskCob3 B} {D D' : Set ℂ} {φ φ' : ℂ → ℂ} {k : ℂ ≃ₜ ℂ}

/-- A homeomorphism of the disc carries windows to windows. -/
theorem IsWindow.image (hφ : IsWindow S.curve D φ) (hk : Carries k S S') :
    IsWindow S'.curve (k '' D) (k ∘ φ) where
  isOpenEmbedding := k.isOpenEmbedding.comp hφ.isOpenEmbedding
  range_subset := by
    rintro _ ⟨w, rfl⟩
    exact mem_ball_zero_iff.2 (hk.isInner.norm_lt_one
      (mem_ball_zero_iff.1 (hφ.range_subset ⟨w, rfl⟩)))
  image_square := by rw [image_comp, hφ.image_square]
  mem_iff z := by rw [← hk.image_eq, Function.comp_apply, k.injective.mem_set_image, hφ.mem_iff]

theorem IsVerticalOff.mono {V V' : Set ℂ} {C : Set (ℂ × ℝ)} (vC : IsVerticalOff V C)
    (h : V ⊆ V') : IsVerticalOff V' C := fun z hz => vC z fun hz' => hz (h hz')

theorem IsVerticalOff.reverse {V : Set ℂ} {C : Set (ℂ × ℝ)} (vC : IsVerticalOff V C) :
    IsVerticalOff V (flip ⁻¹' C) := fun z hz _ hs _ ht =>
  vC z hz _ ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩ _ ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩

/-- The solid over the window whose boundary is the merging surface. -/
def mergeSolid : Set (ℂ × ℝ) :=
  windowSolid (Ici (1 / 2)) (Icc (-3) 0 ×ℂ Icc (-1) 1) (Icc (1 / 2) (3 / 4))

theorem mem_mergeSolid_of_notMem {w : ℂ} (hw : w ∉ leftPart) (t : ℝ) :
    (w, t) ∈ mergeSolid ↔ w ∈ sides := by
  refine ⟨?_, fun h => Or.inl (Or.inl ⟨h, trivial⟩)⟩
  rintro ((h | h) | h)
  · exact h.1
  · exact absurd (square_subset_leftPart h.1) hw
  · exact absurd (mem_leftPart ⟨h.1.1.1, h.1.1.2.trans zero_le_one⟩ h.1.2) hw

/-- The merging surface is vertical off the part of the window between the strand and the
circle. -/
theorem IsWindow.isVerticalOff_mergeSolid (hφ : IsWindow S.curve D φ) :
    IsVerticalOff (φ '' leftPart) (windowSurface S.curve φ mergeSolid) := by
  intro z hz s hs t ht h
  rw [hφ.mem_windowSurface_of_notMem_image isClosed_leftPart
    (fun w hw => mem_mergeSolid_of_notMem hw) hz] at h ⊢
  exact ⟨ht, h.2⟩

namespace AddsDisc

variable (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ)

theorem merge_eq : h.merge hφ =
    homMk (windowSurface S.curve φ mergeSolid) (h.isCobordism_merge hφ) := rfl

/-- Windows that agree between the strand and the circle give the same cobordism. -/
theorem merge_congr (h' : AddsDisc S T D') (hφ' : IsWindow S.curve D' φ')
    (hφφ' : EqOn φ φ' leftPart) : h.merge hφ = h'.merge hφ' := by
  have h1 := hφ.windowSurface_congr_left hφ' isClosed_leftPart
    (fun w hw => mem_mergeSolid_of_notMem hw) hφφ'
  simp only [merge_eq, h1]

/-- The reflected window gives the same cobordism. -/
theorem merge_comp_conj : h.merge hφ.comp_conj = h.merge hφ := by
  have h1 : windowSurface S.curve (φ ∘ Complex.conjCLE) mergeSolid =
      windowSurface S.curve φ mergeSolid :=
    windowSurface_comp Complex.conjCLE.toHomeomorph fun w t => by
      have h2 : ∀ x : ℝ, -x ∈ Icc (-1 : ℝ) 1 ↔ x ∈ Icc (-1 : ℝ) 1 := fun x =>
        ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
          fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      have h3 : Complex.conjCLE.toHomeomorph w = ⟨w.re, -w.im⟩ := rfl
      simp only [mergeSolid, windowSolid, sides, square, mem_union, mem_prod, Complex.mem_reProdIm,
        h3, h2, mem_univ]
  simp only [merge_eq, h1]

/-- A homeomorphism of the disc carries the merging surface to the one in the moved window. -/
theorem move_merge (hS : Carries k S S') (hT : Carries k T T') :
    move hT hS (h.merge hφ) = (h.image hS hT).merge (hφ.image hS) := by
  refine (hS.isInner.isTrack_prod.move_homMk hT hS (h.isCobordism_merge hφ)).trans ?_
  simp only [merge, image_windowSurface, hS.image_eq]

end AddsDisc

end BarNatan.DiskCob3
