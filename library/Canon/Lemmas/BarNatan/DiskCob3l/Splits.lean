/-
Splitting off a circle and merging with it.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Sphere
import Canon.Lemmas.BarNatan.DiskCob3l.Window
import Canon.Lemmas.Topology.ConvexBump

/-!
# A smoothing splits off its circles

A circle that splits off a strand and dies leaves a bump on the curtain over the strand, and the
bump can be pushed in.  Together with the neck relation this shows that in `Cob³/l(B)` a smoothing
with a circle beside a strand is the direct sum of two copies of the smoothing without this circle.

## Main results

* `BarNatan.DiskCob3.AddsDisc.split_comp_death`, `BarNatan.DiskCob3.AddsDisc.birth_comp_merge`:
  splitting and death cancel, and so do birth and merging.
* `BarNatan.DiskCob3.AddsDisc.exists_splitting`: the direct sum.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open EmbeddedCob3 (stack curtain)

/-- A box in the space over a window. -/
def windowBox (a b a' b' c d : ℝ) : Set (ℂ × ℝ) := (Icc a b ×ℂ Icc a' b') ×ˢ Icc c d

section Box

variable {a b a' b' c d : ℝ}

/-- A box is convex. -/
theorem convex_windowBox : Convex ℝ (windowBox a b a' b' c d) :=
  (((convex_Icc a b).linear_preimage Complex.reLm).inter
    ((convex_Icc a' b').linear_preimage Complex.imLm)).prod (convex_Icc c d)

/-- A box is compact. -/
theorem isCompact_windowBox : IsCompact (windowBox a b a' b' c d) :=
  (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc

/-- A box is a neighbourhood of each point between its faces. -/
theorem windowBox_mem_nhds {x : ℂ × ℝ} (h : x.1.re ∈ Ioo a b) (h' : x.1.im ∈ Ioo a' b')
    (h'' : x.2 ∈ Ioo c d) : windowBox a b a' b' c d ∈ 𝓝 x := by
  refine prod_mem_nhds (Filter.inter_mem ?_ ?_) (Icc_mem_nhds h''.1 h''.2)
  · exact Complex.continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds h.1 h.2)
  · exact Complex.continuous_im.continuousAt.preimage_mem_nhds (Icc_mem_nhds h'.1 h'.2)

/-- A smaller box lies inside a larger one. -/
theorem windowBox_subset_interior {a₁ b₁ a₁' b₁' c₁ d₁ : ℝ} (ha : a < a₁) (hb : b₁ < b)
    (ha' : a' < a₁') (hb' : b₁' < b') (hc : c < c₁) (hd : d₁ < d) :
    windowBox a₁ b₁ a₁' b₁' c₁ d₁ ⊆ interior (windowBox a b a' b' c d) := fun _ hx =>
  mem_interior_iff_mem_nhds.2 (windowBox_mem_nhds ⟨ha.trans_le hx.1.1.1, hx.1.1.2.trans_lt hb⟩
    ⟨ha'.trans_le hx.1.2.1, hx.1.2.2.trans_lt hb'⟩ ⟨hc.trans_le hx.2.1, hx.2.2.trans_lt hd⟩)

end Box

variable {S D : Set ℂ} {φ : ℂ → ℂ}

/-- A convex bump on a solid in a window can be pushed in. -/
theorem IsWindow.isotopic_of_bump (hφ : IsWindow S D φ) {A P N V W : Set (ℂ × ℝ)} (hA : Convex ℝ A)
    (hP : Convex ℝ P) (hN : Convex ℝ N) (hAc : IsCompact A) (hPc : IsCompact P) (hNc : IsCompact N)
    {o : ℂ × ℝ} (hoA : A ∈ 𝓝 o) (hoP : P ∈ 𝓝 o) (hPN : P ⊆ interior N)
    (hN' : ∀ x ∈ N, x.2 ∈ Ioo (0 : ℝ) 1) (hVW : V ∩ N = A ∪ P ∧ W ∩ N = A ∧ V \ N = W \ N) :
    Isotopic (windowSurface S φ V) (windowSurface S φ W) := by
  obtain ⟨hV, hW, hVW⟩ := hVW
  obtain ⟨h, -, hh, hAP⟩ := exists_homeomorph_image_union_eq hA hP hN hAc.isClosed hPc hNc
    (hW ▸ inter_subset_right) hPN hoA hoP
  have h1 : h '' V = W := by
    rw [← inter_union_sdiff V N, image_union, hV, hAP, hVW]
    refine (congrArg (A ∪ ·) ((image_congr fun x hx => hh x hx.2).trans (image_id' _))).trans ?_
    rw [← hW, inter_union_sdiff]
  exact h1 ▸ hφ.isotopic h hNc hN' hh V

variable {B : Set ℂ} {S T : DiskCob3 B}

namespace AddsDisc

variable (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ)

/-- **Splitting and death**: a circle that splits off a strand and dies leaves no trace. -/
theorem split_comp_death : h.split hφ ≫ h.death = 𝟙 S := by
  have hmem : ∀ {a b a' b' : ℝ}, ∀ x ∈ windowBox a b a' b' (1 / 8) (7 / 8), x.2 ∈ Ioo (0 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have h1 : stack (windowSurface S.curve φ (windowSolid (Iic (1 / 2)) (Icc 0 3 ×ℂ Icc (-1) 1)
      (Icc (1 / 4) (1 / 2)))) (deathSurface S.curve D) = windowSurface S.curve φ
        (windowSolid (Icc (1 / 4) (3 / 4)) (Icc 0 3 ×ℂ Icc (-1) 1) (Icc (5 / 8) (3 / 4))) := by
    rw [hφ.deathSurface_eq, ← windowSolid_empty _ (Icc 0 3 ×ℂ Icc (-1) 1)]
    refine stack_windowSurface hφ.injective (ε := 1 / 8) (by norm_num) (fun w t ht => ?_)
      fun w t ht => ?_
    · refine windowSolid_iff ?_ ?_ _ w <;> simp only [mem_Icc, mem_Iic] <;> grind
    · refine windowSolid_iff ?_ ?_ _ w <;> simp only [mem_Icc, mem_Ici, mem_empty_iff_false] <;>
        grind
  have h2 := hφ.isotopic_of_bump (A := windowBox (-1) (3 / 2) (-1) 1 (5 / 8) (3 / 4))
    (P := windowBox (-1) 1 (-1) 1 (1 / 4) (3 / 4))
    (N := windowBox (-3 / 2) (3 / 2) (-3 / 2) (3 / 2) (1 / 8) (7 / 8)) (o := (0, 11 / 16))
    (V := windowSolid (Icc (1 / 4) (3 / 4)) (Icc 0 3 ×ℂ Icc (-1) 1) (Icc (5 / 8) (3 / 4)))
    (W := windowSolid ∅ (Icc (-1) 3 ×ℂ Icc (-1) 1) (Icc (5 / 8) (3 / 4))) convex_windowBox
    convex_windowBox convex_windowBox isCompact_windowBox isCompact_windowBox isCompact_windowBox
    (windowBox_mem_nhds (by norm_num) (by norm_num) (by norm_num))
    (windowBox_mem_nhds (by norm_num) (by norm_num) (by norm_num))
    (windowBox_subset_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) hmem (by
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨w, t⟩ <;>
      simp only [windowSolid, sides, square, windowBox, mem_union, mem_inter_iff, Set.mem_sdiff,
        mem_prod, Complex.mem_reProdIm, mem_Icc, mem_Iic, mem_Ici, mem_univ, and_true,
        mem_empty_iff_false] <;> grind)
  have h3 := hφ.isotopic_of_bump (A := windowBox 2 4 (-2) 2 (1 / 8) (7 / 8))
    (P := windowBox (-1) 3 (-1) 1 (5 / 8) (3 / 4))
    (N := windowBox (-3 / 2) 4 (-2) 2 (1 / 8) (7 / 8)) (o := (5 / 2, 11 / 16))
    (V := windowSolid ∅ (Icc (-1) 3 ×ℂ Icc (-1) 1) (Icc (5 / 8) (3 / 4)))
    (W := sides ×ˢ univ) convex_windowBox convex_windowBox convex_windowBox isCompact_windowBox
    isCompact_windowBox isCompact_windowBox
    (windowBox_mem_nhds (by norm_num) (by norm_num) (by norm_num))
    (windowBox_mem_nhds (by norm_num) (by norm_num) (by norm_num))
    (windowBox_subset_interior (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) hmem (by
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨w, t⟩ <;>
      simp only [windowSolid, sides, square, windowBox, mem_union, mem_inter_iff, Set.mem_sdiff,
        mem_prod, Complex.mem_reProdIm, mem_Icc, mem_Iic, mem_Ici, mem_univ, and_true,
        mem_empty_iff_false] <;> grind)
  refine homMk_eq_homMk.2 ?_
  rw [h1, hφ.curtain_eq]
  exact h2.trans h3

end AddsDisc

/-- The reflection of a window that exchanges its two lines. -/
def mirror : ℂ ≃ₜ ℂ :=
  (Complex.conjCLE.toHomeomorph).trans (Homeomorph.neg ℂ)

/-- The reflection changes the sign of the real part. -/
theorem re_mirror (z : ℂ) : (mirror z).re = -z.re := rfl

/-- The reflection keeps the imaginary part. -/
theorem im_mirror (z : ℂ) : (mirror z).im = z.im := neg_neg z.im

/-- The reflection is an involution. -/
theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z :=
  Complex.ext (neg_neg z.re) ((im_mirror _).trans (im_mirror z))

/-- A reflected window is a window. -/
theorem IsWindow.mirror {S : Set ℂ} (hφ : IsWindow S D φ) :
    IsWindow S D (φ ∘ DiskCob3.mirror) where
  isOpenEmbedding := hφ.isOpenEmbedding.comp DiskCob3.mirror.isOpenEmbedding
  range_subset := (range_comp_subset_range _ _).trans hφ.range_subset
  image_square := by
    have h : ∀ z ∈ square, DiskCob3.mirror z ∈ square := fun z hz =>
      ⟨⟨neg_le_neg hz.1.2, neg_le.1 hz.1.1⟩, by
        rw [mem_preimage, im_mirror]
        exact hz.2⟩
    rw [image_comp, ← hφ.image_square]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 h) fun z hz => ⟨_, h z hz, mirror_mirror z⟩
  mem_iff z := by
    rw [Function.comp_apply, hφ.mem_iff, re_mirror, abs_neg]

/-- The surface of a solid that is turned upside down and reflected. -/
theorem preimage_flip_windowSurface {S : Set ℂ} (hφ : φ.Injective) {V V' : Set (ℂ × ℝ)}
    (h : ∀ w t, (w, t) ∈ V' ↔ (mirror w, 1 - t) ∈ V) :
    flip ⁻¹' windowSurface S φ V = windowSurface S (φ ∘ mirror) V' := by
  let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := mirror.prodCongr (Homeomorph.subLeft 1)
  have hI : ∀ t : ℝ, 1 - t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hr : range (φ ∘ mirror) = range φ := mirror.surjective.range_comp φ
  ext ⟨z, t⟩
  rw [mem_preimage, flip_apply]
  by_cases hz : z ∈ range (φ ∘ mirror)
  · obtain ⟨w, rfl⟩ := hz
    rw [apply_mem_windowSurface (hφ.comp mirror.injective), Function.comp_apply,
      apply_mem_windowSurface hφ, hI, show V' = g ⁻¹' V from ext fun x => h x.1 x.2,
      ← g.preimage_frontier]
    rfl
  · rw [mem_windowSurface_of_notMem hz, mem_windowSurface_of_notMem (hr ▸ hz), hI]

namespace AddsDisc

variable (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ)

/-- Merging with a strand is splitting off it, turned upside down, in the reflected window. -/
theorem reverse_merge : reverse (h.merge hφ) = h.split hφ.mirror := by
  have key : ∀ {X Y : DiskCob3 B} {C C' : Set (ℂ × ℝ)} (hC : IsCobordism X Y C)
      (hC' : IsCobordism X Y C'), C = C' → homMk C hC = homMk C' hC' := by
    rintro X Y C _ hC hC' rfl
    rfl
  refine key _ _ (preimage_flip_windowSurface hφ.injective fun w t => ?_)
  simp only [windowSolid, sides, square, mem_union, mem_prod, Complex.mem_reProdIm, mem_Icc,
    mem_Iic, mem_Ici, mem_univ, and_true, re_mirror, im_mirror]
  grind

/-- **Birth and merging**: a circle that is born and merges with a strand leaves no trace. -/
theorem birth_comp_merge : h.birth ≫ h.merge hφ = 𝟙 S := by
  rw [← reverse_reverse (h.birth ≫ h.merge hφ), reverse_comp, reverse_merge, reverse_birth,
    split_comp_death, reverse_id]

/-- A circle that splits off a strand and dies leaves nothing behind, modulo the relations. -/
theorem map_split_comp_map_death :
    (DiskCob3l.proj B).map (h.split hφ) ≫ (DiskCob3l.proj B).map h.death = 𝟙 _ := by
  rw [← Functor.map_comp, split_comp_death, CategoryTheory.Functor.map_id]

/-- A circle that is born and merges with a strand leaves nothing behind, modulo the relations. -/
theorem map_birth_comp_map_merge :
    (DiskCob3l.proj B).map h.birth ≫ (DiskCob3l.proj B).map (h.merge hφ) = 𝟙 _ := by
  rw [← Functor.map_comp, birth_comp_merge, CategoryTheory.Functor.map_id]

/-- A tube between the two sides of a strand is a circle that splits off the strand on the right and
merges with the strand on the left. -/
theorem map_tube : (DiskCob3l.proj B).map (h.tube hφ) =
    (DiskCob3l.proj B).map (h.split hφ) ≫ (DiskCob3l.proj B).map (h.merge hφ) := by
  have h1 := congrArg (fun x => (DiskCob3l.proj B).map (h.split hφ) ≫ x ≫
    (DiskCob3l.proj B).map (h.merge hφ)) (h.neck hφ)
  simp only [Functor.map_comp, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
    Category.assoc, h.map_birth_comp_map_merge hφ, Category.comp_id,
    reassoc_of% h.map_split_comp_map_death hφ] at h1
  exact add_left_cancel h1

variable (hS : S.curve.Nonempty)

include h hS

/-- **Splitting off a circle**: in `Cob³/l(B)` a smoothing with a circle that bounds a disc is the
direct sum of two copies of the smoothing without this circle, if this smoothing is not empty. -/
theorem exists_splitting : ∃ (m : (DiskCob3l.proj B).obj T ⟶ (DiskCob3l.proj B).obj S)
    (s : (DiskCob3l.proj B).obj S ⟶ (DiskCob3l.proj B).obj T),
    (DiskCob3l.proj B).map h.birth ≫ m = 𝟙 _ ∧ s ≫ (DiskCob3l.proj B).map h.death = 𝟙 _ ∧
      s ≫ m = 0 ∧
      m ≫ (DiskCob3l.proj B).map h.birth + (DiskCob3l.proj B).map h.death ≫ s = 𝟙 _ := by
  obtain ⟨φ, hφ⟩ := h.exists_isWindow hS
  have h1 := h.neck hφ
  have h2 := h.map_split_comp_map_death hφ
  simp only [Functor.map_comp, map_tube, Category.assoc] at h1
  refine ⟨(DiskCob3l.proj B).map (h.merge hφ) - (DiskCob3l.proj B).map h.death ≫
    (DiskCob3l.proj B).map (h.split hφ) ≫ (DiskCob3l.proj B).map (h.merge hφ),
    (DiskCob3l.proj B).map (h.split hφ), ?_, h2, ?_, ?_⟩
  · rw [Preadditive.comp_sub, ← Category.assoc, h.birth_comp_death, Limits.zero_comp, sub_zero,
      h.map_birth_comp_map_merge]
  · rw [Preadditive.comp_sub, reassoc_of% h2, sub_self]
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, sub_add_eq_add_sub, ← h1,
      add_sub_cancel_right]

/-- A morphism that vanishes when the circle dies begins with another morphism and ends with the
birth of the circle. -/
theorem existsUnique_comp_birth {X : DiskCob3l B} {x : X ⟶ (DiskCob3l.proj B).obj T}
    (hx : x ≫ (DiskCob3l.proj B).map h.death = 0) :
    ∃! y, y ≫ (DiskCob3l.proj B).map h.birth = x := by
  obtain ⟨m, s, hbm, -, -, hid⟩ := h.exists_splitting hS
  refine ⟨x ≫ m, ?_, fun y hy => ?_⟩
  · have h1 := congrArg (x ≫ ·) hid
    simpa only [Preadditive.comp_add, reassoc_of% hx, Limits.zero_comp, add_zero, Category.comp_id,
      Category.assoc] using h1
  · rw [← hy, Category.assoc, hbm, Category.comp_id]

/-- A morphism that vanishes when the circle is born begins with the death of the circle. -/
theorem existsUnique_death_comp {X : DiskCob3l B} {x : (DiskCob3l.proj B).obj T ⟶ X}
    (hx : (DiskCob3l.proj B).map h.birth ≫ x = 0) :
    ∃! y, (DiskCob3l.proj B).map h.death ≫ y = x := by
  obtain ⟨m, s, -, hsd, -, hid⟩ := h.exists_splitting hS
  refine ⟨s ≫ x, ?_, fun y hy => ?_⟩
  · have h1 := congrArg (· ≫ x) hid
    simpa only [Preadditive.add_comp, Category.assoc, hx, Limits.comp_zero, zero_add,
      Category.id_comp] using h1
  · rw [← hy, reassoc_of% hsd]

/-- An endomorphism that fixes the birth of the circle, and one way to split the circle off, is the
identity. -/
theorem eq_id {f : (DiskCob3l.proj B).obj T ⟶ (DiskCob3l.proj B).obj T}
    {s : (DiskCob3l.proj B).obj S ⟶ (DiskCob3l.proj B).obj T}
    (hs : s ≫ (DiskCob3l.proj B).map h.death = 𝟙 _)
    (hb : (DiskCob3l.proj B).map h.birth ≫ f = (DiskCob3l.proj B).map h.birth)
    (hf : s ≫ f = s) : f = 𝟙 _ := by
  obtain ⟨y, hy, -⟩ := h.existsUnique_death_comp hS (x := f - 𝟙 _) (by
    rw [Preadditive.comp_sub, hb, Category.comp_id, sub_self])
  have h1 : s ≫ (f - 𝟙 _) = 0 := by
    rw [Preadditive.comp_sub, hf, Category.comp_id, sub_self]
  rw [← hy, reassoc_of% hs] at h1
  rw [h1, Limits.comp_zero] at hy
  exact (sub_eq_zero.1 hy.symm)

end AddsDisc

end BarNatan.DiskCob3
