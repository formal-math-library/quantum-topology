/-
The boundary of a dual block as the boundary of a product.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.BlockSplit

/-!
# Boundaries of blocks

Let `p` be the centre of a face `σ`.  In a block, split as the product of its parts inside and
around `σ`, the base is (rim of the first) times (the second) and (the first) times (rim of the
second).  The cell shared with the block of a proper face `τ` of `σ` is (star of the centre of
`τ` in the rim) times (the second part), and the meeting with a full subcomplex that contains `σ`
is (the first) times (its meeting with the second).

## Main results

* `HandleCalculus.dualCell_eq_splitChains`, `HandleCalculus.space_upperLink_eq_union`.
* `HandleCalculus.space_upperLink_lowRim`: the piece of the cells shared with the smaller faces.
* `HandleCalculus.dualCell_pair_of_subset`, `HandleCalculus.dualCell_pair_of_superset`,
  `HandleCalculus.dualCell_pair_eq_empty`: the cells shared with other blocks.
* `HandleCalculus.fullSet_inter_dualCell`, `HandleCalculus.chainSet_lowChains`: the subcomplex.
* `HandleCalculus.isPiecewiseAffineBijOn_splitMap_dualCell`,
  `HandleCalculus.isPiecewiseAffineBijOn_splitMap_upperLink`: the products.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {σ τ : Finset E}
  {A : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Membership in the chains that avoid being the centre alone. -/
theorem ne_singleton_iff {r : Finset E} {p : E} (hp : p ∈ r) : r ≠ {p} ↔ ∃ z ∈ r, z ≠ p := by
  rw [← not_iff_not]
  push Not
  exact ⟨fun h z hz ↦ Finset.mem_singleton.1 (h ▸ hz), fun h ↦
    Finset.eq_singleton_iff_unique_mem.2 ⟨hp, h⟩⟩

variable (hσ : σ ∈ K.faces)
include hσ

/-- A block is made of the chains with any parts inside and around. -/
theorem dualCell_eq_splitChains :
    dualCell (derived K c hc) c₁ {c σ} =
      chainSet (derived K c hc) c₁ (splitChains c σ (lowChains K c σ) (upChains K c σ)) := by
  rw [dualCell_eq_chainSet]
  refine chainSet_congr fun r hr ↦ ?_
  simp only [mem_ofPred_eq, Finset.singleton_subset_iff, splitChains]
  exact ⟨fun h ↦ ⟨h, (lowPart_mem hc hσ hr h).2, (upPart_mem hc hσ hr h).2⟩, And.left⟩

/-- The cell shared with the block of a proper face. -/
theorem dualCell_pair_of_subset (hτ : τ ∈ K.faces) (hτσ : τ ⊆ σ) :
    dualCell (derived K c hc) c₁ {c σ, c τ} = chainSet (derived K c hc) c₁
      (splitChains c σ {a ∈ lowChains K c σ | c τ ∈ a} (upChains K c σ)) := by
  rw [dualCell_eq_chainSet]
  refine chainSet_congr fun r hr ↦ ?_
  simp only [mem_ofPred_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, splitChains]
  exact ⟨fun h ↦ ⟨h.1, ⟨(lowPart_mem hc hσ hr h.1).2, (mem_lowPart hc hσ hτ).2 ⟨h.2, hτσ⟩⟩,
    (upPart_mem hc hσ hr h.1).2⟩, fun h ↦ ⟨h.1, ((mem_lowPart hc hσ hτ).1 h.2.1.2).1⟩⟩

/-- The cell shared with the block of a face around. -/
theorem dualCell_pair_of_superset (hτ : τ ∈ K.faces) (hστ : σ ⊆ τ) :
    dualCell (derived K c hc) c₁ {c σ, c τ} = chainSet (derived K c hc) c₁
      (splitChains c σ (lowChains K c σ) {b ∈ upChains K c σ | c τ ∈ b}) := by
  rw [dualCell_eq_chainSet]
  refine chainSet_congr fun r hr ↦ ?_
  simp only [mem_ofPred_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, splitChains]
  exact ⟨fun h ↦ ⟨h.1, (lowPart_mem hc hσ hr h.1).2, (upPart_mem hc hσ hr h.1).2,
    (mem_upPart hc hσ hr h.1 hτ).2 ⟨h.2, hστ⟩⟩,
    fun h ↦ ⟨h.1, ((mem_upPart hc hσ hr h.1 hτ).1 h.2.2.2).1⟩⟩

/-- Blocks of incomparable faces are apart. -/
theorem dualCell_pair_eq_empty (hτ : τ ∈ K.faces) (h₁ : ¬ τ ⊆ σ) (h₂ : ¬ σ ⊆ τ) :
    dualCell (derived K c hc) c₁ {c σ, c τ} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨C, hC, ⟨r, hr⟩, h, -⟩ := mem_dualCell.1 hx
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h
  obtain ⟨τ', hτ', he, hor⟩ := exists_eq_centre hc hσ (hC.1 r hr) (h r hr).1 (h r hr).2
  obtain rfl := hc.injOn hτ' hτ he
  exact hor.elim h₁ h₂

/-- The base of a block has two pieces: the part inside off the centre, or the part around. -/
theorem space_upperLink_eq_union (hc₁ : IsCentreMap (derived K c hc) c₁) :
    (upperLink (derived K c hc) c₁ hc₁ {c σ}).space =
      chainSet (derived K c hc) c₁
        (splitChains c σ (lowChains K c σ \ {{c σ}}) (upChains K c σ)) ∪
      chainSet (derived K c hc) c₁
        (splitChains c σ (lowChains K c σ) (upChains K c σ \ {{c σ}})) := by
  rw [space_upperLink hc₁]
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset ?_ ?_)
  · obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    have hne : C.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
    have hσC : ∀ r ∈ C, c σ ∈ r := fun r hr ↦ Finset.singleton_subset_iff.1 (hCS hr).subset
    obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
    have hle : ∀ r ∈ C, m ⊆ r := fun r hr ↦ (hC.2 m hm r hr).elim id fun h ↦
      (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
    by_cases hlow : lowPart c σ m = {c σ}
    · refine mem_union_right _ (sum_smul_mem_chainSet (h := fun r ↦ r) 
        (S := splitChains c σ (lowChains K c σ) (upChains K c σ \ {{c σ}}))
        (l := l) (by rwa [Finset.image_id'])
        (fun r hr ↦ ⟨hσC r hr, (lowPart_mem hc hσ (hC.1 r hr) (hσC r hr)).2,
          (upPart_mem hc hσ (hC.1 r hr) (hσC r hr)).2, fun he ↦ ?_⟩) (fun r _ ↦ hl r) hl1)
      have h1 : upPart c σ m ⊆ {c σ} := (upPart_mono (hle r hr)).trans he.le
      refine (hCS hm).ne ((Finset.singleton_subset_iff.2 (hσC m hm)).antisymm ?_)
      rw [← lowPart_union_upPart (c := c) (σ := σ) (r := m), hlow]
      exact Finset.union_subset subset_rfl h1
    · refine mem_union_left _ (sum_smul_mem_chainSet (h := fun r ↦ r) 
        (S := splitChains c σ (lowChains K c σ \ {{c σ}}) (upChains K c σ))
        (l := l) (by rwa [Finset.image_id'])
        (fun r hr ↦ ⟨hσC r hr, ⟨(lowPart_mem hc hσ (hC.1 r hr) (hσC r hr)).2, fun he ↦ ?_⟩,
          (upPart_mem hc hσ (hC.1 r hr) (hσC r hr)).2⟩) (fun r _ ↦ hl r) hl1)
      exact hlow (((lowPart_mono (hle r hr)).trans (le_of_eq (mem_singleton_iff.1 he))).antisymm
        (Finset.singleton_subset_iff.2 (lowPart_mem hc hσ (hC.1 m hm) (hσC m hm)).2.1))
  · refine chainSet_mono fun r hr ↦
      (Finset.singleton_subset_iff.2 hr.1).ssubset_of_ne fun h ↦ hr.2.1.2 ?_
    rw [← h, mem_singleton_iff]
    exact (parts_of_mem_lowChains hc hσ (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩)
      (singleton_mem_lowChains hc hσ)).1
  · refine chainSet_mono fun r hr ↦
      (Finset.singleton_subset_iff.2 hr.1).ssubset_of_ne fun h ↦ hr.2.2.2 ?_
    rw [← h, mem_singleton_iff]
    exact (parts_of_mem_lowChains hc hσ (singleton_mem_derived.2 ⟨σ, hσ, rfl⟩)
      (singleton_mem_lowChains hc hσ)).2

/-- The piece of the base over the rim inside is what the block shares with those of the proper
faces. -/
theorem space_upperLink_lowRim (hc₁ : IsCentreMap (derived K c hc) c₁) :
    chainSet (derived K c hc) c₁
        (splitChains c σ (lowChains K c σ \ {{c σ}}) (upChains K c σ)) =
      ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun τ hτ ↦ ?_)
  · obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card
      (Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero))
    have hle : ∀ r ∈ C, m ⊆ r := fun r hr ↦ (hC.2 m hm r hr).elim id fun h ↦
      (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
    obtain ⟨hσm, ⟨hlow, hne⟩, -⟩ := hCS hm
    obtain ⟨z, hz, hzσ⟩ := (ne_singleton_iff hlow.1).1 hne
    obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (hC.1 m hm) hσm (Finset.mem_inter.1 hz).1
    obtain ⟨hτm, hτσ⟩ := (mem_lowPart hc hσ hτ).1 hz
    refine mem_biUnion (x := τ) ⟨hτ, hτσ.ssubset_of_ne fun h ↦ hzσ (by rw [h])⟩ ?_
    rw [dualCell_eq_chainSet]
    exact sum_smul_mem_chainSet (h := fun r ↦ r)
        (l := l) (by rwa [Finset.image_id'])
      (fun r hr ↦ by
        simp [Finset.insert_subset_iff, hle r hr hσm, hle r hr hτm]) (fun r _ ↦ hl r) hl1
  · rw [dualCell_pair_of_subset hσ hτ.1 hτ.2.subset]
    exact chainSet_mono fun r hr ↦ ⟨hr.1, ⟨hr.2.1.1, fun h ↦ hτ.2.ne
      (hc.injOn hτ.1 hσ (Finset.mem_singleton.1 (mem_singleton_iff.1 h ▸ hr.2.1.2)))⟩, hr.2.2⟩

/-- A full subcomplex that contains the face meets the block in a product. -/
theorem fullSet_inter_dualCell (hc₁ : IsCentreMap (derived K c hc) c₁) (hσA : ↑σ ⊆ A) :
    fullSet K A ∩ dualCell (derived K c hc) c₁ {c σ} = chainSet (derived K c hc) c₁
      (splitChains c σ (lowChains K c σ)
        {b ∈ upChains K c σ | ∀ τ ∈ K.faces, c τ ∈ b → ↑τ ⊆ A}) := by
  rw [fullSet_eq_chainSet_derived hc hc₁, dualCell_eq_chainSet, chainSet_inter hc₁]
  refine chainSet_congr fun r hr ↦ ?_
  simp only [mem_inter_iff, mem_ofPred_eq, Finset.singleton_subset_iff, splitChains]
  constructor
  · exact fun ⟨hA, h⟩ ↦ ⟨h, (lowPart_mem hc hσ hr h).2, (upPart_mem hc hσ hr h).2,
      fun τ hτ hτb ↦ hA τ hτ (Finset.mem_sdiff.1 hτb).1⟩
  · rintro ⟨h, -, -, hA⟩
    refine ⟨fun τ hτ hτr ↦ ?_, h⟩
    obtain ⟨τ', hτ', he, hle | hge⟩ := exists_eq_centre hc hσ hr h hτr
    · obtain rfl := hc.injOn hτ' hτ he
      exact (Finset.coe_subset.2 hle).trans hσA
    · obtain rfl := hc.injOn hτ' hτ he
      exact hA τ' hτ ((mem_upPart hc hσ hr h hτ).2 ⟨hτr, hge⟩)

/-- The part of a block inside the face is its meeting with the face. -/
theorem chainSet_lowChains (hc₁ : IsCentreMap (derived K c hc) c₁) :
    chainSet (derived K c hc) c₁ (lowChains K c σ) =
      convexHull ℝ (σ : Set E) ∩ dualCell (derived K c hc) c₁ {c σ} := by
  have h : fullSet K (σ : Set E) = convexHull ℝ (σ : Set E) := by
    refine Subset.antisymm (iUnion₂_subset fun s hs ↦ convexHull_mono hs.2) ?_
    exact subset_biUnion_of_mem (u := fun s : Finset E ↦ convexHull ℝ (s : Set E))
      (show σ ∈ {s ∈ K.faces | ↑s ⊆ (σ : Set E)} from ⟨hσ, subset_rfl⟩)
  rw [← h, fullSet_inter_dualCell hσ hc₁ subset_rfl]
  refine chainSet_congr fun r hr ↦ ⟨fun hl ↦ ?_, fun ⟨hσr, _, _, hu⟩ ↦ ⟨hσr, fun τ hτ hτr ↦ ?_⟩⟩
  · obtain ⟨hlr, hur⟩ := parts_of_mem_lowChains hc hσ hr hl
    refine ⟨hl.1, hlr.symm ▸ hl, hur.symm ▸ singleton_mem_upChains hc hσ, fun τ hτ hτr ↦ ?_⟩
    rw [hur, Finset.mem_singleton] at hτr
    rw [hc.injOn hτ hσ hτr]
  · obtain ⟨τ', hτ', he, hle | hge⟩ := exists_eq_centre hc hσ hr hσr hτr
    · exact hc.injOn hτ' hτ he ▸ hle
    · obtain rfl := hc.injOn hτ' hτ he
      exact Finset.coe_subset.1 (hu τ' hτ ((mem_upPart hc hσ hr hσr hτ).2 ⟨hτr, hge⟩))

/-- Around a face which no larger face of the subcomplex contains, the subcomplex has only the
centre. -/
theorem chainSet_upChains_of_maximal (hc₁ : IsCentreMap (derived K c hc) c₁) (hσA : ↑σ ⊆ A)
    (hmax : ∀ τ ∈ K.faces, σ ⊆ τ → ↑τ ⊆ A → τ = σ) :
    chainSet (derived K c hc) c₁ {b ∈ upChains K c σ | ∀ τ ∈ K.faces, c τ ∈ b → ↑τ ⊆ A} =
      {c σ} := by
  have hp : ({c σ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 ?_)
  · obtain ⟨C, l, hC, hCS, -, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    have he : ∀ r ∈ C, r = {c σ} := fun r hr ↦ by
      obtain ⟨⟨hσr, hup⟩, hA⟩ := hCS hr
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hσr, fun z hz ↦ ?_⟩
      obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (hC.1 r hr) hσr hz
      rw [hmax τ hτ (hup τ hτ hz) (hA τ hτ hz)]
    rw [mem_singleton_iff, Finset.sum_congr rfl fun r hr ↦ show l r • c₁ r = l r • c σ by
      rw [he r hr, hc₁.apply_singleton hp], ← Finset.sum_smul, hl1, one_smul]
  · have hS : ({c σ} : Finset E) ∈ {b ∈ upChains K c σ | ∀ τ ∈ K.faces, c τ ∈ b → ↑τ ⊆ A} :=
      ⟨singleton_mem_upChains hc hσ, fun τ hτ h ↦
        (hc.injOn hτ hσ (Finset.mem_singleton.1 h)).symm ▸ hσA⟩
    have := sum_smul_mem_chainSet (T := derived K c hc) (c := c₁)
      (h := fun _ : Unit ↦ ({c σ} : Finset E))
      (I := Finset.univ) ⟨by simp [hp], by simp⟩ (fun _ _ ↦ hS) (l := fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one) (by simp)
    simpa [hc₁.apply_singleton hp] using this

variable [FiniteDimensional ℝ E] (hK : K.faces.Finite)
include hK

/-- A block is the product of its parts inside and around the face. -/
theorem isPiecewiseAffineBijOn_splitMap_dualCell (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsPiecewiseAffineBijOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ})
      (chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ
        chainSet (derived K c hc) c₁ (upChains K c σ)) := by
  rw [dualCell_eq_splitChains hσ]
  exact isPiecewiseAffineBijOn_splitMap hσ hK subset_rfl subset_rfl

/-- The base of a block is the boundary of the product. -/
theorem isPiecewiseAffineBijOn_splitMap_upperLink (hc₁ : IsCentreMap (derived K c hc) c₁) :
    IsPiecewiseAffineBijOn (splitMap σ hc₁) (upperLink (derived K c hc) c₁ hc₁ {c σ}).space
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) ×ˢ
          chainSet (derived K c hc) c₁ (upChains K c σ) ∪
        chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ
          chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})) := by
  have h := isPiecewiseAffineBijOn_splitMap_dualCell hσ hK hc₁
  have hsub : (upperLink (derived K c hc) c₁ hc₁ {c σ}).space ⊆
      dualCell (derived K c hc) c₁ {c σ} := space_upperLink_subset
  refine ⟨h.isPiecewiseAffineOn.mono hsub, ?_⟩
  have himg := (h.bijOn.injOn.mono hsub).bijOn_image
  rwa [space_upperLink_eq_union hσ hc₁, image_union,
    (bijOn_splitMap hσ sdiff_subset subset_rfl).image_eq,
    (bijOn_splitMap hσ subset_rfl sdiff_subset).image_eq,
    ← space_upperLink_eq_union hσ hc₁] at himg

/-- The cell shared with the block of a proper face is a star in the rim times the part around. -/
theorem isPiecewiseAffineBijOn_splitMap_of_subset (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hτ : τ ∈ K.faces) (hτσ : τ ⊆ σ) :
    IsPiecewiseAffineBijOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ, c τ})
      (chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c τ ∈ a} ×ˢ
        chainSet (derived K c hc) c₁ (upChains K c σ)) := by
  rw [dualCell_pair_of_subset hσ hτ hτσ]
  exact isPiecewiseAffineBijOn_splitMap hσ hK (sep_subset _ _) subset_rfl

/-- The cell shared with the block of a face around is the part inside times a star in the rim. -/
theorem isPiecewiseAffineBijOn_splitMap_of_superset (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hτ : τ ∈ K.faces) (hστ : σ ⊆ τ) :
    IsPiecewiseAffineBijOn (splitMap σ hc₁) (dualCell (derived K c hc) c₁ {c σ, c τ})
      (chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ
        chainSet (derived K c hc) c₁ {b ∈ upChains K c σ | c τ ∈ b}) := by
  rw [dualCell_pair_of_superset hσ hτ hστ]
  exact isPiecewiseAffineBijOn_splitMap hσ hK subset_rfl (sep_subset _ _)

/-- A full subcomplex that contains the face is, in the block, the part inside times its trace
around. -/
theorem isPiecewiseAffineBijOn_splitMap_fullSet (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hσA : ↑σ ⊆ A) :
    IsPiecewiseAffineBijOn (splitMap σ hc₁)
      (fullSet K A ∩ dualCell (derived K c hc) c₁ {c σ})
      (chainSet (derived K c hc) c₁ (lowChains K c σ) ×ˢ
        chainSet (derived K c hc) c₁
          {b ∈ upChains K c σ | ∀ τ ∈ K.faces, c τ ∈ b → ↑τ ⊆ A}) := by
  rw [fullSet_inter_dualCell hσ hc₁ hσA]
  exact isPiecewiseAffineBijOn_splitMap hσ hK subset_rfl (sep_subset _ _)

end HandleCalculus
