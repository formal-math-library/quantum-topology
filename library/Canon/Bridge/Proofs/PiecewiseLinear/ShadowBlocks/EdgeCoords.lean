/-
Coordinates in the block of an edge.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Sides

/-!
# Coordinates in the block of an edge

On the meet with the block of a triangle at the edge the coordinates of the triangle's block are
those of the edge's block with the centre of the triangle added inside and the centre of the edge
left out around.

## Main results

* `HandleCalculus.exists_junction_coords`: the two systems of coordinates.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet chainSet_subset_space)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {e σ : Finset E}

/-- **The coordinates of a junction.** -/
theorem exists_junction_coords (hc₁ : IsCentreMap (derived K c hc) c₁) (he : e ∈ K.faces)
    (hσ : σ ∈ K.faces) (heσ : e ⊆ σ) (hec : e.card = 2) (hσc : σ.card = 3) :
    ∃ ι : E → E, ∀ x ∈ dualCell (derived K c hc) c₁ {c e, c σ},
      splitMap σ hc₁ x = (ι (splitMap e hc₁ x).1, eraseMap e hc₁ (splitMap e hc₁ x).2) := by
  refine ⟨vertexMap (derived (derived K c hc) c₁ hc₁) fun z ↦
    c₁ (insert (c σ) (invFunOn c₁ (derived K c hc).faces z)), fun x hx ↦ ?_⟩
  rw [dualCell_eq_chainSet] at hx
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
  have hmem : ∀ r ∈ C, c e ∈ r ∧ c σ ∈ r := fun r hr ↦
    ⟨hCS hr (Finset.mem_insert_self _ _),
      hCS hr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hne : e ≠ σ := fun h ↦ by simp [h, hσc] at hec
  -- faces comparable with both
  have hcmp : ∀ r ∈ C, ∀ τ ∈ K.faces, c τ ∈ r →
      (τ ⊆ σ ↔ τ ⊆ e ∨ τ = σ) ∧ (σ ⊆ τ ↔ e ⊆ τ ∧ τ ≠ e) := fun r hr τ hτ hτr ↦ by
    obtain ⟨τ₁, hτ₁, h₁, hor₁⟩ := exists_eq_centre hc he (hC.1 r hr) (hmem r hr).1 hτr
    obtain rfl := hc.injOn hτ₁ hτ h₁
    obtain ⟨τ₂, hτ₂, h₂, hor₂⟩ := exists_eq_centre hc hσ (hC.1 r hr) (hmem r hr).2 hτr
    obtain rfl := hc.injOn hτ₂ hτ₁ h₂
    refine ⟨⟨fun h ↦ ?_, fun h ↦ h.elim (·.trans heσ) (·.le)⟩,
      fun h ↦ ⟨heσ.trans h, fun h' ↦ hne (heσ.antisymm (h' ▸ h))⟩, fun ⟨h, h'⟩ ↦ ?_⟩
    · rcases hor₁ with hle | hge
      · exact .inl hle
      · rcases eq_or_ne τ₂ e with h' | h'
        · exact .inl h'.le
        · have hlt : e.card < τ₂.card := Finset.card_lt_card (hge.ssubset_of_ne h'.symm)
          exact .inr (Finset.eq_of_subset_of_card_le h (by omega))
    · refine hor₂.elim (fun hle ↦ ?_) id
      have hlt : e.card < τ₂.card := Finset.card_lt_card (h.ssubset_of_ne (Ne.symm h'))
      exact (Finset.eq_of_subset_of_card_le hle (by omega)).ge
  have hlow : ∀ r ∈ C, lowPart c σ r = insert (c σ) (lowPart c e r) := fun r hr ↦ by
    ext z
    rw [Finset.mem_insert]
    constructor
    · intro hz
      obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (hC.1 r hr) (hmem r hr).2
        (Finset.mem_inter.1 hz).1
      obtain ⟨hτr, hτσ⟩ := (mem_lowPart hc hσ hτ).1 hz
      exact ((hcmp r hr τ hτ hτr).1.1 hτσ).symm.imp (congrArg c)
        fun h ↦ (mem_lowPart hc he hτ).2 ⟨hτr, h⟩
    · rintro (rfl | hz)
      · exact (mem_lowPart hc hσ hσ).2 ⟨(hmem r hr).2, subset_rfl⟩
      · obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc he (hC.1 r hr) (hmem r hr).1
          (Finset.mem_inter.1 hz).1
        obtain ⟨hτr, hτe⟩ := (mem_lowPart hc he hτ).1 hz
        exact (mem_lowPart hc hσ hτ).2 ⟨hτr, hτe.trans heσ⟩
  have hup : ∀ r ∈ C, upPart c σ r = (upPart c e r).erase (c e) := fun r hr ↦ by
    ext z
    rw [Finset.mem_erase]
    constructor
    · intro hz
      obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc hσ (hC.1 r hr) (hmem r hr).2
        (Finset.mem_sdiff.1 hz).1
      obtain ⟨hτr, hστ⟩ := (mem_upPart hc hσ (hC.1 r hr) (hmem r hr).2 hτ).1 hz
      obtain ⟨h, h'⟩ := (hcmp r hr τ hτ hτr).2.1 hστ
      exact ⟨fun he' ↦ h' (hc.injOn hτ he he'),
        (mem_upPart hc he (hC.1 r hr) (hmem r hr).1 hτ).2 ⟨hτr, h⟩⟩
    · rintro ⟨hze, hz⟩
      obtain ⟨τ, hτ, rfl, -⟩ := exists_eq_centre hc he (hC.1 r hr) (hmem r hr).1
        (Finset.mem_sdiff.1 hz).1
      obtain ⟨hτr, h⟩ := (mem_upPart hc he (hC.1 r hr) (hmem r hr).1 hτ).1 hz
      exact (mem_upPart hc hσ (hC.1 r hr) (hmem r hr).2 hτ).2
        ⟨hτr, (hcmp r hr τ hτ hτr).2.2 ⟨h, fun h' ↦ hze (by rw [h'])⟩⟩
  obtain ⟨hchl, hchu⟩ := isFaceChain_image_parts he hC fun r hr ↦ (hmem r hr).1
  rw [splitMap_sum_smul hC (fun r _ ↦ hl r) hl1, splitMap_sum_smul hC (fun r _ ↦ hl r) hl1,
    eraseMap, vertexMap_sum_smul hc₁ hchl (fun r _ ↦ hl r) hl1,
    vertexMap_sum_smul hc₁ hchu (fun r _ ↦ hl r) hl1]
  refine Prod.ext (Finset.sum_congr rfl fun r hr ↦ ?_) (Finset.sum_congr rfl fun r hr ↦ ?_)
  · rw [hc₁.injOn.leftInvOn_invFunOn (hchl.1 _ (Finset.mem_image_of_mem _ hr)), hlow r hr]
  · rw [hc₁.injOn.leftInvOn_invFunOn (hchu.1 _ (Finset.mem_image_of_mem _ hr)), hup r hr]

end HandleCalculus
