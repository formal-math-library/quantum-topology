/-
The constituents that an edge of a graph clasper meets are those at its two ends.
-/
import Canon.Lemmas.Clasper.TreeCount

/-!
# The constituents at the ends of an edge

In a surface with an atlas of star charts the band of an edge meets a constituent exactly when
one of the two ends of the edge lies at that constituent.

## Main results

* `Clasper.IsAtlas.edge_inter_nonempty_iff`: the edge at a place `x` meets the constituent `c`
  exactly when `c` is the constituent at `x` or at the other end of the edge.
* `Clasper.IsAtlas.edge_inter_nonempty_iff_exists`: the edge `e` meets the constituent `c`
  exactly when `c` is the constituent at the place of one of the two ends of `e`.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Each constituent of a surface with an atlas of star charts is the image of its standard
piece under its chart. -/
theorem IsAtlas.constituent_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    Sum.elim leaf (Sum.elim diskLeaf node) c = χ c '' stdPiece c := by
  rcases c with l | d | v
  · exact h.2.2.1 l
  · exact h.2.2.2.1 d
  · exact h.2.2.2.2.1 v

/-- The midpoint of the chord along which the band at a slot is attached lies in the standard
piece of the constituent at that place. -/
theorem slotRot_two_mem_stdPiece (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    slotRot (endSlot x) ((0 : ℝ), (2 : ℂ)) ∈ stdPiece (endConstituent x) := by
  have h2 : ‖(2 : ℂ)‖ ≤ 2 := by simp
  have hd : ∀ k : Fin 3, slotRot k ((0 : ℝ), (2 : ℂ)) ∈ stdDisc := fun k =>
    slotRot_mem_stdDisc_of_norm_le_two k rfl h2
  rcases x with l | d | ⟨v, k⟩
  · refine ⟨hd 0, ?_⟩
    show 1 / 2 ≤ ‖slotDir 0 * (2 : ℂ)‖
    rw [norm_mul, norm_slotDir]
    norm_num
  · exact hd 0
  · exact hd k

/-- The band at a place meets the constituent at that place. -/
theorem IsAtlas.edge_inter_endConstituent_nonempty
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (edge (ends x).1 ∩ Sum.elim leaf (Sum.elim diskLeaf node) (endConstituent x)).Nonempty := by
  refine ⟨χ (endConstituent x) (slotRot (endSlot x) ((0 : ℝ), (2 : ℂ))), ?_, ?_⟩
  · rw [h.2.2.2.2.2.1 x]
    exact mem_image_of_mem _ (mem_image_of_mem _ two_mem_stdBand)
  · rw [h.constituent_eq]
    exact mem_image_of_mem _ (slotRot_two_mem_stdPiece x)

/-- The edge at a place `x` meets the constituent `c` exactly when `c` is the constituent at `x`
or the constituent at another place of the same edge, its other end. -/
theorem IsAtlas.edge_inter_nonempty_iff (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    (edge (ends x).1 ∩ Sum.elim leaf (Sum.elim diskLeaf node) c).Nonempty ↔
      c = endConstituent x ∨ ∃ y, y ≠ x ∧ (ends y).1 = (ends x).1 ∧ endConstituent y = c := by
  constructor
  · rintro ⟨z, hz, hzc⟩
    rw [h.2.2.2.2.2.1 x] at hz
    rw [h.constituent_eq] at hzc
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hz
    obtain ⟨p', hp', e⟩ := hzc
    rcases h.eq_or_of_band_eq x hq (stdPiece_subset_chartDomain c hp') e.symm with
      ⟨hc, -⟩ | ⟨y, hne, hy, hc, -⟩
    · exact Or.inl hc
    · exact Or.inr ⟨y, hne, hy, hc⟩
  · rintro (rfl | ⟨y, -, hy, rfl⟩)
    · exact h.edge_inter_endConstituent_nonempty x
    · rw [← hy]
      exact h.edge_inter_endConstituent_nonempty y

/-- The edge `e` meets the constituent `c` exactly when `c` is the constituent at the place of
one of the two ends of `e`. -/
theorem IsAtlas.edge_inter_nonempty_iff_exists
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (e : Fin ne)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    (edge e ∩ Sum.elim leaf (Sum.elim diskLeaf node) c).Nonempty ↔
      ∃ b, endConstituent (ends.symm (e, b)) = c := by
  have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  have key := h.edge_inter_nonempty_iff (ends.symm (e, false)) c
  rw [hx] at key
  rw [key]
  constructor
  · rintro (rfl | ⟨y, -, hy, rfl⟩)
    · exact ⟨false, rfl⟩
    · refine ⟨(ends y).2, ?_⟩
      rw [← hy, Prod.mk.eta, Equiv.symm_apply_apply]
  · rintro ⟨b, rfl⟩
    cases b
    · exact Or.inl rfl
    · refine Or.inr ⟨ends.symm (e, true), ?_, ?_, rfl⟩
      · intro heq
        have := congrArg (fun z => (ends z).2) heq
        simp at this
      · rw [Equiv.apply_symm_apply]

end Clasper
