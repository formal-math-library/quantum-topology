/-
The parts of a figure in embedded columns.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Chart
import Canon.Homfly.GraphBasis.Proofs.Spanning.Regions
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# The parts of a figure in columns

A figure whose coupons are each inside or outside of every one of some embedded columns is the
union of its part outside of them and the images of its parts in them.

## Main definitions

* `SkeinStructure.GraphBasis.columnPart`, `SkeinStructure.GraphBasis.outsidePart`.

## Main results

* `SkeinStructure.GraphBasis.mem_column_or_notMem`: when a coupon is in or out of a column.
* `SkeinStructure.GraphBasis.eq_outsidePart_sup`: the parts of a figure.
-/

open CategoryTheory DGGPR DGGPR.Spanning RibbonGraphB Set
open scoped ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- **A coupon in or out of a column.**  If the points of a continuous square in an embedded column
are in an open part of the column, then all of them are in the column or none. -/
theorem mem_column_or_notMem {O U B : Set (ℝ × ℝ × ℝ)} {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hK : IsChartInto O column U K) (hB : IsOpen B) (hBc : B ⊆ column)
    {w : unitSquare → ℝ × ℝ × ℝ} (hw : Continuous w)
    (h : ∀ q, w q ∈ K '' column → w q ∈ K '' B) :
    (∀ q, w q ∈ K '' column) ∨ ∀ q, w q ∉ K '' column := by
  obtain ⟨hU, hsub, hs, hinj, -, -⟩ := id hK
  have hclosed : IsClosed (w ⁻¹' (K '' column)) :=
    (isCompact_column.image_of_continuousOn (hs.continuousOn.mono hsub)).isClosed.preimage hw
  have hopen : IsOpen (w ⁻¹' (K '' column)) := by
    rw [show w ⁻¹' (K '' column) = w ⁻¹' (K '' B) from
      Set.ext fun q => ⟨h q, fun h => image_mono hBc h⟩]
    exact (Manifold.contDiffOn_invFunOn_of_bijective_fderiv hB (hs.mono (hBc.trans hsub))
      (hinj.mono (hBc.trans hsub)) fun p hp => hK.bijective_fderiv (hsub (hBc hp))).1.preimage hw
  have : PreconnectedSpace unitSquare :=
    Subtype.preconnectedSpace (isPreconnected_Icc.prod isPreconnected_Icc)
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · exact Or.inr fun q hq => (h ▸ (show q ∈ w ⁻¹' _ from hq) : q ∈ (∅ : Set unitSquare))
  · exact Or.inl fun q => show q ∈ w ⁻¹' (K '' column) by rw [h]; trivial

variable {C : Type u} [Category.{v} C] {ι : Type*}

/-- The figure of the column that `K` carries onto the part of `G` in the image of the column. -/
def columnPart (G : Figure C) (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Figure C :=
  ({z | z.1 ∈ columnSlab ∧
      (K z.1, fderiv ℝ K z.1 z.2.1, fderiv ℝ K z.1 z.2.2.1, z.2.2.2) ∈ G.1},
    {w | (∀ q, w.1 q ∈ column) ∧ (K ∘ w.1, w.2) ∈ G.2})

/-- The part of `G` outside the images of the columns. -/
def outsidePart (G : Figure C) (K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Figure C :=
  ({z ∈ G.1 | ∀ i, z.1 ∉ K i '' columnSlab}, {w ∈ G.2 | ∀ i, ∀ q, w.1 q ∉ K i '' column})

/-- The part in a column is a figure of the column. -/
theorem inColumn_columnPart (G : Figure C) (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    InColumn (columnPart G K) :=
  ⟨fun _ hz => hz.1, fun _ hw => hw.1⟩

/-- The part outside avoids every column. -/
theorem avoids_outsidePart (G : Figure C) (K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (i : ι) :
    Avoids (outsidePart G K) (K i) :=
  ⟨fun _ hz => hz.2 i, fun _ hw => hw.2 i⟩

/-- **A figure cut by columns.** -/
theorem eq_outsidePart_sup (G : Figure C) {K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsurj : ∀ i, ∀ p ∈ column, Function.Surjective (fderiv ℝ (K i) p))
    (hsplit : ∀ i, ∀ w ∈ G.2, (∀ q, w.1 q ∈ K i '' column) ∨ ∀ q, w.1 q ∉ K i '' column) :
    G = outsidePart G K ⊔ ⨆ i, (columnPart G (K i)).map (K i) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion]
    constructor
    · intro hz
      by_cases h : ∀ i, z.1 ∉ K i '' columnSlab
      · exact Or.inl ⟨hz, h⟩
      push Not at h
      obtain ⟨i, p, hp, e⟩ := h
      obtain ⟨τ, hτ⟩ := hsurj i p (columnSlab_subset_column hp) z.2.1
      obtain ⟨ν, hν⟩ := hsurj i p (columnSlab_subset_column hp) z.2.2.1
      have he : (K i p, fderiv ℝ (K i) p τ, fderiv ℝ (K i) p ν, z.2.2.2) = z := by
        rw [e, hτ, hν]
      exact Or.inr ⟨i, (p, τ, ν, z.2.2.2), ⟨hp, he.symm ▸ hz⟩, he⟩
    · rintro (h | ⟨i, z', hz', rfl⟩)
      exacts [h.1, hz'.2]
  · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion]
    constructor
    · intro hw
      by_cases h : ∀ i, ∀ q, w.1 q ∉ K i '' column
      · exact Or.inl ⟨hw, h⟩
      push Not at h
      obtain ⟨i, q₀, hq₀⟩ := h
      have hall := (hsplit i w hw).resolve_right fun h => h q₀ hq₀
      choose p hp hpe using hall
      have he : (K i ∘ p, w.2) = w := Prod.ext (funext hpe) rfl
      exact Or.inr ⟨i, (p, w.2), ⟨hp, he.symm ▸ hw⟩, he⟩
    · rintro (h | ⟨i, w', hw', rfl⟩)
      exacts [h.1, hw'.2]

end SkeinStructure.GraphBasis

end
