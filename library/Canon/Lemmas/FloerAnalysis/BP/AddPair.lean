/-
A pointed diagram with one more circle in each family and one more basepoint on the same surface.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.BP.GeneratorSplit
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A diagram with an added pair of circles

A pointed diagram gets one new lower circle, one new upper circle and one new basepoint on the
same surface.  When the new lower circle meets no old upper circle, a generator of the larger
diagram is a generator of the smaller one with a common point of the two new circles appended.

## Main results

* `FloerAnalysis.BP.PairData.addPair`: the larger diagram.
* `FloerAnalysis.BP.PairData.generatorEquiv`: the splitting of its generators.
-/

open Set SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- A new lower circle, a new upper circle and a new basepoint that extend a pointed diagram to
one with one circle more in each family, the new lower circle missing the old upper circles. -/
structure PairData (D : PointedDiagram) where
  /-- The new lower circle. -/
  a : Circle → D.Surface
  /-- The new upper circle. -/
  b : Circle → D.Surface
  /-- The new basepoint. -/
  p : D.Surface
  a_isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a
  b_isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b
  a_disjoint : ∀ i, Disjoint (range a) (range (D.lower i))
  b_disjoint : ∀ j, Disjoint (range b) (range (D.upper j))
  a_disjoint_upper : ∀ j, Disjoint (range a) (range (D.upper j))
  transverse : ∀ s t, a s = b t → ((starRingEnd ℂ) (HeegaardFloer.velocity a s) *
    HeegaardFloer.velocity b t).im ≠ 0
  lower_transverse : ∀ i s t, D.lower i s = b t →
    ((starRingEnd ℂ) (HeegaardFloer.velocity (D.lower i) s) *
      HeegaardFloer.velocity b t).im ≠ 0
  p_notMem : p ∉ range a ∪ range b ∪ ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
  w_notMem : ∀ m, D.w m ∉ range a ∪ range b
  p_ne : ∀ m, p ≠ D.w m
  lower_component : ∀ q ∉ range a ∪ ⋃ i, range (D.lower i),
    ∃! m, (Fin.cons p D.w : Fin (D.k + 1) → D.Surface) m ∈
      connectedComponentIn (range a ∪ ⋃ i, range (D.lower i))ᶜ q
  upper_component : ∀ q ∉ range b ∪ ⋃ j, range (D.upper j),
    ∃! m, (Fin.cons p D.w : Fin (D.k + 1) → D.Surface) m ∈
      connectedComponentIn (range b ∪ ⋃ j, range (D.upper j))ᶜ q

namespace PairData

variable {D : PointedDiagram} (P : PairData D)

/-- The union of a family with one more member. -/
theorem iUnion_range_cons {n : ℕ} {X : Type*} (c : Circle → X) (γ : Fin n → Circle → X) :
    (⋃ i, range ((Fin.cons c γ : Fin (n + 1) → Circle → X) i)) = range c ∪ ⋃ i, range (γ i) := by
  ext q
  simp [Fin.exists_fin_succ]

/-- The diagram with the new circles and the new basepoint in front of the old ones. -/
abbrev addPair : PointedDiagram where
  genus := D.genus
  k := D.k + 1
  d := D.d + 1
  d_add_one := by have := D.d_add_one; omega
  d_pos := D.d.succ_pos
  Surface := D.Surface
  isOfType := D.isOfType
  lower := Fin.cons P.a D.lower
  upper := Fin.cons P.b D.upper
  w := Fin.cons P.p D.w
  lower_isSmoothEmbedding := Fin.cases P.a_isSmoothEmbedding D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := Fin.cases P.b_isSmoothEmbedding D.upper_isSmoothEmbedding
  lower_disjoint := by
    intro i i' h
    induction i using Fin.cases with
    | zero => induction i' using Fin.cases with
      | zero => exact absurd rfl h
      | succ i' => simpa using P.a_disjoint i'
    | succ i => induction i' using Fin.cases with
      | zero => simpa using (P.a_disjoint i).symm
      | succ i' => simpa using D.lower_disjoint fun e => h (congrArg Fin.succ e)
  upper_disjoint := by
    intro i i' h
    induction i using Fin.cases with
    | zero => induction i' using Fin.cases with
      | zero => exact absurd rfl h
      | succ i' => simpa using P.b_disjoint i'
    | succ i => induction i' using Fin.cases with
      | zero => simpa using (P.b_disjoint i).symm
      | succ i' => simpa using D.upper_disjoint fun e => h (congrArg Fin.succ e)
  transverse := by
    intro i j s t h
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact P.transverse s t h
      | succ j =>
        exact absurd ⟨t, h.symm⟩ (disjoint_left.1 (P.a_disjoint_upper j) ⟨s, rfl⟩)
    | succ i => induction j using Fin.cases with
      | zero => exact P.lower_transverse i s t h
      | succ j => exact D.transverse i j s t h
  w_injective := Fin.cons_injective_iff.2
    ⟨fun ⟨m, hm⟩ => P.p_ne m hm.symm, D.w_injective⟩
  w_notMem := by
    intro m
    simp only [iUnion_range_cons]
    induction m using Fin.cases with
    | zero =>
      have := P.p_notMem
      simp only [Fin.cons_zero, mem_union] at this ⊢
      tauto
    | succ m =>
      have h1 := P.w_notMem m
      have h2 := D.w_notMem m
      simp only [Fin.cons_succ, mem_union] at h1 h2 ⊢
      tauto
  lower_component := by simpa only [iUnion_range_cons] using P.lower_component
  upper_component := by simpa only [iUnion_range_cons] using P.upper_component

/-- The old circles of a family are those left when the first is deleted. -/
theorem lower_comp_succAbove :
    (range ∘ P.addPair.lower) ∘ (0 : Fin (D.d + 1)).succAbove = range ∘ D.lower := by
  funext i; simp [addPair]

/-- The old upper circles are those left when the first is deleted. -/
theorem upper_comp_succAbove :
    (range ∘ P.addPair.upper) ∘ (0 : Fin (D.d + 1)).succAbove = range ∘ D.upper := by
  funext i; simp [addPair]

/-- The new lower circle meets no upper circle but the new one. -/
theorem disjoint_lower_zero (l : Fin (D.d + 1)) (hl : l ≠ 0) :
    Disjoint ((range ∘ P.addPair.lower) (0 : Fin (D.d + 1)))
      ((range ∘ P.addPair.upper) l) := by
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hl
  exact P.a_disjoint_upper l

/-- The common points of the tori of the larger diagram are those of the smaller with a common
point of the new circles appended. -/
def generatorEquiv : D.Generator × ↥(range P.a ∩ range P.b) ≃ P.addPair.Generator :=
  Equiv.ofBijective
    (fun g => ⟨appendPoint ((g.1 : SymmetricProductSpace D.Surface D.d), (g.2 : D.Surface)),
      appendPoint_mem_tori (a := range ∘ P.addPair.lower) (b := range ∘ P.addPair.upper)
        (i := 0) (j := 0) g.2.2
        (by rw [P.lower_comp_succAbove, P.upper_comp_succAbove]; exact g.1.2)⟩)
    ⟨fun g g' h => by
      obtain ⟨⟨t, ht⟩, x, hx⟩ := g
      obtain ⟨⟨t', ht'⟩, x', hx'⟩ := g'
      have he := congrArg Subtype.val h
      have hu := existsUnique_split (a := range ∘ P.addPair.lower)
        (b := range ∘ P.addPair.upper) (i := 0) (j := 0) P.addPair.lower_disjoint
        P.disjoint_lower_zero
        (appendPoint_mem_tori (a := range ∘ P.addPair.lower) (b := range ∘ P.addPair.upper)
          (i := 0) (j := 0) (x := x) (t := t) hx
          (by rw [P.lower_comp_succAbove, P.upper_comp_succAbove]; exact ht))
      have := hu.unique (y₁ := (t, x)) (y₂ := (t', x')) ⟨rfl, hx,
          by rw [P.lower_comp_succAbove, P.upper_comp_succAbove]; exact ht⟩
        ⟨he.symm, hx', by rw [P.lower_comp_succAbove, P.upper_comp_succAbove]; exact ht'⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
      rfl,
    fun s => by
      obtain ⟨⟨t, x⟩, ⟨he, hx, ht⟩, -⟩ := existsUnique_split (a := range ∘ P.addPair.lower)
        (b := range ∘ P.addPair.upper) (i := 0) (j := 0) P.addPair.lower_disjoint
        P.disjoint_lower_zero s.2
      rw [P.lower_comp_succAbove, P.upper_comp_succAbove] at ht
      exact ⟨(⟨t, ht⟩, ⟨x, hx⟩), Subtype.ext he⟩⟩

/-- The larger generator is the smaller one with the point appended. -/
theorem coe_generatorEquiv (t : D.Generator) (x : ↥(range P.a ∩ range P.b)) :
    (P.generatorEquiv (t, x) : SymmetricProductSpace D.Surface (D.d + 1)) =
      appendPoint ((t : SymmetricProductSpace D.Surface D.d), (x : D.Surface)) :=
  rfl

end PairData

end FloerAnalysis.BP
