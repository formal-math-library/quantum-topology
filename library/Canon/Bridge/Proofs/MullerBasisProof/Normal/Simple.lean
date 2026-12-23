/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Defs
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Ideal
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Skein.MullerBasis

/-!
# The normalisation of a simple diagram does not fail

In a simple diagram of a glued space of ideal triangles no arc is homotopic with fixed ends into
a boundary side, since such an arc is trivial, and no closed curve is null-homotopic, since such
a curve bounds a disc.

## Main statements

* `Surface.ClosurePattern.IsFanInput.not_exists_homotopic_sideSet`: the arcs.
* `Surface.ClosurePattern.IsFanInput.not_exists_loopHomotopic_const`: the closed curves.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  [Finite F] {P : ClosurePattern side₀} {hsurj : ∀ e, ∃ f k, side₀ f k = e} {n m : ℕ}
  {e : Fin m × Bool ≃ P.End} {c : Fin n → ℝ → IdealRealization side₀}
  {γ : Fin m → ℝ → IdealRealization side₀}

/-- The closed curves and arcs of an input of fans, as one family, are closed, connected and
disjoint, so they are the components of their union. -/
theorem IsFanInput.connectedComponentIn_eq (h : P.IsFanInput hsurj c γ e) :
    (∀ i, ∀ z ∈ range (c i), connectedComponentIn
        ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) z = range (c i)) ∧
      ∀ k, ∀ z ∈ γ k '' Icc 0 1, connectedComponentIn
        ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) z = γ k '' Icc 0 1 := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  let C : Fin n ⊕ Fin m → Set (IdealRealization side₀) :=
    Sum.elim (fun i => range (c i)) fun k => γ k '' Icc 0 1
  have hU : (⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1 = ⋃ j, C j := by
    ext z
    simp [C, Sum.exists]
  have hC : ∀ j, IsClosed (C j) := by
    rintro (i | k)
    · exact ((h.isCurveSystem.periodic i).compact_of_continuous one_ne_zero
        (h.isCurveSystem.contMDiff i).continuous).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (h.contMDiffOn k).continuousOn).isClosed
  have hc : ∀ j, IsConnected (C j) := by
    rintro (i | k)
    · exact isConnected_range (h.isCurveSystem.contMDiff i).continuous
    · exact (isConnected_Icc zero_le_one).image _ (h.contMDiffOn k).continuousOn
  have hd : Pairwise (Function.onFun Disjoint C) := by
    rintro (i | k) (i' | k') hne <;> refine disjoint_left.2 fun z hz hz' => ?_ <;>
      obtain ⟨x, hx⟩ := hz <;> obtain ⟨x', hx'⟩ := hz'
    · exact hne (congrArg Sum.inl (h.isCurveSystem.eq_imp i i' x x' (hx.trans hx'.symm)).1)
    · exact h.ne_curve k' i x x' hx'.1 (hx'.2.trans hx.symm)
    · exact h.ne_curve k i' x' x hx.1 (hx.2.trans hx'.symm)
    · exact hne (congrArg Sum.inr (h.eq_imp k k' x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm)).1)
  rw [hU]
  exact ⟨fun i z hz =>
      connectedComponentIn_iUnion_eq_of_pairwise_disjoint hc hC hd (i := Sum.inl i) hz,
    fun k z hz => connectedComponentIn_iUnion_eq_of_pairwise_disjoint hc hC hd (i := Sum.inr k) hz⟩

/-- In a simple diagram no arc is homotopic with fixed ends into a boundary side. -/
theorem IsFanInput.not_exists_homotopic_sideSet (h : P.IsFanInput hsurj c γ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1)) :
    ¬ ∃ (k : Fin m) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
      ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) ∈ sideSet b) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1 := by
  rintro ⟨k, b, G, hG, hG0, hG1, hGe⟩
  refine hD.2 (γ k 0) ?_
  rw [h.connectedComponentIn_eq.2 k _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩]
  refine isTrivialArc_image_of_homotopy_boundary hsurj (h.contMDiffOn k).continuousOn
    (fun x hx x' hx' he => (h.eq_imp k k x hx x' hx' he).2) (h.mem_boundary_iff k) hG hG0
    (fun x hx => ?_) hGe
  exact boundary_eq_iUnion_sideSet.ge (mem_iUnion.2 ⟨b, hG1 x hx⟩)

/-- In a simple diagram no closed curve is null-homotopic. -/
theorem IsFanInput.not_exists_loopHomotopic_const (h : P.IsFanInput hsurj c γ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1)) :
    ¬ ∃ (j : Fin n) (x : IdealRealization side₀), LoopHomotopic (c j) fun _ => x := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).secondCountableTopology
  rintro ⟨j, x, hx⟩
  have hb := boundsDisk_range_of_loopHomotopic_const
    (fun t t' ht => (h.isCurveSystem.eq_imp j j t t' ht).2) hx
  obtain ⟨n', m', c', γ', hc', hγ', hd₁, hd₂, hd₃, hU, -⟩ := hD.1
  let C : Fin n' ⊕ Fin m' → Set (IdealRealization side₀) :=
    Sum.elim c' fun k => range (γ' k)
  have hU' : (⋃ i, c' i) ∪ (⋃ k, range (γ' k)) = ⋃ i, C i := by
    ext z
    simp [C, Sum.exists]
  have hC : ∀ i, IsClosed (C i) ∧ IsConnected (C i) := by
    rintro (i | k)
    · obtain ⟨f, hf, hfe⟩ := (hc' i).1
      change IsClosed (c' i) ∧ IsConnected (c' i)
      rw [← hfe]
      exact ⟨(isCompact_range hf.continuous).isClosed, isConnected_range hf.continuous⟩
    · exact ⟨(isCompact_range (hγ' k).1.continuous).isClosed,
        isConnected_range (hγ' k).1.continuous⟩
  have hd : Pairwise (Function.onFun Disjoint C) := by
    rintro (i | k) (i' | k') hne
    · exact hd₁ fun he => hne (congrArg Sum.inl he)
    · exact hd₃ i k'
    · exact (hd₃ i' k).symm
    · exact hd₂ fun he => hne (congrArg Sum.inr he)
  have hz : c j 0 ∈ ⋃ i, C i := by
    rw [← hU', ← hU]
    exact Or.inl (mem_iUnion.2 ⟨j, 0, rfl⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  have heq : C i = range (c j) := by
    rw [← h.connectedComponentIn_eq.1 j _ ⟨0, rfl⟩, hU, hU']
    exact (connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun i => (hC i).2)
      (fun i => (hC i).1) hd hi).symm
  rcases i with i | k
  · exact (hc' i).2.1 (by rw [show c' i = range (c j) from heq]; exact hb)
  · obtain ⟨t, ht⟩ := heq.subset ⟨0, rfl⟩
    have h0 := ((hγ' k).2 0).2 (Or.inl rfl)
    rw [← ht] at h0
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
      (h.isCurveSystem.isInteriorPoint j t) h0

end ClosurePattern

end Surface
