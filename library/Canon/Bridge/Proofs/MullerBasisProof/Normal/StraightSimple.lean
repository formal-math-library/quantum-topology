/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Diagram
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Simple
import Canon.Lemmas.Skein.TwoPunctures

/-!
# The straight position of a simple diagram is a simple diagram

A trivial arc shrinks, with fixed ends, through the half-disc which it cuts off into the boundary
side at its ends.  So the arcs of a straight position of a simple diagram, which are homotopic
with fixed ends to those of the diagram, are not trivial, and the curves and arcs of the straight
position form a simple diagram again.

## Main statements

* `Skein.IsTrivialArc.exists_homotopy_boundary`: a trivial arc shrinks into the boundary.
* `Skein.MullerSmoothing.IsStraightDiagram.isSimpleDiagram`: the simple diagram.
* `Skein.MullerSmoothing.IsStraightDiagram.isSimpleDiagram_comp`: some of its arcs.
-/

open Set Function Surface Surface.IdealRealization
open scoped Topology ContDiff Manifold

universe u t

noncomputable section

namespace Skein

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]

/-- **A trivial arc shrinks into the boundary**, the points on the boundary staying fixed. -/
theorem IsTrivialArc.exists_homotopy_boundary {α : Set S} (h : IsTrivialArc I α) {g : ℝ → S}
    (hg : ContinuousOn g (Icc 0 1)) (hgα : MapsTo g (Icc 0 1) α) :
    ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = g t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (1, t) ∈ I.boundary S) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ I.boundary S → G (u, t) = g t := by
  obtain ⟨ψ, hψ, hinj, hb, rfl⟩ := h
  set C : Set (EuclideanHalfSpace 2) := cornerCurve with hC
  have hCD : C ⊆ standardHalfDisc := by
    intro x hx k
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    have hx0 : 0 ≤ x.1 0 := x.2
    fin_cases k <;> rw [abs_le] <;> constructor <;> simp <;> nlinarith
  have hcl : IsClosed C := by
    have hk : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
      (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
    exact isClosed_eq (continuous_const.mul (hk 0)) (continuous_const.sub ((hk 1).pow 2))
  have hcc : IsCompact C := TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset hcl hCD
  -- the points of the standard curve
  have hC' : CompactSpace C := isCompact_iff_compactSpace.1 hcc
  have hemb : Topology.IsClosedEmbedding (C.domRestrict ψ) :=
    (hψ.comp continuous_subtype_val).isClosedEmbedding fun x y e =>
      Subtype.ext (hinj (hCD x.2) (hCD y.2) e)
  choose p hpC hp using fun t : Icc (0 : ℝ) 1 => hgα t.2
  have hpc : Continuous fun t : Icc (0 : ℝ) 1 => (⟨p t, hpC t⟩ : C) := by
    refine hemb.isEmbedding.isInducing.continuous_iff.2 ?_
    exact hg.domRestrict.congr fun t => (hp t).symm
  let q : ℝ → EuclideanHalfSpace 2 := fun t => p (projIcc 0 1 zero_le_one t)
  have hq : Continuous q := (continuous_subtype_val.comp hpc).comp continuous_projIcc
  let squash : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun u x =>
    ⟨!₂[max 0 (1 - u) * x.1 0, x.1 1], mul_nonneg (le_max_left _ _) x.2⟩
  have hs : Continuous fun z : ℝ × ℝ => squash z.1 (q z.2) := by
    have hv : ∀ k : Fin 2, Continuous fun z : ℝ × ℝ => (q z.2).1 k := fun k =>
      (PiLp.continuous_apply 2 _ k).comp (continuous_subtype_val.comp (hq.comp continuous_snd))
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact ((continuous_const.max (continuous_const.sub continuous_fst)).mul (hv 0))
    · exact hv 1
  refine ⟨fun z => ψ (squash z.1 (q z.2)), (hψ.comp hs).continuousOn, fun t ht => ?_,
    fun t ht => ?_, fun u hu t ht htb => ?_⟩
  · have hsq : squash 0 (q t) = q t := by
      refine Subtype.ext (PiLp.ext fun k => ?_)
      fin_cases k <;> simp [squash]
    show ψ (squash 0 (q t)) = g t
    rw [hsq]
    simp only [q, projIcc_of_mem _ ht, hp]
  · refine (hb _).2 ?_
    simp [squash]
  · have hqt : ψ (q t) = g t := by simp only [q, projIcc_of_mem _ ht, hp]
    have h0 : (q t).1 0 = 0 := (hb _).1 (hqt.symm ▸ htb)
    have hsq : squash u (q t) = q t := by
      refine Subtype.ext (PiLp.ext fun k => ?_)
      fin_cases k <;> simp [squash, h0]
    show ψ (squash u (q t)) = g t
    rw [hsq, hqt]

end Trivial

namespace MullerSmoothing

variable {F : Type u} {E : Type t} [Finite F] {side₀ : F → Fin 3 → E}
  [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)} {P : ClosurePattern side₀} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ₀ γ : Fin m → ℝ → IdealRealization side₀}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} {σ : Fin m → Bool → ℤˣ}
  {e : Fin m × Bool ≃ P.End}

/-- **Some of the arcs of the straight position of a simple diagram form a simple diagram with
its curves**, when they are an input of fans with them. -/
theorem IsStraightDiagram.isSimpleDiagram_comp (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) {P' : ClosurePattern side₀} {m' : ℕ}
    {f : Fin m' → Fin m} {e' : Fin m' × Bool ≃ P'.End}
    (hF : P'.IsFanInput hsurj c (fun k => γ (f k)) e') :
    IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ k, γ (f k) '' Icc 0 1) := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  obtain ⟨hcomp, hcompA⟩ := hF.connectedComponentIn_eq
  have hintc : ∀ i, Disjoint (range (c i)) ((𝓡∂ 2).boundary (IdealRealization side₀)) := fun i =>
    Set.disjoint_left.2 fun z ⟨x, hx⟩ hz =>
      ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (hF.isCurveSystem.isInteriorPoint i x) (hx ▸ hz)
  have hrange : ∀ k, range (fun x : unitInterval => γ (f k) x) = γ (f k) '' Icc 0 1 := fun k => by
    rw [← image_univ, ← Subtype.coe_image_univ (Icc (0 : ℝ) 1), image_image]
  refine ⟨⟨n, m', fun i => range (c i), fun k x => γ (f k) x, fun i =>
      ⟨(h.isSimpleClosedCurve_and_not_boundsDisk hD i).1,
        (h.isSimpleClosedCurve_and_not_boundsDisk hD i).2, hintc i⟩,
    fun k => ⟨?_, fun x => ?_⟩, fun i i' hii => ?_, fun k k' hkk => ?_, fun i k => ?_, ?_, ?_⟩,
    fun z => ?_⟩
  · exact ((hF.contMDiffOn k).continuousOn.domRestrict.isClosedEmbedding fun x y e' =>
      Subtype.ext (hF.eq_imp k k x x.2 y y.2 e').2).isEmbedding
  · rw [hF.mem_boundary_iff k x x.2, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  · exact Set.disjoint_left.2 fun z ⟨x, hx⟩ ⟨x', hx'⟩ =>
      hii (hF.isCurveSystem.eq_imp i i' x x' (hx.trans hx'.symm)).1
  · exact Set.disjoint_left.2 fun z ⟨x, hx⟩ ⟨x', hx'⟩ =>
      hkk (hF.eq_imp k k' x x.2 x' x'.2 (hx.trans hx'.symm)).1
  · exact Set.disjoint_left.2 fun z ⟨x, hx⟩ ⟨x', hx'⟩ =>
      hF.ne_curve k i x x' x'.2 (hx'.trans hx.symm)
  · simp only [hrange]
  · ext z
    constructor
    · rintro ⟨hz | hz, hzb⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact absurd hzb (Set.disjoint_left.1 (hintc i) hi)
      · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
        rcases (hF.mem_boundary_iff k x hx).1 hzb with rfl | rfl
        · exact ⟨k, Or.inl rfl⟩
        · exact ⟨k, Or.inr rfl⟩
    · rintro ⟨k, hk | hk⟩ <;> rw [← hk]
      · exact ⟨Or.inr (mem_iUnion.2 ⟨k, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩),
          (hF.mem_boundary_iff k 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)⟩
      · exact ⟨Or.inr (mem_iUnion.2 ⟨k, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩),
          (hF.mem_boundary_iff k 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)⟩
  · intro htriv
    obtain ⟨ψ, -, -, hb, hψ⟩ := id htriv
    have hmemC : (⟨!₂[0, 1], le_rfl⟩ : EuclideanHalfSpace 2) ∈ cornerCurve := by
      show (4 : ℝ) * (!₂[(0 : ℝ), 1]) 0 = 1 - (!₂[(0 : ℝ), 1]) 1 ^ 2
      simp
    have hmem := hψ.subset (mem_image_of_mem ψ hmemC)
    have hzU : z ∈ (⋃ i, range (c i)) ∪ ⋃ k, γ (f k) '' Icc 0 1 := by
      by_contra hz
      rw [connectedComponentIn_eq_empty hz] at hmem
      exact hmem
    rcases hzU with hz | hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      rw [hcomp i z hi] at hmem
      exact Set.disjoint_left.1 (hintc i) hmem ((hb _).2 (by simp))
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    rw [hcompA k z hk] at htriv
    obtain ⟨G, hG, hG0, hG1, hGe⟩ := htriv.exists_homotopy_boundary (hF.contMDiffOn k).continuousOn
      fun x hx => ⟨x, hx, rfl⟩
    -- the path in the boundary runs in the side of the end
    set b := (e' (k, false)).1
    have hend : ∀ x ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc (0 : ℝ) 1, G (u, x) = γ (f k) x := by
      rintro x (rfl | hx) u hu
      · exact hGe u hu 0 ⟨le_rfl, zero_le_one⟩
          ((hF.mem_boundary_iff k 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl))
      · obtain rfl : x = 1 := hx
        exact hGe u hu 1 ⟨zero_le_one, le_rfl⟩
          ((hF.mem_boundary_iff k 1 ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl))
    have h0 : γ (f k) 0 ∈ ClosurePattern.sideSet b := by
      have := hF.mem_sideSet (k, false)
      simpa [IdealTriangulation.arcEnd] using this
    refine h.not_homotopic_sideSet hD ⟨f k, b, G, hG, hG0, fun x hx => ?_,
      fun u hu => ⟨hend 0 (Or.inl rfl) u hu, hend 1 (Or.inr rfl) u hu⟩⟩
    have hpre : IsPreconnected ((fun x => G (1, x)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (hG.comp (by fun_prop)
        fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
    have hstart : G (1, 0) = γ (f k) 0 := hend 0 (Or.inl rfl) 1 ⟨zero_le_one, le_rfl⟩
    rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj h0]
    have hsub : (fun x => G (1, x)) '' Icc 0 1 ⊆
        (𝓡∂ 2).boundary (IdealRealization side₀) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hG1 y hy
    exact hpre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, hstart⟩ hsub ⟨x, hx, rfl⟩

/-- **The straight position of a simple diagram is a simple diagram.** -/
theorem IsStraightDiagram.isSimpleDiagram (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) :
    IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) :=
  h.isSimpleDiagram_comp hD (f := fun k => k) h.isFanInput

end MullerSmoothing

end Skein
