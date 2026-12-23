/-
One step towards disjoint dual discs, and their existence.
-/
import Canon.Lemmas.DiscEmbedding.Good.DisjointDuals
import Canon.Lemmas.DiscEmbedding.Good.DualFingers
import Canon.Lemmas.DiscEmbedding.Good.DualGeneric
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CompressingDisc

/-!
# One dual disc with null curves off it

A torus of a dual system is compressed along a disc above a slab of its levels, put in general
position and moved by fingers: the result is a dual disc off which the curves of all low tori are
still null-homotopic.  So one torus after another gets a dual disc, disjoint from those before.

## Main results

* `DiscEmbedding.DualSystem.exists_dualDisc_null`.
* `DiscEmbedding.DualSystem.exists_disjoint_dualDiscs`.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [SecondCountableTopology M]

/-- **One dual disc.** Each torus of a dual system has a dual disc preserving the orientations,
with signed self count zero, off which the curves of all low tori are null-homotopic. -/
theorem DualSystem.exists_dualDisc_null (hdim : finrank ℝ EM = 4) {W : Set M} (hW : IsOpen W)
    (hWJ : W ⊆ J.interior M) {ι : Type*} [Finite ι] (S : DualSystem J W ι) (i : ι)
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M}
    (hpos : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (S.torus i) p) :
    ∃ δ : DualDisc S i, (δ.disc.PreservesOrientation ν o ∧ δ.disc.selfCount () = 0) ∧
      ∃ N : ℝ, N ≤ 0 ∧
      ∀ k w, w.re ≤ N → IsNullIn (W \ δ.block) (S.torus k) (Complex.I / 2) 1 w ∧
        IsNullIn (W \ δ.block) (S.torus k) (1 / 2) Complex.I w := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨N, η₀, ε₀, j, E, hN, hη₀, hηε, hε₀, ⟨ε, hε, hcollar⟩, hE, N₁, hN₁, hnull⟩ :=
    exists_compressingDisc hdim o hW hWJ S i
  obtain ⟨P, hfold⟩ := exists_preDual (J.isOpen_interior (n := ∞) (by simp)) hW hWJ S i hη₀ hηε hε₀
    (by linarith) hε hcollar hE hN₁ fun k a ha => (hnull k a (by simpa using ha)).2
  obtain ⟨δ, N₂, hN₂, hδ, hcount, hdeep, hker⟩ := P.exists_dualDisc hdim hW hpos
  obtain ⟨δ', hδ', hcount', N₃, hN₃, hnull'⟩ := δ.exists_fingers hdim o hW hWJ hN₂ hdeep hker
  exact ⟨δ', ⟨hδ' ν o hδ, hcount'.trans (hcount hfold)⟩, N₃, hN₃, hnull'⟩

/-- **Disjoint dual discs.** The tori of a dual system with positive tori have dual discs
preserving the orientations, with signed self count zero and disjoint blocks. -/
theorem DualSystem.exists_disjoint_dualDiscs (hdim : finrank ℝ EM = 4) {W : Set M}
    (hW : IsOpen W) (hWJ : W ⊆ J.interior M) {ι : Type*} [Finite ι] (S : DualSystem J W ι)
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M}
    (hpos : ∀ k p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (S.torus k) p) :
    ∃ δ : ∀ i, DualDisc S i,
      (∀ i, (δ i).disc.PreservesOrientation ν o ∧ (δ i).disc.selfCount () = 0) ∧
      Pairwise (Function.onFun Disjoint fun i => (δ i).block) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨δ, hδ, hdisj, -⟩ := exists_disjoint_dualDiscs_of_step
    (Q := fun D => D.PreservesOrientation ν o ∧ D.selfCount () = 0) (fun _ hW' hWJ' S' hpos' i => S'.exists_dualDisc_null hdim hW' hWJ' i (hpos' i)) hW hWJ S hpos
  exact ⟨δ, hδ, hdisj⟩

end DiscEmbedding
