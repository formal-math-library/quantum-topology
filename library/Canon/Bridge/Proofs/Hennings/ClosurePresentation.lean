import Canon.Bridge.Proofs.Diagram.ClosureLinkExists
import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation
import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedUniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BottomTanglePresentations
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold

/-!
# Homology spheres by closures of sliced bottom tangle words

An integral homology sphere over any model is the result of surgery on the closure of a sliced
bottom tangle word with vanishing linking matrix, each component framed by a sign: the other
part of the library presents it by such a bottom tangle diagram, and every diagram comes from a word.

## Main results

* `Manifold3.IsIntegralHomologySphere.exists_isClosureLink_isSurgery`
-/

noncomputable section

open scoped Manifold ContDiff
open Diagram.Sliced

/-- An integral homology sphere is the result of surgery on the closure of a word of a bottom
tangle with vanishing linking matrix, framed by signs. -/
theorem Manifold3.IsIntegralHomologySphere.exists_isClosureLink_isSurgery
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (hM : Manifold3.IsIntegralHomologySphere I M)
    (o : Manifold.Orientation I M) :
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
      (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsBottomTangle w n ∧ bottomLinkingMatrix w n = 0 ∧ IsClosureLink w n K ∧
        Kirby.IsSurgery { toLink := K.toLink, framing := fun i => (ε i : ℤ) } M o := by
  obtain ⟨T, hT, hdiff⟩ := o.exists_homologySphere_other hM
  have := hT.connectedSpace
  obtain ⟨n, D, ε, G, ⟨-, ⟨G₀, hG₀, hrep₀⟩, hrep⟩, hG⟩ :=
    T.exists_isFramedPresentation_isPresentedBy hT
  obtain ⟨w, hw, rfl⟩ := D.exists_toDiagram_eq
  obtain ⟨K, hK⟩ := hw.exists_isClosureLink
  -- the linking matrix of the word vanishes
  have hzero : bottomLinkingMatrix w n = 0 := by
    obtain ⟨-, F, e, -, -, -, hF, hlk⟩ := hK.exists_framedClosure (0 : Fin n → ℤ)
    obtain ⟨e', he'⟩ :=
      Canon.BottomTangleDiagram.exists_linkingMatrix_eq_diagonal hrep₀ hG₀ (f := 0) hF
    simpa [he'] using hlk.symm
  obtain ⟨L, F, e, hiso, hl, hfr, hF, -⟩ := hK.exists_framedClosure fun i => (ε i : ℤ)
  have hTF := hG.of_isIsotopicUnoriented (hrep.isIsotopicUnoriented_of_sliced hF)
  have hK0 : ∀ i, K.framing i = 0 := fun i => by rw [hK.2.1 i, hzero]; rfl
  refine ⟨n, w, ε, K, hw, hzero, hK, ?_⟩
  simpa [hK0] using (hTF.isSurgery hdiff hl hfr).of_isotopicB hiso.symm
