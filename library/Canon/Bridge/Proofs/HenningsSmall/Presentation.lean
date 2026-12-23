/-
Surgery presentations of 3-manifolds by closures of bottom tangle words, and their first homology.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Bridge.Proofs.Hennings.ClosurePresentation
import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.Bridge.Proofs.Manifold.OtherCopy
import Canon.Hennings.BottomTangle
import Canon.Kirby.Proofs.LickorishWallace
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Discriminant

/-!
# Presentations by bottom tangle words and the order of the first homology

Every closed connected oriented 3-manifold is presented by the closure of a `0`-framed bottom
tangle word with framings, and for each such presentation the matrix `B` of linking numbers and
framings presents the first homology: the homology is finite exactly when `det B ≠ 0`, and then it
has `|det B|` elements.

## Main results

* `Hennings.exists_isPresentation_of_isSurgery`
* `Hennings.exists_isPresentation`
* `Hennings.IsPresentation.exists_homologyPresentation`
* `Hennings.IsPresentation.card_homology`
* `Hennings.IsPresentation.det_eq_zero_of_infinite`
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric Diagram.Sliced AlgebraicTopology

namespace Hennings

/-- Every closed oriented 3-manifold obtained by surgery on a framed link of the 3-sphere has a
presentation by a bottom tangle word with framings. -/
theorem exists_isPresentation_of_isSurgery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
    (hE : Module.finrank ℝ E = 3) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hL : Kirby.IsSurgery L M o) :
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ), IsPresentation w f M o := by
  have := hL.connectedSpace
  obtain ⟨T, hT⟩ := o.exists_otherCopy hE
  obtain ⟨F, e₀, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  have hTF := hL.isPresentedBy_other hT hF rfl fun _ => rfl
  have : ConnectedSpace T.carrier := by
    obtain ⟨Φ, -⟩ := hT
    exact Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨n, D, e, L₀, -, hz, hD₀, hD⟩ := F.exists_bottomTangle_framings
  obtain ⟨w, hw, rfl⟩ := D.exists_toDiagram_eq
  obtain ⟨K, hK⟩ := hw.exists_isClosureLink
  have hdiag : ∀ i, bottomLinkingMatrix w n i i = 0 := fun i => by
    obtain ⟨-, G, σ, -, -, -, hG, hlk⟩ := hK.exists_framedClosure (0 : Fin n → ℤ)
    obtain ⟨τ, hτ⟩ := (hD₀.isIsotopicUnoriented_of_sliced hG).exists_framingNumber_eq
    have h := congrFun₂ hlk i i
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.zero_apply, add_zero,
      Matrix.submatrix_apply, ← Diagram.Sliced.framingNumber_eq_linkingMatrix] at h
    obtain ⟨j, hj⟩ := τ.surjective (σ i)
    rw [← h, ← hj, hτ]
    exact hz j
  obtain ⟨L', F', σ, hiso, hl, hfr, hF', -⟩ :=
    hK.exists_framedClosure fun i => F.framingNumber (e i)
  have hS := (hTF.of_isIsotopicUnoriented (hD.isIsotopicUnoriented_of_sliced hF')).isSurgery
    hT hl hfr
  have hK0 : ∀ i, K.framing i = 0 := fun i => by rw [hK.2.1 i, hdiag]
  refine ⟨n, w, fun i => F.framingNumber (e i), hdiag, K, hK, ?_⟩
  simpa [hK0] using hS.of_isotopicB hiso.symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Every closed connected oriented 3-manifold has a presentation by a bottom tangle word with
framings. -/
theorem exists_isPresentation (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (f : Fin n → ℤ), IsPresentation w f M o := by
  obtain ⟨_, _, hL⟩ := Kirby.exists_isSurgery_proved M o
  exact exists_isPresentation_of_isSurgery finrank_euclideanSpace_fin hL

variable {w : List (List Diagram.Elementary)} {n : ℕ} {f : Fin n → ℤ}

omit [SecondCountableTopology M]

/-- The linking numbers of the word with the framings on the diagonal present the first homology
of the presented manifold. -/
theorem IsPresentation.exists_homologyPresentation (h : IsPresentation w f M o) :
    ∃ φ : (Fin n → ℤ) →+ (singularHomologyB ℤ 1).obj (TopCat.of M), Function.Surjective φ ∧
      ∀ x, φ x = 0 ↔ ∃ u, (bottomLinkingMatrix w n + Matrix.diagonal f) *ᵥ u = x := by
  obtain ⟨hdiag, K, hK, hS⟩ := h
  obtain ⟨L, F, e, hiso, hl, hf, -, hlk⟩ := hK.exists_framedClosure f
  have hfr : (fun i => K.framing i + f i) = f :=
    funext fun i => by rw [hK.2.1 i, hdiag i, zero_add]
  rw [hfr] at hiso
  obtain ⟨Lk, fr⟩ := L
  obtain rfl : Lk = Knot.Link.ofPeriodOne F.toLink e := hl
  obtain rfl : fr = fun i => F.framingNumber (e i) := funext hf
  obtain ⟨φ, -, hφ, hker, -⟩ := (hS.of_isotopicB hiso).exists_linkingPresentation
  refine ⟨φ, hφ, fun x => ?_⟩
  rw [← hlk]
  exact Knot.Link.linkingMatrix_toSphere_ofPeriodOne F e ▸ hker x

/-- When the first homology is finite the matrix of the presentation is nonsingular, and the
homology has as many elements as the absolute value of its determinant. -/
theorem IsPresentation.card_homology (h : IsPresentation w f M o)
    [hfin : Finite ((singularHomologyB ℤ 1).obj (TopCat.of M))] :
    (bottomLinkingMatrix w n + Matrix.diagonal f).det ≠ 0 ∧
      Nat.card ((singularHomologyB ℤ 1).obj (TopCat.of M)) =
        (bottomLinkingMatrix w n + Matrix.diagonal f).det.natAbs := by
  obtain ⟨φ, hφ, hker⟩ := h.exists_homologyPresentation
  have h0 := (Matrix.det_ne_zero_iff_finite_of_presentation _ φ hφ hker).2 hfin
  refine ⟨h0, ?_⟩
  rw [← Canon.natCard_matrixCokernel h0]
  have hK : (LinearMap.range
      (bottomLinkingMatrix w n + Matrix.diagonal f).mulVecLin).toAddSubgroup = φ.ker := by
    ext y
    exact (hker y).symm
  exact (Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hK).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)).toEquiv).symm

/-- When the first homology is infinite the matrix of the presentation is singular. -/
theorem IsPresentation.det_eq_zero_of_infinite (h : IsPresentation w f M o)
    [Infinite ((singularHomologyB ℤ 1).obj (TopCat.of M))] :
    (bottomLinkingMatrix w n + Matrix.diagonal f).det = 0 := by
  obtain ⟨φ, hφ, hker⟩ := h.exists_homologyPresentation
  by_contra h0
  have := (Matrix.det_ne_zero_iff_finite_of_presentation _ φ hφ hker).1 h0
  exact not_finite ((singularHomologyB ℤ 1).obj (TopCat.of M))

end Hennings

end
