/-
Threaded links at the negative of a root, and linking matrices of isotopic framed links.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.FrameSpace
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Value

/-!
# Threaded links at the negative of a root

Both facts serve the parity parts of the Kirby colour and use no category of a level.

## Main results

* `Canon.Skein.SpaceBracket.threadValue_chebyshev_neg`
* `WRT.linkingMatrix_eq_periodOne`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.SpaceBracket

/-- At `-A` a link in space threaded by Chebyshev polynomials changes by `-1` for each odd colour
and odd framing number. -/
theorem threadValue_chebyshev_neg (F : SpatialFramedLink) (a : ℂˣ)
    (n : Fin F.numComponents → ℕ) :
    threadValue (-a) F.toFramedLink
        (fun i : Fin F.numComponents => Polynomial.Chebyshev.S ℂ (n i : ℤ)) =
      (∏ i, (-1 : ℂ) ^ ((n i : ℤ) * F.framingNumber i)) *
        threadValue a F.toFramedLink
          fun i : Fin F.numComponents => Polynomial.Chebyshev.S ℂ (n i : ℤ) := by
  classical
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨κ, hlk, hκ⟩ := hD.exists_cable_represents
  have hval : ∀ A : ℂˣ, threadValue A F.toFramedLink
      (fun i : Fin F.numComponents => Polynomial.Chebyshev.S ℂ (n i : ℤ)) =
        evalAt A (D.coloredBracket fun z => (n (κ z) : ℤ)) := fun A => by
    have h := LinkDiagram.evalAt_decoratedBracket_eq_threadValue A κ
      (fun j _ hP => hD.evalAt_cable_eq A κ hlk hκ j hP)
      fun i => Polynomial.Chebyshev.S ℤ (n i : ℤ)
    simp only [Polynomial.Chebyshev.map_S] at h
    exact h.symm
  obtain ⟨M, hM, -⟩ := hD
  rw [hval, hval]
  refine (hM.bracketEval_neg_coloredBracket a fun z => n (κ z)).trans (congrArg (· * _) ?_)
  refine Fintype.prod_equiv κ _ _ fun z => ?_
  congr 2
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [← LinkDiagram.doubledLinkingMatrix_self, hlk, SpatialFramedLink.linkingMatrix, dif_pos rfl]

end Canon.Skein.SpaceBracket

namespace WRT

open Canon Canon.LinkDiagram Canon.Skein.SpaceBracket

/-- A framed link in the sphere and an isotopic link in space with the same framing numbers have
the same linking matrix. -/
theorem linkingMatrix_eq_periodOne {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hiso : L.toLink.IsotopicB K.toSphere) {g : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, IsFraming (K.toPeriodOne.curve i) (g i))
    (hf : ∀ i, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber i = L.framing i) :
    L.toLink.linkingMatrix L.framing =
      (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).linkingMatrix := by
  refine Eq.trans ?_ ((Knot.Link.linkingMatrix_toSphere_ofPeriodOne
    (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink) (Equiv.refl (Fin m))).trans
      (Matrix.submatrix_id_id _))
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_true]
    exact (hf i).symm
  · simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_neg hij]
    exact (hiso.sphereLinkingNumber_eq i j).trans (congrArg
      (fun K => Knot.Link.sphereLinkingNumber (Knot.Link.toSphere K) i j)
      (Knot.Link.ofPeriodOne_toPeriodOne K).symm)

end WRT

end
