import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.CyclicExpansion.LinkPolynomial
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Normalised traces under diffeomorphisms, and small copies of closed oriented 3-manifolds

An orientation-preserving diffeomorphism carries the values of the normalised trace of a banded
link to those of its image, hence also the polynomials of the banded link.  A compact oriented
3-manifold of any universe is diffeomorphic, preserving orientation, to a closed oriented
3-manifold in `Type`.

## Main results

* `WRT.IsColouredLinkTrace.map`, `CyclicExpansion.IsLinkPolynomial.map`: transport.
* `Manifold.Orientation.exists_closedOrientedManifold`: the small copy.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

namespace WRT

variable {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

omit [T2Space N] in
/-- The result of surgery is carried by an orientation-preserving diffeomorphism to a result of
the same surgery. -/
theorem IsSurgeryAlong.comp {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube K}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hg : IsSurgeryAlong T o g)
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ) : IsSurgeryAlong T o' (Φ ∘ g) := by
  obtain ⟨h, hh, hsm, hor⟩ := hg
  refine ⟨Φ.symm.toHomeomorph.trans h, fun x hx => ?_, Φ.contMDiff.comp_contMDiffOn hsm,
    fun x hx => ?_⟩
  · simpa using hh x hx
  · exact Manifold.Orientation.PreservesAt.comp (hΦ (g x)) (hor x hx)
      (Φ.mdifferentiable (by simp) _)
      ((hsm.contMDiffAt (T.isClosed_closedTube.isOpen_compl.mem_nhds hx)).mdifferentiableAt
        (by simp))

/-- An orientation-preserving diffeomorphism carries the values of the normalised trace of a
banded link to values of the normalised trace of its image. -/
theorem IsColouredLinkTrace.map {F : Type*} [CommRing F] {A : Fˣ} {r k : ℕ} {c : Fin k → ℕ}
    {t : F} {K : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K}
    (h : IsColouredLinkTrace A r o TK c t) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ) :
    IsColouredLinkTrace A r o' (TK.map Φ Φ.contMDiff Φ.injective
      fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective) c t := by
  obtain ⟨hr, hroot, n, L, T, g, D, oD, lab, hlink, hsur, hcarry, hrest⟩ := h
  exact ⟨hr, hroot, n, L, T, Φ ∘ g, D, oD, lab, hlink, hsur.comp Φ hΦ,
    fun j s w hw => congrArg Φ (hcarry j s w hw), hrest⟩

end WRT

/-- An orientation-preserving diffeomorphism carries a polynomial of a banded link to a polynomial
of its image. -/
theorem CyclicExpansion.IsLinkPolynomial.map {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) N} {k : ℕ} {c : Fin k → ℕ} {P : LaurentPolynomial ℤ}
    {K : Knot.Link (𝓡 3) M k} {TK : Knot.Tube K}
    (h : CyclicExpansion.IsLinkPolynomial o TK c P) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : o.Preserves o' Φ) :
    CyclicExpansion.IsLinkPolynomial o' (TK.map Φ Φ.contMDiff Φ.injective
      fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective) c P := by
  obtain ⟨tr, htr, hexp, hP⟩ := h
  exact ⟨tr, fun r hr A hA => (htr r hr A hA).map Φ hΦ, hexp, hP⟩

omit [T2Space N] in
/-- A compact oriented 3-manifold has a copy among the closed oriented 3-manifolds in `Type`. -/
theorem Manifold.Orientation.exists_closedOrientedManifold [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.carrier),
      o.Preserves (Manifold.Orientation.ofOther X.orientation) Φ := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
  let e : M ≃ₜ Set.range f := hf.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Set.range f) := e.symm.chartedSpacePullback
  have : IsManifold (𝓡 3) ∞ (Set.range f) := e.symm.isManifold_pullback (𝓡 3) ∞
  have : CompactSpace (Set.range f) := e.compactSpace
  let Ψ : Set.range f ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := e.symm.diffeomorphPullback (𝓡 3) ∞
  let o' : Manifold.Orientation (𝓡 3) (Set.range f) :=
    o.comap Ψ (Ψ.contMDiff.of_le (by simp))
      fun x => (Ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  exact ⟨{ carrier := Set.range f, orientation := o'.toOther }, Ψ.symm,
    Manifold.Orientation.Preserves.diffeomorph_symm (o := o') (f := Ψ)
      (Manifold.Orientation.preserves_comap o Ψ (Ψ.contMDiff.of_le (by simp))
        fun x => (Ψ.mfderivToContinuousLinearEquiv (by simp) x).bijective)⟩
