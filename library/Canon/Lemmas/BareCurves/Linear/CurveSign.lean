/-
A holomorphic curve has at most one sign.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.AdaptedPath
import Canon.Lemmas.BareCurves.Linear.ConjugateRotation
import Canon.Lemmas.BareCurves.Linear.PlaneChange
import Canon.Lemmas.BareCurves.Linear.RotationPath

/-!
# The sign of a curve

The sign of a holomorphic curve is read off a rotation of its normal planes that is adapted to
frames of the boundary.  Two such rotations have the same sign: moved to the same planes, they are
joined by the conjugation with a square and a path of rotations.

## Main results

* `BareCurves.HasBorderSign.exists_of_isAdapted`: **signs with a border** do not depend on the
  adapted rotation.
* `BareCurves.HasSignFor.hasRotationSign`: every adapted rotation has the sign of the curve.
* `BareCurves.eq_of_hasSignFor`: **a curve has at most one sign**.
-/

open Manifold Set SkeinCount SingularInstanton
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ τ : ℤˣ}

variable {f f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} {I I' : S → E →L[ℝ] E}

/-- **Signs with a border** do not depend on the adapted rotation, if the border is carried to its
planes. -/
theorem HasBorderSign.exists_of_isAdapted (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes)
    (hI : IsNormalRotation J u I) (hf : IsFrameFor (E := E) i closes u f) (hA : IsAdapted J u i I f)
    (hI' : IsNormalRotation J u I') (hf' : IsFrameFor (E := E) i closes u f')
    (hA' : IsAdapted J u i I' f') {m n : ℕ} {ψ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    {Q : (S → E) → Fin n → ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h : HasBorderSign J i u I ⟨m, n, fun j p => (-(I p).comp (I p)).comp (ψ j p), Q, B⟩ σ) :
    ∃ Q' : (S → E) → Fin n → ℝ,
      (∀ w : S → E, Q' (fun p => -I' p (I' p (w p))) = Q fun p => -I p (I p (w p))) ∧
        HasBorderSign J i u I' ⟨m, n, fun j p => (-(I' p).comp (I' p)).comp (ψ j p), Q', B⟩ σ := by
  obtain ⟨K, hK, hKA, hKI, hKI'⟩ :=
    exists_isAdapted_of_planes hu.isAlmostComplexStructure hI hA hI'
  have hi := hu.isSmoothEmbedding.isEmbedding.injective
  obtain ⟨k, k', H, hk, hH, hHb, hHp, hHs⟩ := exists_square_path hu hc hK hI'
    (fun p e => (hKI p e).symm) hf hf' hKA hA'
  obtain ⟨Q', hQ', h1⟩ := h.of_sub_mem_range hu hI hK hKI'
  have h2 := h1.conj_square hu (hf.isBoundaryRotation hi hK hKA) hk
  rw [← (funext fun p => (hH p).1 : H 0 = _)] at h2
  have h3 := h2.of_path hu hHb
    (fun s hs p e => (hHp s hs p e).trans (hHp 0 (by simp) p e).symm) hHs
  rw [(funext fun p => (hH p).2 : H 1 = I')] at h3
  have h4 (p) : (K p).comp (K p) = (I' p).comp (I' p) := ContinuousLinearMap.ext (hKI p)
  exact ⟨Q', fun w => by simpa only [hKI] using hQ' w, by simpa only [h4] using h3⟩

/-- **Every adapted rotation** has the sign of the curve. -/
theorem HasSignFor.hasRotationSign (h : HasSignFor J i closes u σ) (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) (hI : IsNormalRotation J u I) (hf : IsFrameFor (E := E) i closes u f)
    (hA : IsAdapted J u i I f) : HasRotationSign J i u I σ := by
  obtain ⟨-, I', f', hI', hf', hA', hs⟩ := hasSignFor_iff.1 h
  have hi := hu.isSmoothEmbedding.isEmbedding.injective
  have h0 (x) : (⟨0, 0, x⟩ : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) = noBorder :=
    congrArg (fun x => (⟨0, 0, x⟩ : Border _ _)) (Subsingleton.elim x _)
  obtain ⟨Q, -, h1⟩ := HasBorderSign.exists_of_isAdapted (m := 0) (n := 0) (ψ := Fin.elim0)
    (Q := fun _ => Fin.elim0) (B := 0) (σ := σ) hu hc hI' hf' hA' hI hf hA (by
      rw [h0]
      exact (hasRotationSign_iff hu (hf'.isBoundaryRotation hi hI' hA')).1 hs)
  rw [h0] at h1
  exact (hasRotationSign_iff hu (hf.isBoundaryRotation hi hI hA)).2 h1

/-- **A curve has at most one sign.** -/
theorem eq_of_hasSignFor (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes)
    (h : HasSignFor J i closes u σ) (h' : HasSignFor J i closes u τ) : σ = τ := by
  obtain ⟨-, I, f, hI, hf, hA, hs⟩ := hasSignFor_iff.1 h'
  exact (h.hasRotationSign hu hc hI hf hA).unique hu.isAlmostComplexStructure
    (hf.isBoundaryRotation hu.isSmoothEmbedding.isEmbedding.injective hI hA) hs

end BareCurves

end
