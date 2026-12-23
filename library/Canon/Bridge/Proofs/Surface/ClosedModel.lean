/-
Closed oriented manifolds over any model as closed oriented manifolds over Euclidean space.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Manifold.Orientation.ModelChange
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A closed oriented manifold over any model, in the other part of the library

The bundled closed oriented manifolds of the other part of the library live in the lowest universe and are
charted over `ℝ ^ m`.  A compact Hausdorff oriented manifold without boundary of dimension `m`
over any model with corners and in any universe is diffeomorphic to one of them, preserving
orientation.

## Main results

* `Manifold.Orientation.exists_overEuclidean`: the same space charted over `ℝ ^ m`.
* `Manifold.Orientation.exists_closedOrientedManifold_other`: a copy in the lowest universe, as
  a closed oriented manifold of the other part of the library.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Manifold

universe v

/-- An oriented manifold without boundary of dimension `m` over any model is diffeomorphic,
preserving orientation, to one charted over `ℝ ^ m`. -/
theorem Orientation.exists_overEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {m : ℕ} (hE : finrank ℝ E = m) (o : Orientation I M) :
    ∃ (M' : Type v) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) M')
      (_ : IsManifold (𝓡 m) ∞ M') (o' : Orientation (𝓡 m) M') (Φ : M ≃ₘ^∞⟮I, 𝓡 m⟯ M'),
      o.Preserves o' Φ := by
  let Φ₁ : M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ OverVectorSpace I M := OverVectorSpace.diffeomorph I M ∞
  have h₁ : o.Preserves (OverVectorSpace.orientation o) Φ₁ := OverVectorSpace.preserves_equiv o
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  let ψ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin m)) :=
    L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ∀ n : WithTop ℕ∞, ContMDiffOn 𝓘(ℝ, E) (𝓡 m) n ψ ψ.source := fun n =>
    L.contDiff.contMDiff.contMDiffOn
  have hψ' : ∀ n : WithTop ℕ∞, ContMDiffOn (𝓡 m) 𝓘(ℝ, E) n ψ.symm ψ.target := fun n =>
    L.symm.contDiff.contMDiff.contMDiffOn
  have hsrc : ∀ x : OverVectorSpace I M, chartAt E x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 m) ∞ (ModelChange ψ (OverVectorSpace I M) hsrc) :=
    ModelChange.isManifold 𝓘(ℝ, E) (𝓡 m) (hψ ∞) (hψ' ∞) _ hsrc
  let Φ₂ : OverVectorSpace I M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓡 m⟯ ModelChange ψ (OverVectorSpace I M) hsrc :=
    ModelChange.diffeomorph 𝓘(ℝ, E) (𝓡 m) (hψ ∞) (hψ' ∞) _ hsrc
  have h₂ : (OverVectorSpace.orientation o).Preserves
      (ModelChange.orientation (hψ 1) (hψ' 1) (OverVectorSpace.orientation o)) Φ₂ :=
    ModelChange.preserves_equiv (hψ 1) (hψ' 1) _
  exact ⟨ModelChange ψ (OverVectorSpace I M) hsrc, inferInstance, inferInstance, inferInstance, _,
    Φ₁.trans Φ₂, h₁.diffeomorph_trans h₂⟩

/-- A compact Hausdorff oriented manifold without boundary of dimension `m`, over any model and
in any universe, is diffeomorphic, preserving orientation, to a closed oriented manifold of the
other part of the library. -/
theorem Orientation.exists_closedOrientedManifold_other {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {m : ℕ}
    (hE : finrank ℝ E = m) (o : Orientation I M) :
    ∃ (T : Canon.ClosedOrientedManifold m) (Φ : M ≃ₘ^∞⟮I, 𝓡 m⟯ T.carrier),
      o.Preserves (Orientation.ofOther T.orientation) Φ := by
  obtain ⟨M₁, _, _, _, o₁, Φ, hΦ⟩ := o.exists_overEuclidean hE
  have : CompactSpace M₁ := Φ.toHomeomorph.compactSpace
  have : T2Space M₁ := Φ.toHomeomorph.t2Space
  have : SecondCountableTopology M₁ :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) M₁
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M₁
  let e : range f ≃ₜ M₁ := hf.toHomeomorph.symm
  obtain ⟨hc, hm, o₀, Ψ, -, hΨ⟩ := e.exists_orientation_pullback o₁
  have : CompactSpace (range f) := e.symm.compactSpace
  exact ⟨{ carrier := range f, orientation := o₀.toOther }, Φ.trans Ψ.symm,
    hΦ.diffeomorph_trans hΨ.diffeomorph_symm⟩

end Manifold
