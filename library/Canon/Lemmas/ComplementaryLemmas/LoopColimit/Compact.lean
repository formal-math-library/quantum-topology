import Canon.Lemmas.ComplementaryLemmas.LoopColimit.ClosedEmbedding

/-!
# Symmetric spectra with compact levels

The structure maps of a symmetric spectrum with compact Hausdorff levels, such as the sphere
spectrum, are inclusions as soon as the adjoint structure maps are injective.
-/

open Topology OnePoint KTop

universe u

namespace ComplementaryLemmas.LoopColimit

variable {T : SymmetricSpectrum.{u}}

/-- The adjoint structure map `Tₖ → ΩTₖ₊₁` is continuous for the k-topology. -/
theorem continuous_adjoint (k : ℕ) :
    Continuous fun x : T.X k => (toK (adjoint k x) : KLoops T 1 (k + 1)) := by
  have : UCompactlyGeneratedSpace.{u} (T.X k) := T.cg k
  have : IsGeneratedBy KTest.{u} (T.X k) := (KTop.isGeneratedBy_iff _).2 this
  refine (IsGeneratedBy.continuous_iff KTest.{u} _).2 fun L f => continuous_toK_iff.2 ?_
  exact continuous_loops_iff.2 (T.kcont_σ k (i := CompHaus.of (L × sphere 1))
    ⟨fun q => (f q.1, q.2), (f.continuous.comp continuous_fst).prodMk continuous_snd⟩)

/-- A symmetric spectrum with compact Hausdorff levels and injective adjoint structure maps has
inclusions as structure maps. -/
theorem isInclusion_of_compactSpace (hc : ∀ k, CompactSpace (T.X k)) (h2 : ∀ k, T2Space (T.X k))
    (hσ : ∀ k, Function.Injective (T.σ k)) : IsInclusion T := fun k => by
  have := hc k
  have := h2 (k + 1)
  have : T2Space (KLoops T 1 (k + 1)) :=
    .of_injective_continuous (WithGeneratedByTopology.equiv (X := KTest.{u})).injective
      WithGeneratedByTopology.continuous_equiv
  refine (continuous_adjoint k).isClosedEmbedding fun x y h => hσ k (funext fun t => ?_)
  exact congrArg (fun γ : KLoops T 1 (k + 1) => (fromK γ).1 t) h

end ComplementaryLemmas.LoopColimit
