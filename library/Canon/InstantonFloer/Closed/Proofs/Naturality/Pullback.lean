/-
Admissible data pulled back along an orientation preserving diffeomorphism.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.Complex

/-!
# Admissible data along a diffeomorphism

* `FarTopology.InstantonClosed.exists_pullback`: admissible data on the target of an orientation
  preserving diffeomorphism give admissible data on the source, in the pulled back frame, with
  the same homology in every degree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}

/-- **Pullback of admissible data** along a diffeomorphism that preserves the orientations; the
graded homology does not change. -/
theorem exists_pullback (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hf : o.Preserves o' f) {e' : OrientedFrame o'}
    (P' : PerturbationSpace e') (π' : P'.Element)
    (d' : OrientationData P'.toPerturbationFamily π')
    (hπ' : IsAdmissible P'.toPerturbationFamily π') :
    ∃ (e₁ : OrientedFrame o) (P₁ : PerturbationSpace e₁) (π₁ : P₁.Element)
      (d₁ : OrientationData P₁.toPerturbationFamily π₁),
      IsAdmissible P₁.toPerturbationFamily π₁ ∧
        ∀ j : ZMod 8, Nonempty (gradedHomology d₁ j ≃+ gradedHomology d' j) := by
  obtain ⟨e₁, h⟩ := exists_carries f hf e'
  exact ⟨e₁, h.spacePull P', h.elementPull π', h.dataPull d', (h.isAdmissible_pull_iff π').2 hπ',
    fun j => ⟨((h.nonempty_homology_equiv (d := d')).2 j).some.symm⟩⟩

end FarTopology.InstantonClosed
