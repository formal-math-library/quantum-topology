import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.Lemmas.ModularFunctor.EmptySurface


namespace PreModularFunctor

open ModularFunctor.LabelSet

theorem finrank_eq_one_iff_nonempty_linearEquiv (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module.finrank ℂ W = 1 ↔ Nonempty (W ≃ₗ[ℂ] ℂ) :=
  Module.nonempty_linearEquiv_iff_finrank_eq_one.symm.trans
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

theorem finrank_eq_zero_iff_subsingleton (W : Type*) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] : Module.finrank ℂ W = 0 ↔ Subsingleton W :=
  Module.finrank_zero_iff

theorem diskAxiom_iff_nonempty_linearEquiv_and_subsingleton {L : Type}
    [ModularFunctor.LabelSet L] [Finite L] (V : PreModularFunctor L) :
    V.DiskAxiom ↔ ∀ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsDisk → ∀ i,
      (Y.label i = one → Nonempty (V.space Y ≃ₗ[ℂ] ℂ)) ∧
        (Y.label i ≠ one → Subsingleton (V.space Y)) := by
  simp only [DiskAxiom, finrank_eq_one_iff_nonempty_linearEquiv,
    finrank_eq_zero_iff_subsingleton]

theorem emptySurfaceAxiom_iff_nonempty_linearEquiv {L : Type} [ModularFunctor.LabelSet L]
    [Finite L] (V : PreModularFunctor L) :
    V.EmptySurfaceAxiom ↔ ∀ Y : LabeledExtendedSurface L, IsEmpty Y.toExtendedSurface.carrier →
      Nonempty (V.space Y ≃ₗ[ℂ] ℂ) := by
  simp only [EmptySurfaceAxiom, finrank_eq_one_iff_nonempty_linearEquiv]

end PreModularFunctor
