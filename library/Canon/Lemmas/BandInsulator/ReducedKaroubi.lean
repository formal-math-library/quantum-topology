import Canon.Lemmas.BandInsulator.ReducedIso
import Canon.Lemmas.KTheory.GradedKaroubi

/-!
# Phases modulo odd involutions in twisted K-theory

The Bloch transform determines the isomorphism of the phases of a lattice symmetry modulo odd
involutions with the classes of graded bundles on the torus, and through it gives each of these
phases a class in twisted K-theory.

## Main results

* `AltlandZirnbauer.PhasesModOdd.existsUnique_addEquiv`: the isomorphism is unique.
* `AltlandZirnbauer.PhasesModOdd.exists_toKaroubiK`: the class in twisted K-theory.
-/

noncomputable section

open KTheory

namespace AltlandZirnbauer.PhasesModOdd

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The Bloch transform determines the isomorphism of the phases modulo odd involutions with the
classes of graded twisted bundles: there is one and only one that sends a system to the class of its
transforms. -/
theorem existsUnique_addEquiv : ∃! Φ : PhasesModOdd σ ≃+ ModuleClasses σ.twist,
    ∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
      P.IsBlochTransform T → Φ (mk P) = ModuleClasses.mk T := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_moduleClasses (σ := σ)
  refine ⟨Φ, hΦ, fun Ψ hΨ => AddEquiv.toAddMonoidHom_injective (hom_ext fun P => ?_)⟩
  exact (hΨ P _ P.isBlochTransform_bandGraded).trans (hΦ P _ P.isBlochTransform_bandGraded).symm

/-- The class of the Bloch transform in twisted K-theory is a homomorphism on the phases modulo odd
involutions. If no symmetry reverses the sign of the Hamiltonian, it is bijective. -/
theorem exists_toKaroubiK : ∃ κ : PhasesModOdd σ →+ KaroubiK σ.twist,
    (∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
      P.IsBlochTransform T → κ (mk P) = KaroubiK.ofGraded T) ∧
    ((∀ g, σ.hamiltonian g = 1) → Function.Bijective κ) := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_moduleClasses (σ := σ)
  refine ⟨(ModuleClasses.toKaroubiK σ.twist).comp Φ.toAddMonoidHom, fun P T h =>
    (congrArg _ (hΦ P T h)).trans (ModuleClasses.toKaroubiK_mk T), fun hc => ?_⟩
  have := Fintype.ofFinite (σ.twist.sym ⧸ σ.twist.kernel)
  obtain ⟨e, he⟩ := GradedTwistedBundle.exists_addEquiv_karoubiK (τ := σ.twist) (MonoidHom.ext hc)
  rw [show ModuleClasses.toKaroubiK σ.twist = e.toAddMonoidHom from
    ModuleClasses.hom_ext fun T => (ModuleClasses.toKaroubiK_mk T).trans (he T).symm]
  exact e.bijective.comp Φ.bijective

end AltlandZirnbauer.PhasesModOdd

end
