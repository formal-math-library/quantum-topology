/-
A generic complex structure exists on every closed oriented surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModelForms
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructure

/-!
# Complex structures on closed oriented surfaces

A closed oriented surface of genus `g` is diffeomorphic, preserving orientation, to the
hyperelliptic curve of genus `g`, in such a way that no holomorphic sphere in the symmetric
product passes through a divisor of `g` points over a given finite set.

## Main results

* `FloerAnalysis.Diag.exists_generic_complexStructure`.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

/-- **Generic complex structures exist.** A closed oriented smooth surface of genus `g` with a
finite set of points is diffeomorphic to a compact connected Riemann surface, the orientation
`1, i` going to the given one, so that every holomorphic sphere through a divisor of `g` distinct
points over the finite set is constant. -/
theorem exists_generic_complexStructure {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (oX : Manifold.Orientation (𝓡 2) X) {P : Set X}
    (hP : P.Finite) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : T2Space S) (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X),
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      Surface.IsOfType S g 0 0 ∧ oS.Preserves oX Φ ∧
      ∀ a : Fin g → S, Injective a → (∀ i, Φ (a i) ∈ P) →
        ∀ f f' : ℂ → SymmetricProductSpace S g,
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f' →
          (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a →
          ∀ z, f z = f 0 := by
  obtain ⟨p, q, h⟩ := Hyperelliptic.exists_isHyperellipticModel g
  obtain ⟨oS, hoS⟩ := exists_complexPositive_orientation (Hyperelliptic.Curve g)
  obtain ⟨Φ, hΦ, hgen⟩ :=
    h.exists_diffeomorph_generic (Hyperelliptic.isOfType g) oS hX oX hP
  exact ⟨Hyperelliptic.Curve g, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, oS, Φ, hoS, Hyperelliptic.isOfType g, hΦ, hgen⟩

end FloerAnalysis.Diag

end
