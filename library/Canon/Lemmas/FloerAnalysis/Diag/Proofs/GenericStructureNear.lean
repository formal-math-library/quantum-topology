/-
A complex structure on a closed oriented surface generic near finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.GenericNear
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticModelForms
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructure

/-!
# Complex structures generic near finitely many points

The statement of `FloerAnalysis.Diag.exists_generic_complexStructure` with neighbourhoods: no
sphere passes through a divisor of points that lie near `g` distinct points of the finite set.

## Main results

* `FloerAnalysis.Diag.exists_generic_complexStructure_near`.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

/-- **Generic complex structures exist, openly.** A closed oriented smooth surface of genus `g`
with a finite set of points is diffeomorphic to a compact connected Riemann surface, the
orientation `1, i` going to the given one, so that the points have neighbourhoods with every
holomorphic sphere through a divisor of points near `g` distinct ones constant. -/
theorem exists_generic_complexStructure_near {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (oX : Manifold.Orientation (𝓡 2) X) {P : Set X}
    (hP : P.Finite) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : T2Space S) (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X),
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      Surface.IsOfType S g 0 0 ∧ oS.Preserves oX Φ ∧
      ∃ W : X → Set X, (∀ z, IsOpen (W z)) ∧ (∀ z ∈ P, z ∈ W z) ∧
        ∀ c : Fin g → X, Injective c → (∀ i, c i ∈ P) →
        ∀ a : Fin g → S, (∀ i, Φ (a i) ∈ W (c i)) →
        ∀ f f' : ℂ → SymmetricProductSpace S g,
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f' →
          (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a →
          ∀ z, f z = f 0 := by
  obtain ⟨p, q, h⟩ := Hyperelliptic.exists_isHyperellipticModel g
  obtain ⟨oS, hoS⟩ := exists_complexPositive_orientation (Hyperelliptic.Curve g)
  obtain ⟨Y, tY, cY, mY, oY, Ψ, hΨ⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType oY oX
    ((Hyperelliptic.isOfType g).of_homeomorph Ψ.toHomeomorph) hX
  set χ := Ψ.trans e
  obtain ⟨ψ, hψo, W, hW, hWP, hψ⟩ := h.exists_diffeomorph_nhds
    (P := χ ⁻¹' P) (hP.preimage χ.injective.injOn)
  refine ⟨Hyperelliptic.Curve g, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, oS, ψ.trans χ, hoS, Hyperelliptic.isOfType g,
    (hψo oS).diffeomorph_trans (hΨ.diffeomorph_trans he), fun z => χ '' W (χ.symm z),
    fun z => χ.toHomeomorph.isOpenMap _ (hW _), fun z hz => ?_, fun c hc hcP a ha => ?_⟩
  · exact ⟨χ.symm z, hWP _ (by simpa using hz), χ.apply_symm_apply z⟩
  · refine hψ (χ.symm ∘ c) (χ.symm.injective.comp hc) (fun i => by simpa using hcP i) a
      fun i => ?_
    obtain ⟨s, hs, hsa⟩ := ha i
    rw [show ψ (a i) = s from χ.injective hsa.symm]
    exact hs

end FloerAnalysis.Diag

end
