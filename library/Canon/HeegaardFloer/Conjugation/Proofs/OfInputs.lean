/-
The conjugation involution on the minus complex from naturality.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerTheory.TorsionGrading.SelfConjugate
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists
import Canon.Lemmas.HeegaardFloer.Conjugation.Exists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.Proofs.Involution

/-!
# The conjugation involution from its inputs

For a `Spin^c` structure equal to its conjugate every Chern pairing of a periodic domain is zero,
so weak admissibility is strong admissibility and every weakly admissible diagram carries a
vertex of the minus flavour.  The complexes, the conjugate pairs and the isomorphisms `η` are
there at every vertex; the homotopy statements follow from the existence and uniqueness of
naturality maps.

## Main results

* `FloerTheory.Conjugation.isStronglyAdmissible_of_conj_eq`: weak admissibility is strong.
* `FloerTheory.Conjugation.conjugationMap_wellDefined_of_inputs`: the theorem from naturality.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis StatementNotions FurtherProofs.FloerNaturality

noncomputable section

namespace FloerTheory.Conjugation

/-- For a self-conjugate structure weak admissibility gives strong admissibility: every pairing
is zero. -/
theorem isStronglyAdmissible_of_conj_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace.MetrizableSpace M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hs : SmoothEulerStructure.conj s = s)
    (h : IsWeaklyAdmissible o H₁ H₂ α β z s) : IsStronglyAdmissible o H₁ H₂ α β z s := by
  intro φ hφ hne n hn
  obtain ⟨e, he, u, hu, θ, ho, hus, hsm, hθ, hθ1, -, hk⟩ := id hn
  rw [TorsionGrading.hasTorsionChernClass_of_conj_eq o hs e he u hu θ ho hus hsm hθ hθ1] at hk
  obtain rfl : n = 0 := by
    push_cast at hk
    exact_mod_cast (by linarith : (n : ℝ) = 0)
  obtain ⟨y, hy, hpos⟩ := (h φ hφ hne (by simpa using hn)).1
  exact ⟨y, hy, by simpa using hpos⟩

/-- **The conjugation involution on `CF⁻`**, granted naturality maps.

Route: Hendricks and Manolescu, Section 2.2; naturality enters by the hypothesis. -/
theorem conjugationMap_wellDefined_of_inputs
    (hsys : ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
      HasNaturalityMaps Flavour.minus s)
    (f : Flavour) (hf : f.levels = Set.Iio 0) :
    ∀ (X : BasedThreeManifold) (s : X.SpinClass), SmoothEulerStructure.conj s = s →
        (Nonempty (FloerVertex X f s) ∧
          ∀ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint →
            IsWeaklyAdmissible X.orientation D.lowerBody D.upperBody
              (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
              (D.inclusion D.basepoint) s →
              ∃ n : FloerVertex X f s, n.diagram = D) ∧
        (∀ n : FloerVertex X f s,
          n.chainDifferential * n.chainDifferential = 0 ∧
          n.chainU * n.chainDifferential = n.chainDifferential * n.chainU ∧
          (∃ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h) ∧
          ∀ (n' : FloerVertex X f s)
            (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.IsConjugate n' h →
              IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
                (n.conjugationIso n' h) ∧
              Function.Bijective (n.conjugationIso n' h)) ∧
        (∀ n n' : FloerVertex X f s,
          (∃ Φ, IsNaturalityMap n n' Φ ∧ ∃ Ψ, n.IsHomotopyInverse n' Φ Ψ) ∧
          ∀ Φ Φ', IsNaturalityMap n n' Φ →
            IsNaturalityMap n n' Φ' → n.AreHomotopic n' Φ Φ') ∧
        (∀ n : FloerVertex X f s,
          (∃ ι, IsConjugationInvolution n n ι) ∧
          ∀ ι ι', IsConjugationInvolution n n ι → IsConjugationInvolution n n ι' →
            n.AreHomotopic n ι ι') ∧
        (∀ (n n' : FloerVertex X f s) (ι : n.Chains →ₗ[ZMod 2] n.Chains)
          (ι' : n'.Chains →ₗ[ZMod 2] n'.Chains) (Φ : n.Chains →ₗ[ZMod 2] n'.Chains),
          IsConjugationInvolution n n ι → IsConjugationInvolution n' n' ι' →
            IsNaturalityMap n n' Φ → n.AreHomotopic n' (Φ ∘ₗ ι) (ι' ∘ₗ Φ)) ∧
        ∀ (n : FloerVertex X f s) (ι : n.Chains →ₗ[ZMod 2] n.Chains),
          IsConjugationInvolution n n ι → n.AreHomotopic n (ι ∘ₗ ι) LinearMap.id := by
  obtain rfl : f = Flavour.minus := by
    cases f
    subst hf
    rfl
  intro X s hs
  have S := hsys X s hs
  refine ⟨⟨nonempty_floerVertex X _ s fun D => GenericPaths.nonempty_genericPaths D, ?_⟩,
    fun n => ⟨GenericPaths.chainDifferential_mul_self n,
      GenericPaths.chainU_mul_chainDifferential n, n.exists_isConjugate_of_conj_eq hs,
      fun n' h hc => ⟨hc.isEquivariantChainMap_conjugationIso hs hs,
        hc.bijective_conjugationIso hs hs⟩⟩,
    fun n n' => ⟨?_, S.areHomotopic n n'⟩,
    fun n => ⟨exists_isConjugationInvolution hs S rfl,
      fun _ _ => areHomotopic_of_isConjugationInvolution hs S⟩,
    fun _ _ _ _ _ h h' hΦ => areHomotopic_comp_isConjugationInvolution hs S S h h' hΦ hΦ,
    fun _ _ h => areHomotopic_id_of_isConjugationInvolution hs S h h⟩
  · intro D hw hweak
    obtain ⟨J, hJ⟩ := GenericPaths.nonempty_genericPaths D
    exact ⟨⟨D, J, hw, ⟨fun _ => isStronglyAdmissible_of_conj_eq hs hweak, fun _ => hweak⟩, hJ⟩,
      rfl⟩
  · obtain ⟨Φ, hΦ⟩ := S.exists_map n n'
    obtain ⟨Ψ, hΨ⟩ := S.exists_map n' n
    exact ⟨Φ, hΦ, Ψ, S.isHomotopyInverse hΦ hΨ⟩

end FloerTheory.Conjugation

end
