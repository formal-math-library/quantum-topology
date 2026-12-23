/-
Proof that embedded contact homology modulo two is the plus homology of the opposite manifold.
-/
import Canon.EmbeddedContact.Equivalence.Proofs.CheckEquiv
import Canon.EmbeddedContact.Equivalence.Proofs.HatEquiv
import Canon.EmbeddedContact.Equivalence.Proofs.TotalPlus
import Canon.EmbeddedContact.Equivalence.Statements
import Canon.Lemmas.GaugeAnalysis.EchUnique
import Canon.Lemmas.GaugeAnalysis.Proofs.ContactClauses

/-!
# The theorem of Colin, Ghiggini and Honda

## Main result

* `EmbeddedContact.exists_addEquiv_isSpinPlusHomology_proved`
-/

open scoped Manifold ContDiff Polynomial DirectSum
open EmbeddedContact.Equivalence GaugeAnalysis MonopoleFloer SmoothEulerStructure

noncomputable section

namespace EmbeddedContact

-- the instances on `ZMod 2` with which the statement elaborates
attribute [local instance 50] DivisionRing.toRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring

/-- **The theorem of Colin, Ghiggini and Honda**, proved.

Route: Colin, Ghiggini and Honda (arXiv:1208.1074, 1208.1077 and, for the plus version, 1208.1526)
compare both complexes with one of an open book.  Departure: the isomorphism is composed of three
others instead: Taubes's with the “from” monopole cohomology (`Equivalence.hasHatEquiv`), the
duality with the “to” homology of the opposite manifold
(`MonopoleFloer.exists_isHatCohomologyModTwo`), and that of Kutluhan, Lee and Taubes with the plus
homology (`Equivalence.hasCheckEquiv`).  The sum over all classes uses that the structures are the
translates of one (`GaugeAnalysis.existsUnique_class_isTranslate`) and that the total plus homology is a
sum over them (`Equivalence.exists_equiv_directSum_isSpinPlusHomology`).  That embedded contact
homology does not depend on the choices, for which the papers cite Taubes, is
`GaugeAnalysis.EchUnique.exists_transitive_system`. -/
theorem exists_addEquiv_isSpinPlusHomology_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α) :
    (∃! s₀, Manifold3.IsContactSpinClass o α s₀) ∧
    (∀ s₀, Manifold3.IsContactSpinClass o α s₀ →
      ∀ Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y),
      (∃ t, SmoothEulerStructure.IsTranslate Γ s₀ t) ∧
      (∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V) ∧
      (∃ φ : ∀ V V' : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V →
          IsEmbeddedContactHomologyModTwo α Γ o V' → (V ≃ₗ[ZMod 2] V'),
        ∀ (V V' V'' : ModuleCat.{0} (ZMod 2)) (h : IsEmbeddedContactHomologyModTwo α Γ o V)
          (h' : IsEmbeddedContactHomologyModTwo α Γ o V')
          (h'' : IsEmbeddedContactHomologyModTwo α Γ o V''),
          (φ V V' h h').trans (φ V' V'' h' h'') = φ V V'' h h'') ∧
      ∀ t, SmoothEulerStructure.IsTranslate Γ s₀ t →
        (∃ (A : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
          HeegaardFloer.IsSpinPlusHomology (-o) (SmoothEulerStructure.conj t) P) ∧
        ∀ (V : ModuleCat.{0} (ZMod 2)) (A : ModuleCat.{0} (ZMod 2)[X])
          (P : ℤ → AddSubgroup A), IsEmbeddedContactHomologyModTwo α Γ o V →
          HeegaardFloer.IsSpinPlusHomology (-o) (SmoothEulerStructure.conj t) P →
          Nonempty (V ≃+ A)) ∧
    (∃ A : ModuleCat.{0} (ZMod 2)[X], HeegaardFloer.IsTotalPlusHomology (-o) A) ∧
    ∀ (V : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y) → ModuleCat.{0} (ZMod 2))
      (A : ModuleCat.{0} (ZMod 2)[X]),
      (∀ Γ, IsEmbeddedContactHomologyModTwo α Γ o (V Γ)) →
      HeegaardFloer.IsTotalPlusHomology (-o) A → Nonempty ((⨁ Γ, V Γ) ≃+ A) := by
  have hB (s) : HasCheckEquiv (-o) s := hasCheckEquiv _ s
  have hW {Γ s₀ t} (hs₀ : Manifold3.IsContactSpinClass o α s₀) (ht : IsTranslate Γ s₀ t) :=
    hasHatEquiv hα hn hs₀ ht
  have h₀ := existsUnique_isContactSpinClass o hα
  refine ⟨h₀, fun s₀ hs₀ Γ => ?_, exists_isTotalPlusHomology _, fun V A hV hA => ?_⟩
  · have ht := (existsUnique_isTranslate o Γ s₀).exists
    exact ⟨ht, (hW hs₀ ht.choose_spec).1, EchUnique.exists_transitive_system,
      fun t ht => ⟨exists_isSpinPlusHomology _ _, fun V A P hV hA =>
        nonempty_addEquiv (hasChainAction _ _) (hB _) (hW hs₀ ht) hV hA⟩⟩
  · obtain ⟨s₀, hs₀, -⟩ := h₀
    obtain ⟨W, P, hP, ⟨f⟩⟩ := exists_equiv_directSum_isSpinPlusHomology hA
    choose τ hτ hτ' using fun Γ => existsUnique_isTranslate o Γ s₀
    have hb : Function.Bijective fun Γ => conj (τ Γ) := by
      refine ⟨fun Γ Γ' h => ?_, fun s => ?_⟩
      · have h' : τ Γ = τ Γ' := by
          rw [← conj_conj_of_boundaryless (τ Γ), ← conj_conj_of_boundaryless (τ Γ')]
          exact congrArg conj h
        exact (existsUnique_class_isTranslate o s₀ (τ Γ)).unique (hτ Γ) (h' ▸ hτ Γ')
      · obtain ⟨Γ, t, ht, rfl⟩ := exists_isTranslate_conj_eq o s₀ s
        exact ⟨Γ, congrArg conj (hτ' Γ t ht).symm⟩
    have g (Γ) : Nonempty (V Γ ≃+ W (conj (τ Γ))) :=
      nonempty_addEquiv (hasChainAction _ _) (hB _) (hW hs₀ (hτ Γ)) (hV Γ) (hP _)
    let e : (⨁ s, W s) ≃+ ⨁ Γ, W (conj (τ Γ)) :=
      DirectSum.equivCongrLeft (β := fun s => W s) (Equiv.ofBijective _ hb).symm
    exact ⟨((DFinsupp.mapRange.addEquiv fun Γ => (g Γ).some).trans e.symm).trans f.toAddEquiv⟩

end EmbeddedContact
