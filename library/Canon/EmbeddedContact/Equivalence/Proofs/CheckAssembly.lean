/-
Plus homology is the “to” monopole homology modulo two: the assembly.
-/
import Canon.EmbeddedContact.Equivalence.Proofs.Isomorphisms
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Proofs.Nondegenerate
import Canon.Lemmas.GaugeAnalysis.Proofs.PlusHomologyExists

/-!
# The plus homology and the “to” monopole homology: the assembly

The plus homology of an oriented manifold is the “to” monopole homology, and both are the embedded
contact homology of the oppositely oriented manifold.

## Main result

* `EmbeddedContact.Equivalence.exists_addEquiv_isCheckHomologyModTwo`
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer MonopoleFloer SmoothEulerStructure

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace EmbeddedContact.Equivalence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Plus homology and “to” monopole homology agree through embedded contact homology**, given the
isomorphisms with monopole homology. -/
theorem exists_addEquiv_isCheckHomologyModTwo (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (hU : HasChainAction o s) (hB : HasCheckEquiv o s)
    (hW : ∀ (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) s₀,
      Manifold3.IsContactForm (-o) α → Manifold3.IsNondegenerateReeb α →
      Manifold3.IsContactSpinClass (-o) α s₀ → ∀ Γ t, IsTranslate Γ s₀ t →
      HasHatEquiv (-o) α Γ t) :
    (∃ (A : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A), IsSpinPlusHomology o s P) ∧
    (∃ B : ModuleCat.{0} (ZMod 2)[X], IsCheckHomologyModTwo o s B) ∧
    (∀ (A B : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      IsSpinPlusHomology o s P → IsCheckHomologyModTwo o s B → Nonempty (A ≃+ B)) ∧
    (∃ α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold3.IsContactForm (-o) α ∧ Manifold3.IsNondegenerateReeb α ∧
        ∃ s₀, Manifold3.IsContactSpinClass (-o) α s₀) ∧
    ∀ (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (s₀ : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsContactForm (-o) α → Manifold3.IsNondegenerateReeb α →
      Manifold3.IsContactSpinClass (-o) α s₀ →
      (∃ Γ t, IsTranslate Γ s₀ t ∧ conj t = s) ∧
      ∀ (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))
        (t : Manifold.VectorFieldClass (𝓡 3) Y), IsTranslate Γ s₀ t → conj t = s →
        (∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ (-o) V) ∧
        (∃ W : ModuleCat.{0} (ZMod 2), IsHatCohomologyModTwo (-o) t W) ∧
        ∀ (V W : ModuleCat.{0} (ZMod 2)) (A B : ModuleCat.{0} (ZMod 2)[X])
          (P : ℤ → AddSubgroup A),
          IsEmbeddedContactHomologyModTwo α Γ (-o) V → IsHatCohomologyModTwo (-o) t W →
          IsSpinPlusHomology o s P → IsCheckHomologyModTwo o s B →
          Nonempty (V ≃+ A) ∧ Nonempty (V ≃+ W) ∧ Nonempty (W ≃+ B) := by
  refine ⟨GaugeAnalysis.exists_isSpinPlusHomology _ _, hB.1, hB.2,
    GaugeAnalysis.exists_nondegenerate_contactForm _, fun α s₀ hα hn hs₀ =>
      ⟨GaugeAnalysis.exists_isTranslate_conj_eq o s₀ s, fun Γ t ht hts => ?_⟩⟩
  subst hts
  have hW' := hW α s₀ hα hn hs₀ Γ t ht
  obtain ⟨B₀, hB₀⟩ := hB.1
  have ho := o.neg_neg.symm
  refine ⟨hW'.1, ?_, fun V W A B P hV hW hA hB' => ?_⟩
  · obtain ⟨W, hW, -⟩ := exists_isHatCohomologyModTwo (o := -o) (ho ▸ hU) (ho ▸ hB₀)
    exact ⟨W, hW⟩
  · obtain ⟨f⟩ := nonempty_addEquiv (o := -o) (ho ▸ hU) (ho ▸ hB) hW' hV (ho ▸ hA)
    obtain ⟨g⟩ := hW'.2 V W hV hW
    obtain ⟨k⟩ := hB.2 A B P hA hB'
    exact ⟨⟨f⟩, ⟨g⟩, ⟨(g.symm.trans f).trans k⟩⟩

end EmbeddedContact.Equivalence
