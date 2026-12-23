/-
Proof that the plus homology modulo two is the “to” monopole homology, through embedded contact
homology.
-/
import Canon.EmbeddedContact.Equivalence.Proofs.CheckEquiv
import Canon.EmbeddedContact.Equivalence.Proofs.HatEquiv
import Canon.EmbeddedContact.Equivalence.Statements
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Proofs.Nondegenerate
import Canon.Lemmas.GaugeAnalysis.Proofs.ContactClauses
import Canon.Lemmas.GaugeAnalysis.Proofs.PlusHomologyExists

/-!
# Plus homology and monopole homology modulo two

## Main result

* `EmbeddedContact.exists_addEquiv_isCheckHomologyModTwo_proved`
-/

open scoped Manifold ContDiff Polynomial
open EmbeddedContact.Equivalence GaugeAnalysis MonopoleFloer SmoothEulerStructure

noncomputable section

namespace EmbeddedContact

-- the instances on `ZMod 2` with which the statement elaborates
attribute [local instance 50] DivisionRing.toRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring

/-- **Plus homology and monopole homology modulo two**, proved.

Route: as in the source, through embedded contact homology of the opposite manifold. This is the
“from” monopole cohomology of that manifold, by Taubes (`EmbeddedContact.Equivalence.hasHatEquiv`),
and so the “to” homology of the given one, by the duality of Kronheimer and Mrowka
(`MonopoleFloer.exists_isHatCohomologyModTwo`). The plus groups of Ozsváth and Szabó exist by
`GaugeAnalysis.exists_isSpinPlusHomology`, a nondegenerate contact form exists by Lutz and Martinet
(`GaugeAnalysis.exists_nondegenerate_contactForm`), and some class belongs to the given spin-c structure
by `GaugeAnalysis.exists_isTranslate_conj_eq`. Departures: that the differential of embedded contact
homology squares to zero is not taken from Hutchings and Taubes, it comes with the comparison of its
counts with those of the monopoles
(`EmbeddedContact.Equivalence.exists_isEmbeddedContactHomologyModTwo`); that embedded contact
homology is the plus homology, too, is not taken from Colin, Ghiggini and Honda, for the theorem of
Kutluhan, Lee and Taubes compares the plus homology with the “to” homology
(`EmbeddedContact.Equivalence.hasCheckEquiv`). -/
theorem exists_addEquiv_isCheckHomologyModTwo_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    (∃ (A : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      HeegaardFloer.IsSpinPlusHomology o s P) ∧
    (∃ B : ModuleCat.{0} (ZMod 2)[X], MonopoleFloer.IsCheckHomologyModTwo o s B) ∧
    (∀ (A B : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      HeegaardFloer.IsSpinPlusHomology o s P → MonopoleFloer.IsCheckHomologyModTwo o s B →
      Nonempty (A ≃+ B)) ∧
    (∃ α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold3.IsContactForm (-o) α ∧ Manifold3.IsNondegenerateReeb α ∧
        ∃ s₀, Manifold3.IsContactSpinClass (-o) α s₀) ∧
    ∀ (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (s₀ : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsContactForm (-o) α → Manifold3.IsNondegenerateReeb α →
      Manifold3.IsContactSpinClass (-o) α s₀ →
      (∃ Γ t, SmoothEulerStructure.IsTranslate Γ s₀ t ∧ SmoothEulerStructure.conj t = s) ∧
      ∀ (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))
        (t : Manifold.VectorFieldClass (𝓡 3) Y),
        SmoothEulerStructure.IsTranslate Γ s₀ t → SmoothEulerStructure.conj t = s →
        (∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ (-o) V) ∧
        (∃ W : ModuleCat.{0} (ZMod 2), MonopoleFloer.IsHatCohomologyModTwo (-o) t W) ∧
        ∀ (V W : ModuleCat.{0} (ZMod 2)) (A B : ModuleCat.{0} (ZMod 2)[X])
          (P : ℤ → AddSubgroup A),
          IsEmbeddedContactHomologyModTwo α Γ (-o) V →
          MonopoleFloer.IsHatCohomologyModTwo (-o) t W →
          HeegaardFloer.IsSpinPlusHomology o s P → MonopoleFloer.IsCheckHomologyModTwo o s B →
          Nonempty (V ≃+ A) ∧ Nonempty (V ≃+ W) ∧ Nonempty (W ≃+ B) := by
  have hB := hasCheckEquiv o s
  refine ⟨exists_isSpinPlusHomology _ _, hB.1, hB.2, exists_nondegenerate_contactForm _,
    fun α s₀ hα hn hs₀ => ⟨exists_isTranslate_conj_eq o s₀ s, fun Γ t ht hts => ?_⟩⟩
  subst hts
  have hW' := hasHatEquiv hα hn hs₀ ht
  obtain ⟨B₀, hB₀⟩ := hB.1
  have ho := o.neg_neg.symm
  refine ⟨hW'.1, ?_, fun V W A B P hV hW hA hB' => ?_⟩
  · obtain ⟨W, hW, -⟩ := exists_isHatCohomologyModTwo (o := -o) (hasChainAction _ _) (ho ▸ hB₀)
    exact ⟨W, hW⟩
  · obtain ⟨f⟩ := nonempty_addEquiv (o := -o) (hasChainAction _ _) (ho ▸ hB) hW' hV (ho ▸ hA)
    obtain ⟨g⟩ := hW'.2 V W hV hW
    obtain ⟨k⟩ := hB.2 A B P hA hB'
    exact ⟨⟨f⟩, ⟨g⟩, ⟨(g.symm.trans f).trans k⟩⟩

end EmbeddedContact
