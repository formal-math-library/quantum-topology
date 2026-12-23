import Canon.Lemmas.Algebra.Homology.KInjectiveQuasiIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualInputs
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualSource
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualTarget
import Canon.Lemmas.ClassicalLanglands.SixOperations.DisjointSupportLift

/-!
# The comparison of the two duality resolutions along a closed immersion

Along a closed immersion `g : X ⟶ Y` an identification of `D_{Y←X} ⊗ (D_X ⊗ ω⁻¹)` with
`D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)` gives a quasi-isomorphism `D_{Y←X} ⊗ I_X ⟶ Hom(D_{Y←X}, g⁻¹I_Y)`: on
each of the finitely many parts of fixed dimensions both have this one sheaf as cohomology, in
degree minus the dimension of `X`.

## Main results

* `ClassicalLanglands.exists_quasiIso_transferDualityResolution`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- **`D_{Y←X} ⊗ I_X` is quasi-isomorphic to `Hom(D_{Y←X}, g⁻¹I_Y)`.** -/
theorem exists_quasiIso_transferDualityResolution
    (e : (transferSecondTensor g).obj (dualityTarget X) ≅
      (transferFirstTensor g).obj (dualityTarget Y)) :
    ∃ b : transferDualityResolution g ⟶ embeddingDualityResolution g, QuasiIso b := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback g.left.base)))
  have hJ := isKInjective_embeddingDualityResolution_of_isClosedImmersion g
  have hq := quasiIso_transferSecondTensor_dualityResolutionι g
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
  have hcpt : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : ℕ × ℕ => (dimensionPairLocus g p : Set X.left))
    (fun p => (dimensionPairLocus g p).isOpen) fun x _ => by
      obtain ⟨p, hp⟩ := Opens.mem_iSup.1 ((iSup_dimensionPairLocus g).ge
        (show x ∈ (⊤ : X.left.Opens) from trivial))
      exact Set.mem_iUnion.2 ⟨p, hp⟩
  have hcov : ⨆ p : t, dimensionPairLocus g p.1 = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨p, hp⟩, hx⟩
  obtain ⟨b₀, hb₀⟩ := exists_quasiIso_of_disjoint_support
    (K := ((transferSecondTensor g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (dualityComplex X)) (J := embeddingDualityResolution g)
    (fun p : t => dimensionPairLocus g p.1)
    (fun p q hpq => pairwise_disjoint_dimensionPairLocus g fun h => hpq (Subtype.ext h)) hcov
    (fun p => -(p.1.1 : ℤ))
    (fun i j => (transferSecondTensor g).map_zero ((dualityComplex X).X i)
      ((dualityComplex X).X j))
    (fun p _ hj => isZero_sectionsSupportedIn_transferSecondTerm g p.1 hj)
    (fun p _ hj => isZero_sectionsSupportedIn_homology_embeddingDualityResolution g p.1 hj)
    fun p => ⟨(nonempty_transferSecondTerm_iso g p.1).some ≪≫
      (sectionsSupportedInFunctor (dimensionPairLocus g p.1)).mapIso e ≪≫
      (nonempty_transferFirstTerm_iso g p.1).some.symm ≪≫
      (nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution g p.1).some⟩
  exact @CochainComplex.exists_quasiIso_of_isKInjective _ _ _ _ _ _ _ hJ _ hq b₀ hb₀

end ClassicalLanglands

end
