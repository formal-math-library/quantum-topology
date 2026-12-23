import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EssentiallySmallStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableExtension
import Canon.DerivedGeometry.IndCoherentSheaves
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# Existence of ind-coherent sheaves and of their map to quasi-coherent sheaves

Over a field of characteristic zero, let a prestack be locally almost of finite type, with
quasi-coherent sheaves that have small mapping spaces and a small set of coherent ones up to
isomorphism.  The Ind-category of the coherent sheaves is then an Ind-completion of them, and as
they form a stable subcategory whose inclusion in the cocomplete category of all quasi-coherent
sheaves is right exact, the inclusion extends to the Ind-category preserving small colimits.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.1.

## Main results

* `DerivedGeometry.Prestack.exists_small_model_coherentSheaves`
* `DerivedGeometry.Prestack.exists_isIndCompletion_indCoherentSheaves`
* `DerivedGeometry.Prestack.exists_indCoherentSheaves_extension`
* `DerivedGeometry.Prestack.stable_cocomplete_indCoherentSheaves`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  (hf : HasSmallFillers.{u} (QCoh Z : SSet.{u + 1}))
  {ι : Type u} (g : ι → (coherentSheaves Z) _⦋0⦌)
  (hg : ∀ s ∈ coherentObjects Z, ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s))

include hf g hg

/-- Coherent sheaves form an essentially small infinity-category when there are few of them up to
isomorphism and the mapping spaces of quasi-coherent sheaves are small. -/
theorem exists_small_model_coherentSheaves :
    ∃ (J : SSet.{u + 1}) (_ : ∀ n, Small.{u} (J.obj n)) (φ : J ⟶ coherentSheaves Z),
      InfinityCat.IsEquivalence φ := by
  have := quasicategory_qcoh Z
  have : Quasicategory (coherentSheaves Z) := quasicategory_fullSubcomplex _
  refine exists_small_model (hf.fullSubcomplex _) (Set.range g) fun c => ?_
  obtain ⟨i, hi⟩ := hg c.1 ((vertex_mem_fullSubcomplex_iff _).1 c.2)
  exact ⟨g i, ⟨i, rfl⟩, vertexIso_fullSubcomplex hi⟩

/-- **Ind-coherent sheaves are an Ind-completion of the coherent ones.** -/
theorem exists_isIndCompletion_indCoherentSheaves (hZ : IsSchemeAlmostFiniteType Z) :
    ∃ j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}),
      IsIndCompletion.{u} j := by
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_coherentSheaves hf g hg
  rw [indCoherentSheaves_eq hZ]
  exact exists_isIndCompletion_indCategory_of_isEquivalence hφ

/-- **The map from ind-coherent to quasi-coherent sheaves exists**: the inclusion of the coherent
sheaves extends to their Ind-completion preserving small colimits, on a scheme almost of finite
type. -/
theorem exists_indCoherentSheaves_extension (hZ : IsSchemeAlmostFiniteType Z) :
    ∃ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
      (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
      InfinityCat.IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
        SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Z) := by
  have := quasicategory_qcoh Z
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, hc, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Z
  obtain ⟨hCoh, hincl, -⟩ := isStableCategory_isExact_coherentSheaves hZ.isAlmostFiniteType hS hdet
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_coherentSheaves hf g hg
  obtain ⟨j, hj⟩ := exists_isIndCompletion_indCoherentSheaves hf g hg hZ
  obtain ⟨Ψ, hΨ, hψ⟩ :=
    hj.exists_preservesSmallColimits_extension hφ hCoh hc hf hincl
  exact ⟨j, Ψ, hj, hΨ, hψ⟩

/-- Ind-coherent sheaves form a stable infinity-category with small colimits and small mapping
spaces, on a prestack locally almost of finite type. -/
theorem stable_cocomplete_indCoherentSheaves
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    {j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    (hj : InfinityCat.IsIndCompletion.{u} j) :
    IsStableCategory (indCoherentSheaves Z : SSet.{u + 1}) ∧
      SSet.IsCocomplete.{u} (indCoherentSheaves Z : SSet.{u + 1}) ∧
        HasSmallFillers.{u} (indCoherentSheaves Z : SSet.{u + 1}) := by
  have := quasicategory_qcoh Z
  have := quasicategory_dgAlgebra k
  have : Quasicategory (coherentSheaves Z) := quasicategory_fullSubcomplex _
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Z
  refine hj.isStableCategory_of_hasSmallFillers
    (isStableCategory_isExact_coherentSheaves hZ hS hdet).1 (hf.fullSubcomplex _) (Set.range g)
    fun c => ?_
  obtain ⟨i, hi⟩ := hg c.1 ((vertex_mem_fullSubcomplex_iff _).1 c.2)
  exact ⟨g i, ⟨i, rfl⟩, vertexIso_fullSubcomplex hi⟩

end DerivedGeometry.Prestack

end
