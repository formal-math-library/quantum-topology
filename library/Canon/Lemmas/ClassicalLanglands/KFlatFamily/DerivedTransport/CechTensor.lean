import Canon.Lemmas.Algebra.Homology.AlternatingCech.Augmentation
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackReplacement
import Canon.Lemmas.Homology.KunnethField

/-!
# Tensor products of Čech complexes of sections

On a separated scheme with a finite affine cover the Čech complex of the sections of a complex of
quasi-coherent modules is, over an affine open inside a member of the cover, homotopy equivalent to
the complex. So the tensor product of two complexes maps quasi-isomorphically to that of their Čech
complexes, without flatness.

## Main results

* `MainEquivalence.DerivedTransport.exists_homotopyEquiv_toCechSections`
* `MainEquivalence.DerivedTransport.quasiIso_tensor_toCechSections`
-/

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite HomologicalComplex
  AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AffineSystem

noncomputable section

namespace MainEquivalence.DerivedTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [X.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι]
  {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i))

/-- Over an affine open inside a member of the cover the map of a complex to the Čech complex of its
sections is a homotopy equivalence. -/
theorem exists_homotopyEquiv_toCechSections (K : (X.hasQuasicoherentTerms).FullSubcategory)
    {W : X.Opens} (hW : IsAffineOpen W) {j : ι} (hj : W ≤ U j) :
    ∃ e : HomotopyEquiv (sectionsComplex K.obj W) (sectionsComplex ((cechSections hU).obj K) W),
      e.hom = ((openModuleSections W).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((toCechSections hU).app K) := by
  let F := openModuleSections W
  let G := (augmentedDiagram hU).obj K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)
  have (s : Finset ι) : IsIso (FinsetComplex.trans G (Finset.subset_insert j s)) := by
    have hne : (insert j s).Nonempty := Finset.insert_nonempty j s
    have key : ∀ (a b : WithBot {s : Finset ι // s.Nonempty}) (h : a ≤ b), a = index ι s →
        b = some ⟨insert j s, hne⟩ →
        IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (augmentedMap hU K h)) := by
      rintro a _ h ha rfl
      have (n : ℤ) : IsIso (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (augmentedMap hU K h)).f n) := by
        change IsIso (F.map ((augmentedMap hU K h).f n))
        refine (ConcreteCategory.isIso_iff_bijective _).2
          (bijective_augmentedMap_app hU K h hW (fun x hx ↦ ?_) n)
        by_cases hs : s.Nonempty
        · by_cases hxs : x ∈ s.inf U
          · left
            change x ∈ (insert j s).inf U
            rw [Finset.inf_insert]
            exact ⟨hj hx, hxs⟩
          · exact Or.inr ⟨⟨s, hs⟩, ha.trans (index_of_nonempty hs), hxs⟩
        · left
          change x ∈ (insert j s).inf U
          rw [Finset.not_nonempty_iff_eq_empty.1 hs]
          simpa using hj hx
      exact HomologicalComplex.Hom.isIso_of_components _
    exact key _ _ (monotone_index (Finset.subset_insert j s)) rfl (index_of_nonempty hne)
  let m := AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    ((augmentedDiagram hU).obj K)
  refine ⟨(AlternatingCech.contractionEquiv G j).trans (HomotopyEquiv.ofIso m.symm), ?_⟩
  change AlternatingCech.augmentation G ≫ m.inv = _
  rw [Iso.comp_inv_eq]
  exact (map_augmentation (ι := ι) F ((augmentedDiagram hU).obj K)).symm

/-- For a cover, the tensor product of the maps of two complexes to the Čech complexes of their
sections is a quasi-isomorphism, whatever the complexes. -/
theorem quasiIso_tensor_toCechSections (hcov : ⨆ i, U i = ⊤)
    (K L : (X.hasQuasicoherentTerms).FullSubcategory) :
    QuasiIso (tensorComplexMap ((toCechSections hU).app K) ((toCechSections hU).app L)) := by
  have hK := hasQuasicoherentTerms_cechSections hU K
  have hL := hasQuasicoherentTerms_cechSections hU L
  refine quasiIso_of_moduleSections_of_cover U hcov _
    (isQuasicoherent_tensorComplex K.property L.property)
    (isQuasicoherent_tensorComplex hK hL) fun W hW ⟨j, hj⟩ ↦ ?_
  have := isIso_tensorComparison hW K.property L.property
  have := isIso_tensorComparison hW hK hL
  obtain ⟨a, ha⟩ := exists_homotopyEquiv_toCechSections hU K hW hj
  obtain ⟨b, hb⟩ := exists_homotopyEquiv_toCechSections hU L hW hj
  have h : QuasiIso (HomologicalComplex.tensorHom a.hom b.hom) :=
    (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2
      (CochainComplex.isIso_homologyMap_tensorHom a b n)
  rw [ha, hb] at h
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (asIso (tensorComparison W K.obj L.obj))
    (asIso (tensorComparison W _ _)) (tensorComparison_naturality W _ _).symm)).1 h

end MainEquivalence.DerivedTransport
