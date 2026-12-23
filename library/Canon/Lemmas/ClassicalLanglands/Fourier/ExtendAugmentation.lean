import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapAugmentation
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.ClassicalLanglands.Fourier.Transform
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The Čech resolution of a complex of modules over a sheaf of rings

For finitely many opens covering a space, the alternating Čech complex resolves every complex of
modules over a sheaf of rings, naturally: over an open inside one member of the cover the
augmentation is a homotopy equivalence on sections.

## Main results

* `ClassicalLanglands.quasiIso_of_sectionsAt`: quasi-isomorphisms may be checked on a basis.
* `ClassicalLanglands.extendAugmentation`, `ClassicalLanglands.quasiIso_extendAugmentation`:
  the resolution.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A map of complexes of modules is a quasi-isomorphism if it is one on the sections over the
opens of a basis. -/
theorem quasiIso_of_sectionsAt {B : Set (Opens X)} (hB : Opens.IsBasis B)
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (φ : K ⟶ L)
    (h : ∀ W ∈ B, QuasiIso (((sectionsAt W).mapHomologicalComplex (.up ℤ)).map φ)) :
    QuasiIso φ := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  intro m
  rw [HomologicalComplex.exactAt_iff]
  refine exact_of_locally_exact _ fun U s hs x hx ↦ ?_
  obtain ⟨W, hWB, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.1 hB hx
  let E := CochainComplex.mappingCone φ
  let F := (sectionsAt (R := R) W).mapHomologicalComplex (ComplexShape.up ℤ)
  have hac : (F.obj E).ExactAt m :=
    ((CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 (h W hWB) m).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ (sectionsAt W)).symm
  obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff _).1 ((HomologicalComplex.exactAt_iff _ m).1 hac)
    (resHom (E.X m) hWU s) ((PresheafOfModules.naturality_apply (E.sc m).g.val
      (homOfLE hWU).op s).trans ((congrArg _ hs).trans (map_zero _)))
  exact ⟨W, hWU, hxW, t, ht⟩

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → Opens X)

omit [LinearOrder ι] [Fintype ι] in
/-- The map from a complex to the value of its Čech diagram at the empty set. -/
def extendEmptyUnit (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    K ⟶ ((AlternatingCech.system (extendSystem (R := R) U)).obj K).obj ∅ where
  f m := (extendFromOpenUnit ((∅ : Finset ι).inf U) R).app (K.X m)
  comm' i j _ := ((extendFromOpenUnit ((∅ : Finset ι).inf U) R).naturality (K.d i j)).symm

/-- The augmentation of the Čech complex of a complex, natural in the complex. -/
def extendAugmentation : 𝟭 (CochainComplex (SheafOfModules.{u} R) ℤ) ⟶
    AlternatingCech.totalOn (extendSystem (R := R) U)
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) where
  app K := extendEmptyUnit U K ≫
    AlternatingCech.augmentation ((AlternatingCech.system (extendSystem (R := R) U)).obj K)
  naturality K L φ := by
    have e : φ ≫ extendEmptyUnit U L = extendEmptyUnit U K ≫
        ((AlternatingCech.system (extendSystem (R := R) U)).map φ).app ∅ :=
      HomologicalComplex.hom_ext _ _ fun m ↦
        (extendFromOpenUnit ((∅ : Finset ι).inf U) R).naturality (φ.f m)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans
      ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (extendEmptyUnit U K ≫ ·)
      (AlternatingCech.augmentation_naturality _).symm).trans (Category.assoc _ _ _).symm

variable {U}

/-- **The Čech complex resolves every complex** when the opens cover. -/
theorem quasiIso_extendAugmentation (hU : ⨆ i, U i = ⊤)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    QuasiIso ((extendAugmentation (R := R) U).app K) := by
  refine quasiIso_of_sectionsAt (B := {W | ∃ j, W ≤ U j})
    (Opens.isBasis_iff_nbhd.2 fun {W x} hx ↦ ?_) _ fun W ⟨j, hj⟩ ↦ ?_
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (show x ∈ (⊤ : Opens X) from trivial))
    exact ⟨W ⊓ U j, ⟨j, inf_le_right⟩, ⟨hx, hj⟩, inf_le_left⟩
  · let F := sectionsAt (R := R) W
    let G := (AlternatingCech.system (extendSystem (R := R) U)).obj K
    have : IsIso ((F.mapHomologicalComplex (.up ℤ)).map (extendEmptyUnit U K)) := by
      have (m : ℤ) : IsIso (((F.mapHomologicalComplex (.up ℤ)).map (extendEmptyUnit U K)).f m) :=
        (ConcreteCategory.isIso_iff_bijective _).2 (bijective_unit_empty U (K.X m) W)
      exact HomologicalComplex.Hom.isIso_of_components _
    have : ∀ s, IsIso (FinsetComplex.trans (G ⋙ F.mapHomologicalComplex (.up ℤ))
        (Finset.subset_insert j s)) := fun s ↦ by
      have (m : ℤ) : IsIso ((FinsetComplex.trans (G ⋙ F.mapHomologicalComplex (.up ℤ))
          (Finset.subset_insert j s)).f m) :=
        isIso_trans_sectionsSys U (K.X m) hj s
      exact HomologicalComplex.Hom.isIso_of_components _
    have : QuasiIso (AlternatingCech.augmentation (G ⋙ F.mapHomologicalComplex (.up ℤ))) :=
      (inferInstance : QuasiIso (AlternatingCech.contractionEquiv
        (G ⋙ F.mapHomologicalComplex (.up ℤ)) j).hom)
    have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (AlternatingCech.augmentation G)) := by
      rw [← quasiIso_iff_comp_right _
        (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).hom,
        AlternatingCech.map_augmentation_mapTotalIso]
      infer_instance
    change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map
      (extendEmptyUnit U K ≫ AlternatingCech.augmentation G))
    rw [Functor.map_comp]
    infer_instance

end ClassicalLanglands
