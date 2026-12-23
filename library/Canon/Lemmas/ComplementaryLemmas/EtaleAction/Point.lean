import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Cohomology
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# The étale cohomology of a point

Every covering sieve of the spectrum of a separably closed field is the largest sieve. So taking
global sections is exact and the cohomology in positive degrees vanishes.

## Main results

* `ComplementaryLemmas.EtaleAction.isZero_etaleCohomology`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ≅ S)

include s in
/-- A covering sieve of the spectrum of a separably closed field is the largest sieve. -/
theorem eq_top_of_mem {R : Sieve (Etale.mk (𝟙 S))} (hR : R ∈ S.smallEtaleTopology _) : R = ⊤ := by
  rw [← Sieve.id_mem_iff_eq_top]
  obtain ⟨W, g, hg, w, hw⟩ := (mem_smallEtaleTopology_iff R).1 hR (s.hom default)
  have hgW : g.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w g)
  obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed W.hom s.hom w (by rw [← hgW]; exact hw)
  have hs : (s.inv ≫ l) ≫ W.hom = 𝟙 S :=
    (Category.assoc _ _ _).trans ((congrArg (s.inv ≫ ·) hl).trans s.inv_hom_id)
  let t : Etale.mk (𝟙 S) ⟶ W := MorphismProperty.Over.homMk (s.inv ≫ l) hs trivial
  have h : t ≫ g = 𝟙 _ :=
    MorphismProperty.Over.Hom.ext ((congrArg ((s.inv ≫ l) ≫ ·) hgW).trans hs)
  exact h ▸ R.downward_closed hg t

include s in
/-- A surjection of sheaves on the spectrum of a separably closed field is surjective on global
sections. -/
theorem preservesEpimorphisms_sections : (sections S).PreservesEpimorphisms where
  preserves {F G} f _ := by
    have hf := (Sheaf.isLocallySurjective_iff_epi' _ f).2 inferInstance
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦ ?_
    have h := eq_top_of_mem s (Presheaf.imageSieve_mem S.smallEtaleTopology f.hom x)
    obtain ⟨y, hy⟩ : Presheaf.imageSieve f.hom x (𝟙 _) := h ▸ trivial
    exact ⟨y, hy.trans (by simp)⟩

include s in
/-- The cohomology of the spectrum of a separably closed field vanishes in positive degrees. -/
theorem isZero_etaleCohomology (r : ℕ) (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    IsZero ((S.etaleCohomology (r + 1)).obj F) := by
  have := preservesEpimorphisms_sections s
  have : (sections S).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  refine .of_iso ?_ ((InjectiveResolution.of F).isoRightDerivedObj (sections S) (r + 1))
  exact HomologicalComplex.ExactAt.isZero_homology
    (((InjectiveResolution.of F).cocomplex_exactAt_succ r).map (sections S))

end ComplementaryLemmas.EtaleAction
