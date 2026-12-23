import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Quasi-isomorphisms between complexes of vector spaces

Over a field, complexes with isomorphic homology in every degree are joined by a chain map
inducing any prescribed isomorphisms in homology.

## Main results

* `Blob.exists_homologyMap_eq`: every family of maps in homology comes from a chain map.
* `Blob.exists_quasiIso_of_homology_iso`: isomorphic homologies give a quasi-isomorphism.
-/

open CategoryTheory Limits

namespace Blob

universe v u

variable {k : Type u} [Field k] {ι : Type*} {c : ComplexShape ι}
  {A B : HomologicalComplex (ModuleCat.{v} k) c}

/-- Over a field, any family of maps between the homologies is induced by a chain map. -/
theorem exists_homologyMap_eq (φ : ∀ i, A.homology i ⟶ B.homology i) :
    ∃ f : A ⟶ B, ∀ i, HomologicalComplex.homologyMap f i = φ i := by
  have hr : ∀ i, ∃ r : A.X i ⟶ A.cycles i, A.iCycles i ≫ r = 𝟙 _ := fun i => by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (A.iCycles i).hom
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance))
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
  have hs : ∀ i, ∃ s : B.homology i ⟶ B.cycles i, s ≫ B.homologyπ i = 𝟙 _ := fun i => by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (B.homologyπ i).hom LinearMap.id
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
  choose r hr using hr
  choose s hs using hs
  let f : A ⟶ B :=
    { f := fun i => r i ≫ A.homologyπ i ≫ φ i ≫ s i ≫ B.iCycles i
      comm' := fun i j _ => by
        simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
        rw [← A.toCycles_i i j, Category.assoc, reassoc_of% (hr j), ← Category.assoc,
          A.toCycles_comp_homologyπ, zero_comp] }
  refine ⟨f, fun i => (cancel_epi (A.homologyπ i)).1 ?_⟩
  have hc : HomologicalComplex.cyclesMap f i = A.homologyπ i ≫ φ i ≫ s i := by
    rw [← cancel_mono (B.iCycles i), HomologicalComplex.cyclesMap_i]
    simp [f, reassoc_of% (hr i)]
  rw [HomologicalComplex.homologyπ_naturality, hc, Category.assoc, Category.assoc, hs i,
    Category.comp_id]

/-- Over a field, complexes with isomorphic homology in every degree are quasi-isomorphic by a
single chain map. -/
theorem exists_quasiIso_of_homology_iso (φ : ∀ i, A.homology i ≅ B.homology i) :
    ∃ f : A ⟶ B, QuasiIso f := by
  obtain ⟨f, hf⟩ := exists_homologyMap_eq fun i => (φ i).hom
  refine ⟨f, ⟨fun i => ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, hf i]
  infer_instance

end Blob
