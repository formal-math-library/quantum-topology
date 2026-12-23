import Canon.Algebra.GradedModuleProjCat

/-!
# Isomorphisms and degrees in the category of graded modules up to units

Isomorphisms of the homogeneous parts give an isomorphism of degree zero, and the degree of a
composite is the sum of the degrees.

## Main results

* `GradedModule.ProjCat.exists_iso_of_linearEquiv`: isomorphic parts, isomorphic graded modules.
* `GradedModule.ProjCat.HasDegree.comp`: degrees add.
-/

noncomputable section

open CategoryTheory DirectSum

namespace GradedModule.ProjCat

universe w u

variable {R : Type u} [CommRing R] {ι : Type} [AddCommMonoid ι] [DecidableEq ι]

/-- Degrees add under composition. -/
theorem HasDegree.comp {M N P : ProjCat.{w} R ι} {φ : M ⟶ N} {ψ : N ⟶ P} {d d' : ι}
    (hφ : HasDegree φ d) (hψ : HasDegree ψ d') : HasDegree (φ ≫ ψ) (d + d') := by
  obtain ⟨f, hf, rfl⟩ := hφ
  obtain ⟨g, hg, rfl⟩ := hψ
  have hgf : IsHomogeneous (g.1 ∘ₗ f.1) (d + d') := fun i x => by
    obtain ⟨y, hy⟩ := hf i x
    obtain ⟨z, hz⟩ := hg (i + d) y
    rw [← add_assoc]
    exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩
  exact ⟨⟨_, _, hgf⟩, hgf, rfl⟩

/-- Isomorphisms of the parts give an isomorphism of graded modules of degree zero. -/
theorem exists_iso_of_linearEquiv {M N : ι → ModuleCat.{w} R} (e : ∀ i, M i ≃ₗ[R] N i) :
    ∃ f : @CategoryTheory.Iso (ProjCat.{w} R ι) _ M N, HasDegree f.hom 0 := by
  let t : (⨁ i, M i) ≃ₗ[R] ⨁ i, N i := DFinsupp.mapRange.linearEquiv e
  have h₁ : IsHomogeneous t.toLinearMap (0 : ι) := fun i x => by
    rw [add_zero]
    exact ⟨e i x, DFinsupp.mapRange_single (hf := fun j => map_zero (e j))⟩
  have h₂ : IsHomogeneous t.symm.toLinearMap (0 : ι) := fun i x => by
    rw [add_zero]
    exact ⟨(e i).symm x, DFinsupp.mapRange_single (hf := fun j => map_zero (e j).symm)⟩
  exact ⟨⟨Quot.mk _ ⟨_, _, h₁⟩, Quot.mk _ ⟨_, _, h₂⟩,
    congrArg (Quot.mk _) (Subtype.ext t.symm_comp), congrArg (Quot.mk _) (Subtype.ext t.comp_symm)⟩,
    ⟨_, h₁, rfl⟩⟩

end GradedModule.ProjCat
