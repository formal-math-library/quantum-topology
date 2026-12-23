import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Étale sheafification at geometric points

An étale covering of the spectrum of an algebraically closed field has a section, so a presheaf and
its étale sheafification agree at geometric points.

## Main results

* `ComplementaryLemmas.Picard.bijective_toSheafify_app`.
-/

universe w u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComplementaryLemmas.Picard

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)

/-- An étale covering sieve of a geometric point contains the identity. -/
theorem id_mem_of_mem_etaleTopology {S : Sieve (Over.mk x)}
    (hS : S ∈ Scheme.etaleTopology.over X (Over.mk x)) : S (𝟙 _) := by
  rw [GrothendieckTopology.mem_over_iff] at hS
  obtain ⟨Y, f, hf, y, hy⟩ := (Scheme.geometricFiber Ω).jointly_surjective _ hS (𝟙 (Spec (.of Ω)))
  have := (Sieve.overEquiv (Over.mk x) S).downward_closed hf y
  rw [show y ≫ f = 𝟙 (Spec (.of Ω)) from hy] at this
  rw [← (Sieve.overEquiv (Over.mk x)).symm_apply_apply S]
  exact this

/-- **A presheaf and its étale sheafification agree at geometric points.** -/
theorem bijective_toSheafify_app (P : (Over X)ᵒᵖ ⥤ Type w)
    [HasSheafify (Scheme.etaleTopology.over X) (Type w)]
    [(Scheme.etaleTopology.over X).WEqualsLocallyBijective (Type w)] :
    Function.Bijective ((toSheafify (Scheme.etaleTopology.over X) P).app (op (Over.mk x))) := by
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · have hab := Presheaf.equalizerSieve_mem (Scheme.etaleTopology.over X) (toSheafify _ P) a b h
    exact (Presheaf.equalizerSieve_eq_top_iff (F := P) (X := op (Over.mk x)) a b).1
      (Sieve.id_mem_iff_eq_top.1 (id_mem_of_mem_etaleTopology x hab))
  · obtain ⟨a, ha⟩ := id_mem_of_mem_etaleTopology x
      (Presheaf.imageSieve_mem (Scheme.etaleTopology.over X) (toSheafify _ P) b)
    have h : (sheafify (Scheme.etaleTopology.over X) P).map (𝟙 (Over.mk x)).op = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    exact ⟨a, ha.trans (ConcreteCategory.congr_hom h b)⟩

end ComplementaryLemmas.Picard
