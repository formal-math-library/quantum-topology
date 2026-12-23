import Canon.Lemmas.ComplementaryLemmas.Torsor.Space

/-!
# The trivial torsor

The product of a group and a functor on algebras is a torsor under the group: its points glue when
those of the group do.

## Main results

* `ComplementaryLemmas.Torsor.isTorsor_of_equiv_prod`
-/

universe u

open CategoryTheory AlgebraicGeometry.Prestack

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k] {E X : CommAlgCat.{u} k ⥤ Type u}
  {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {π : E ⟶ X} (e : ∀ R, E.obj R ≃ G.obj R × X.obj R)
  (hmap : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (p : E.obj R),
    e S (E.map φ p) = ((G.map φ).hom (e R p).1, X.map φ (e R p).2))
  (hπ : ∀ (R : CommAlgCat.{u} k) (p : E.obj R), π.app R p = (e R p).2)

include hmap hπ

/-- The product of a group and a functor, with the group acting by left multiplication, is a
torsor. -/
theorem isTorsor_of_equiv_prod [∀ R, MulAction (G.obj R) (E.obj R)]
    (hsmul : ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (p : E.obj R),
      e R (g • p) = (g * (e R p).1, (e R p).2)) : IsTorsor G π where
  map_smul φ g p := (e _).injective (by rw [hmap, hsmul, hsmul, hmap, map_mul])
  app_smul g p := by rw [hπ, hπ, hsmul]
  locallyTrivial R x := by
    refine ⟨R, 𝟙 R, ?_, (e R).symm (1, x), ?_, fun S ψ p hp ↦ ⟨(e S p).1, ?_, fun g hg ↦ ?_⟩⟩
    · exact RingHom.FaithfullyFlat.of_bijective Function.bijective_id
    · rw [hπ, Equiv.apply_symm_apply, Functor.map_id_apply]
    · rw [hπ, Category.id_comp] at hp
      refine (e S).injective ?_
      rw [hsmul, hmap, Equiv.apply_symm_apply, map_one, mul_one, ← hp]
    · rw [← hg, hsmul, hmap, Equiv.apply_symm_apply, map_one, mul_one]
  glues := glues_of_equiv_prod e hmap hπ

end ComplementaryLemmas.Torsor
