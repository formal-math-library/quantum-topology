/-
Reduced closures and products with a point over an algebra.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Density

/-!
# Reduced closures stay dense after a base change

A closed subfunctor of a product that contains `(x, y)` for all rational points `y` of a set, for a
point `x` over any algebra, contains `(x, b)` for every point `b` of the reduced closure of the set.

## Main results

* `AlgebraicGeometry.mem_prod_of_mem_pointsClosure`: the density after a base change.
-/

noncomputable section

universe u w

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type w} {G : CommAlgCat.{u} k ⥤ Type w}

/-- A closed subfunctor `W` of `F × G` that contains `(x, y)` for the rational points `y` of `t`
contains `(x, b)` for all `b` in the reduced closure of `t`. -/
theorem mem_prod_of_mem_pointsClosure {W : Subfunctor (FunctorToTypes.prod F G)}
    (hW : IsClosedSubfunctor W) {T : CommAlgCat.{u} k} (x : F.obj T)
    {t : Set (G.obj (CommAlgCat.of k k))}
    (ht : ∀ y ∈ t, ((x, G.map (CommAlgCat.ofHom (Algebra.ofId k T)) y) :
      (FunctorToTypes.prod F G).obj T) ∈ W.obj T)
    {b : G.obj T} (hb : b ∈ (pointsClosure G t).obj T) :
    ((x, b) : (FunctorToTypes.prod F G).obj T) ∈ W.obj T := by
  -- exchange the factors and let `B` be the subfunctor that `x` generates
  obtain ⟨W', hW', hW''⟩ := hW.exists_comap (F := FunctorToTypes.prod G F)
    (fun R p => (p.2, p.1)) (fun φ p => rfl)
  obtain ⟨D, hD, hD'⟩ := exists_isClosedSubfunctor_forall hW'
    { obj := fun S => {a : F.obj S | ∃ φ : T ⟶ S, F.map φ x = a}
      map := fun {S S'} ψ a ⟨φ, hφ⟩ => ⟨φ ≫ ψ, by rw [← hφ, Functor.map_comp_apply]⟩ }
  have htD : t ⊆ D.obj (CommAlgCat.of k k) := fun y hy => by
    refine (hD' _ y).2 fun S ψ _ ⟨φ, hφ⟩ => ?_
    subst hφ
    rw [hW'']
    show ((F.map φ x, G.map ψ y) : (FunctorToTypes.prod F G).obj S) ∈ W.obj S
    rw [show ψ = CommAlgCat.ofHom (Algebra.ofId k T) ≫ φ from
      CommAlgCat.hom_ext (Subsingleton.elim _ _), Functor.map_comp_apply]
    exact W.map φ (ht y hy)
  have := (hD' T b).1 (pointsClosure_le hD htD _ hb) T (𝟙 T) x ⟨𝟙 T, by simp⟩
  rw [hW''] at this
  change ((x, G.map (𝟙 T) b) : (FunctorToTypes.prod F G).obj T) ∈ W.obj T at this
  rwa [Functor.map_id_apply] at this

end AlgebraicGeometry
