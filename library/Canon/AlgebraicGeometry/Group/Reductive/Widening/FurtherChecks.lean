import Canon.AlgebraicGeometry.Group.Reductive


universe u

open CategoryTheory

namespace AlgebraicGroup

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

theorem map_mem_centerOf (N : ∀ R : CommAlgCat.{u} k, Subgroup (G.obj R))
    (hN : ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S), ∀ g ∈ N R, (G.map f).hom g ∈ N S)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G.obj R) :
    g ∈ centerOf G N R → (G.map f).hom g ∈ centerOf G N S := by
  intro hg
  refine ⟨hN R S f g hg.1, fun T f' h hh => ?_⟩
  have hc := hg.2 T (f ≫ f') h hh
  rwa [Functor.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at hc

end AlgebraicGroup
