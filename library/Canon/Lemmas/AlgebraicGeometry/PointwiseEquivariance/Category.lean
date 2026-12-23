import Canon.RepresentationTheory.Springer.Exotic.Grading.SheafEquivariance

/-!
# The category of equivariant quasi-coherent sheaves

The quasi-coherent sheaves with an equivariant structure on a scheme with the action of a group
scheme, and the maps that commute with these structures.

## Main definitions

* `ComplementaryLemmas.EquivariantQcSheaf G X`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

variable {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]

/-- A quasi-coherent sheaf on `X` with a `G`-equivariant structure. -/
structure EquivariantQcSheaf where
  /-- The sheaf. -/
  sheaf : X.left.Modules
  quasicoherent : sheaf.IsQuasicoherent
  /-- The equivariant structure. -/
  equivariance : SheafEquivariance G X sheaf

namespace EquivariantQcSheaf

variable {G X}

instance (E : EquivariantQcSheaf G X) : E.sheaf.IsQuasicoherent :=
  E.quasicoherent

/-- A map of equivariant sheaves: it commutes with the equivariant structures. -/
@[ext]
structure Hom (E F : EquivariantQcSheaf G X) where
  /-- The map of sheaves. -/
  hom : E.sheaf ⟶ F.sheaf
  comm : E.equivariance.iso.hom ≫ (Scheme.Modules.pullback (snd G X).left).map hom =
    (Scheme.Modules.pullback (γ[G, X] : G ⊗ X ⟶ X).left).map hom ≫ F.equivariance.iso.hom

instance : Category (EquivariantQcSheaf G X) where
  Hom := Hom
  id E := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, f.comm, Category.assoc, g.comm,
      Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end EquivariantQcSheaf

end ComplementaryLemmas
