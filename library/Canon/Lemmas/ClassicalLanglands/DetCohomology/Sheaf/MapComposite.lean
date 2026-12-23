import Canon.ClassicalLanglands.DetCohomology

/-!
# Composites of actions on determinants of cohomology

Isomorphisms of modules act functorially on determinants of cohomology: the identity acts as the
identity, and a composite as the composite.  Both are read off on sections of determinant lines.

* `AlgebraicGeometry.DetCohomology.detCohomologyMap_refl`
* `AlgebraicGeometry.DetCohomology.detCohomologyMap_comp`
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {E E' E'' : (Total f S).Modules}

/-- The identity acts on sections of determinant lines as the identity. -/
theorem mapSections_refl {U : S.left.Opens} (ω : sections E U) :
    mapSections (Iso.refl E) U ω = ω :=
  rfl

/-- A composite isomorphism acts on sections of determinant lines as the composite. -/
theorem mapSections_trans (e : E ≅ E') (e' : E' ≅ E'') {U : S.left.Opens} (ω : sections E U) :
    mapSections (e ≪≫ e') U ω = mapSections e' U (mapSections e U ω) :=
  rfl

/-- The action of the identity on determinants is the identity. -/
theorem detCohomologyMap_refl (E : (Total f S).Modules) :
    detCohomologyMap (Iso.refl E) = 𝟙 (detCohomology f S E) :=
  Scheme.Modules.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun ω => mapSections_refl ω

/-- The action on determinants of a composite isomorphism is the composite. -/
theorem detCohomologyMap_comp (e : E ≅ E') (e' : E' ≅ E'') :
    detCohomologyMap (e ≪≫ e') = detCohomologyMap e ≫ detCohomologyMap e' :=
  Scheme.Modules.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun ω =>
    mapSections_trans e e' ω

end AlgebraicGeometry.DetCohomology
