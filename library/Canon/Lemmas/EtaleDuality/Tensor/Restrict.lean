import Canon.Lemmas.EtaleDuality.EtaleRestriction
import Canon.Lemmas.EtaleDuality.Tensor.Pull

/-!
# Restrictions of étale sheaves are monoidal

The restriction of étale sheaves along an étale morphism is isomorphic to the inverse image. We show
that this is an isomorphism of monoidal functors.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleSheaf

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory
  laxMonoidalSheafPushforward oplaxMonoidalSheafPullback

variable (κ : Type u) [CommRing κ] {U X : Scheme.{u}} (j : U ⟶ X) [AlgebraicGeometry.Etale j]

instance isMonoidal_restrictPushAdj_counit : (restrictPushAdj κ j).counit.IsMonoidal :=
  let adj : j.etaleCompose ⊣ j.etaleBaseChange :=
    MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤ j inferInstance trivial
  inferInstanceAs (adj.sheafPushforwardContinuous (E := ModuleCat.{u} κ) _ _).counit.IsMonoidal

/-- The restriction of étale sheaves is their inverse image, as a monoidal functor. -/
instance isMonoidal_restrictIso_hom : (restrictIso κ j).hom.IsMonoidal :=
  Adjunction.isMonoidal_conjugateEquiv_symm (pullPushAdj κ j) (restrictPushAdj κ j) (𝟙 _)

end EtaleDuality.EtaleSheaf
