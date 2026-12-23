import Canon.Lemmas.CategoryTheory.Sites.PullbackMonoidal
import Canon.Lemmas.EtaleDuality.SheafBaseChange
import Canon.Lemmas.EtaleDuality.Stalk
import Canon.Lemmas.EtaleDuality.Tensor.Basic

/-!
# Inverse images of étale sheaves are monoidal

The étale sheaves of `κ`-modules on a scheme form a symmetric monoidal category. We show that the
inverse image along any morphism of schemes is a braided monoidal functor, and that the isomorphism
between the inverse images along the two sides of a commutative square is monoidal.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open MonoidalCategory Functor OplaxMonoidal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory
  laxMonoidalSheafPushforward oplaxMonoidalSheafPullback

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}} (f : Y ⟶ X)

namespace EtaleSheaf

instance (F G : EtaleSheaf κ X) : IsIso (δ (f.etaleBaseChange.sheafPullback (ModuleCat.{u} κ)
    X.smallEtaleTopology Y.smallEtaleTopology) F G) :=
  isIso_of_isIso_stalk κ _ fun y ↦
    have := initiallySmall_elements_fiber f y
    isIso_sheafFiber_map_δ (pointSmallEtale y) (coverPreserving_etaleBaseChange f) F G

instance : IsIso (η (f.etaleBaseChange.sheafPullback (ModuleCat.{u} κ) X.smallEtaleTopology
    Y.smallEtaleTopology)) :=
  isIso_of_isIso_stalk κ _ fun y ↦
    have := initiallySmall_elements_fiber f y
    isIso_sheafFiber_map_η (pointSmallEtale y) (coverPreserving_etaleBaseChange f)

/-- The inverse image of étale sheaves is a braided monoidal functor. -/
instance braidedPull : (pull κ f).Braided :=
  braidedSheafPullback f.etaleBaseChange X.smallEtaleTopology Y.smallEtaleTopology (ModuleCat.{u} κ)

instance isMonoidal_pullPushAdj : (pullPushAdj κ f).IsMonoidal :=
  isMonoidal_sheafAdjunctionContinuous

instance isMonoidal_pushComp_hom {Z : Scheme.{u}} {g : Z ⟶ Y} {gf : Z ⟶ X} (w : g ≫ f = gf) :
    (pushComp (κ := κ) w).hom.IsMonoidal :=
  inferInstanceAs
    (sheafPushforwardContinuousComp' (etaleBaseChangeComp g f gf w) _ _ _ _).hom.IsMonoidal

section Square

variable {X' Y' : Scheme.{u}} {f : Y ⟶ X} {g' : Y' ⟶ Y} {f' : Y' ⟶ X'} {g : X' ⟶ X}
  (w : g' ≫ f = f' ≫ g)

instance isMonoidal_pushSquareIso_hom : (pushSquareIso (κ := κ) w).hom.IsMonoidal :=
  inferInstanceAs ((pushComp w).hom ≫ (pushComp rfl).inv).IsMonoidal

/-- The inverse images of sheaves along the two sides of a commutative square. -/
def pullSquareIso : pull κ g ⋙ pull κ f' ≅ pull κ f ⋙ pull κ g' :=
  (conjugateIsoEquiv ((pullPushAdj κ f).comp (pullPushAdj κ g'))
    ((pullPushAdj κ g).comp (pullPushAdj κ f'))).symm (pushSquareIso w)

instance isMonoidal_pullSquareIso_hom : (pullSquareIso κ w).hom.IsMonoidal :=
  Adjunction.isMonoidal_conjugateEquiv_symm ((pullPushAdj κ f).comp (pullPushAdj κ g'))
    ((pullPushAdj κ g).comp (pullPushAdj κ f')) (pushSquareIso w).hom

end Square

end EtaleSheaf

end EtaleDuality
