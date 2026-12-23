/-
The unbundled structure of a symmetric monoidal bicategory of companions.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Lemmas.Bicategory.Companions.Symmetric

/-!
# The unbundled structure of a symmetric monoidal bicategory of companions

The structure 1-morphisms of `Canon.Bridge.symMonData` of the symmetric monoidal bicategory of
companions are marked, and its structure cells are canonical.

## Main definitions

* `Canon.Bridge.companionsData`: the data on the bicategory itself.
-/

universe t s w v u

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable {B : Type u} [Bicategory.{w, v} B] {K : TensorCompanions.{t, s} B}
  (M : SymMonCompanions K)

/-- The unbundled data of the symmetric monoidal bicategory of companions. -/
@[reducible]
def companionsData : SymmetricMonoidalBicategoryData B :=
  symMonData M.toSymMonBicat

namespace CompanionsData

open SymmetricMonoidalBicategoryData

/-- A component of the inverse of the right unitor is marked. -/
instance markedRInvApp (a : B) : K.toCompanions.Marked (M.tensorUnit.rInvApp a) :=
  ⟨M.right.inv.app a, Iso.refl _⟩

/-- A tensor product of marked 1-morphisms is marked. -/
instance markedTensorHom {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') [K.toCompanions.Marked f]
    [K.toCompanions.Marked g] :
    K.toCompanions.Marked (@tensorHom B _ (companionsData M) a a' b b' f g) :=
  markedTensor K f g

/-- The associator is marked. -/
instance markedAssociator (a b c : B) :
    K.toCompanions.Marked (@associator B _ (companionsData M) a b c).hom :=
  ⟨M.assoc.hom.app ((a, b), c), Iso.refl _⟩

/-- The inverse associator is marked. -/
instance markedAssociatorInv (a b c : B) :
    K.toCompanions.Marked (@associator B _ (companionsData M) a b c).inv :=
  ⟨M.assoc.inv.app ((a, b), c), Iso.refl _⟩

/-- The left unitor is marked. -/
instance markedLeftUnitor (a : B) :
    K.toCompanions.Marked (@leftUnitor B _ (companionsData M) a).hom :=
  ⟨M.left.hom.app a, Iso.refl _⟩

/-- The right unitor is marked. -/
instance markedRightUnitor (a : B) :
    K.toCompanions.Marked (@rightUnitor B _ (companionsData M) a).hom :=
  ⟨M.right.inv.app a, Iso.refl _⟩

/-- The braiding is marked. -/
instance markedBraiding (a b : B) :
    K.toCompanions.Marked (@braiding B _ (companionsData M) a b) :=
  ⟨M.braid.hom.app (a, b), Iso.refl _⟩

/-- A tensor product of canonical 2-morphisms is canonical. -/
instance isCanonical_tensorHom₂ {a a' b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    [K.toCompanions.Marked f] [K.toCompanions.Marked f'] [K.toCompanions.Marked g]
    [K.toCompanions.Marked g'] (η : f ⟶ f') (θ : g ⟶ g') [K.toCompanions.IsCanonical η]
    [K.toCompanions.IsCanonical θ] :
    K.toCompanions.IsCanonical (@tensorHom₂ B _ (companionsData M) a a' b b' f f' g g' η θ) :=
  isCanonical_map₂ K η θ

/-- A tensor product of canonical isomorphisms is canonical. -/
instance isCanonical_tensorIso {a a' b b' : B} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    [K.toCompanions.Marked f] [K.toCompanions.Marked f'] [K.toCompanions.Marked g]
    [K.toCompanions.Marked g'] (e : f ≅ f') (e' : g ≅ g') [K.toCompanions.IsCanonical e.hom]
    [K.toCompanions.IsCanonical e'.hom] :
    K.toCompanions.IsCanonical
      (@tensorIso B _ (companionsData M) a a' b b' f f' g g' e e').hom :=
  isCanonical_map₂Iso K e e'

/-- The comparison of a tensor product of identities is canonical. -/
instance isCanonical_tensorId (a b : B) :
    K.toCompanions.IsCanonical (@tensorId B _ (companionsData M) a b).hom :=
  isCanonical_mapId K a b

/-- The tensorator is canonical. -/
instance isCanonical_tensorComp {a a' a'' b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ a'') (g' : b' ⟶ b'') [K.toCompanions.Marked f] [K.toCompanions.Marked g]
    [K.toCompanions.Marked f'] [K.toCompanions.Marked g'] :
    K.toCompanions.IsCanonical
      (@tensorComp B _ (companionsData M) a a' a'' b b' b'' f g f' g').hom :=
  isCanonical_tensorator K f f' g g'

/-- The associator at marked 1-morphisms is canonical. -/
instance isCanonical_associatorNat {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    [K.toCompanions.Marked f] [K.toCompanions.Marked g] [K.toCompanions.Marked h] :
    K.toCompanions.IsCanonical
      (@associatorNat B _ (companionsData M) a a' b b' c c' f g h).hom :=
  M.toMonoidalCompanions.isCanonical_assocNat f g h

/-- The braiding at marked 1-morphisms is canonical. -/
instance isCanonical_braidingNat {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b')
    [K.toCompanions.Marked f] [K.toCompanions.Marked g] :
    K.toCompanions.IsCanonical (@braidingNat B _ (companionsData M) a a' b b' f g).hom :=
  M.isCanonical_bNat f g

/-- The unit of the associator is canonical. -/
instance isCanonical_associatorUnit (a b c : B) :
    K.toCompanions.IsCanonical (@associator B _ (companionsData M) a b c).unit.hom :=
  Companions.isCanonical_inv K.toCompanions
    (K.toCompanions.cancelIso (M.assoc.hom_inv_app ((a, b), c)))

/-- The counit of the associator is canonical. -/
instance isCanonical_associatorCounit (a b c : B) :
    K.toCompanions.IsCanonical (@associator B _ (companionsData M) a b c).counit.hom :=
  Companions.isCanonical_cancelIso (M.assoc.inv_hom_app ((a, b), c))

/-- The pentagonator is canonical. -/
instance isCanonical_pentagonatorCell (a b c d : B) :
    K.toCompanions.IsCanonical (@pentagonator B _ (companionsData M) a b c d).hom :=
  M.toMonoidalCompanions.isCanonical_pentagonIso a b c d

/-- The counit of the right unitor is canonical. -/
instance isCanonical_rightCounit (a : B) :
    K.toCompanions.IsCanonical (M.tensorUnit.rCounitIso a).hom :=
  Companions.isCanonical_cancelIso (M.right.inv_hom_app a)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The middle unit cell is canonical. -/
instance isCanonical_middleUnit (a b : B) :
    K.toCompanions.IsCanonical (@middleUnit B _ (companionsData M) a b).hom := by
  change K.toCompanions.IsCanonical
    (whiskerLeftIso (K.tensor.map (M.tensorUnit.rInvApp a ×ₘ 𝟙 b)) (M.twoUnitors.middleApp a b) ≪≫
      tensorator K.tensor (M.tensorUnit.rInvApp a) (M.tensorUnit.rApp a) (𝟙 b) (𝟙 b) ≪≫
      M.tensorAssociator.tensorHomIso (M.tensorUnit.rCounitIso a) (λ_ (𝟙 b)) ≪≫
      M.tensorAssociator.tensorIdIso a b).hom
  infer_instance

/-- The first hexagonator is canonical. -/
instance isCanonical_hexagonatorForward (a b c : B) :
    K.toCompanions.IsCanonical (@hexagonatorForward B _ (companionsData M) a b c).hom :=
  M.isCanonical_hexRIso a b c

/-- The second hexagonator is canonical. -/
instance isCanonical_hexagonatorReverse (a b c : B) :
    K.toCompanions.IsCanonical (@hexagonatorReverse B _ (companionsData M) a b c).hom :=
  M.isCanonical_hexSIso a b c

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The syllepsis is canonical. -/
instance isCanonical_syllepsisCell (a b : B) :
    K.toCompanions.IsCanonical (@syllepsis B _ (companionsData M) a b).hom := by
  change K.toCompanions.IsCanonical ((M.syllepsis).fullTwistIso a b).symm.hom
  dsimp only [Syllepsis.fullTwistIso]
  infer_instance

end CompanionsData

end Canon.Bridge
