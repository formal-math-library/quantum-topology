/-
The symmetric monoidal groupoid of finite conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet
import Canon.FieldTheoryResults.ConformalNets.Tensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal groupoid of finite conformal nets

Finite conformal nets have finite tensor products. One is chosen for each pair; products of
isomorphisms, associators, unitors and exchanges are the isomorphisms determined on the factors,
and the laws hold interval by interval. The left unitor is the exchange followed by the right one.

## Main definitions

* `FieldTheoryResults.ConformalNets.FiniteNet.monoidalCategory`,
  `FieldTheoryResults.ConformalNets.FiniteNet.symmetricCategory`: the structure.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets.FiniteNet

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {a a' a'' b b' b'' c c' : FiniteNet}

/-- A chosen tensor product of two finite nets. -/
def tensor (a b : FiniteNet) : FiniteNet := (exists_finiteNet_tensor a b).choose

/-- Its identification with the spatial tensor product. -/
def tensorProduct (a b : FiniteNet) : Net.TensorProduct a.net b.net (tensor a b).net :=
  (exists_finiteNet_tensor a b).choose_spec.some

/-- The tensor product of two isomorphisms. -/
def tensorMap (f : a ⟶ a') (g : b ⟶ b') : tensor a b ⟶ tensor a' b' :=
  (existsUnique_netIso_tensor (tensorProduct a b) (tensorProduct a' b') f g).exists.choose

/-- It acts on each factor. -/
theorem isTensorMap_tensorMap (f : a ⟶ a') (g : b ⟶ b') (I : Interval) :
    IsTensorMap ((tensorProduct a b).iso I) ((tensorProduct a' b').iso I) (NetIso.hom f I)
      (NetIso.hom g I) (NetIso.hom (tensorMap f g) I) :=
  (existsUnique_netIso_tensor (tensorProduct a b) (tensorProduct a' b') f g).exists.choose_spec I

/-- The isomorphism that moves the brackets. -/
def reassociation (a b c : FiniteNet) : tensor (tensor a b) c ⟶ tensor a (tensor b c) :=
  (existsUnique_netIso_reassociation (tensorProduct a b) (tensorProduct (tensor a b) c)
    (tensorProduct b c) (tensorProduct a (tensor b c))).exists.choose

/-- It keeps the three factors. -/
theorem isReassociationMap_reassociation (a b c : FiniteNet) (I : Interval) :
    IsReassociationMap ((tensorProduct a b).iso I) ((tensorProduct (tensor a b) c).iso I)
      ((tensorProduct b c).iso I) ((tensorProduct a (tensor b c)).iso I)
      (NetIso.hom (reassociation a b c) I) :=
  (existsUnique_netIso_reassociation (tensorProduct a b) (tensorProduct (tensor a b) c)
    (tensorProduct b c) (tensorProduct a (tensor b c))).exists.choose_spec I

/-- The exchange of the factors. -/
def exchange (a b : FiniteNet) : tensor a b ⟶ tensor b a :=
  (existsUnique_netIso_exchange (tensorProduct a b) (tensorProduct b a)).exists.choose

/-- It exchanges them. -/
theorem isExchangeMap_exchange (a b : FiniteNet) (I : Interval) :
    IsExchangeMap ((tensorProduct a b).iso I) ((tensorProduct b a).iso I)
      (NetIso.hom (exchange a b) I) :=
  (existsUnique_netIso_exchange (tensorProduct a b) (tensorProduct b a)).exists.choose_spec I

/-- The removal of the trivial net on the right. -/
def removal (a : FiniteNet) : tensor a trivial ⟶ a :=
  (existsUnique_netIso_rightUnit (tensorProduct a trivial)).exists.choose

/-- It forgets the scalars. -/
theorem isRightUnitMap_removal (a : FiniteNet) (I : Interval) :
    IsRightUnitMap ((tensorProduct a trivial).iso I) (NetIso.hom (removal a) I) :=
  (existsUnique_netIso_rightUnit (tensorProduct a trivial)).exists.choose_spec I

/-- Products of identities are identities. -/
theorem tensorMap_id (a b : FiniteNet) : tensorMap (𝟙 a) (𝟙 b) = 𝟙 (tensor a b) :=
  NetIso.ext fun I z => congrArg (fun Φ : NormalStarAlgHom ((tensor a b).net.alg I).alg
      ((tensor a b).net.alg I).alg => Φ z)
    ((isTensorMap_tensorMap (𝟙 a) (𝟙 b) I).hom_eq ((tensorProduct a b).bijective I)
      ((tensorProduct a b).bijective I) (.id ((tensorProduct a b).bijective I)))

/-- Products of composites are composites of products. -/
theorem tensorMap_comp (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') :=
  NetIso.ext fun I z => congrArg (fun Φ : NormalStarAlgHom ((tensor a b).net.alg I).alg
      ((tensor a'' b'').net.alg I).alg => Φ z)
    (((isTensorMap_tensorMap f g I).comp (isTensorMap_tensorMap f' g' I)).hom_eq
      ((tensorProduct a b).bijective I) ((tensorProduct a'' b'').bijective I)
      (isTensorMap_tensorMap (f ≫ f') (g ≫ g') I))

/-- Moving the brackets is natural. -/
theorem reassociation_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    tensorMap (tensorMap f g) h ≫ reassociation a' b' c' =
      reassociation a b c ≫ tensorMap f (tensorMap g h) :=
  NetIso.ext fun I z => (isReassociationMap_reassociation a' b' c' I).natural
    ((tensorProduct a b).bijective I) ((tensorProduct _ c).bijective I)
    ((tensorProduct b c).bijective I) ((tensorProduct a' _).bijective I)
    (IsOrientedHom.of_hom (M := (tensor (tensor a b) c).net.alg I)
      (N := (tensor (tensor a' b') c').net.alg I) (NetIso.hom (tensorMap (tensorMap f g) h) I))
    (IsOrientedHom.of_hom (M := (tensor a (tensor b c)).net.alg I)
      (N := (tensor a' (tensor b' c')).net.alg I) (NetIso.hom (tensorMap f (tensorMap g h)) I))
    (isTensorMap_tensorMap f g I).on_factors (isTensorMap_tensorMap g h I).on_factors
    (isTensorMap_tensorMap (tensorMap f g) h I).on_factors
    (isTensorMap_tensorMap f (tensorMap g h) I).on_factors
    (isReassociationMap_reassociation a b c I) z

/-- The exchange is natural. -/
theorem exchange_natural (f : a ⟶ a') (g : b ⟶ b') :
    tensorMap f g ≫ exchange a' b' = exchange a b ≫ tensorMap g f :=
  NetIso.ext fun I z => IsExchangeMap.natural ((tensorProduct a b).bijective I)
    ((tensorProduct b' a').bijective I)
    (IsOrientedHom.of_hom (M := (tensor a b).net.alg I) (N := (tensor a' b').net.alg I)
      (NetIso.hom (tensorMap f g) I))
    (IsOrientedHom.of_hom (M := (tensor b a).net.alg I) (N := (tensor b' a').net.alg I)
      (NetIso.hom (tensorMap g f) I))
    (isTensorMap_tensorMap f g I).on_factors (isTensorMap_tensorMap g f I).on_factors
    (isExchangeMap_exchange a' b' I) (isExchangeMap_exchange a b I) z

/-- The removal of the trivial net is natural. -/
theorem removal_natural (f : a ⟶ a') :
    tensorMap f (𝟙 trivial) ≫ removal a' = removal a ≫ f :=
  NetIso.ext fun I z => IsRightUnitMap.natural
    (isTensorMap_tensorMap f (𝟙 trivial) I).1 (isRightUnitMap_removal a' I)
    (isRightUnitMap_removal a I) z

/-- Exchanging twice gives the identity. -/
theorem exchange_exchange (a b : FiniteNet) : exchange a b ≫ exchange b a = 𝟙 (tensor a b) :=
  NetIso.ext fun I z => congrArg (fun Φ : NormalStarAlgHom ((tensor a b).net.alg I).alg
      ((tensor a b).net.alg I).alg => Φ z)
    ((isExchangeMap_exchange a b I).comp_self ((tensorProduct a b).bijective I)
      (isExchangeMap_exchange b a I))

/-- Moving the brackets satisfies the pentagon. -/
theorem pentagon_reassociation (w x y z : FiniteNet) :
    tensorMap (reassociation w x y) (𝟙 z) ≫ reassociation w (tensor x y) z ≫
        tensorMap (𝟙 w) (reassociation x y z) =
      reassociation (tensor w x) y z ≫ reassociation w x (tensor y z) :=
  NetIso.ext fun I v => by
    have h := IsReassociationMap.pentagon ((tensorProduct w x).bijective I)
      ((tensorProduct (tensor w x) y).bijective I)
      ((tensorProduct (tensor (tensor w x) y) z).bijective I)
      ((tensorProduct y z).bijective I) ((tensorProduct x (tensor y z)).bijective I)
      ((tensorProduct w (tensor x (tensor y z))).bijective I) ((tensorProduct x y).bijective I)
      ((tensorProduct (tensor x y) z).bijective I)
      (isReassociationMap_reassociation (tensor w x) y z I)
      (isReassociationMap_reassociation w x (tensor y z) I)
      (isReassociationMap_reassociation w x y I)
      (isTensorMap_tensorMap (reassociation w x y) (𝟙 z) I)
      (isReassociationMap_reassociation w (tensor x y) z I)
      (isReassociationMap_reassociation x y z I)
      (isTensorMap_tensorMap (𝟙 w) (reassociation x y z) I)
    exact (congrArg (fun Φ => Φ v) h).symm

/-- Removing a trivial middle factor satisfies the triangle. -/
theorem triangle_reassociation (x y : FiniteNet) :
    reassociation x trivial y ≫ tensorMap (𝟙 x) (exchange trivial y ≫ removal y) =
      tensorMap (removal x) (𝟙 y) :=
  NetIso.ext fun I v => by
    have h := IsReassociationMap.triangle
      ((tensorProduct (tensor x trivial) y).bijective I) ((tensorProduct trivial y).bijective I)
      ((tensorProduct x y).bijective I) (isReassociationMap_reassociation x trivial y I)
      (isRightUnitMap_removal x I) (isTensorMap_tensorMap (removal x) (𝟙 y) I)
      (isExchangeMap_exchange trivial y I) (isRightUnitMap_removal y I)
      (isTensorMap_tensorMap (𝟙 x) (exchange trivial y ≫ removal y) I)
    exact (congrArg (fun Φ => Φ v) h).symm

/-- The exchange satisfies the hexagon. -/
theorem hexagon_exchange (x y z : FiniteNet) :
    reassociation x y z ≫ exchange x (tensor y z) ≫ reassociation y z x =
      tensorMap (exchange x y) (𝟙 z) ≫ reassociation y x z ≫ tensorMap (𝟙 y) (exchange x z) :=
  NetIso.ext fun I v => by
    have h := IsReassociationMap.hexagon ((tensorProduct x y).bijective I)
      ((tensorProduct (tensor x y) z).bijective I) ((tensorProduct y z).bijective I)
      ((tensorProduct z x).bijective I) ((tensorProduct y (tensor z x)).bijective I)
      ((tensorProduct x z).bijective I) (isReassociationMap_reassociation x y z I)
      (isExchangeMap_exchange x (tensor y z) I) (isReassociationMap_reassociation y z x I)
      (isExchangeMap_exchange x y I) (isTensorMap_tensorMap (exchange x y) (𝟙 z) I)
      (isReassociationMap_reassociation y x z I) (isExchangeMap_exchange x z I)
      (isTensorMap_tensorMap (𝟙 y) (exchange x z) I)
    exact congrArg (fun Φ => Φ v) h

/-- The left unitor is natural. -/
theorem leftRemoval_natural (f : a ⟶ a') :
    tensorMap (𝟙 trivial) f ≫ exchange trivial a' ≫ removal a' =
      (exchange trivial a ≫ removal a) ≫ f := by
  rw [← Category.assoc, exchange_natural, Category.assoc, removal_natural, Category.assoc]

/-- The operations on finite nets. -/
abbrev monoidalStruct : MonoidalCategoryStruct FiniteNet where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft a _ _ g := tensorMap (𝟙 a) g
  whiskerRight f b := tensorMap f (𝟙 b)
  tensorUnit := trivial
  associator a b c := asIso (reassociation a b c)
  leftUnitor a := asIso (exchange trivial a ≫ removal a)
  rightUnitor a := asIso (removal a)

/-- **Finite conformal nets form a monoidal category** under the spatial tensor product. -/
abbrev monoidalCategory : MonoidalCategory FiniteNet :=
  @MonoidalCategory.ofTensorHom FiniteNet _ monoidalStruct tensorMap_id (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) tensorMap_comp reassociation_natural leftRemoval_natural removal_natural
    pentagon_reassociation triangle_reassociation

attribute [local instance] monoidalCategory

/-- The exchange as an isomorphism, its inverse being the exchange back. -/
def exchangeIso (a b : FiniteNet) : a ⊗ b ≅ b ⊗ a where
  hom := exchange a b
  inv := exchange b a
  hom_inv_id := exchange_exchange a b
  inv_hom_id := exchange_exchange b a

/-- **The exchange makes finite nets a symmetric monoidal category.** -/
abbrev symmetricCategory : SymmetricCategory FiniteNet where
  braiding := exchangeIso
  braiding_naturality_right x _ _ g := exchange_natural (𝟙 x) g
  braiding_naturality_left f z := exchange_natural f (𝟙 z)
  hexagon_forward := hexagon_exchange
  hexagon_reverse x y z := by
    have h : α_ z x y ≪≫ exchangeIso z (x ⊗ y) ≪≫ α_ x y z =
        whiskerRightIso (exchangeIso z x) y ≪≫ α_ x z y ≪≫
          whiskerLeftIso x (exchangeIso z y) := Iso.ext (hexagon_exchange z x y)
    have h' := congrArg Iso.inv h
    simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
    exact h'
  symmetry := exchange_exchange

end FieldTheoryResults.ConformalNets.FiniteNet
