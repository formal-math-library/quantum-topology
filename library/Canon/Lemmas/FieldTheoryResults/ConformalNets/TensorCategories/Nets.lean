/-
The symmetric monoidal groupoid of finite conformal nets for chosen tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCoherence
import Canon.FieldTheoryResults.ConformalNets.TensorProducts
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal groupoid of finite conformal nets

For chosen tensor products of finite nets, products of isomorphisms, associators, unitors and
braidings are the isomorphisms determined on the factors, and the laws hold interval by interval.
The unit is the trivial net; the left unitor is the braiding followed by the right one.

## Main definitions

* `FieldTheoryResults.ConformalNets.SpatialTensor.monoidalCategory₀`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.symmetricCategory₀`: the structure.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets.SpatialTensor

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open FiniteNet (trivial)

variable (T : SpatialTensor) {a a' a'' b b' b'' c c' : FiniteNet}

/-- The tensor product of two isomorphisms, which acts by each on its factor. -/
def map₀ (f : a ⟶ a') (g : b ⟶ b') : T.net a b ⟶ T.net a' b' :=
  (show ∃ γ : NetIso (T.net a b).net (T.net a' b').net, ∀ I,
      IsTensorMap ((T.product₀ a b).iso I) ((T.product₀ a' b').iso I) (NetIso.hom f I)
        (NetIso.hom g I) (γ.hom I) from (existsUnique_netIso_tensor _ _ f g).exists).choose

/-- It acts on each factor. -/
theorem isTensorMap_map₀ (f : a ⟶ a') (g : b ⟶ b') (I : Interval) :
    IsTensorMap ((T.product₀ a b).iso I) ((T.product₀ a' b').iso I) (NetIso.hom f I)
      (NetIso.hom g I) (NetIso.hom (T.map₀ f g) I) :=
  (existsUnique_netIso_tensor (T.product₀ a b) (T.product₀ a' b') f g).exists.choose_spec I

/-- The isomorphism that moves the brackets, keeping the three factors. -/
def associator₀ (a b c : FiniteNet) : T.net (T.net a b) c ⟶ T.net a (T.net b c) :=
  (show ∃ γ : NetIso (T.net (T.net a b) c).net (T.net a (T.net b c)).net, ∀ I,
      IsReassociationMap ((T.product₀ a b).iso I) ((T.product₀ (T.net a b) c).iso I)
        ((T.product₀ b c).iso I) ((T.product₀ a (T.net b c)).iso I) (γ.hom I) from
    (existsUnique_netIso_reassociation _ _ _ _).exists).choose

/-- It keeps the three factors. -/
theorem isReassociationMap_associator₀ (a b c : FiniteNet) (I : Interval) :
    IsReassociationMap ((T.product₀ a b).iso I) ((T.product₀ (T.net a b) c).iso I)
      ((T.product₀ b c).iso I) ((T.product₀ a (T.net b c)).iso I)
      (NetIso.hom (T.associator₀ a b c) I) :=
  (existsUnique_netIso_reassociation (T.product₀ a b) (T.product₀ (T.net a b) c)
    (T.product₀ b c) (T.product₀ a (T.net b c))).exists.choose_spec I

/-- The isomorphism that exchanges the factors. -/
def braiding₀ (a b : FiniteNet) : T.net a b ⟶ T.net b a :=
  (show ∃ γ : NetIso (T.net a b).net (T.net b a).net, ∀ I,
      IsExchangeMap ((T.product₀ a b).iso I) ((T.product₀ b a).iso I) (γ.hom I) from
    (existsUnique_netIso_exchange _ _).exists).choose

/-- It exchanges them. -/
theorem isExchangeMap_braiding₀ (a b : FiniteNet) (I : Interval) :
    IsExchangeMap ((T.product₀ a b).iso I) ((T.product₀ b a).iso I)
      (NetIso.hom (T.braiding₀ a b) I) :=
  (existsUnique_netIso_exchange (T.product₀ a b) (T.product₀ b a)).exists.choose_spec I

/-- The isomorphism that removes the trivial net on the right. -/
def rightUnitor₀ (a : FiniteNet) : T.net a trivial ⟶ a :=
  (show ∃ γ : NetIso (T.net a trivial).net a.net, ∀ I,
      IsRightUnitMap ((T.product₀ a trivial).iso I) (γ.hom I) from
    (existsUnique_netIso_rightUnit _).exists).choose

/-- It forgets the scalars. -/
theorem isRightUnitMap_rightUnitor₀ (a : FiniteNet) (I : Interval) :
    IsRightUnitMap ((T.product₀ a trivial).iso I) (NetIso.hom (T.rightUnitor₀ a) I) :=
  (existsUnique_netIso_rightUnit (T.product₀ a trivial)).exists.choose_spec I

/-- Products of identities are identities. -/
theorem map_id₀ (a b : FiniteNet) : T.map₀ (𝟙 a) (𝟙 b) = 𝟙 (T.net a b) :=
  NetIso.ext fun I z => congrArg (fun Φ : NormalStarAlgHom ((T.net a b).net.alg I).alg
      ((T.net a b).net.alg I).alg => Φ z)
    ((T.isTensorMap_map₀ (𝟙 a) (𝟙 b) I).hom_eq ((T.product₀ a b).bijective I)
      ((T.product₀ a b).bijective I) (.id ((T.product₀ a b).bijective I)))

/-- Products of composites are composites of products. -/
theorem map_comp₀ (f : a ⟶ a') (g : b ⟶ b') (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    T.map₀ f g ≫ T.map₀ f' g' = T.map₀ (f ≫ f') (g ≫ g') :=
  NetIso.ext fun I z => congrArg (fun Φ : NormalStarAlgHom ((T.net a b).net.alg I).alg
      ((T.net a'' b'').net.alg I).alg => Φ z)
    (((T.isTensorMap_map₀ f g I).comp (T.isTensorMap_map₀ f' g' I)).hom_eq
      ((T.product₀ a b).bijective I) ((T.product₀ a'' b'').bijective I)
      (T.isTensorMap_map₀ (f ≫ f') (g ≫ g') I))

/-- Moving the brackets is natural. -/
theorem associator_natural₀ (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    T.map₀ (T.map₀ f g) h ≫ T.associator₀ a' b' c' =
      T.associator₀ a b c ≫ T.map₀ f (T.map₀ g h) :=
  NetIso.ext fun I z => (T.isReassociationMap_associator₀ a' b' c' I).natural
    ((T.product₀ a b).bijective I) ((T.product₀ _ c).bijective I)
    ((T.product₀ b c).bijective I) ((T.product₀ a' _).bijective I)
    (IsOrientedHom.of_hom (M := (T.net (T.net a b) c).net.alg I)
      (N := (T.net (T.net a' b') c').net.alg I) (NetIso.hom (T.map₀ (T.map₀ f g) h) I))
    (IsOrientedHom.of_hom (M := (T.net a (T.net b c)).net.alg I)
      (N := (T.net a' (T.net b' c')).net.alg I) (NetIso.hom (T.map₀ f (T.map₀ g h)) I))
    (T.isTensorMap_map₀ f g I).on_factors (T.isTensorMap_map₀ g h I).on_factors
    (T.isTensorMap_map₀ (T.map₀ f g) h I).on_factors
    (T.isTensorMap_map₀ f (T.map₀ g h) I).on_factors
    (T.isReassociationMap_associator₀ a b c I) z

/-- The braiding is natural. -/
theorem braiding_natural₀ (f : a ⟶ a') (g : b ⟶ b') :
    T.map₀ f g ≫ T.braiding₀ a' b' = T.braiding₀ a b ≫ T.map₀ g f :=
  NetIso.ext fun I z => IsExchangeMap.natural ((T.product₀ a b).bijective I)
    ((T.product₀ b' a').bijective I)
    (IsOrientedHom.of_hom (M := (T.net a b).net.alg I) (N := (T.net a' b').net.alg I)
      (NetIso.hom (T.map₀ f g) I))
    (IsOrientedHom.of_hom (M := (T.net b a).net.alg I) (N := (T.net b' a').net.alg I)
      (NetIso.hom (T.map₀ g f) I))
    (T.isTensorMap_map₀ f g I).on_factors (T.isTensorMap_map₀ g f I).on_factors
    (T.isExchangeMap_braiding₀ a' b' I) (T.isExchangeMap_braiding₀ a b I) z

/-- The right unitor is natural. -/
theorem rightUnitor_natural₀ (f : a ⟶ a') :
    T.map₀ f (𝟙 trivial) ≫ T.rightUnitor₀ a' = T.rightUnitor₀ a ≫ f :=
  NetIso.ext fun I z => IsRightUnitMap.natural (T.isTensorMap_map₀ f (𝟙 trivial) I).1
    (T.isRightUnitMap_rightUnitor₀ a' I) (T.isRightUnitMap_rightUnitor₀ a I) z

/-- Exchanging twice gives the identity. -/
theorem braiding_braiding₀ (a b : FiniteNet) : T.braiding₀ a b ≫ T.braiding₀ b a = 𝟙 (T.net a b) :=
  NetIso.ext fun I z => congrArg (fun Φ : NormalStarAlgHom ((T.net a b).net.alg I).alg
      ((T.net a b).net.alg I).alg => Φ z)
    ((T.isExchangeMap_braiding₀ a b I).comp_self ((T.product₀ a b).bijective I)
      (T.isExchangeMap_braiding₀ b a I))

/-- Moving the brackets satisfies the pentagon. -/
theorem pentagon₀ (w x y z : FiniteNet) :
    T.map₀ (T.associator₀ w x y) (𝟙 z) ≫ T.associator₀ w (T.net x y) z ≫
        T.map₀ (𝟙 w) (T.associator₀ x y z) =
      T.associator₀ (T.net w x) y z ≫ T.associator₀ w x (T.net y z) :=
  NetIso.ext fun I v => by
    have h := IsReassociationMap.pentagon ((T.product₀ w x).bijective I)
      ((T.product₀ (T.net w x) y).bijective I)
      ((T.product₀ (T.net (T.net w x) y) z).bijective I)
      ((T.product₀ y z).bijective I) ((T.product₀ x (T.net y z)).bijective I)
      ((T.product₀ w (T.net x (T.net y z))).bijective I) ((T.product₀ x y).bijective I)
      ((T.product₀ (T.net x y) z).bijective I)
      (T.isReassociationMap_associator₀ (T.net w x) y z I)
      (T.isReassociationMap_associator₀ w x (T.net y z) I)
      (T.isReassociationMap_associator₀ w x y I)
      (T.isTensorMap_map₀ (T.associator₀ w x y) (𝟙 z) I)
      (T.isReassociationMap_associator₀ w (T.net x y) z I)
      (T.isReassociationMap_associator₀ x y z I)
      (T.isTensorMap_map₀ (𝟙 w) (T.associator₀ x y z) I)
    exact (congrArg (fun Φ => Φ v) h).symm

/-- A trivial middle factor satisfies the triangle. -/
theorem triangle₀ (x y : FiniteNet) :
    T.associator₀ x trivial y ≫ T.map₀ (𝟙 x) (T.braiding₀ trivial y ≫ T.rightUnitor₀ y) =
      T.map₀ (T.rightUnitor₀ x) (𝟙 y) :=
  NetIso.ext fun I v => by
    have h := IsReassociationMap.triangle
      ((T.product₀ (T.net x trivial) y).bijective I) ((T.product₀ trivial y).bijective I)
      ((T.product₀ x y).bijective I) (T.isReassociationMap_associator₀ x trivial y I)
      (T.isRightUnitMap_rightUnitor₀ x I) (T.isTensorMap_map₀ (T.rightUnitor₀ x) (𝟙 y) I)
      (T.isExchangeMap_braiding₀ trivial y I) (T.isRightUnitMap_rightUnitor₀ y I)
      (T.isTensorMap_map₀ (𝟙 x) (T.braiding₀ trivial y ≫ T.rightUnitor₀ y) I)
    exact (congrArg (fun Φ => Φ v) h).symm

/-- The braiding satisfies the hexagon. -/
theorem hexagon₀ (x y z : FiniteNet) :
    T.associator₀ x y z ≫ T.braiding₀ x (T.net y z) ≫ T.associator₀ y z x =
      T.map₀ (T.braiding₀ x y) (𝟙 z) ≫ T.associator₀ y x z ≫ T.map₀ (𝟙 y) (T.braiding₀ x z) :=
  NetIso.ext fun I v => by
    have h := IsReassociationMap.hexagon ((T.product₀ x y).bijective I)
      ((T.product₀ (T.net x y) z).bijective I) ((T.product₀ y z).bijective I)
      ((T.product₀ z x).bijective I) ((T.product₀ y (T.net z x)).bijective I)
      ((T.product₀ x z).bijective I) (T.isReassociationMap_associator₀ x y z I)
      (T.isExchangeMap_braiding₀ x (T.net y z) I) (T.isReassociationMap_associator₀ y z x I)
      (T.isExchangeMap_braiding₀ x y I) (T.isTensorMap_map₀ (T.braiding₀ x y) (𝟙 z) I)
      (T.isReassociationMap_associator₀ y x z I) (T.isExchangeMap_braiding₀ x z I)
      (T.isTensorMap_map₀ (𝟙 y) (T.braiding₀ x z) I)
    exact congrArg (fun Φ => Φ v) h

/-- The left unitor is natural. -/
theorem leftUnitor_natural₀ (f : a ⟶ a') :
    T.map₀ (𝟙 trivial) f ≫ T.braiding₀ trivial a' ≫ T.rightUnitor₀ a' =
      (T.braiding₀ trivial a ≫ T.rightUnitor₀ a) ≫ f := by
  rw [← Category.assoc, T.braiding_natural₀, Category.assoc, T.rightUnitor_natural₀, Category.assoc]

/-- The operations on finite nets. -/
abbrev monoidalStruct₀ : MonoidalCategoryStruct FiniteNet where
  tensorObj := T.net
  tensorHom := T.map₀
  whiskerLeft a _ _ g := T.map₀ (𝟙 a) g
  whiskerRight f b := T.map₀ f (𝟙 b)
  tensorUnit := trivial
  associator a b c := asIso (T.associator₀ a b c)
  leftUnitor a := asIso (T.braiding₀ trivial a ≫ T.rightUnitor₀ a)
  rightUnitor a := asIso (T.rightUnitor₀ a)

/-- **Finite conformal nets form a monoidal category** under the chosen tensor products. -/
abbrev monoidalCategory₀ : MonoidalCategory FiniteNet :=
  @MonoidalCategory.ofTensorHom FiniteNet _ T.monoidalStruct₀ T.map_id₀ (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) T.map_comp₀ T.associator_natural₀ T.leftUnitor_natural₀ T.rightUnitor_natural₀
    T.pentagon₀ T.triangle₀

/-- The braiding as an isomorphism, its inverse being the braiding back. -/
def braidingIso₀ (a b : FiniteNet) : T.net a b ≅ T.net b a where
  hom := T.braiding₀ a b
  inv := T.braiding₀ b a
  hom_inv_id := T.braiding_braiding₀ a b
  inv_hom_id := T.braiding_braiding₀ b a

/-- **The braiding makes finite nets a symmetric monoidal category.** -/
abbrev symmetricCategory₀ : @SymmetricCategory FiniteNet _ T.monoidalCategory₀ :=
  letI := T.monoidalCategory₀
  { braiding := T.braidingIso₀
    braiding_naturality_right := fun x _ _ g => T.braiding_natural₀ (𝟙 x) g
    braiding_naturality_left := fun f z => T.braiding_natural₀ f (𝟙 z)
    hexagon_forward := T.hexagon₀
    hexagon_reverse := fun x y z => by
      have h : α_ z x y ≪≫ T.braidingIso₀ z (x ⊗ y) ≪≫ α_ x y z =
          whiskerRightIso (T.braidingIso₀ z x) y ≪≫ α_ x z y ≪≫
            whiskerLeftIso x (T.braidingIso₀ z y) := Iso.ext (T.hexagon₀ z x y)
      have h' := congrArg Iso.inv h
      simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
      exact h'
    symmetry := T.braiding_braiding₀ }

end FieldTheoryResults.ConformalNets.SpatialTensor
