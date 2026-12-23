/-
The symmetric monoidal groupoid of defects for chosen tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Nets

/-!
# The symmetric monoidal groupoid of defects

For chosen tensor products of defects over those of nets, products of isomorphisms, associators,
unitors and braidings lie over those of the two nets and are determined on the factors, and the laws
hold interval by interval. The unit is the identity defect of the trivial net. The source and target
functors are strictly monoidal and respect the braiding.

## Main definitions

* `FieldTheoryResults.ConformalNets.SpatialTensor.monoidalCategory₁`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.symmetricCategory₁`: the structure.
* `FieldTheoryResults.ConformalNets.SpatialTensor.srcBraided`,
  `FieldTheoryResults.ConformalNets.SpatialTensor.tgtBraided`: the two functors to nets.
-/

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets.SpatialTensor

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

attribute [local instance 2000] normalFunCoe

variable (T : SpatialTensor) {X X' X'' Y Y' Y'' Z Z' : DefectObj}

/-- The tensor product of two defects, with the tensor products of their nets. -/
def obj₁ (X Y : DefectObj) : DefectObj :=
  ⟨T.net X.src Y.src, T.net X.tgt Y.tgt, T.defect X Y⟩

/-- The identity defect of the trivial net. -/
abbrev unit₁ : DefectObj := identityFunctor.obj FiniteNet.trivial

/-- The tensor product of two isomorphisms of defects: over those of the isomorphisms of nets it
acts by each on its factor. -/
def map₁ (f : X ⟶ X') (g : Y ⟶ Y') : T.obj₁ X Y ⟶ T.obj₁ X' Y' :=
  ⟨T.map₀ f.src g.src, T.map₀ f.tgt g.tgt,
    (show ∃ η : DefectIsoOver (T.map₀ f.src g.src) (T.map₀ f.tgt g.tgt) (T.obj₁ X Y).defect.net
        (T.obj₁ X' Y').defect.net, ∀ I, IsTensorMap ((T.product₁ X Y).iso I)
          ((T.product₁ X' Y').iso I) (f.iso.hom I) (g.iso.hom I) (η.hom I) from
      (existsUnique_defectIso_tensor _ _ (T.isTensorMap_map₀ f.src g.src)
        (T.isTensorMap_map₀ f.tgt g.tgt) f.iso g.iso).exists).choose⟩

/-- It acts on each factor. -/
theorem isTensorMap_map₁ (f : X ⟶ X') (g : Y ⟶ Y') (I : BiInterval) :
    IsTensorMap ((T.product₁ X Y).iso I) ((T.product₁ X' Y').iso I) (f.iso.hom I) (g.iso.hom I)
      ((T.map₁ f g).iso.hom I) :=
  (existsUnique_defectIso_tensor (T.product₁ X Y) (T.product₁ X' Y')
    (T.isTensorMap_map₀ f.src g.src) (T.isTensorMap_map₀ f.tgt g.tgt) f.iso
    g.iso).exists.choose_spec I

/-- The isomorphism that moves the brackets, over those of nets. -/
def associator₁ (X Y Z : DefectObj) : T.obj₁ (T.obj₁ X Y) Z ⟶ T.obj₁ X (T.obj₁ Y Z) :=
  ⟨T.associator₀ X.src Y.src Z.src, T.associator₀ X.tgt Y.tgt Z.tgt,
    (show ∃ η : DefectIsoOver (T.associator₀ X.src Y.src Z.src) (T.associator₀ X.tgt Y.tgt Z.tgt)
        (T.obj₁ (T.obj₁ X Y) Z).defect.net (T.obj₁ X (T.obj₁ Y Z)).defect.net,
        ∀ I, IsReassociationMap ((T.product₁ X Y).iso I) ((T.product₁ (T.obj₁ X Y) Z).iso I)
          ((T.product₁ Y Z).iso I) ((T.product₁ X (T.obj₁ Y Z)).iso I) (η.hom I) from
      (existsUnique_defectIso_reassociation _ _ _ _
        (T.isReassociationMap_associator₀ X.src Y.src Z.src)
        (T.isReassociationMap_associator₀ X.tgt Y.tgt Z.tgt)).exists).choose⟩

/-- It keeps the three factors. -/
theorem isReassociationMap_associator₁ (X Y Z : DefectObj) (I : BiInterval) :
    IsReassociationMap ((T.product₁ X Y).iso I) ((T.product₁ (T.obj₁ X Y) Z).iso I)
      ((T.product₁ Y Z).iso I) ((T.product₁ X (T.obj₁ Y Z)).iso I)
      ((T.associator₁ X Y Z).iso.hom I) :=
  (existsUnique_defectIso_reassociation (T.product₁ X Y) (T.product₁ (T.obj₁ X Y) Z)
    (T.product₁ Y Z) (T.product₁ X (T.obj₁ Y Z))
    (T.isReassociationMap_associator₀ X.src Y.src Z.src)
    (T.isReassociationMap_associator₀ X.tgt Y.tgt Z.tgt)).exists.choose_spec I

/-- The isomorphism that exchanges the factors, over those of nets. -/
def braiding₁ (X Y : DefectObj) : T.obj₁ X Y ⟶ T.obj₁ Y X :=
  ⟨T.braiding₀ X.src Y.src, T.braiding₀ X.tgt Y.tgt,
    (show ∃ η : DefectIsoOver (T.braiding₀ X.src Y.src) (T.braiding₀ X.tgt Y.tgt)
        (T.obj₁ X Y).defect.net (T.obj₁ Y X).defect.net,
        ∀ I, IsExchangeMap ((T.product₁ X Y).iso I) ((T.product₁ Y X).iso I) (η.hom I) from
      (existsUnique_defectIso_exchange _ _ (T.isExchangeMap_braiding₀ X.src Y.src)
        (T.isExchangeMap_braiding₀ X.tgt Y.tgt)).exists).choose⟩

/-- It exchanges them. -/
theorem isExchangeMap_braiding₁ (X Y : DefectObj) (I : BiInterval) :
    IsExchangeMap ((T.product₁ X Y).iso I) ((T.product₁ Y X).iso I) ((T.braiding₁ X Y).iso.hom I) :=
  (existsUnique_defectIso_exchange (T.product₁ X Y) (T.product₁ Y X)
    (T.isExchangeMap_braiding₀ X.src Y.src)
    (T.isExchangeMap_braiding₀ X.tgt Y.tgt)).exists.choose_spec I

/-- The isomorphism that removes the unit on the right, over those of nets. -/
def rightUnitor₁ (X : DefectObj) : T.obj₁ X unit₁ ⟶ X :=
  ⟨T.rightUnitor₀ X.src, T.rightUnitor₀ X.tgt,
    (show ∃ η : DefectIsoOver (T.rightUnitor₀ X.src) (T.rightUnitor₀ X.tgt)
        (T.obj₁ X unit₁).defect.net X.defect.net,
        ∀ I, IsRightUnitMap ((T.product₁ X unit₁).iso I) (η.hom I) from
      (existsUnique_defectIso_rightUnit (T.product₁ X unit₁) (T.isRightUnitMap_rightUnitor₀ X.src)
        (T.isRightUnitMap_rightUnitor₀ X.tgt)).exists).choose⟩

/-- It forgets the scalars. -/
theorem isRightUnitMap_rightUnitor₁ (X : DefectObj) (I : BiInterval) :
    IsRightUnitMap ((T.product₁ X unit₁).iso I) ((T.rightUnitor₁ X).iso.hom I) :=
  (existsUnique_defectIso_rightUnit (T.product₁ X unit₁) (T.isRightUnitMap_rightUnitor₀ X.src)
    (T.isRightUnitMap_rightUnitor₀ X.tgt)).exists.choose_spec I

/-- Only one morphism of defects acts on each factor as two given ones. -/
theorem eq_map₁ {f : X ⟶ X'} {g : Y ⟶ Y'} {χ : T.obj₁ X Y ⟶ T.obj₁ X' Y'}
    (hs : ∀ I, IsTensorMap ((T.product₀ X.src Y.src).iso I)
      ((T.product₀ X'.src Y'.src).iso I) (f.src.hom I) (g.src.hom I) (χ.src.hom I))
    (ht : ∀ I, IsTensorMap ((T.product₀ X.tgt Y.tgt).iso I)
      ((T.product₀ X'.tgt Y'.tgt).iso I) (f.tgt.hom I) (g.tgt.hom I) (χ.tgt.hom I))
    (hi : ∀ I, IsTensorMap ((T.product₁ X Y).iso I) ((T.product₁ X' Y').iso I) (f.iso.hom I)
      (g.iso.hom I) (χ.iso.hom I)) : χ = T.map₁ f g :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq ((T.product₀ X.src Y.src).bijective I)
        ((T.product₀ X'.src Y'.src).bijective I)
        (T.isTensorMap_map₀ f.src g.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq ((T.product₀ X.tgt Y.tgt).bijective I)
        ((T.product₀ X'.tgt Y'.tgt).bijective I)
        (T.isTensorMap_map₀ f.tgt g.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq ((T.product₁ X Y).bijective I) ((T.product₁ X' Y').bijective I)
        (T.isTensorMap_map₁ f g I))

/-- Only one morphism of defects exchanges the factors. -/
theorem eq_braiding₁ {χ : T.obj₁ X Y ⟶ T.obj₁ Y X}
    (hs : ∀ I, IsExchangeMap ((T.product₀ X.src Y.src).iso I)
      ((T.product₀ Y.src X.src).iso I) (χ.src.hom I))
    (ht : ∀ I, IsExchangeMap ((T.product₀ X.tgt Y.tgt).iso I)
      ((T.product₀ Y.tgt X.tgt).iso I) (χ.tgt.hom I))
    (hi : ∀ I, IsExchangeMap ((T.product₁ X Y).iso I) ((T.product₁ Y X).iso I)
      (χ.iso.hom I)) : χ = T.braiding₁ X Y :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq ((T.product₀ X.src Y.src).bijective I)
        ((T.product₀ Y.src X.src).bijective I) (T.isExchangeMap_braiding₀ X.src Y.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq ((T.product₀ X.tgt Y.tgt).bijective I)
        ((T.product₀ Y.tgt X.tgt).bijective I) (T.isExchangeMap_braiding₀ X.tgt Y.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq ((T.product₁ X Y).bijective I) ((T.product₁ Y X).bijective I)
        (T.isExchangeMap_braiding₁ X Y I))

/-- Only one morphism of defects moves the brackets. -/
theorem eq_associator₁ {χ : T.obj₁ (T.obj₁ X Y) Z ⟶ T.obj₁ X (T.obj₁ Y Z)}
    (hs : ∀ I, IsReassociationMap ((T.product₀ X.src Y.src).iso I)
      ((T.product₀ (T.net X.src Y.src) Z.src).iso I) ((T.product₀ Y.src Z.src).iso I)
      ((T.product₀ X.src (T.net Y.src Z.src)).iso I) (χ.src.hom I))
    (ht : ∀ I, IsReassociationMap ((T.product₀ X.tgt Y.tgt).iso I)
      ((T.product₀ (T.net X.tgt Y.tgt) Z.tgt).iso I) ((T.product₀ Y.tgt Z.tgt).iso I)
      ((T.product₀ X.tgt (T.net Y.tgt Z.tgt)).iso I) (χ.tgt.hom I))
    (hi : ∀ I, IsReassociationMap ((T.product₁ X Y).iso I)
      ((T.product₁ (T.obj₁ X Y) Z).iso I) ((T.product₁ Y Z).iso I)
      ((T.product₁ X (T.obj₁ Y Z)).iso I) (χ.iso.hom I)) : χ = T.associator₁ X Y Z :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq ((T.product₀ X.src Y.src).bijective I)
        ((T.product₀ (T.net X.src Y.src) Z.src).bijective I)
        ((T.product₀ Y.src Z.src).bijective I)
        ((T.product₀ X.src (T.net Y.src Z.src)).bijective I)
        (T.isReassociationMap_associator₀ X.src Y.src Z.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq ((T.product₀ X.tgt Y.tgt).bijective I)
        ((T.product₀ (T.net X.tgt Y.tgt) Z.tgt).bijective I)
        ((T.product₀ Y.tgt Z.tgt).bijective I)
        ((T.product₀ X.tgt (T.net Y.tgt Z.tgt)).bijective I)
        (T.isReassociationMap_associator₀ X.tgt Y.tgt Z.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq ((T.product₁ X Y).bijective I) ((T.product₁ (T.obj₁ X Y) Z).bijective I)
        ((T.product₁ Y Z).bijective I) ((T.product₁ X (T.obj₁ Y Z)).bijective I)
        (T.isReassociationMap_associator₁ X Y Z I))

/-- Only one morphism of defects forgets the scalars. -/
theorem eq_rightUnitor₁ {χ : T.obj₁ X unit₁ ⟶ X}
    (hs : ∀ I, IsRightUnitMap ((T.product₀ X.src FiniteNet.trivial).iso I) (χ.src.hom I))
    (ht : ∀ I, IsRightUnitMap ((T.product₀ X.tgt FiniteNet.trivial).iso I) (χ.tgt.hom I))
    (hi : ∀ I, IsRightUnitMap ((T.product₁ X unit₁).iso I) (χ.iso.hom I)) : χ = T.rightUnitor₁ X :=
  DefectHom.ext
    (NetIso.ext fun I z => congr_elements z
      ((hs I).hom_eq (T.isRightUnitMap_rightUnitor₀ X.src I)))
    (NetIso.ext fun I z => congr_elements z
      ((ht I).hom_eq (T.isRightUnitMap_rightUnitor₀ X.tgt I)))
    fun I z => congr_elements z
      ((hi I).hom_eq (T.isRightUnitMap_rightUnitor₁ X I))

/-- Products of identities are identities. -/
theorem map_id₁ (X Y : DefectObj) : T.map₁ (𝟙 X) (𝟙 Y) = 𝟙 (T.obj₁ X Y) :=
  DefectHom.ext (T.map_id₀ _ _) (T.map_id₀ _ _) fun I z =>
    congrArg (fun Φ : NormalStarAlgHom ((T.obj₁ X Y).defect.net.alg I).alg
        ((T.obj₁ X Y).defect.net.alg I).alg => Φ z)
      ((T.isTensorMap_map₁ (𝟙 X) (𝟙 Y) I).hom_eq ((T.product₁ X Y).bijective I)
        ((T.product₁ X Y).bijective I) (.id ((T.product₁ X Y).bijective I)))

/-- Products of composites are composites of products. -/
theorem map_comp₁ (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    T.map₁ f g ≫ T.map₁ f' g' = T.map₁ (f ≫ f') (g ≫ g') :=
  DefectHom.ext (T.map_comp₀ _ _ _ _) (T.map_comp₀ _ _ _ _) fun I z =>
    congrArg (fun Φ : NormalStarAlgHom ((T.obj₁ X Y).defect.net.alg I).alg
        ((T.obj₁ X'' Y'').defect.net.alg I).alg => Φ z)
      (((T.isTensorMap_map₁ f g I).comp (T.isTensorMap_map₁ f' g' I)).hom_eq
        ((T.product₁ X Y).bijective I) ((T.product₁ X'' Y'').bijective I)
        (T.isTensorMap_map₁ (f ≫ f') (g ≫ g') I))

/-- Moving the brackets is natural. -/
theorem associator_natural₁ (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    T.map₁ (T.map₁ f g) h ≫ T.associator₁ X' Y' Z' =
      T.associator₁ X Y Z ≫ T.map₁ f (T.map₁ g h) :=
  DefectHom.ext (T.associator_natural₀ _ _ _) (T.associator_natural₀ _ _ _)
    fun I v => congrArg (fun Φ : NormalStarAlgHom ((T.obj₁ (T.obj₁ X Y) Z).defect.net.alg I).alg
        ((T.obj₁ X' (T.obj₁ Y' Z')).defect.net.alg I).alg => Φ v)
      ((T.isReassociationMap_associator₁ X Y Z I).comp_tensorMap
        (T.isReassociationMap_associator₁ X' Y' Z' I) (T.isTensorMap_map₁ f g I)
        (T.isTensorMap_map₁ g h I) (T.isTensorMap_map₁ (T.map₁ f g) h I)
        (T.isTensorMap_map₁ f (T.map₁ g h) I))

/-- The braiding is natural. -/
theorem braiding_natural₁ (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map₁ f g ≫ T.braiding₁ X' Y' = T.braiding₁ X Y ≫ T.map₁ g f :=
  DefectHom.ext (T.braiding_natural₀ _ _) (T.braiding_natural₀ _ _) fun I v =>
    congrArg (fun Φ : NormalStarAlgHom ((T.obj₁ X Y).defect.net.alg I).alg
        ((T.obj₁ Y' X').defect.net.alg I).alg => Φ v)
      ((T.isExchangeMap_braiding₁ X Y I).comp_tensorMap (T.isExchangeMap_braiding₁ X' Y' I)
        (T.isTensorMap_map₁ f g I) (T.isTensorMap_map₁ g f I))

/-- The right unitor is natural. -/
theorem rightUnitor_natural₁ (f : X ⟶ X') :
    T.map₁ f (𝟙 unit₁) ≫ T.rightUnitor₁ X' = T.rightUnitor₁ X ≫ f :=
  DefectHom.ext (T.rightUnitor_natural₀ _) (T.rightUnitor_natural₀ _) fun I z =>
    IsRightUnitMap.natural (μ := fun x => f.iso.hom I x)
      (m := fun x => (T.map₁ f (𝟙 unit₁)).iso.hom I x) (T.isTensorMap_map₁ f (𝟙 unit₁) I).1
      (T.isRightUnitMap_rightUnitor₁ X' I) (T.isRightUnitMap_rightUnitor₁ X I) z

/-- Exchanging twice gives the identity. -/
theorem braiding_braiding₁ (X Y : DefectObj) : T.braiding₁ X Y ≫ T.braiding₁ Y X = 𝟙 (T.obj₁ X Y) :=
  DefectHom.ext (T.braiding_braiding₀ _ _) (T.braiding_braiding₀ _ _) fun I z =>
    congrArg (fun Φ : NormalStarAlgHom ((T.obj₁ X Y).defect.net.alg I).alg
        ((T.obj₁ X Y).defect.net.alg I).alg => Φ z)
      ((T.isExchangeMap_braiding₁ X Y I).comp_self ((T.product₁ X Y).bijective I)
        (T.isExchangeMap_braiding₁ Y X I))

/-- Moving the brackets satisfies the pentagon. -/
theorem pentagon₁ (W X Y Z : DefectObj) :
    T.map₁ (T.associator₁ W X Y) (𝟙 Z) ≫ T.associator₁ W (T.obj₁ X Y) Z ≫
        T.map₁ (𝟙 W) (T.associator₁ X Y Z) =
      T.associator₁ (T.obj₁ W X) Y Z ≫ T.associator₁ W X (T.obj₁ Y Z) :=
  DefectHom.ext (T.pentagon₀ _ _ _ _)
    (T.pentagon₀ _ _ _ _) fun I v => by
    have h := IsReassociationMap.pentagon ((T.product₁ W X).bijective I)
      ((T.product₁ (T.obj₁ W X) Y).bijective I)
      ((T.product₁ (T.obj₁ (T.obj₁ W X) Y) Z).bijective I)
      ((T.product₁ Y Z).bijective I) ((T.product₁ X (T.obj₁ Y Z)).bijective I)
      ((T.product₁ W (T.obj₁ X (T.obj₁ Y Z))).bijective I) ((T.product₁ X Y).bijective I)
      ((T.product₁ (T.obj₁ X Y) Z).bijective I)
      (T.isReassociationMap_associator₁ (T.obj₁ W X) Y Z I)
      (T.isReassociationMap_associator₁ W X (T.obj₁ Y Z) I)
      (T.isReassociationMap_associator₁ W X Y I)
      (T.isTensorMap_map₁ (T.associator₁ W X Y) (𝟙 Z) I)
      (T.isReassociationMap_associator₁ W (T.obj₁ X Y) Z I)
      (T.isReassociationMap_associator₁ X Y Z I)
      (T.isTensorMap_map₁ (𝟙 W) (T.associator₁ X Y Z) I)
    exact (congrArg (fun Φ : NormalStarAlgHom _ _ => Φ v) h).symm

/-- Removing a unit in the middle satisfies the triangle. -/
theorem triangle₁ (X Y : DefectObj) :
    T.associator₁ X unit₁ Y ≫ T.map₁ (𝟙 X) (T.braiding₁ unit₁ Y ≫ T.rightUnitor₁ Y) =
      T.map₁ (T.rightUnitor₁ X) (𝟙 Y) :=
  DefectHom.ext (T.triangle₀ _ _) (T.triangle₀ _ _)
    fun I v => by
    have h := IsReassociationMap.triangle
      ((T.product₁ (T.obj₁ X unit₁) Y).bijective I) ((T.product₁ unit₁ Y).bijective I)
      ((T.product₁ X Y).bijective I) (T.isReassociationMap_associator₁ X unit₁ Y I)
      (T.isRightUnitMap_rightUnitor₁ X I) (T.isTensorMap_map₁ (T.rightUnitor₁ X) (𝟙 Y) I)
      (T.isExchangeMap_braiding₁ unit₁ Y I) (T.isRightUnitMap_rightUnitor₁ Y I)
      (T.isTensorMap_map₁ (𝟙 X) (T.braiding₁ unit₁ Y ≫ T.rightUnitor₁ Y) I)
    exact (congrArg (fun Φ : NormalStarAlgHom _ _ => Φ v) h).symm

/-- The braiding satisfies the hexagon. -/
theorem hexagon₁ (X Y Z : DefectObj) :
    T.associator₁ X Y Z ≫ T.braiding₁ X (T.obj₁ Y Z) ≫ T.associator₁ Y Z X =
      T.map₁ (T.braiding₁ X Y) (𝟙 Z) ≫ T.associator₁ Y X Z ≫ T.map₁ (𝟙 Y) (T.braiding₁ X Z) :=
  DefectHom.ext (T.hexagon₀ _ _ _) (T.hexagon₀ _ _ _)
    fun I v => by
    have h := IsReassociationMap.hexagon ((T.product₁ X Y).bijective I)
      ((T.product₁ (T.obj₁ X Y) Z).bijective I) ((T.product₁ Y Z).bijective I)
      ((T.product₁ Z X).bijective I) ((T.product₁ Y (T.obj₁ Z X)).bijective I)
      ((T.product₁ X Z).bijective I) (T.isReassociationMap_associator₁ X Y Z I)
      (T.isExchangeMap_braiding₁ X (T.obj₁ Y Z) I) (T.isReassociationMap_associator₁ Y Z X I)
      (T.isExchangeMap_braiding₁ X Y I) (T.isTensorMap_map₁ (T.braiding₁ X Y) (𝟙 Z) I)
      (T.isReassociationMap_associator₁ Y X Z I) (T.isExchangeMap_braiding₁ X Z I)
      (T.isTensorMap_map₁ (𝟙 Y) (T.braiding₁ X Z) I)
    have h' := congrArg (fun Φ : NormalStarAlgHom _ _ => Φ v) h
    exact h'

/-- The left unitor is natural. -/
theorem leftUnitor_natural₁ (f : X ⟶ X') :
    T.map₁ (𝟙 unit₁) f ≫ T.braiding₁ unit₁ X' ≫ T.rightUnitor₁ X' =
      (T.braiding₁ unit₁ X ≫ T.rightUnitor₁ X) ≫ f := by
  rw [← Category.assoc, T.braiding_natural₁, Category.assoc, T.rightUnitor_natural₁, Category.assoc]

/-- The operations on defects. -/
abbrev monoidalStruct₁ : MonoidalCategoryStruct DefectObj where
  tensorObj := T.obj₁
  tensorHom := T.map₁
  whiskerLeft X _ _ g := T.map₁ (𝟙 X) g
  whiskerRight f Y := T.map₁ f (𝟙 Y)
  tensorUnit := unit₁
  associator X Y Z := asIso (T.associator₁ X Y Z)
  leftUnitor X := asIso (T.braiding₁ unit₁ X ≫ T.rightUnitor₁ X)
  rightUnitor X := asIso (T.rightUnitor₁ X)

/-- **Defects form a monoidal category** under the chosen tensor products. -/
abbrev monoidalCategory₁ : MonoidalCategory DefectObj :=
  @MonoidalCategory.ofTensorHom DefectObj _ T.monoidalStruct₁ T.map_id₁ (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) T.map_comp₁ T.associator_natural₁ T.leftUnitor_natural₁ T.rightUnitor_natural₁
    T.pentagon₁ T.triangle₁

/-- The braiding as an isomorphism, its inverse being the braiding back. -/
def braidingIso₁ (X Y : DefectObj) : T.obj₁ X Y ≅ T.obj₁ Y X where
  hom := T.braiding₁ X Y
  inv := T.braiding₁ Y X
  hom_inv_id := T.braiding_braiding₁ X Y
  inv_hom_id := T.braiding_braiding₁ Y X

/-- **The braiding makes defects a symmetric monoidal category.** -/
abbrev symmetricCategory₁ : @SymmetricCategory DefectObj _ T.monoidalCategory₁ :=
  letI := T.monoidalCategory₁
  { braiding := T.braidingIso₁
    braiding_naturality_right := fun X _ _ g => T.braiding_natural₁ (𝟙 X) g
    braiding_naturality_left := fun f Z => T.braiding_natural₁ f (𝟙 Z)
    hexagon_forward := T.hexagon₁
    hexagon_reverse := fun X Y Z => by
      have h : α_ Z X Y ≪≫ T.braidingIso₁ Z (X ⊗ Y) ≪≫ α_ X Y Z =
          whiskerRightIso (T.braidingIso₁ Z X) Y ≪≫ α_ X Z Y ≪≫
            whiskerLeftIso X (T.braidingIso₁ Z Y) := Iso.ext (T.hexagon₁ Z X Y)
      have h' := congrArg Iso.inv h
      simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
      exact h'
    symmetry := T.braiding_braiding₁ }

end FieldTheoryResults.ConformalNets.SpatialTensor
