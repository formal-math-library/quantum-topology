/-
The symmetric monoidal groupoid of defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalNets
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorDefectAxioms
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable

/-!
# The symmetric monoidal groupoid of defects

Defects between finite nets have tensor products that are defects on separable spaces, over the
chosen tensor products of their nets, and the laws hold interval by interval. The source and
target functors are strictly monoidal and respect the braiding.

## Main definitions

* `FieldTheoryResults.ConformalNets.DefectObj.monoidalCategory`,
  `FieldTheoryResults.ConformalNets.DefectObj.symmetricCategory`: the structure.
* `FieldTheoryResults.ConformalNets.DefectObj.srcBraided`, `FieldTheoryResults.ConformalNets.DefectObj.tgtBraided`:
  the two functors to nets.
-/

open CategoryTheory MonoidalCategory TopologicalSpace VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

attribute [local instance 2000] normalFunCoe

/-- Two defects have a tensor product that is a defect between chosen tensor products of their
nets. -/
theorem exists_defect_tensor (X Y : DefectObj) :
    ∃ F : Defect (X.src.tensor Y.src) (X.tgt.tensor Y.tgt),
      Nonempty (BicolouredNet.TensorProduct (X.src.tensorProduct Y.src)
        (X.tgt.tensorProduct Y.tgt) X.defect.net Y.defect.net F.net) := by
  obtain ⟨F, hF, ⟨φ⟩⟩ := BicolouredNet.exists_tensorProduct_alg (X.src.tensorProduct Y.src)
    (X.tgt.tensorProduct Y.tgt) X.defect.net Y.defect.net
  have hs : ∀ I, SeparableSpace (F.alg I).space := fun I => by
    have := X.defect.separable I
    have := Y.defect.separable I
    rw [hF]
    exact HilbertTensor.separableSpace
  exact ⟨⟨F, φ.isDefect X.defect.isDefect Y.defect.isDefect X.defect.separable Y.defect.separable,
    hs⟩, ⟨φ⟩⟩

namespace DefectObj

variable {X X' X'' Y Y' Y'' Z Z' : DefectObj}

/-- The chosen tensor product of two defects. -/
def tensor (X Y : DefectObj) : DefectObj :=
  ⟨X.src.tensor Y.src, X.tgt.tensor Y.tgt, (exists_defect_tensor X Y).choose⟩

/-- Its identification with the spatial tensor product. -/
def tensorProduct (X Y : DefectObj) :
    BicolouredNet.TensorProduct (X.src.tensorProduct Y.src) (X.tgt.tensorProduct Y.tgt)
      X.defect.net Y.defect.net (tensor X Y).defect.net :=
  (exists_defect_tensor X Y).choose_spec.some

/-- The unit: the identity defect of the trivial net. -/
def unit : DefectObj := ⟨FiniteNet.trivial, FiniteNet.trivial, Defect.identity FiniteNet.trivial⟩

/-- The tensor product of two isomorphisms of defects, with its defining property. -/
theorem exists_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ η : DefectIsoOver (FiniteNet.tensorMap f.src g.src) (FiniteNet.tensorMap f.tgt g.tgt)
        (tensor X Y).defect.net (tensor X' Y').defect.net,
      ∀ I, IsTensorMap ((tensorProduct X Y).iso I) ((tensorProduct X' Y').iso I) (f.iso.hom I)
        (g.iso.hom I) (η.hom I) :=
  (existsUnique_defectIso_tensor (tensorProduct X Y) (tensorProduct X' Y')
    (FiniteNet.isTensorMap_tensorMap f.src g.src) (FiniteNet.isTensorMap_tensorMap f.tgt g.tgt)
    f.iso g.iso).exists

/-- The tensor product of two isomorphisms of defects. -/
def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  ⟨FiniteNet.tensorMap f.src g.src, FiniteNet.tensorMap f.tgt g.tgt,
    (exists_tensorMap f g).choose⟩

/-- It acts on each factor. -/
theorem isTensorMap_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') (I : BiInterval) :
    IsTensorMap ((tensorProduct X Y).iso I) ((tensorProduct X' Y').iso I) (f.iso.hom I)
      (g.iso.hom I) ((tensorMap f g).iso.hom I) :=
  (exists_tensorMap f g).choose_spec I

/-- Moving the brackets of three defects. -/
theorem exists_reassociation (X Y Z : DefectObj) :
    ∃ η : DefectIsoOver (FiniteNet.reassociation X.src Y.src Z.src)
        (FiniteNet.reassociation X.tgt Y.tgt Z.tgt) (tensor (tensor X Y) Z).defect.net
        (tensor X (tensor Y Z)).defect.net,
      ∀ I, IsReassociationMap ((tensorProduct X Y).iso I) ((tensorProduct (tensor X Y) Z).iso I)
        ((tensorProduct Y Z).iso I) ((tensorProduct X (tensor Y Z)).iso I) (η.hom I) :=
  (existsUnique_defectIso_reassociation (tensorProduct X Y) (tensorProduct (tensor X Y) Z)
    (tensorProduct Y Z) (tensorProduct X (tensor Y Z))
    (FiniteNet.isReassociationMap_reassociation X.src Y.src Z.src)
    (FiniteNet.isReassociationMap_reassociation X.tgt Y.tgt Z.tgt)).exists

/-- The isomorphism that moves the brackets. -/
def reassociation (X Y Z : DefectObj) : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) :=
  ⟨FiniteNet.reassociation X.src Y.src Z.src, FiniteNet.reassociation X.tgt Y.tgt Z.tgt,
    (exists_reassociation X Y Z).choose⟩

/-- It keeps the three factors. -/
theorem isReassociationMap_reassociation (X Y Z : DefectObj) (I : BiInterval) :
    IsReassociationMap ((tensorProduct X Y).iso I) ((tensorProduct (tensor X Y) Z).iso I)
      ((tensorProduct Y Z).iso I) ((tensorProduct X (tensor Y Z)).iso I)
      ((reassociation X Y Z).iso.hom I) :=
  (exists_reassociation X Y Z).choose_spec I

/-- Exchanging two defects. -/
theorem exists_exchange (X Y : DefectObj) :
    ∃ η : DefectIsoOver (FiniteNet.exchange X.src Y.src) (FiniteNet.exchange X.tgt Y.tgt)
        (tensor X Y).defect.net (tensor Y X).defect.net,
      ∀ I, IsExchangeMap ((tensorProduct X Y).iso I) ((tensorProduct Y X).iso I) (η.hom I) :=
  (existsUnique_defectIso_exchange (tensorProduct X Y) (tensorProduct Y X)
    (FiniteNet.isExchangeMap_exchange X.src Y.src)
    (FiniteNet.isExchangeMap_exchange X.tgt Y.tgt)).exists

/-- The exchange of the factors. -/
def exchange (X Y : DefectObj) : tensor X Y ⟶ tensor Y X :=
  ⟨FiniteNet.exchange X.src Y.src, FiniteNet.exchange X.tgt Y.tgt, (exists_exchange X Y).choose⟩

/-- It exchanges them. -/
theorem isExchangeMap_exchange (X Y : DefectObj) (I : BiInterval) :
    IsExchangeMap ((tensorProduct X Y).iso I) ((tensorProduct Y X).iso I)
      ((exchange X Y).iso.hom I) :=
  (exists_exchange X Y).choose_spec I

/-- Removing the unit on the right. -/
theorem exists_removal (X : DefectObj) :
    ∃ η : DefectIsoOver (FiniteNet.removal X.src) (FiniteNet.removal X.tgt)
        (tensor X unit).defect.net X.defect.net,
      ∀ I, IsRightUnitMap ((tensorProduct X unit).iso I) (η.hom I) :=
  (existsUnique_defectIso_rightUnit (tensorProduct X unit)
    (FiniteNet.isRightUnitMap_removal X.src) (FiniteNet.isRightUnitMap_removal X.tgt)).exists

/-- The removal of the unit on the right. -/
def removal (X : DefectObj) : tensor X unit ⟶ X :=
  ⟨FiniteNet.removal X.src, FiniteNet.removal X.tgt, (exists_removal X).choose⟩

/-- It forgets the scalars. -/
theorem isRightUnitMap_removal (X : DefectObj) (I : BiInterval) :
    IsRightUnitMap ((tensorProduct X unit).iso I) ((removal X).iso.hom I) :=
  (exists_removal X).choose_spec I

/-- Products of identities are identities. -/
theorem tensorMap_id (X Y : DefectObj) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) :=
  DefectHom.ext (FiniteNet.tensorMap_id _ _) (FiniteNet.tensorMap_id _ _) fun I z =>
    congrArg (fun Φ : NormalStarAlgHom ((tensor X Y).defect.net.alg I).alg
        ((tensor X Y).defect.net.alg I).alg => Φ z)
      ((isTensorMap_tensorMap (𝟙 X) (𝟙 Y) I).hom_eq ((tensorProduct X Y).bijective I)
        ((tensorProduct X Y).bijective I) (.id ((tensorProduct X Y).bijective I)))

/-- Products of composites are composites of products. -/
theorem tensorMap_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g') :=
  DefectHom.ext (FiniteNet.tensorMap_comp _ _ _ _) (FiniteNet.tensorMap_comp _ _ _ _) fun I z =>
    congrArg (fun Φ : NormalStarAlgHom ((tensor X Y).defect.net.alg I).alg
        ((tensor X'' Y'').defect.net.alg I).alg => Φ z)
      (((isTensorMap_tensorMap f g I).comp (isTensorMap_tensorMap f' g' I)).hom_eq
        ((tensorProduct X Y).bijective I) ((tensorProduct X'' Y'').bijective I)
        (isTensorMap_tensorMap (f ≫ f') (g ≫ g') I))

/-- Moving the brackets is natural. -/
theorem reassociation_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorMap (tensorMap f g) h ≫ reassociation X' Y' Z' =
      reassociation X Y Z ≫ tensorMap f (tensorMap g h) :=
  DefectHom.ext (FiniteNet.reassociation_natural _ _ _) (FiniteNet.reassociation_natural _ _ _)
    fun I v => congrArg (fun Φ : NormalStarAlgHom ((tensor (tensor X Y) Z).defect.net.alg I).alg
        ((tensor X' (tensor Y' Z')).defect.net.alg I).alg => Φ v)
      ((isReassociationMap_reassociation X Y Z I).comp_tensorMap
        (isReassociationMap_reassociation X' Y' Z' I) (isTensorMap_tensorMap f g I)
        (isTensorMap_tensorMap g h I) (isTensorMap_tensorMap (tensorMap f g) h I)
        (isTensorMap_tensorMap f (tensorMap g h) I))

/-- The exchange is natural. -/
theorem exchange_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap f g ≫ exchange X' Y' = exchange X Y ≫ tensorMap g f :=
  DefectHom.ext (FiniteNet.exchange_natural _ _) (FiniteNet.exchange_natural _ _) fun I v =>
    congrArg (fun Φ : NormalStarAlgHom ((tensor X Y).defect.net.alg I).alg
        ((tensor Y' X').defect.net.alg I).alg => Φ v)
      ((isExchangeMap_exchange X Y I).comp_tensorMap (isExchangeMap_exchange X' Y' I)
        (isTensorMap_tensorMap f g I) (isTensorMap_tensorMap g f I))

/-- The removal of the unit is natural. -/
theorem removal_natural (f : X ⟶ X') :
    tensorMap f (𝟙 unit) ≫ removal X' = removal X ≫ f :=
  DefectHom.ext (FiniteNet.removal_natural _) (FiniteNet.removal_natural _) fun I z =>
    IsRightUnitMap.natural (μ := fun x => f.iso.hom I x)
      (m := fun x => (tensorMap f (𝟙 unit)).iso.hom I x) (isTensorMap_tensorMap f (𝟙 unit) I).1
      (isRightUnitMap_removal X' I) (isRightUnitMap_removal X I) z

/-- Exchanging twice gives the identity. -/
theorem exchange_exchange (X Y : DefectObj) : exchange X Y ≫ exchange Y X = 𝟙 (tensor X Y) :=
  DefectHom.ext (FiniteNet.exchange_exchange _ _) (FiniteNet.exchange_exchange _ _) fun I z =>
    congrArg (fun Φ : NormalStarAlgHom ((tensor X Y).defect.net.alg I).alg
        ((tensor X Y).defect.net.alg I).alg => Φ z)
      ((isExchangeMap_exchange X Y I).comp_self ((tensorProduct X Y).bijective I)
        (isExchangeMap_exchange Y X I))

/-- Moving the brackets satisfies the pentagon. -/
theorem pentagon_reassociation (W X Y Z : DefectObj) :
    tensorMap (reassociation W X Y) (𝟙 Z) ≫ reassociation W (tensor X Y) Z ≫
        tensorMap (𝟙 W) (reassociation X Y Z) =
      reassociation (tensor W X) Y Z ≫ reassociation W X (tensor Y Z) :=
  DefectHom.ext (FiniteNet.pentagon_reassociation _ _ _ _)
    (FiniteNet.pentagon_reassociation _ _ _ _) fun I v => by
    have h := IsReassociationMap.pentagon ((tensorProduct W X).bijective I)
      ((tensorProduct (tensor W X) Y).bijective I)
      ((tensorProduct (tensor (tensor W X) Y) Z).bijective I)
      ((tensorProduct Y Z).bijective I) ((tensorProduct X (tensor Y Z)).bijective I)
      ((tensorProduct W (tensor X (tensor Y Z))).bijective I) ((tensorProduct X Y).bijective I)
      ((tensorProduct (tensor X Y) Z).bijective I)
      (isReassociationMap_reassociation (tensor W X) Y Z I)
      (isReassociationMap_reassociation W X (tensor Y Z) I)
      (isReassociationMap_reassociation W X Y I)
      (isTensorMap_tensorMap (reassociation W X Y) (𝟙 Z) I)
      (isReassociationMap_reassociation W (tensor X Y) Z I)
      (isReassociationMap_reassociation X Y Z I)
      (isTensorMap_tensorMap (𝟙 W) (reassociation X Y Z) I)
    exact (congrArg (fun Φ : NormalStarAlgHom _ _ => Φ v) h).symm

/-- Removing a unit in the middle satisfies the triangle. -/
theorem triangle_reassociation (X Y : DefectObj) :
    reassociation X unit Y ≫ tensorMap (𝟙 X) (exchange unit Y ≫ removal Y) =
      tensorMap (removal X) (𝟙 Y) :=
  DefectHom.ext (FiniteNet.triangle_reassociation _ _) (FiniteNet.triangle_reassociation _ _)
    fun I v => by
    have h := IsReassociationMap.triangle
      ((tensorProduct (tensor X unit) Y).bijective I) ((tensorProduct unit Y).bijective I)
      ((tensorProduct X Y).bijective I) (isReassociationMap_reassociation X unit Y I)
      (isRightUnitMap_removal X I) (isTensorMap_tensorMap (removal X) (𝟙 Y) I)
      (isExchangeMap_exchange unit Y I) (isRightUnitMap_removal Y I)
      (isTensorMap_tensorMap (𝟙 X) (exchange unit Y ≫ removal Y) I)
    exact (congrArg (fun Φ : NormalStarAlgHom _ _ => Φ v) h).symm

/-- The exchange satisfies the hexagon. -/
theorem hexagon_exchange (X Y Z : DefectObj) :
    reassociation X Y Z ≫ exchange X (tensor Y Z) ≫ reassociation Y Z X =
      tensorMap (exchange X Y) (𝟙 Z) ≫ reassociation Y X Z ≫ tensorMap (𝟙 Y) (exchange X Z) :=
  DefectHom.ext (FiniteNet.hexagon_exchange _ _ _) (FiniteNet.hexagon_exchange _ _ _)
    fun I v => by
    have h := IsReassociationMap.hexagon ((tensorProduct X Y).bijective I)
      ((tensorProduct (tensor X Y) Z).bijective I) ((tensorProduct Y Z).bijective I)
      ((tensorProduct Z X).bijective I) ((tensorProduct Y (tensor Z X)).bijective I)
      ((tensorProduct X Z).bijective I) (isReassociationMap_reassociation X Y Z I)
      (isExchangeMap_exchange X (tensor Y Z) I) (isReassociationMap_reassociation Y Z X I)
      (isExchangeMap_exchange X Y I) (isTensorMap_tensorMap (exchange X Y) (𝟙 Z) I)
      (isReassociationMap_reassociation Y X Z I) (isExchangeMap_exchange X Z I)
      (isTensorMap_tensorMap (𝟙 Y) (exchange X Z) I)
    have h' := congrArg (fun Φ : NormalStarAlgHom _ _ => Φ v) h
    exact h'

/-- The left unitor is natural. -/
theorem leftRemoval_natural (f : X ⟶ X') :
    tensorMap (𝟙 unit) f ≫ exchange unit X' ≫ removal X' =
      (exchange unit X ≫ removal X) ≫ f := by
  rw [← Category.assoc, exchange_natural, Category.assoc, removal_natural, Category.assoc]

/-- The operations on defects. -/
abbrev monoidalStruct : MonoidalCategoryStruct DefectObj where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := unit
  associator X Y Z := asIso (reassociation X Y Z)
  leftUnitor X := asIso (exchange unit X ≫ removal X)
  rightUnitor X := asIso (removal X)

/-- **Defects form a monoidal category** under the spatial tensor product. -/
abbrev monoidalCategory : MonoidalCategory DefectObj :=
  @MonoidalCategory.ofTensorHom DefectObj _ monoidalStruct tensorMap_id (fun _ _ _ _ => rfl)
    (fun _ _ => rfl) tensorMap_comp reassociation_natural leftRemoval_natural removal_natural
    pentagon_reassociation triangle_reassociation

attribute [local instance] monoidalCategory

/-- The exchange as an isomorphism, its inverse being the exchange back. -/
def exchangeIso (X Y : DefectObj) : X ⊗ Y ≅ Y ⊗ X where
  hom := exchange X Y
  inv := exchange Y X
  hom_inv_id := exchange_exchange X Y
  inv_hom_id := exchange_exchange Y X

/-- **The exchange makes defects a symmetric monoidal category.** -/
abbrev symmetricCategory : SymmetricCategory DefectObj where
  braiding := exchangeIso
  braiding_naturality_right X _ _ g := exchange_natural (𝟙 X) g
  braiding_naturality_left f Z := exchange_natural f (𝟙 Z)
  hexagon_forward := hexagon_exchange
  hexagon_reverse X Y Z := by
    have h : α_ Z X Y ≪≫ exchangeIso Z (X ⊗ Y) ≪≫ α_ X Y Z =
        whiskerRightIso (exchangeIso Z X) Y ≪≫ α_ X Z Y ≪≫
          whiskerLeftIso X (exchangeIso Z Y) := Iso.ext (hexagon_exchange Z X Y)
    have h' := congrArg Iso.inv h
    simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
    exact h'
  symmetry := exchange_exchange

attribute [local instance] symmetricCategory FiniteNet.monoidalCategory FiniteNet.symmetricCategory

/-- The net on the white side respects tensor products strictly. -/
abbrev srcBraided : srcFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      associativity := fun X Y Z => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, whiskerLeft_id,
          Category.comp_id]
        rfl
      left_unitality := fun X => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The net on the black side respects tensor products strictly. -/
abbrev tgtBraided : tgtFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      associativity := fun X Y Z => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, whiskerLeft_id,
          Category.comp_id]
        rfl
      left_unitality := fun X => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end DefectObj

end FieldTheoryResults.ConformalNets
