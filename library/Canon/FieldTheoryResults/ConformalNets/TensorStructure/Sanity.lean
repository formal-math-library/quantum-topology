/-
Tests for the symmetric monoidal categories of nets, defects and sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.TensorStructure
import Canon.FieldTheoryResults.ConformalNets.Basic.Sanity
import Canon.FieldTheoryResults.ConformalNets.TensorProducts.Sanity
import Canon.Lemmas.FurtherNotions.ConformalNets.SignedSymmetry
import Canon.Lemmas.FurtherNotions.ConformalNets.SimpleTensors
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Sectors
import Canon.Lemmas.FurtherNotions.MonoidalLift
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CellFibrations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFunctors
import Canon.Lemmas.FurtherNotions.ConformalNets.SetProducts

/-!
# Tests for the symmetric monoidal categories of nets, defects and sectors

With the tensor products that are constructed, those of the nets, defects and sectors of functions
on finite sets are the ones of the products of the sets, and dimensions of sectors are multiplied.

For every choice of tensor products:

* the unit of nets is the trivial net, that of defects its identity defect, that of sectors a line;
* products of morphisms, associators, unitors and braidings have the expected values on simple
  tensors, and on the product of an object with itself the first morphism acts on the first factor;
* the nets of a product of defects and the defects of a product of sectors are the products, and
  monoidal isomorphisms of nets and of defects lift to defects and to sectors;
* nets, defects and sectors of functions on finite sets multiply like the sets, and the braiding of
  nets exchanges the two arguments of a function;
* another choice gives the same structures, up to the isomorphisms that keep the factors;
* the exchange of sectors with the sign `-1` for two odd ones belongs to no tensor products.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.TensorStructureTests

open CategoryTheory MonoidalCategory VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Examples

open FurtherNotions.ConformalNets
open FurtherNotions.TwoPoints (sector)

variable {X X' Y Y' S S' : Type} [DecidableEq X] [Finite X] [DecidableEq X'] [Finite X']
  [DecidableEq Y] [Finite Y] [DecidableEq Y'] [Finite Y'] [DecidableEq S] [Finite S]
  [DecidableEq S'] [Finite S']

variable (X X') in
/-- **The product of the nets of two finite sets is the net of their product.** -/
theorem nonempty_iso_setNet :
    Nonempty (NetTensor.monoidal.tensorObj (setNet X) (setNet X') ≅ setNet (X × X')) :=
  TensorProductsTests.nonempty_iso_setNet spatialTensor X X'

/-- **The product of the defects of two finite sets is the defect of their product.** -/
theorem nonempty_iso_setDefect (w : S → X) (k : S → Y) (w' : S' → X') (k' : S' → Y') :
    Nonempty (DefectTensor.monoidal.tensorObj ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩ ≅
      ⟨_, _, setDefect (Prod.map w w') (Prod.map k k')⟩) :=
  let ⟨e, _⟩ := TensorProductsTests.exists_iso_setDefect spatialTensor w k w' k'
  ⟨e⟩

variable {R R' W W' : Type} [DecidableEq R] [Finite R] [DecidableEq R'] [Finite R'] [Finite W]
  [Finite W'] {w : S → X} {k : S → Y} {v : R → X} {l : R → Y} {w' : S' → X'} {k' : S' → Y'}
  {v' : R' → X'} {l' : R' → Y'} {p : W → S} {q : W → R} {p' : W' → S'} {q' : W' → R'}

/-- **The product of the sectors of two finite sets is the sector of their product.** -/
theorem nonempty_iso_setSector (hw : ∀ i, w (p i) = v (q i)) (hk : ∀ i, k (p i) = l (q i))
    (hw' : ∀ i, w' (p' i) = v' (q' i)) (hk' : ∀ i, k' (p' i) = l' (q' i)) :
    Nonempty (SectorTensor.monoidal.tensorObj ⟨_, _, _, _, setSector p q hw hk⟩
        ⟨_, _, _, _, setSector p' q' hw' hk'⟩ ≅
      ⟨_, _, _, _, setSector (w := Prod.map w w') (k := Prod.map k k') (w' := Prod.map v v')
        (k' := Prod.map l l') (Prod.map p p') (Prod.map q q')
        (fun r => Prod.ext (hw r.1) (hw' r.2)) fun r => Prod.ext (hk r.1) (hk' r.2)⟩) :=
  TensorProductsTests.nonempty_iso_setSector spatialTensor hw hk hw' hk'

/-- **Dimensions of sectors are multiplied**: the vacuum sector of the two-point net has dimension
two, its product with itself has dimension four. -/
theorem finrank_sector : Module.finrank ℂ sector.sector.sector.space = 2 ∧
    Module.finrank ℂ (SectorTensor.monoidal.tensorObj sector sector).sector.sector.space = 4 :=
  ⟨finrank_euclideanSpace_fin, TensorProductsTests.finrank_sector spatialTensor⟩

end Examples

variable (T : SpatialTensor)

section Nets

variable {A A' B B' C : FiniteNet} {I : Interval}

/-- The operators of a net on an interval. -/
abbrev NetOp (A : FiniteNet) (I : Interval) := (A.net.alg I).Elements

/-- The element `z` of the product of two nets is the simple tensor `x ⊗ y`. -/
def IsNetSimple (x : NetOp A I) (y : NetOp B I) (z : NetOp (T.net A B) I) : Prop :=
  (T.product₀ A B).iso I z = leftFactor _ x * rightFactor _ y

/-- **The unit of nets is the trivial net.** -/
theorem unit_net : (NetTensor T).monoidal.tensorUnit = FiniteNet.trivial := rfl

/-- **Isomorphisms of nets are tensored factor by factor**: `x ⊗ y` goes to `f x ⊗ g y`. -/
theorem tensorHom_net (f : A ⟶ A') (g : B ⟶ B') {x : NetOp A I} {y : NetOp B I} {z}
    (h : IsNetSimple T x y z) :
    IsNetSimple T (NetIso.hom f I x) (NetIso.hom g I y)
      (NetIso.hom ((NetTensor T).monoidal.tensorHom f g) I z) :=
  (T.isTensorMap_map₀ f g I).apply_mul h

/-- **On the product of a net with itself the first isomorphism acts on the first factor.** -/
theorem tensorHom_net_self (f g : A ⟶ A) {z x}
    (h : (T.product₀ A A).iso I z = leftFactor _ x) :
    (T.product₀ A A).iso I (NetIso.hom ((NetTensor T).monoidal.tensorHom f g) I z) =
      leftFactor _ (NetIso.hom f I x) :=
  (T.isTensorMap_map₀ f g I).left z x h

/-- **The braiding of nets exchanges the factors**: `x ⊗ y` goes to `y ⊗ x`. -/
theorem braiding_net {x : NetOp A I} {y : NetOp B I} {z} (h : IsNetSimple T x y z) :
    IsNetSimple T y x (NetIso.hom ((NetTensor T).symmetric.braiding A B).hom I z) :=
  (T.isExchangeMap_braiding₀ A B I).apply_mul h

/-- **The associator of nets moves the brackets**: `(x ⊗ y) ⊗ z` goes to `x ⊗ (y ⊗ z)`. -/
theorem associator_net {x : NetOp A I} {y : NetOp B I} {z : NetOp C I} {t u p}
    (ht : IsNetSimple T x y t) (hu : IsNetSimple T y z u) (hp : IsNetSimple T t z p) :
    IsNetSimple T x u (NetIso.hom ((NetTensor T).monoidal.associator A B C).hom I p) :=
  (T.isReassociationMap_associator₀ A B C I).apply_mul ht hu hp

/-- **The right unitor of nets removes the trivial net**: `x ⊗ 1` goes to `x`. -/
theorem rightUnitor_net {z x}
    (h : (T.product₀ A FiniteNet.trivial).iso I z = leftFactor _ x) :
    NetIso.hom ((NetTensor T).monoidal.rightUnitor A).hom I z = x :=
  (T.isRightUnitMap_rightUnitor₀ A I).left z x h

/-- **The left unitor of nets removes the trivial net**: `1 ⊗ x` goes to `x`. -/
theorem leftUnitor_net {z x}
    (h : (T.product₀ FiniteNet.trivial A).iso I z = rightFactor _ x) :
    NetIso.hom ((NetTensor T).monoidal.leftUnitor A).hom I z = x :=
  (T.isRightUnitMap_rightUnitor₀ A I).left _ x
    ((T.isExchangeMap_braiding₀ _ A I).right z x h)

end Nets

section Defects

variable {X X' Y Y' Z : DefectObj} {I : BiInterval}

/-- The operators of a defect on an interval. -/
abbrev DefectOp (X : DefectObj) (I : BiInterval) := (X.defect.net.alg I).Elements

/-- The element `z` of the product of two defects is the simple tensor `x ⊗ y`. -/
def IsDefectSimple (x : DefectOp X I) (y : DefectOp Y I) (z : DefectOp (T.obj₁ X Y) I) : Prop :=
  (T.product₁ X Y).iso I z = leftFactor _ x * rightFactor _ y

/-- **The unit of defects is the identity defect of the trivial net.** -/
theorem unit_defect :
    (DefectTensor T).monoidal.tensorUnit = identityFunctor.obj FiniteNet.trivial := rfl

/-- **Isomorphisms of defects are tensored factor by factor**: `x ⊗ y` goes to `f x ⊗ g y`. -/
theorem tensorHom_defect (f : X ⟶ X') (g : Y ⟶ Y') {x : DefectOp X I} {y : DefectOp Y I} {z}
    (h : IsDefectSimple T x y z) :
    IsDefectSimple T (f.iso.hom I x) (g.iso.hom I y)
      (((DefectTensor T).monoidal.tensorHom f g).iso.hom I z) :=
  (T.isTensorMap_map₁ f g I).apply_mul h

/-- **On the product of a defect with itself the first isomorphism acts on the first factor.** -/
theorem tensorHom_defect_self (f g : X ⟶ X) {z x}
    (h : (T.product₁ X X).iso I z = leftFactor _ x) :
    (T.product₁ X X).iso I (((DefectTensor T).monoidal.tensorHom f g).iso.hom I z) =
      leftFactor _ (f.iso.hom I x) :=
  (T.isTensorMap_map₁ f g I).left z x h

/-- **The braiding of defects exchanges the factors**: `x ⊗ y` goes to `y ⊗ x`. -/
theorem braiding_defect {x : DefectOp X I} {y : DefectOp Y I} {z} (h : IsDefectSimple T x y z) :
    IsDefectSimple T y x (((DefectTensor T).symmetric.braiding X Y).hom.iso.hom I z) :=
  (T.isExchangeMap_braiding₁ X Y I).apply_mul h

/-- **The associator of defects moves the brackets**: `(x ⊗ y) ⊗ z` goes to `x ⊗ (y ⊗ z)`. -/
theorem associator_defect {x : DefectOp X I} {y : DefectOp Y I} {z : DefectOp Z I} {t u p}
    (ht : IsDefectSimple T x y t) (hu : IsDefectSimple T y z u) (hp : IsDefectSimple T t z p) :
    IsDefectSimple T x u (((DefectTensor T).monoidal.associator X Y Z).hom.iso.hom I p) :=
  (T.isReassociationMap_associator₁ X Y Z I).apply_mul ht hu hp

/-- **The right unitor of defects removes the unit**: `x ⊗ 1` goes to `x`. -/
theorem rightUnitor_defect {z x}
    (h : (T.product₁ X (identityFunctor.obj FiniteNet.trivial)).iso I z = leftFactor _ x) :
    ((DefectTensor T).monoidal.rightUnitor X).hom.iso.hom I z = x :=
  (T.isRightUnitMap_rightUnitor₁ X I).left z x h

/-- **The left unitor of defects removes the unit**: `1 ⊗ x` goes to `x`. -/
theorem leftUnitor_defect {z x}
    (h : (T.product₁ (identityFunctor.obj FiniteNet.trivial) X).iso I z = rightFactor _ x) :
    ((DefectTensor T).monoidal.leftUnitor X).hom.iso.hom I z = x :=
  (T.isRightUnitMap_rightUnitor₁ X I).left _ x
    ((T.isExchangeMap_braiding₁ _ X I).right z x h)

end Defects

section Sectors

variable {H H' K K' L : SectorObj}

/-- **The unit of sectors is a line.** -/
theorem finrank_unit :
    Module.finrank ℂ (SectorTensor T).monoidal.tensorUnit.sector.sector.space = 1 :=
  SectorObj.unitSpace.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

/-- **Morphisms of sectors are tensored factor by factor**: `ξ ⊗ η` goes to `f ξ ⊗ g η`. -/
theorem tensorHom_sector (f : H ⟶ H') (g : K ⟶ K') (ξ : H.sector.sector.space)
    (η : K.sector.sector.space) :
    T.space H' K' (((SectorTensor T).monoidal.tensorHom f g).toCLM
      ((T.space H K).symm (tensorVector ξ η))) = tensorVector (f.toCLM ξ) (g.toCLM η) :=
  (congrArg (T.space H' K') (T.map_apply₂ f g ξ η)).trans
    ((T.space H' K').apply_symm_apply _)

/-- **On the product of a sector with itself the first morphism acts on the first factor.** -/
theorem tensorHom_sector_self (f : H ⟶ H) (ξ η : H.sector.sector.space) :
    T.space H H (((SectorTensor T).monoidal.tensorHom f (𝟙 H)).toCLM
      ((T.space H H).symm (tensorVector ξ η))) = tensorVector (f.toCLM ξ) η :=
  tensorHom_sector T f (𝟙 H) ξ η

/-- **The braiding of sectors exchanges the factors**: `ξ ⊗ η` goes to `η ⊗ ξ`. -/
theorem braiding_sector (ξ : H.sector.sector.space) (η : K.sector.sector.space) :
    T.space K H (((SectorTensor T).symmetric.braiding H K).hom.toCLM
      ((T.space H K).symm (tensorVector ξ η))) = tensorVector η ξ :=
  (congrArg (T.space K H) (T.braiding_apply₂ ξ η)).trans
    ((T.space K H).apply_symm_apply _)

/-- **The associator of sectors moves the brackets**: `(ξ ⊗ η) ⊗ ζ` goes to `ξ ⊗ (η ⊗ ζ)`. -/
theorem associator_sector (ξ : H.sector.sector.space) (η : K.sector.sector.space)
    (ζ : L.sector.sector.space) :
    T.space H (T.obj₂ K L) (((SectorTensor T).monoidal.associator H K L).hom.toCLM
      ((T.space (T.obj₂ H K) L).symm
        (tensorVector ((T.space H K).symm (tensorVector ξ η)) ζ))) =
      tensorVector ξ ((T.space K L).symm (tensorVector η ζ)) :=
  (congrArg (T.space H (T.obj₂ K L)) (T.associator_apply₂ ξ η ζ)).trans
    ((T.space H (T.obj₂ K L)).apply_symm_apply _)

/-- **The right unitor of sectors removes the line**: `ξ ⊗ c` goes to `c ξ`. -/
theorem rightUnitor_sector (ξ : H.sector.sector.space) (c : ℂ) :
    ((SectorTensor T).monoidal.rightUnitor H).hom.toCLM ((T.space H SectorObj.unit).symm
      (tensorVector ξ (SectorObj.unitSpace.symm c))) = c • ξ :=
  (T.rightUnitor_apply₂ ξ _).trans
    (congrArg (· • ξ) (SectorObj.unitSpace.apply_symm_apply c))

/-- **The left unitor of sectors removes the line**: `c ⊗ ξ` goes to `c ξ`. -/
theorem leftUnitor_sector (ξ : H.sector.sector.space) (c : ℂ) :
    ((SectorTensor T).monoidal.leftUnitor H).hom.toCLM ((T.space SectorObj.unit H).symm
      (tensorVector (SectorObj.unitSpace.symm c) ξ)) = c • ξ :=
  (congrArg (T.rightUnitor₂ H).toCLM (T.braiding_apply₂ _ ξ)).trans
    (rightUnitor_sector T ξ c)

end Sectors

section Functors

/-- **The source and the target of a product of defects are the products of the nets.** -/
theorem nets_tensorHom {X X' Y Y' : DefectObj} (f : X ⟶ X') (g : Y ⟶ Y') :
    DefectObj.srcFunctor.map ((DefectTensor T).monoidal.tensorHom f g) =
        (NetTensor T).monoidal.tensorHom (DefectObj.srcFunctor.map f) (DefectObj.srcFunctor.map g) ∧
      DefectObj.tgtFunctor.map ((DefectTensor T).monoidal.tensorHom f g) =
        (NetTensor T).monoidal.tensorHom (DefectObj.tgtFunctor.map f)
          (DefectObj.tgtFunctor.map g) :=
  ⟨rfl, rfl⟩

/-- **The upper and the lower defect of a product of sectors are the products of the defects.** -/
theorem defects_tensorHom {H H' K K' : SectorObj} (f : H ⟶ H') (g : K ⟶ K') :
    SectorObj.upperFunctor.map ((SectorTensor T).monoidal.tensorHom f g) =
        (DefectTensor T).monoidal.tensorHom (SectorObj.upperFunctor.map f)
          (SectorObj.upperFunctor.map g) ∧
      SectorObj.lowerFunctor.map ((SectorTensor T).monoidal.tensorHom f g) =
        (DefectTensor T).monoidal.tensorHom (SectorObj.lowerFunctor.map f)
          (SectorObj.lowerFunctor.map g) :=
  ⟨T.upper_map₂ f g, T.lower_map₂ f g⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- The isomorphisms `φ` and `ψ` from the two images of the functor `F` lift to an isomorphism of
symmetric monoidal functors from `F`. -/
def HasLift {D E : Type*} [Category* D] [Category* E] [MonoidalCategory D] [SymmetricCategory D]
    [MonoidalCategory E] [SymmetricCategory E] {S S' : D ⥤ E} [S.Braided] [S'.Braided] {F : C ⥤ D}
    [F.Braided] {G G' : C ⥤ E} [G.Braided] [G'.Braided] (φ : F ⋙ S ≅ G) (ψ : F ⋙ S' ≅ G') : Prop :=
  ∃ (F' : C ⥤ D) (_ : F'.Braided) (e : F ≅ F') (h : F' ⋙ S = G) (h' : F' ⋙ S' = G'),
    NatTrans.IsMonoidal e.hom ∧ NatTrans.IsMonoidal (eqToHom h) ∧ NatTrans.IsMonoidal (eqToHom h') ∧
      Functor.whiskerRight e.hom S ≫ eqToHom h = φ.hom ∧
        Functor.whiskerRight e.hom S' ≫ eqToHom h' = ψ.hom

/-- **Defects are a fibration of symmetric monoidal categories over pairs of nets**: monoidal
isomorphisms of the source and of the target lift. -/
theorem hasLift_defect :
    letI := (NetTensor T).monoidal
    letI := (NetTensor T).symmetric
    letI := (DefectTensor T).monoidal
    letI := (DefectTensor T).symmetric
    letI := T.srcBraided
    letI := T.tgtBraided
    ∀ (F : C ⥤ DefectObj) [F.Braided] {G G' : C ⥤ FiniteNet} [G.Braided] [G'.Braided]
      (φ : F ⋙ DefectObj.srcFunctor ≅ G) (ψ : F ⋙ DefectObj.tgtFunctor ≅ G')
      [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal ψ.hom], HasLift φ ψ := by
  let := T.monoidalNet
  let := T.symmetricNet
  let := T.monoidalDefect
  let := T.symmetricDefect
  let := T.srcBraided
  let := T.tgtBraided
  intro F _ G G' _ _ φ ψ _ _
  exact FurtherNotions.exists_braided_lift F φ ψ fun c =>
    exists_lift_defect (F.obj c) (φ.app c) (ψ.app c)

/-- **Sectors are a fibration of symmetric monoidal categories over pairs of defects**: monoidal
isomorphisms of the upper and of the lower defects that agree on the nets lift. -/
theorem hasLift_sector :
    letI := (DefectTensor T).monoidal
    letI := (DefectTensor T).symmetric
    letI := (SectorTensor T).monoidal
    letI := (SectorTensor T).symmetric
    letI := T.upperBraided
    letI := T.lowerBraided
    ∀ (F : C ⥤ SectorObj) [F.Braided] {G G' : C ⥤ DefectObj} [G.Braided] [G'.Braided]
      (φ : F ⋙ SectorObj.upperFunctor ≅ G) (ψ : F ⋙ SectorObj.lowerFunctor ≅ G')
      [NatTrans.IsMonoidal φ.hom] [NatTrans.IsMonoidal ψ.hom],
      (∀ c, ∃ h : (G.obj c).src = (G'.obj c).src, DefectObj.srcFunctor.map (φ.hom.app c) ≫
        eqToHom h = DefectObj.srcFunctor.map (ψ.hom.app c)) →
      (∀ c, ∃ h : (G.obj c).tgt = (G'.obj c).tgt, DefectObj.tgtFunctor.map (φ.hom.app c) ≫
        eqToHom h = DefectObj.tgtFunctor.map (ψ.hom.app c)) → HasLift φ ψ := by
  let := T.monoidalDefect
  let := T.symmetricDefect
  let := T.monoidalSector
  let := T.symmetricSector
  let := T.upperBraided
  let := T.lowerBraided
  intro F _ G G' _ _ φ ψ _ _ hs ht
  exact FurtherNotions.exists_braided_lift F φ ψ fun c =>
    exists_lift_sector (F.obj c) (φ.app c) (ψ.app c) (hs c) (ht c)

end Functors

section FiniteSets

open FurtherNotions.ConformalNets

/-- **There are such structures**: for some tensor products, the vacuum sector of the two-point net
has a square of dimension four. -/
theorem exists_finrank_tensorObj : ∃ T : SpatialTensor, Module.finrank ℂ
    ((SectorTensor T).monoidal.tensorObj FurtherNotions.TwoPoints.sector
      FurtherNotions.TwoPoints.sector).sector.sector.space = 4 :=
  TensorProductsTests.nonempty_spatialTensor.elim fun T => ⟨T, TensorProductsTests.finrank_sector T⟩

variable {X X' Y Y' S S' R R' W W' : Type} [DecidableEq X] [Finite X] [DecidableEq X'] [Finite X']
  [DecidableEq Y] [Finite Y] [DecidableEq Y'] [Finite Y'] [DecidableEq S] [Finite S]
  [DecidableEq S'] [Finite S'] [DecidableEq R] [Finite R] [DecidableEq R'] [Finite R'] [Finite W]
  [Finite W']

variable (X X') in
/-- **Nets of functions on finite sets multiply**: `X` and `X'` give `X × X'`. -/
theorem tensorObj_setNet :
    Nonempty ((NetTensor T).monoidal.tensorObj (setNet X) (setNet X') ≅ setNet (X × X')) :=
  TensorProductsTests.nonempty_iso_setNet T X X'

/-- **Defects of functions on finite sets multiply**, with the maps to the sets of the nets. -/
theorem tensorObj_setDefect (w : S → X) (k : S → Y) (w' : S' → X') (k' : S' → Y') :
    Nonempty ((DefectTensor T).monoidal.tensorObj ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩ ≅
      ⟨_, _, setDefect (Prod.map w w') (Prod.map k k')⟩) :=
  (TensorProductsTests.exists_iso_setDefect T w k w' k').nonempty

/-- **Sectors of functions on finite sets multiply**, with the maps to the sets of the defects. -/
theorem tensorObj_setSector {w : S → X} {k : S → Y} {v : R → X} {l : R → Y} {w' : S' → X'}
    {k' : S' → Y'} {v' : R' → X'} {l' : R' → Y'} {p : W → S} {q : W → R} {p' : W' → S'}
    {q' : W' → R'} (hw : ∀ i, w (p i) = v (q i)) (hk : ∀ i, k (p i) = l (q i))
    (hw' : ∀ i, w' (p' i) = v' (q' i)) (hk' : ∀ i, k' (p' i) = l' (q' i)) :
    Nonempty ((SectorTensor T).monoidal.tensorObj ⟨_, _, _, _, setSector p q hw hk⟩
        ⟨_, _, _, _, setSector p' q' hw' hk'⟩ ≅
      ⟨_, _, _, _, setSector (w := Prod.map w w') (k := Prod.map k k') (w' := Prod.map v v')
        (k' := Prod.map l l') (Prod.map p p') (Prod.map q q')
        (fun r => Prod.ext (hw r.1) (hw' r.2)) fun r => Prod.ext (hk r.1) (hk' r.2)⟩) :=
  TensorProductsTests.nonempty_iso_setSector T hw hk hw' hk'

end FiniteSets

section Arguments

open FurtherNotions.ConformalNets

variable (X Y : Type) [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y]

/-- The tensor product of the functions on two finite sets, read as functions of two arguments. -/
def arguments : NetIso (T.net (setNet X) (setNet Y)).net (setNet (X × Y)).net :=
  (existsUnique_netIso_tensor (T.product₀ (setNet X) (setNet Y)) (setProduct X Y) (NetIso.id _)
    (NetIso.id _)).choose

/-- It keeps both factors. -/
theorem isTensorMap_arguments (I : Interval) :
    IsTensorMap ((T.product₀ (setNet X) (setNet Y)).iso I) ((setProduct X Y).iso I) (.id _) (.id _)
      ((arguments T X Y).hom I) :=
  (existsUnique_netIso_tensor (T.product₀ (setNet X) (setNet Y)) (setProduct X Y) (NetIso.id _)
    (NetIso.id _)).choose_spec.1 I

variable {X Y} {I : Interval}

/-- **The element `x ⊗ y` is the function `(i, j) ↦ x i * y j`.** -/
theorem value_arguments {z x y}
    (h : (T.product₀ (setNet X) (setNet Y)).iso I z = leftFactor _ x * rightFactor _ y)
    (i : X) (j : Y) : SubsetNet.value (i, j) ((arguments T X Y).hom I z) =
      SubsetNet.value i x * SubsetNet.value j y := by
  have h' : (productEquiv X Y).symm ((arguments T X Y).hom I z) =
      leftFactor _ x * rightFactor _ y := (isTensorMap_arguments T X Y I).apply_mul h
  exact (congrArg (SubsetNet.value (i, j)) (((productEquiv X Y).symm_apply_eq.1 h').trans
    (map_mul (productEquiv X Y) _ _))).trans ((map_mul (SubsetNet.value (i, j)) _ _).trans
      (congrArg₂ (· * ·) (value_leftFactor x (i, j)) (value_rightFactor y (i, j))))

/-- **The braiding exchanges the two arguments.** -/
theorem braiding_setNet (z) (i : X) (j : Y) :
    SubsetNet.value (j, i) ((arguments T Y X).hom I
        (NetIso.hom ((NetTensor T).symmetric.braiding (setNet X) (setNet Y)).hom I z)) =
      SubsetNet.value (i, j) ((arguments T X Y).hom I z) := by
  let s : NormalStarAlgHom (SubsetNet.alg (X × Y)).alg (SubsetNet.alg (Y × X)).alg :=
    evaluate (fun k : Y × X => SubsetNet.value k.swap) fun _ => isCoordinates_value.normal _
  have hs : ∀ z (k : Y × X), SubsetNet.value k (s z) = SubsetNet.value k.swap z :=
    value_evaluate _ fun _ => isCoordinates_value.normal _
  have hX := isTensorMap_arguments T X Y I
  have hY := isTensorMap_arguments T Y X I
  have hβ := T.isExchangeMap_braiding₀ (setNet X) (setNet Y) I
  have h₁ : IsExchangeMap ((T.product₀ (setNet X) (setNet Y)).iso I) ((setProduct Y X).iso I)
      (((arguments T Y X).hom I).comp
        (NetIso.hom ((NetTensor T).symmetric.braiding (setNet X) (setNet Y)).hom I)) :=
    ⟨fun z x h => hY.right _ x (hβ.left z x h), fun z y h => hY.left _ y (hβ.right z y h),
      hβ.source, hY.target⟩
  have h₂ : IsExchangeMap ((T.product₀ (setNet X) (setNet Y)).iso I) ((setProduct Y X).iso I)
      (s.comp ((arguments T X Y).hom I)) :=
    ⟨fun z x h => productEquiv_symm_eq_right.2 fun r => (hs _ r).trans
        (productEquiv_symm_eq_left.1 (hX.left z x h) r.swap),
      fun z y h => productEquiv_symm_eq_left.2 fun r => (hs _ r).trans
        (productEquiv_symm_eq_right.1 (hX.right z y h) r.swap), hβ.source, hY.target⟩
  exact (congrArg (fun Φ : NormalStarAlgHom _ (SubsetNet.alg (Y × X)).alg =>
    SubsetNet.value (j, i) (Φ z)) (h₁.hom_eq hβ.source hY.target h₂)).trans (hs _ (j, i))

/-- **On two copies of one net the braiding is not the identity.** -/
theorem braiding_setNet_ne_id :
    ((NetTensor T).symmetric.braiding (setNet Bool) (setNet Bool)).hom ≠ 𝟙 _ := fun h => by
  let I : Interval := BiInterval.standard.toInterval
  obtain ⟨w, hw⟩ := isCoordinates_value.exists_eq
    (fun r : Bool × Bool => if r = (true, false) then 1 else 0) 1 fun r => by split_ifs <;> simp
  obtain ⟨z, hz⟩ := ((arguments T Bool Bool).bijective I).2 w
  have h' : SubsetNet.value (false, true) w = SubsetNet.value (true, false) w :=
    hz ▸ (congrArg (fun f => SubsetNet.value (false, true) ((arguments T Bool Bool).hom I
      (NetIso.hom f I z))) h).symm.trans (braiding_setNet T z true false)
  simp [hw] at h'

end Arguments

section Choices

variable (T' : SpatialTensor)

/-- **Two choices of tensor products give one structure on nets**: the identity functor is symmetric
monoidal between the two, and in exactly one way that keeps both factors. -/
theorem existsUnique_braided_nets :
    ∃! F : @Functor.Braided FiniteNet _ T.monoidalNet T.symmetricNet.toBraidedCategory FiniteNet _
        T'.monoidalNet T'.symmetricNet.toBraidedCategory (𝟭 FiniteNet),
      ∀ (A B : FiniteNet) (I : Interval), IsTensorMap ((T'.product₀ A B).iso I)
        ((T.product₀ A B).iso I) (NormalStarAlgHom.id _) (NormalStarAlgHom.id _)
        (NetIso.hom (F.toMonoidal.toLaxMonoidal.μ A B) I) :=
  FurtherNotions.ConformalNets.existsUnique_netsId T T'

/-- **Two choices of tensor products give one structure on defects**: the identity functor is
symmetric monoidal between the two, and in exactly one way that keeps both factors. -/
theorem existsUnique_braided_defects :
    ∃! F : @Functor.Braided DefectObj _ T.monoidalDefect T.symmetricDefect.toBraidedCategory
        DefectObj _ T'.monoidalDefect T'.symmetricDefect.toBraidedCategory (𝟭 DefectObj),
      ∀ X Y, FurtherNotions.ConformalNets.KeepsDefects T T' X Y (F.toMonoidal.toLaxMonoidal.μ X Y) :=
  FurtherNotions.ConformalNets.existsUnique_defectsId T T'

/-- **Two choices of tensor products give one structure on sectors**: the identity functor is
symmetric monoidal between the two, and in exactly one way that keeps both factors. -/
theorem existsUnique_braided_sectors :
    ∃! F : @Functor.Braided SectorObj _ T.monoidalSector T.symmetricSector.toBraidedCategory
        SectorObj _ T'.monoidalSector T'.symmetricSector.toBraidedCategory (𝟭 SectorObj),
      ∀ H K, FurtherNotions.ConformalNets.KeepsSectors T T' H K (F.toMonoidal.toLaxMonoidal.μ H K) :=
  FurtherNotions.ConformalNets.existsUnique_sectorsId T T'

end Choices

/-- **Signs are no part of the symmetry**: the exchange of sectors with the sign `-1` for two odd
ones belongs to no tensor products. -/
theorem sectorTensor_ne_signed :
    SectorTensor T ≠ ⟨SectorObj.monoidalCategory, FurtherNotions.ConformalNets.chosenSymmetry⟩ :=
  fun h => FurtherNotions.ConformalNets.sectorObj_ne T <|
    congrArg (fun S => (⟨SectorObj, S⟩ : ConcreteTwoCategory.smc.{1, 0}.Obj)) h

end FieldTheoryResults.ConformalNets.TensorStructureTests

end
