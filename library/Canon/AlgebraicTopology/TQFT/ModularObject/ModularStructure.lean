import Canon.CategoryTheory.Linear.CauchyTensor.Functoriality
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram

noncomputable section

universe w u

namespace Bordism

open CategoryTheory
open MonoidalCategory
open Idempotents

variable (k : Type w) [Field k]

section Tensor

variable (C : Type u) [Category.{w} C]
variable [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Tensoring in `C`, viewed as a functor defined on the pure objects of `C ⊠ C`. It sends `X ⊠ Y`
to `X ⊗ Y` and a pure tensor of morphisms `f ⊗ g` to `f ⊗ₘ g`. Its source is the product that has
not yet been Cauchy completed; what the pair of pants is sent to is `tensorLift`.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def tensorPure :
    LinearTensor k C C ⥤ C where
  obj X := X.fst ⊗ X.snd
  map {X Y} h := TensorProduct.lift
    (LinearMap.mk₂ k (fun (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) => f ⊗ₘ g)
      (fun _ _ _ => by
        simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          MonoidalCategory.tensorHom_def])
      (fun _ _ _ => by
        simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          MonoidalCategory.tensorHom_def])
      (fun _ _ _ => by
        simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
          MonoidalCategory.tensorHom_def])
      (fun _ _ _ => by
        simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
          MonoidalCategory.tensorHom_def])) h
  map_id X := by
    simp only [LinearMap.mk₂_apply, TensorProduct.lift.tmul, LinearTensor.id_def]
    exact Eq.trans (tensorHom_id _ _) (id_whiskerRight _ _)
  map_comp {X Y Z} f g := by
    simp only [LinearTensor.comp_def]
    -- By bilinearity in `(f, g)` the claim reduces to a pair of pure tensors.
    induction f using TensorProduct.induction_on with
    | zero => simp only [Limits.zero_comp, LinearMap.zero_apply, map_zero]
    | add f₁ f₂ h₁ h₂ =>
      simp only [Preadditive.add_comp, LinearMap.add_apply, map_add, h₁, h₂]
    | tmul f₁ f₂ =>
      induction g using TensorProduct.induction_on with
      | zero => simp only [Limits.comp_zero, map_zero]
      | add g₁ g₂ h₁ h₂ => simp only [Preadditive.comp_add, map_add, h₁, h₂]
      | tmul g₁ g₂ =>
        simp only [tensorHom_comp_tensorHom, LinearTensor.compₗ, LinearMap.mk₂_apply,
          LinearMap.coe_comp, LinearEquiv.coe_coe, Linear.leftComp_apply, Linear.comp_apply,
          Function.comp_apply, TensorProduct.curry_apply, TensorProduct.lift.tmul,
          TensorProduct.map_tmul, TensorProduct.tensorTensorTensorComm_tmul]

/-- The functor `tensorPure` is additive on morphisms.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
instance :
    Functor.Additive (tensorPure k C) where
  map_add {_ _ _ _} := by dsimp only [tensorPure]; exact map_add _ _ _

variable [IsCauchyComplete C]

/-- `Z(pants) : C ⊗̂ C ⥤ C`, the extension of `tensorPure` to the Cauchy completion.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def tensorLift :
    (cauchyTensor k C C).carrier ⥤ C := cauchyCompletion.lift k C (tensorPure k C)

/-- `Z(pants)` is additive on morphisms.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
instance :
    Functor.Additive (tensorLift k C) where
  map_add {_ _ φ ψ} := by
    -- It suffices to check additivity on the matrices underlying the two morphisms.
    refine Eq.trans
      (congrArg (toKaroubiEquivalence C).inverse.map
        (Karoubi.hom_ext _ _ ?_))
      (Functor.map_add (toKaroubiEquivalence C).inverse)
    change (cauchyCompletion.matLift C _).map (φ.f + ψ.f) = _
    exact Functor.map_add _

/-- Extends an isomorphism `(L ⊠ R) ⋙ ⊗ ≅ ⊗ ⋙ T` from the pure objects to the whole of `C ⊗̂ C`.
Below, this is applied to the associator `α`.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def liftActIso
    (L R T : C ⥤ C)
    [L.Additive] [L.Linear k]
    [R.Additive] [R.Linear k] [T.Additive]
    (i : LinearTensor.prodMap k L R ⋙ tensorPure k C ≅
      tensorPure k C ⋙ T) :
    cauchyTensor.map k L R ⋙ tensorLift k C ≅
      tensorLift k C ⋙ T :=
  let restrictMap :
      cauchyCompletion.incl k _ ⋙ cauchyTensor.map k L R ≅ LinearTensor.prodMap k L R ⋙
        cauchyCompletion.incl k _ :=
    Functor.isoWhiskerLeft (Mat_.embedding _) ((functorExtension₂CompWhiskeringLeftToKaroubiIso
      _ _).app ((LinearTensor.prodMap k L R).mapMat_))
  let restrictLift :=
    cauchyCompletion.liftIso k C (tensorPure k C)
  let pureIso :
      cauchyCompletion.incl k _ ⋙ cauchyTensor.map k L R ⋙ tensorLift k C ≅
        cauchyCompletion.incl k _ ⋙ tensorLift k C ⋙ T :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight restrictMap _
      ≪≫ Functor.associator _ _ _
      ≪≫ Functor.isoWhiskerLeft (LinearTensor.prodMap k L R) restrictLift
      ≪≫ i
      ≪≫ Functor.isoWhiskerRight restrictLift.symm T
      ≪≫ Functor.associator _ _ _
  haveI : Functor.Additive
      (toKaroubi (Mat_ (LinearTensor k C C)) ⋙
        cauchyTensor.map k L R ⋙ tensorLift k C) :=
    ⟨fun {_ _ a b} => (cauchyTensor.map k L R ⋙ tensorLift k C).map_add
      (f := (toKaroubi _).map a) (g := (toKaroubi _).map b)⟩
  haveI : Functor.Additive
      (toKaroubi (Mat_ (LinearTensor k C C)) ⋙
        tensorLift k C ⋙ T) :=
    ⟨fun {_ _ a b} => (tensorLift k C ⋙ T).map_add
      (f := (toKaroubi _).map a) (g := (toKaroubi _).map b)⟩
  (whiskeringLeftObjToKaroubiFullyFaithful
    (C := Mat_ (LinearTensor k C C))
    (D := C)).preimageIso
      (Mat_.ext
        (F := toKaroubi (Mat_ (LinearTensor k C C)) ⋙
          cauchyTensor.map k L R ⋙ tensorLift k C)
        (G := toKaroubi (Mat_ (LinearTensor k C C)) ⋙
          tensorLift k C ⋙ T)
        pureIso)

end Tensor

/-- What a modular structure consists of before its remaining relations are imposed: Def. 2.1 read
off on the generators of `M`. There is a balanced monoidal category `S = Z(point)` (Lemma 3.4) whose
tensor product extends to `Z(pants)`, together with functors `Z(copants)`, `Z(cap)` and `Z(cup)`,
where `Z(cup)` sends the point to `𝟙_ S`. The pairs `(η, ε)`, `(ε†, η†)`, `(ν, µ)`, `(µ†, ν†)`
make these functors biadjoint. The only relations of `M` that hold by construction are those of a
balanced monoidal category and those of the adjunctions just listed. Such data therefore do not yet
represent `M`; the relations still missing are imposed as the laws of `ModularStructure`.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
structure ModularData where
  /-- `Z(point)`, the value on the generating object (Def. 2.1). -/
  S :
    CauchyCompleteLinCat.{w, w, u} k
  /-- The tensor product on `S`, obtained from `Z(pants)` and the associator `α` (Lemma 3.4). -/
  [monoidal :
    MonoidalCategory S.carrier]
  /-- The tensor product is additive in each variable (Lemma 3.4). -/
  [monoidalPreadditive :
    MonoidalPreadditive S.carrier]
  /-- The tensor product is `k`-linear in each variable (Lemma 3.4). -/
  [monoidalLinear :
    MonoidalLinear k S.carrier]
  /-- The braiding `β` of `S` (Lemma 3.4). -/
  [braided :
    BraidedCategory S.carrier]
  /-- The twist `θ` of `S`, subject to the balance relation (Lemma 3.4). -/
  [balanced :
    BalancedCategory S.carrier]
  /-- The value `Z(copants) : S ⥤ S ⊗̂ S` on the copants. -/
  copants :
    S.carrier ⥤
      (cauchyTensor k S.carrier S.carrier).carrier
  /-- The value `Z(cap) : S ⥤ Vect_k` on the cap. -/
  cap :
    S.carrier ⥤
      (unitCategory k).carrier
  /-- The value `Z(cup) : Vect_k ⥤ S` on the cup. -/
  unit :
    (unitCategory k).carrier ⥤
      S.carrier
  /-- `Z(cup)` sends the point to `𝟙_ S` (Lemma 3.4). -/
  unitIso :
    cauchyCompletion.incl k (SingleObj k) ⋙ unit ≅
      tensorUnitFunctor k S.carrier
  /-- `Z(copants)` is additive. -/
  [copantsAdditive : Functor.Additive copants]
  /-- `Z(copants)` is `k`-linear. -/
  [copantsLinear : Functor.Linear k copants]
  /-- `Z(cap)` is additive. -/
  [capAdditive : Functor.Additive cap]
  /-- `Z(cap)` is `k`-linear. -/
  [capLinear : Functor.Linear k cap]
  /-- `Z(cup)` is additive. -/
  [unitAdditive : Functor.Additive unit]
  /-- `Z(cup)` is `k`-linear. -/
  [unitLinear : Functor.Linear k unit]
  /-- `Z(pants)` is left adjoint to `Z(copants)`, with unit `η` and counit `ε`. Relations (20) and
  (23) are its triangle identities. -/
  mulCopants :
    tensorLift k S.carrier ⊣ copants
  /-- `Z(pants)` is also right adjoint to `Z(copants)`, with unit `ε†` and counit `η†`. Relations
  (29) and (34) are its triangle identities. -/
  copantsMul :
    copants ⊣ tensorLift k S.carrier
  /-- `Z(cup)` is left adjoint to `Z(cap)`, with unit `ν` and counit `µ`. Relations (21) and (22)
  are its triangle identities. -/
  unitCap :
    unit ⊣ cap
  /-- `Z(cup)` is also right adjoint to `Z(cap)`, with unit `µ†` and counit `ν†`. Relations (30)
  and (33) are its triangle identities. -/
  capUnit :
    cap ⊣ unit

namespace ModularData

attribute [instance] monoidal monoidalPreadditive monoidalLinear
attribute [instance] braided balanced
attribute [instance] copantsAdditive copantsLinear
attribute [instance] capAdditive capLinear
attribute [instance] unitAdditive unitLinear

variable {k}

/-- The twist `θ` as a natural isomorphism from the identity functor of `S` to itself.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def twist (D : ModularData.{w, u} k) :
    𝟭 D.S.carrier ≅ 𝟭 D.S.carrier :=
  NatIso.ofComponents BalancedCategory.twist
    (fun f => BalancedCategory.twist_naturality f)

/-- The associator gives `(A ⊗ -) ⊠ 𝟭 ⋙ Z(pants) ≅ Z(pants) ⋙ (A ⊗ -)`: one may tensor with `A` on
the left either in the left leg of `S ⊗̂ S` or after applying `Z(pants)`.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def mulLeft (D : ModularData.{w, u} k) (A : D.S.carrier) :=
  liftActIso k D.S.carrier
    (tensorLeft A) (𝟭 _) (tensorLeft A)
    (NatIso.ofComponents (fun X => α_ A X.fst X.snd) fun {X Y} h => by
      induction h using TensorProduct.induction_on with
      | zero =>
        simp only [Limits.comp_zero, Limits.zero_comp, map_zero,
          MonoidalPreadditive.whiskerLeft_zero, Functor.comp_map, Functor.comp_obj,
          Functor.id_obj, curriedTensor_obj_map, curriedTensor_obj_obj, tensorPure,
          LinearTensor.prodMap]
      | add a b ha hb =>
        simp_all only [Preadditive.comp_add, Preadditive.add_comp, map_add,
          MonoidalPreadditive.whiskerLeft_add, Functor.comp_map, Functor.comp_obj,
          Functor.id_obj, curriedTensor_obj_map, curriedTensor_obj_obj, tensorPure,
          LinearTensor.prodMap]
      | tmul f g =>
        have square := associator_naturality (𝟙 A) f g
        simp only [id_tensorHom] at square
        exact square)

/-- The inverse associator gives `𝟭 ⊠ (- ⊗ B) ⋙ Z(pants) ≅ Z(pants) ⋙ (- ⊗ B)`: one may tensor
with `B` on the right either in the right leg of `S ⊗̂ S` or after applying `Z(pants)`.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def mulRight (D : ModularData.{w, u} k) (B : D.S.carrier) :=
  liftActIso k D.S.carrier
    (𝟭 _) (tensorRight B) (tensorRight B)
    (NatIso.ofComponents (fun X => (α_ X.fst X.snd B).symm) fun {X Y} h => by
      induction h using TensorProduct.induction_on with
      | zero =>
        simp only [Limits.comp_zero, Limits.zero_comp, Limits.zero_app, map_zero,
          Functor.map_zero, Functor.flip_obj_map, Functor.flip_obj_obj, Functor.comp_map,
          Functor.comp_obj, Functor.id_obj, Iso.symm_hom, curriedTensor_obj_obj, tensorPure,
          LinearTensor.prodMap]
      | add a b ha hb =>
        simp_all only [Preadditive.comp_add, Preadditive.add_comp, NatTrans.app_add, map_add,
          Functor.map_add, Functor.flip_obj_map, Functor.flip_obj_obj, Functor.comp_map,
          Functor.comp_obj, Functor.id_obj, Iso.symm_hom, curriedTensor_map_app,
          curriedTensor_obj_obj, tensorPure, LinearTensor.prodMap]
      | tmul f g =>
        have square := associator_inv_naturality f g (𝟙 B)
        simp only [tensorHom_id] at square
        exact square)

/-- An isomorphism `i : P ⋙ Z(pants) ≅ Z(pants) ⋙ Q` induces the map
`Z(copants) ⋙ P ⟶ Q ⋙ Z(copants)` of (25)/(26): first `η` is inserted, next `i` acts under
`Z(copants)`, and finally `ε` cancels the pair that is left.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def phi {D : ModularData.{w, u} k}
    {P : (cauchyTensor k D.S.carrier D.S.carrier).carrier ⥤
      (cauchyTensor k D.S.carrier D.S.carrier).carrier}
    {Q : D.S.carrier ⥤ D.S.carrier}
    (i : P ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ Q) :
    D.copants ⋙ P ⟶ Q ⋙ D.copants :=
  Functor.whiskerLeft (D.copants ⋙ P) D.mulCopants.unit
    ≫ Functor.whiskerLeft D.copants
      (Functor.whiskerRight i.hom D.copants)
    ≫ Functor.whiskerRight D.mulCopants.counit
      (Q ⋙ D.copants)

/-- The map `Q ⋙ Z(copants) ⟶ Z(copants) ⋙ P` of (31)/(32), which runs opposite to `phi`: first
`ε†` is inserted, next `i⁻¹` acts under `Z(copants)`, and finally `η†` cancels what is left.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def phiInv {D : ModularData.{w, u} k}
    {P : (cauchyTensor k D.S.carrier D.S.carrier).carrier ⥤
      (cauchyTensor k D.S.carrier D.S.carrier).carrier}
    {Q : D.S.carrier ⥤ D.S.carrier}
    (i : P ⋙ tensorLift k _ ≅ tensorLift k _ ⋙ Q) :
    Q ⋙ D.copants ⟶ D.copants ⋙ P :=
  Functor.whiskerRight D.copantsMul.unit (Q ⋙ D.copants)
    ≫ Functor.whiskerLeft D.copants
      (Functor.whiskerRight i.inv D.copants)
    ≫ Functor.whiskerLeft (D.copants ⋙ P)
      D.copantsMul.counit

/-- The composite `µ† ; µ`, an endomorphism of the identity functor of `S`. It factors through
`Z(cap)` and then `Z(cup)`, so it amounts to inserting a sphere.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def pmu (D : ModularData.{w, u} k) :
    𝟭 D.S.carrier ⟶ 𝟭 D.S.carrier := D.capUnit.unit ≫ D.unitCap.counit

/-- The endomorphism of `X` defined by a handle with `l` on its left leg and `r` on its right leg,
namely `ε† ; Z(pants)(l ⊗̂ r) ; ε`.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
def handle (D : ModularData.{w, u} k)
    (l r : 𝟭 D.S.carrier ⟶ 𝟭 D.S.carrier)
    (X : D.S.carrier) : X ⟶ X :=
  D.copantsMul.unit.app X
    ≫ (tensorLift k _).map
      ((cauchyTensor.endo k l r).app (D.copants.obj X))
    ≫ D.mulCopants.counit.app X

end ModularData

/-- A modular structure in `2Vect_k`. It consists of the data on the generators of `M` subject to
the remaining relations: the comparisons (25), (26) are inverse to (31), (32) respectively, and the
ribbon relation (27), pivotality (35) and modularity (36) hold. What is described here are the
representations of `M` alone. In the source the name also covers representations of presentations
obtained from `M` by adding generators or relations; among those, only the one that adds the
relation `IsAnomalyFree` is treated here. For an arbitrary symmetric monoidal bicategory the notion
is `CategoryTheory.Bicategory.ModularObjectData.IsModular`. The present version is spelled out for
linear categories, and it is not proved how the two compare.
See more: BDSV, §5, unnumbered (p. 31, prose).
Catalogue: qt-def-modular-structure-in-2vect-k. -/
structure ModularStructure
    extends ModularData.{w, u} k where
  /-- On the left leg, with `X ⊗ -`: the composite of (25) followed by (31) is trivial. -/
  phiL_phiInv (X : S.carrier) :
    toModularData.phi (toModularData.mulLeft X) ≫
      toModularData.phiInv (toModularData.mulLeft X) = 𝟙 _
  /-- On the left leg, with `X ⊗ -`: the composite of (31) followed by (25) is trivial. -/
  phiInv_phiL (X : S.carrier) :
    toModularData.phiInv (toModularData.mulLeft X) ≫
      toModularData.phi (toModularData.mulLeft X) = 𝟙 _
  /-- On the right leg, with `- ⊗ Y`: the composite of (26) followed by (32) is trivial. -/
  phiR_phiInv (Y : S.carrier) :
    toModularData.phi (toModularData.mulRight Y) ≫
      toModularData.phiInv (toModularData.mulRight Y) = 𝟙 _
  /-- On the right leg, with `- ⊗ Y`: the composite of (32) followed by (26) is trivial. -/
  phiInv_phiR (Y : S.carrier) :
    toModularData.phiInv (toModularData.mulRight Y) ≫
      toModularData.phi (toModularData.mulRight Y) = 𝟙 _
  /-- The ribbon relation (27): once the pants are capped off, twisting the first input by `θ`
  agrees with twisting the second. -/
  ribbon (X Y : S.carrier) :
    cap.map ((BalancedCategory.twist X).hom ▷ Y) = cap.map (X ◁ (BalancedCategory.twist Y).hom)
  /-- Pivotality (35): inserting `µ†µ` on the right leg of the handle and capping off gives the
  identity. -/
  pivotal :
    cap.map (toModularData.handle (𝟙 _) toModularData.pmu (𝟙_ _)) = 𝟙 _
  /-- Pivotality (35)z: the mirrored relation, where `µ†µ` is inserted on the left leg. -/
  pivotal' :
    cap.map (toModularData.handle toModularData.pmu (𝟙 _) (𝟙_ _)) = 𝟙 _
  /-- Modularity (36): `µ†µ` equals the handle carrying `θ` on the left and `θ⁻¹` on the right. -/
  modular (X : S.carrier) :
    toModularData.handle toModularData.twist.hom toModularData.twist.inv X =
      toModularData.pmu.app X
  /-- Modularity (36)z: the mirrored relation, with `θ⁻¹` on the left and `θ` on the right. -/
  modular' (X : S.carrier) :
    toModularData.handle toModularData.twist.inv toModularData.twist.hom X =
      toModularData.pmu.app X

variable {k} in
/-- Anomaly-freeness (37): the 2-morphism `ε† θ ε` on the sphere `Z(cup) ⋙ Z(cap)` is the
identity. It is the natural transformation whose component at an object `V` of `Vect_k` is
`Z(cap)` of `ε† ; (θ ⊗̂ 𝟙) ; ε` at `Z(cup)(V)`, and every component is asked to be an identity.
Here `θ` is `twist`, the twist of the balanced structure carried by `ModularData`, on the left
leg. This is the added relation of the presentation `O`, read in a linear representation of `M`.
See more: BDSV, Definition 3.11.
Catalogue: qt-def-anomaly-free-modular-structure.
See more: bdsv-modular-categories-bordism p.19
See more: bdsv-modular-categories-bordism p.39
See more: bdsv-modular-categories-bordism p.19
Convention: `ε† θ ε` is read on the sphere, as a 2-endomorphism of `Z(cup) ⋙ Z(cap)` (the anomaly, a scalar): `θ` is on the left leg of the handle, and the components are those at the objects `Z(cup)(V)`, not at every object of `S`, where the twisted handle is not the identity in general. -/
def ModularStructure.IsAnomalyFree
    (N : ModularStructure.{w, u} k) :
    Prop :=
  ∀ W : (unitCategory k).carrier,
    N.cap.map (N.handle N.twist.hom (𝟙 _) (N.unit.obj W)) = 𝟙 _

end Bordism
