/-
The cells of monoidal homomorphisms and transformations, considered without their axioms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalTransformation

/-!
# Cells of monoidal homomorphisms and transformations

Constructions and computations with monoidal homomorphisms often produce the cells first and
prove the axioms afterwards. The records of this file hold such cells, with their naturality,
and state each axiom as a property of the record; a record that satisfies the axioms is the same
as a homomorphism or transformation (`MonoidalHomomorphism.ofData`,
`MonoidalHomomorphism.toMonoidalHomomorphismData`, and likewise for the other notions). They
are not homomorphisms or transformations by themselves.

It also defines the strictness of such cells and their pasted composites.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}

/-- The cells `(χ, ι, ω, γ, δ)` of a monoidal homomorphism on a homomorphism of bicategories,
with the naturality of `ω`, `γ`, `δ`; the axioms (HTA1), (HTA2) are not imposed.

Convention: this is only the record of the cells of a monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `MonoidalHomomorphism`; by `MonoidalHomomorphism.ofData` that is such a record satisfying (HTA1) and (HTA2). -/
structure MonoidalHomomorphismData (U : TensorUnit S) (U' : TensorUnit S') extends
    Pseudofunctor M M' where
  /-- The tensor comparison `χ`. -/
  χ : Bicategory.Equivalence ((toPseudofunctor.prod toPseudofunctor).comp S'.tensor)
    (S.tensor.comp toPseudofunctor)
  /-- The unit comparison `ι`. -/
  ι : Bicategory.Equivalence U'.unit (obj U.unit)
  /-- The associativity cell `ω_{A,B,C}`. -/
  ω (A B C : M) : TensorComparison.AssocCell χ.hom A B C
  /-- `ω` is natural in `(A, B, C)`. -/
  ω_naturality : TensorComparison.AssocCellNatural χ.hom ω
  /-- The left unit cell `γ_A`. -/
  γ (A : M) : TensorComparison.LeftUnitCell χ.hom ι.hom A
  /-- `γ` is natural in `A`. -/
  γ_naturality : TensorComparison.LeftUnitCellNatural χ.hom ι.hom γ
  /-- The right unit cell `δ_A`. -/
  δ (A : M) : TensorComparison.RightUnitCell χ.hom ι.hom A
  /-- `δ` is natural in `A`. -/
  δ_naturality : TensorComparison.RightUnitCellNatural χ.hom ι.hom δ

variable {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron}

/-- The cells of a braided monoidal homomorphism: those of a monoidal homomorphism and the
braiding cell `u`, natural in its two objects; no axiom is imposed.

Convention: this is only the record of the cells of a braided monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `BraidedMonoidalHomomorphism`; by `BraidedMonoidalHomomorphism.ofData` that is such a record satisfying (HTA1), (HTA2), (BHA1) and (BHA2). -/
structure BraidedMonoidalHomomorphismData {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    (Br : BraidedMonoidalBicategory S π hπ U ν)
    (Br' : BraidedMonoidalBicategory S' π' hπ' U' ν') extends
    MonoidalHomomorphismData U U' where
  /-- The braiding cell `u_{A,B}`. -/
  u (A B : M) : TensorComparison.BraidingCell χ.hom Br Br' A B
  /-- `u` is natural in `(A, B)`. -/
  u_naturality : TensorComparison.BraidingCellNatural χ.hom u

/-- The mate of `u_{B,A}` under the adjunctions `b′ ⊣ b′•` and `H b ⊣ H b•`, an invertible
2-cell from `b′•, χ` to `χ, H b•`. -/
def BraidedMonoidalHomomorphismData.uMate {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'} {Br : BraidedMonoidalBicategory S π hπ U ν}
    {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'} (H : BraidedMonoidalHomomorphismData Br Br')
    (A B : M) :
    Br'.braiding.bInvApp (H.obj B) (H.obj A) ≫ H.χ.hom.app (B, A) ≅
      H.χ.hom.app (A, B) ≫ H.map (Br.braiding.bInvApp B A) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ ((H.mapId _).symm ≪≫
    H.map₂Iso (show 𝟙 (S.tensorObj B A) ≅ Br.braiding.bApp B A ≫ Br.braiding.bInvApp B A from
      { hom := Br.braiding.unit.hom.as.app (B, A)
        inv := Br.braiding.unit.inv.as.app (B, A)
        hom_inv_id := congrArg (fun m => m.as.app (B, A)) Br.braiding.unit.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app (B, A)) Br.braiding.unit.inv_hom_id }) ≪≫
    H.mapComp _ _) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
  whiskerLeftIso _ (whiskerRightIso (H.u B A).symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso (Br'.braiding.bCounitIso (H.obj B) (H.obj A)) _ ≪≫ λ_ _

/-- The cells of a braided monoidal homomorphism that satisfy (SHA1); the other axioms are not
imposed.

Convention: this is only the record of the cells of a sylleptic monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `SyllepticMonoidalBicategory.Homomorphism`; by its `ofData` that is such a record satisfying (HTA1), (HTA2), (BHA1) and (BHA2). -/
structure SyllepticMonoidalHomomorphismData {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    (Sy : SyllepticMonoidalBicategory S π hπ U ν)
    (Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν') extends
    BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory where
  /-- The axiom (SHA1). -/
  sha1 : TensorComparison.SyllepsisCompatible χ.hom u

/-- `SyllepticMonoidalHomomorphismData` between symmetric monoidal bicategories.

Convention: this is only the record of the cells of a symmetric monoidal homomorphism, used before its axioms are checked, not the notion itself, which is `SymmetricMonoidalHomomorphism`, such a record satisfying (HTA1), (HTA2), (BHA1) and (BHA2). -/
abbrev SymmetricMonoidalHomomorphismData {U : TensorUnit S} {U' : TensorUnit S'}
    {ν : TwoUnitors U} {ν' : TwoUnitors U'}
    (Sm : SymmetricMonoidalBicategory S π hπ U ν)
    (Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν') :=
  SyllepticMonoidalHomomorphismData Sm.toSyllepticMonoidalBicategory
    Sm'.toSyllepticMonoidalBicategory

/-- The comparison `eqToHom h ⊗ 1 ≅ eqToHom _`, from `tensorIdIso`. -/
def TensorAssociator.tensorEqToHomLeft (T : TensorAssociator M) {X X' : M} (h : X = X')
    (Z : M) : T.tensorHom (eqToHom h) (𝟙 Z) ≅ eqToHom (congrArg (T.tensorObj · Z) h) := by
  subst h; exact T.tensorIdIso X Z

/-- The comparison `1 ⊗ eqToHom h ≅ eqToHom _`, from `tensorIdIso`. -/
def TensorAssociator.tensorEqToHomRight (T : TensorAssociator M) (Z : M) {X X' : M}
    (h : X = X') : T.tensorHom (𝟙 Z) (eqToHom h) ≅ eqToHom (congrArg (T.tensorObj Z ·) h) := by
  subst h; exact T.tensorIdIso Z X

/-- A 1-cell transported along equalities of its source and target. -/
def transportHom : {X X' Y Y' : M} → X = X' → Y = Y' → (X ⟶ Y) → (X' ⟶ Y')
  | _, _, _, _, rfl, rfl, x => x

/-- The square formed by a 1-cell, its transport and the two equalities, filled by unitors. -/
def transportSquare : {X X' Y Y' : M} → (e : X = X') → (e' : Y = Y') → (x : X ⟶ Y) →
    (x ≫ eqToHom e' ≅ eqToHom e ≫ transportHom e e' x)
  | _, _, _, _, rfl, rfl, x => idNat x

/-- A square with two sides identified with equalities is a transport square if the remaining
1-cell is the transport of the opposite one and the 2-cell is `transportSquare`, conjugated by
the identifications. -/
def IsTransportSquare {X X' Y Y' : M} {x : X ⟶ Y} {y : X' ⟶ Y'} {c : X ⟶ X'} {c' : Y ⟶ Y'}
    (e : X = X') (e' : Y = Y') (ec : c ≅ eqToHom e) (ec' : c' ≅ eqToHom e')
    (n : x ≫ c' ≅ c ≫ y) : Prop :=
  ∃ h : y = transportHom e e' x,
    n = whiskerLeftIso x ec' ≪≫ transportSquare e e' x ≪≫ whiskerRightIso ec.symm _ ≪≫
      whiskerLeftIso c (eqToIso h.symm)

variable {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}

/-- The cells of a symmetric monoidal homomorphism are *strict* if the homomorphism is strict,
`χ` and `ι` are identities, and the naturality of `χ` and the cells `u`, `ω`, `γ`, `δ` are the
coherence cells (`IsTransportSquare`). The chosen inverses of `χ` and `ι` are not constrained;
they are then isomorphic to identities. -/
structure SymmetricMonoidalHomomorphismData.IsStrict
    (H : SymmetricMonoidalHomomorphismData Sm Sm') : Prop where
  /-- The unit comparisons of `H` are identities. -/
  mapId_eq (a : M) : ∃ h, H.mapId a = eqToIso h
  /-- The composition comparisons of `H` are identities. -/
  mapComp_eq {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : ∃ h, H.mapComp f g = eqToIso h
  /-- `H` preserves the tensor of objects. -/
  tensor_obj (A B : M) : S'.tensorObj (H.obj A) (H.obj B) = H.obj (S.tensorObj A B)
  /-- `χ_{A,B}` is the identity 1-cell. -/
  χ_app (A B : M) : H.χ.hom.app (A, B) = eqToHom (tensor_obj A B)
  /-- The naturality 2-cell of `χ` at `(f, g)` is canonical, so `H(f ⊗ g)` is `Hf ⊗ Hg`. -/
  χ_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    IsTransportSquare (tensor_obj A B) (tensor_obj A' B') (eqToIso (χ_app A B))
      (eqToIso (χ_app A' B')) (tensorComparisonNat H.χ.hom f g)
  /-- `H` preserves the unit object. -/
  unit_obj : U'.unit = H.obj U.unit
  /-- `ι` is the identity 1-cell. -/
  ι_hom : H.ι.hom = eqToHom unit_obj
  /-- `u_{A,B}` is canonical, so `H(b_{A,B})` is `b′_{HA,HB}`. -/
  u_eq (A B : M) : IsTransportSquare (tensor_obj A B) (tensor_obj B A) (eqToIso (χ_app A B))
    (eqToIso (χ_app B A)) (H.u A B)
  /-- `ω_{A,B,C}` is canonical, so `H(a_{A,B,C})` is `a′_{HA,HB,HC}`. -/
  ω_eq (A B C : M) : IsTransportSquare
    ((congrArg (S'.tensorObj · (H.obj C)) (tensor_obj A B)).trans
      (tensor_obj (S.tensorObj A B) C))
    ((congrArg (S'.tensorObj (H.obj A) ·) (tensor_obj B C)).trans
      (tensor_obj A (S.tensorObj B C)))
    (whiskerRightIso (S'.tensorHomIso (eqToIso (χ_app A B)) (Iso.refl _) ≪≫
        S'.tensorEqToHomLeft (tensor_obj A B) _) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app _ C)) ≪≫ (eqToHomTransIso _ _).symm)
    (whiskerRightIso (S'.tensorHomIso (Iso.refl _) (eqToIso (χ_app B C)) ≪≫
        S'.tensorEqToHomRight _ (tensor_obj B C)) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app A _)) ≪≫ (eqToHomTransIso _ _).symm)
    ((H.ω A B C).symm ≪≫ (α_ _ _ _).symm)
  /-- `γ_A` is canonical, so `H(l_A)` is `l′_{HA}`. -/
  γ_eq (A : M) : IsTransportSquare
    ((congrArg (S'.tensorObj · (H.obj A)) unit_obj).trans (tensor_obj U.unit A)) rfl
    (whiskerRightIso (S'.tensorHomIso (eqToIso ι_hom) (Iso.refl _) ≪≫
        S'.tensorEqToHomLeft unit_obj _) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app U.unit A)) ≪≫ (eqToHomTransIso _ _).symm)
    (eqToIso (eqToHom_refl _ _).symm)
    (ρ_ _ ≪≫ H.γ A ≪≫ (α_ _ _ _).symm)
  /-- `δ_A` is canonical, so `H(r_A)` is `r′_{HA}`. -/
  δ_eq (A : M) : IsTransportSquare
    ((congrArg (S'.tensorObj (H.obj A) ·) unit_obj).trans (tensor_obj A U.unit)) rfl
    (whiskerRightIso (S'.tensorHomIso (Iso.refl _) (eqToIso ι_hom) ≪≫
        S'.tensorEqToHomRight _ unit_obj) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app A U.unit)) ≪≫ (eqToHomTransIso _ _).symm)
    (eqToIso (eqToHom_refl _ _).symm)
    (ρ_ _ ≪≫ (H.δ A).symm ≪≫ (α_ _ _ _).symm)

namespace MonoidalHomomorphismData

variable (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The component `χ_{A,B} : HA ⊗′ HB ⟶ H(A ⊗ B)`. -/
abbrev χApp (A B : M) : S'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (S.tensorObj A B) :=
  TensorComparison.χApp H.χ.hom A B

/-- The pseudonaturality 2-cell of `χ`. -/
def χNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (H.map f) (H.map g) ≫ H.χApp A' B' ≅ H.χApp A B ≫ H.map (S.tensorHom f g) :=
  TensorComparison.χNat H.χ.hom f g

/-- The printed associativity cell, the inverse of the field `ω`. -/
def ωFig (A B C : M) :
    S'.assocApp (H.obj A) (H.obj B) (H.obj C) ≫ S'.tensorHom (𝟙 (H.obj A)) (H.χApp B C) ≫
        H.χApp A (S.tensorObj B C) ≅
      S'.tensorHom (H.χApp A B) (𝟙 (H.obj C)) ≫ H.χApp (S.tensorObj A B) C ≫
        H.map (S.assocApp A B C) :=
  TensorComparison.ωFig H.χ.hom H.ω A B C

/-- The printed left unit cell, the inverse of the field `γ`. -/
def γFig (A : M) :
    S'.tensorHom H.ι.hom (𝟙 (H.obj A)) ≫ H.χApp U.unit A ≫ H.map (U.lApp A) ≅
      U'.lApp (H.obj A) :=
  TensorComparison.γFig H.χ.hom H.ι.hom H.γ A

/-- The printed right unit cell, the mate of the field `δ`. -/
def δFig (A : M) :
    H.map (U.rInvApp A) ≅
      U'.rInvApp (H.obj A) ≫ S'.tensorHom (𝟙 (H.obj A)) H.ι.hom ≫ H.χApp A U.unit :=
  TensorComparison.δFig H.χ.hom H.ι.hom H.δ A

/-- The path at which both sides of (HTA1) start. -/
abbrev hta1Source (A B C D : M) :
    S'.tensorObj (S'.tensorObj (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C)) (H.obj D) ⟶
      H.obj (S.tensorObj A (S.tensorObj B (S.tensorObj C D))) :=
  TensorComparison.hta1Source H.χ.hom A B C D

/-- The path at which both sides of (HTA1) end. -/
abbrev hta1Target (A B C D : M) :
    S'.tensorObj (S'.tensorObj (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C)) (H.obj D) ⟶
      H.obj (S.tensorObj A (S.tensorObj B (S.tensorObj C D))) :=
  TensorComparison.hta1Target H.χ.hom A B C D

/-- The path at which both sides of (HTA2) start. -/
abbrev hta2Source (A B : M) : S'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (S.tensorObj A B) :=
  TensorComparison.hta2Source H.χ.hom U A B

/-- The side of (HTA1) through the pentagonator of the target. -/
def hta1Left (π' : Pentagonator S') (A B C D : M) :
    H.hta1Source A B C D ⟶ H.hta1Target A B C D :=
  TensorComparison.hta1Left H.χ.hom H.ω π' A B C D

/-- The side of (HTA1) through the image of the pentagonator of the source. -/
def hta1Right (π : Pentagonator S) (A B C D : M) :
    H.hta1Source A B C D ⟶ H.hta1Target A B C D :=
  TensorComparison.hta1Right H.χ.hom H.ω π A B C D

/-- The side of (HTA2) through the middle 2-unitor of the target. -/
def hta2Left (ν' : TwoUnitors U') (A B : M) : H.hta2Source A B ⟶ H.χApp A B :=
  TensorComparison.hta2Left H.χ.hom H.ι.hom H.ω H.γ H.δ ν' A B

/-- The side of (HTA2) through the image of the middle 2-unitor of the source. -/
def hta2Right (ν : TwoUnitors U) (A B : M) : H.hta2Source A B ⟶ H.χApp A B :=
  TensorComparison.hta2Right H.χ.hom ν A B

/-- The axiom (HTA1) for the cells of a record. -/
def HTA1 (MB : MonoidalBicategory M) (MB' : MonoidalBicategory M')
    (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) : Prop :=
  TensorComparison.HTA1 H.χ.hom H.ω MB.pentagonator MB'.pentagonator

/-- The axiom (HTA2) for the cells of a record. -/
def HTA2 (MB : MonoidalBicategory M) (MB' : MonoidalBicategory M')
    (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit) : Prop :=
  TensorComparison.HTA2 H.χ.hom H.ι.hom H.ω H.γ H.δ MB.twoUnitors MB'.twoUnitors

/-- The tensor comparison `χ_K, K(χ_H)` of a composite. -/
abbrev compTensorApp (A B : M) :
    S''.tensorObj (K.obj (H.obj A)) (K.obj (H.obj B)) ⟶ K.obj (H.obj (S.tensorObj A B)) :=
  K.χ.hom.app (H.obj A, H.obj B) ≫ K.map (H.χ.hom.app (A, B))

/-- The pseudonaturality 2-cell of the tensor comparison of a composite. -/
def compTensorNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S''.tensorHom (K.map (H.map f)) (K.map (H.map g)) ≫ H.compTensorApp K A' B' ≅
      H.compTensorApp K A B ≫ K.map (H.map (S.tensorHom f g)) :=
  pasteNat (tensorComparisonNat K.χ.hom (H.map f) (H.map g))
    (K.mapSquare (tensorComparisonNat H.χ.hom f g))

/-- The unit comparison `ι_K, K(ι_H)` of a composite, an adjoint equivalence. -/
def compUnit : Bicategory.Equivalence U''.unit (K.obj (H.obj U.unit)) :=
  Equivalence.mkOfAdjointifyCounit (f := K.ι.hom ≫ K.map H.ι.hom)
    (g := K.map H.ι.inv ≫ K.ι.inv)
    (K.ι.unit ≪≫ whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ ((K.mapId _).symm ≪≫
      K.map₂Iso H.ι.unit ≪≫ K.mapComp _ _)) _ ≪⊗≫ Iso.refl _)
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (K.map H.ι.inv) (whiskerRightIso K.ι.counit _ ≪≫ λ_ _) ≪≫
      (K.mapComp _ _).symm ≪≫ K.map₂Iso H.ι.counit ≪≫ K.mapId _)

/-- The associativity cell of a composite, pasted from `ω_K` and the image of `ω_H`. -/
def compAssoc (A B C : M) :
    S''.tensorHom (H.compTensorApp K A B) (𝟙 _) ≫ H.compTensorApp K (S.tensorObj A B) C ≫
        K.map (H.map (S.assocApp A B C)) ≅
      S''.assocApp _ _ _ ≫ S''.tensorHom (𝟙 _) (H.compTensorApp K B C) ≫
        H.compTensorApp K A (S.tensorObj B C) :=
  whiskerRightIso (S''.tensorHomIso (Iso.refl _) (λ_ _).symm ≪≫
    (tensorator S''.tensor _ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso (whiskerRightIso (S''.tensorHomIso (Iso.refl _)
    (K.mapId _).symm) _ ≪≫
      tensorComparisonNat K.χ.hom (H.χ.hom.app (A, B)) (𝟙 (H.obj C))) _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerLeftIso _ ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.ω A B C) ≪≫ K.mapComp₃ _ _ _) ≪≫
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (K.ω (H.obj A) (H.obj B) (H.obj C)) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso
    (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) (H.χ.hom.app (B, C))).symm _)) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso
    (whiskerLeftIso _ (S''.tensorHomIso (K.mapId _) (Iso.refl _)) ≪≫
      tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (λ_ _) (Iso.refl _)) _)

/-- The left unit cell of a composite, pasted from `γ_K` and the image of `γ_H`. -/
def compLeftUnit (A : M) : U''.lApp (K.obj (H.obj A)) ≅
    S''.tensorHom (K.ι.hom ≫ K.map H.ι.hom) (𝟙 _) ≫ H.compTensorApp K U.unit A ≫
      K.map (H.map (U.lApp A)) :=
  K.γ (H.obj A) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (K.map₂Iso (H.γ A) ≪≫ K.mapComp₃ _ _ _)) ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso
    (tensorComparisonNat K.χ.hom H.ι.hom (𝟙 (H.obj A))).symm _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerLeftIso _ (S''.tensorHomIso (Iso.refl _) (K.mapId _)) ≪≫
    tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _)) _ ≪≫
  whiskerLeftIso _ (α_ _ _ _).symm

/-- The right unit cell of a composite, pasted from `δ_K` and the image of `δ_H`. -/
def compRightUnit (A : M) : S''.tensorHom (𝟙 _) (K.ι.hom ≫ K.map H.ι.hom) ≫
    H.compTensorApp K A U.unit ≫ K.map (H.map (U.rApp A)) ≅ U''.rApp (K.obj (H.obj A)) :=
  whiskerRightIso (S''.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫
    (tensorator S''.tensor _ _ _ _).symm ≪≫
    whiskerLeftIso _ (S''.tensorHomIso (K.mapId _).symm (Iso.refl _))) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
  whiskerLeftIso _ (whiskerRightIso (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) H.ι.hom) _) ≪≫
  whiskerLeftIso _ (α_ _ _ _) ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.δ A))) ≪≫
  K.δ (H.obj A)

/-- The mate `ω*` of `ω` under the adjoint equivalences of the associators. -/
def ωStar (A B C : M) :
    S'.tensorHom (𝟙 (H.obj A)) (H.χ.hom.app (B, C)) ≫ H.χ.hom.app (A, S.tensorObj B C) ≫
        H.map (S.assocInvApp A B C) ≅
      S'.assocInvApp (H.obj A) (H.obj B) (H.obj C) ≫
        S'.tensorHom (H.χ.hom.app (A, B)) (𝟙 (H.obj C)) ≫ H.χ.hom.app (S.tensorObj A B, C) :=
  TensorComparison.ωStar H.χ.hom H.ω A B C

end MonoidalHomomorphismData

/-- The braiding cell of a composite, pasted from `u_K` and the image of `u_H`. -/
def BraidedMonoidalHomomorphismData.compBraid {π'' : Pentagonator S''}
    {hπ'' : π''.Associahedron}
    {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
    {Br'' : BraidedMonoidalBicategory S'' π'' hπ'' U'' ν''}
    (H : BraidedMonoidalHomomorphismData Br Br')
    (K : BraidedMonoidalHomomorphismData Br' Br'') (A B : M) :
    Br''.braiding.bApp (K.obj (H.obj A)) (K.obj (H.obj B)) ≫
        H.compTensorApp K.toMonoidalHomomorphismData B A ≅
      H.compTensorApp K.toMonoidalHomomorphismData A B ≫
        K.map (H.map (Br.braiding.bApp A B)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (K.u (H.obj A) (H.obj B)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (K.mapSquare (H.u A B)) ≪≫ (α_ _ _ _).symm

namespace BraidedMonoidalHomomorphismData

variable {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

/-- The side of (BHA1) through the image of the hexagonator of the source. -/
def bha1a (H : BraidedMonoidalHomomorphismData Br Br') (A B C : M) :
    S'.tensorHom (H.χ.hom.app (A, B)) (𝟙 (H.obj C)) ≫ H.χ.hom.app (S.tensorObj A B, C) ≫
        H.map (S.tensorHom (Br.braiding.bApp A B) (𝟙 C)) ≫ H.map (S.assocApp B A C) ≫
        H.map (S.tensorHom (𝟙 B) (Br.braiding.bApp A C)) ≅
      S'.assocApp (H.obj A) (H.obj B) (H.obj C) ≫
        Br'.braiding.bApp (H.obj A) (S'.tensorObj (H.obj B) (H.obj C)) ≫
        S'.assocApp (H.obj B) (H.obj C) (H.obj A) ≫
        S'.tensorHom (𝟙 (H.obj B)) (H.χ.hom.app (C, A)) ≫ H.χ.hom.app (B, S.tensorObj C A) :=
  TensorComparison.bha1a H.χ.hom H.ω H.u A B C

/-- The side of (BHA1) through the hexagonator of the target. -/
def bha1b (H : BraidedMonoidalHomomorphismData Br Br') (A B C : M) :
    S'.tensorHom (H.χ.hom.app (A, B)) (𝟙 (H.obj C)) ≫ H.χ.hom.app (S.tensorObj A B, C) ≫
        H.map (S.tensorHom (Br.braiding.bApp A B) (𝟙 C)) ≫ H.map (S.assocApp B A C) ≫
        H.map (S.tensorHom (𝟙 B) (Br.braiding.bApp A C)) ≅
      S'.assocApp (H.obj A) (H.obj B) (H.obj C) ≫
        Br'.braiding.bApp (H.obj A) (S'.tensorObj (H.obj B) (H.obj C)) ≫
        S'.assocApp (H.obj B) (H.obj C) (H.obj A) ≫
        S'.tensorHom (𝟙 (H.obj B)) (H.χ.hom.app (C, A)) ≫ H.χ.hom.app (B, S.tensorObj C A) :=
  TensorComparison.bha1b H.χ.hom H.ω H.u A B C

/-- The axiom (BHA1) for the cells of a record. -/
def BHA1 (H : BraidedMonoidalHomomorphismData Br Br') : Prop :=
  ∀ A B C : M, (TensorComparison.bha1a H.χ.hom H.ω H.u A B C).hom =
    (TensorComparison.bha1b H.χ.hom H.ω H.u A B C).hom

/-- The side of (BHA2) through the image of the hexagonator of the source. -/
def bha2a (H : BraidedMonoidalHomomorphismData Br Br') (A B C : M) :
    S'.tensorHom (𝟙 (H.obj A)) (H.χ.hom.app (B, C)) ≫ H.χ.hom.app (A, S.tensorObj B C) ≫
        H.map (S.tensorHom (𝟙 A) (Br.braiding.bApp B C)) ≫ H.map (S.assocInvApp A C B) ≫
        H.map (S.tensorHom (Br.braiding.bApp A C) (𝟙 B)) ≅
      S'.assocInvApp (H.obj A) (H.obj B) (H.obj C) ≫
        Br'.braiding.bApp (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) ≫
        S'.assocInvApp (H.obj C) (H.obj A) (H.obj B) ≫
        S'.tensorHom (H.χ.hom.app (C, A)) (𝟙 (H.obj B)) ≫ H.χ.hom.app (S.tensorObj C A, B) :=
  TensorComparison.bha2a H.χ.hom H.ω H.u A B C

/-- The side of (BHA2) through the hexagonator of the target. -/
def bha2b (H : BraidedMonoidalHomomorphismData Br Br') (A B C : M) :
    S'.tensorHom (𝟙 (H.obj A)) (H.χ.hom.app (B, C)) ≫ H.χ.hom.app (A, S.tensorObj B C) ≫
        H.map (S.tensorHom (𝟙 A) (Br.braiding.bApp B C)) ≫ H.map (S.assocInvApp A C B) ≫
        H.map (S.tensorHom (Br.braiding.bApp A C) (𝟙 B)) ≅
      S'.assocInvApp (H.obj A) (H.obj B) (H.obj C) ≫
        Br'.braiding.bApp (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) ≫
        S'.assocInvApp (H.obj C) (H.obj A) (H.obj B) ≫
        S'.tensorHom (H.χ.hom.app (C, A)) (𝟙 (H.obj B)) ≫ H.χ.hom.app (S.tensorObj C A, B) :=
  TensorComparison.bha2b H.χ.hom H.ω H.u A B C

/-- The axiom (BHA2) for the cells of a record. -/
def BHA2 (H : BraidedMonoidalHomomorphismData Br Br') : Prop :=
  ∀ A B C : M, (TensorComparison.bha2a H.χ.hom H.ω H.u A B C).hom =
    (TensorComparison.bha2b H.χ.hom H.ω H.u A B C).hom

end BraidedMonoidalHomomorphismData

/-- The cells `(θ, Π, M)` of a monoidal transformation, with the naturality of `Π`; the axioms
(MBTA1)–(MBTA3) are not imposed.

Convention: this is only the record of the cells of a monoidal transformation, used before its axioms are checked, not the notion itself, which is `MonoidalTransformation`; by `MonoidalTransformation.ofData` that is such a record satisfying (MBTA1)–(MBTA3). -/
structure MonoidalTransformationData (H₁ H₂ : MonoidalHomomorphismData U U') extends
    Pseudofunctor.StrongTrans H₁.toPseudofunctor H₂.toPseudofunctor where
  /-- The component `Π_{A,B}`. -/
  tensorMod (A B : M) : TensorComparison.TensorModCell H₁.χ.hom H₂.χ.hom toStrongTrans A B
  /-- `Π` is natural in `(A, B)`. -/
  tensorMod_naturality : TensorComparison.TensorModNatural toStrongTrans tensorMod
  /-- The unit cell `M`. -/
  unitMod : TensorComparison.UnitModCell H₁.ι.hom H₂.ι.hom toStrongTrans

/-- The cells of a monoidal transformation between braided cells that satisfy (BTA1); the
axioms (MBTA1)–(MBTA3) are not imposed.

Convention: this is only the record of the cells of a braided monoidal transformation, used before its axioms are checked, not the notion itself, which is `BraidedMonoidalTransformation`; by `BraidedMonoidalTransformation.ofData` that is such a record satisfying (MBTA1)–(MBTA3). -/
structure BraidedMonoidalTransformationData {Br : BraidedMonoidalBicategory S π hπ U ν}
    {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
    (H₁ H₂ : BraidedMonoidalHomomorphismData Br Br') extends
    MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData where
  /-- The axiom (BTA1). -/
  bta1 : TensorComparison.BraidingCompatible toStrongTrans tensorMod H₁.u H₂.u

/-- `BraidedMonoidalTransformationData` between symmetric cells. -/
abbrev SymmetricMonoidalTransformationData (H₁ H₂ : SymmetricMonoidalHomomorphismData Sm Sm') :=
  BraidedMonoidalTransformationData H₁.toBraidedMonoidalHomomorphismData
    H₂.toBraidedMonoidalHomomorphismData

/-- A modification between the transformations underlying two records, compatible with their
tensor and unit modifications. -/
structure MonoidalModification {H₁ H₂ : MonoidalHomomorphismData U U'}
    (θ θ' : MonoidalTransformationData H₁ H₂) extends
    Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans where
  /-- `m` is compatible with the two tensor modifications. -/
  tensor_comm (A B : M) : S'.tensor.map₂ (app A ×ₘ app B) ▷ H₂.χ.hom.app (A, B) ≫
    (θ'.tensorMod A B).hom = (θ.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ app (S.tensorObj A B)
  /-- `m` is compatible with the two unit modifications. -/
  unit_comm : H₁.ι.hom ◁ app U.unit ≫ θ'.unitMod.hom = θ.unitMod.hom

namespace MonoidalTransformationData

variable {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- The tensor modification of a composite: split the tensor, then the two modifications. -/
def compTensorMod (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃)
    (A B : M) :
    S'.tensorHom (θ.app A ≫ θ'.app A) (θ.app B ≫ θ'.app B) ≫ H₃.χ.hom.app (A, B) ≅
      H₁.χ.hom.app (A, B) ≫ θ.app (S.tensorObj A B) ≫ θ'.app (S.tensorObj A B) :=
  whiskerRightIso (tensorator S'.tensor _ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (θ'.tensorMod A B) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (θ.tensorMod A B) _ ≪≫ α_ _ _ _

/-- The unit modification of a composite: the two unit modifications in turn. -/
def compUnitMod (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃) :
    H₁.ι.hom ≫ Pseudofunctor.StrongTrans.app
      (θ.toStrongTrans ≫ θ'.toStrongTrans : H₁.toPseudofunctor ⟶ H₃.toPseudofunctor) U.unit ≅
      H₃.ι.hom :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitMod _ ≪≫ θ'.unitMod

/-- The tensor modification with `θ ⊗ θ` split by the tensorator. -/
def splitTensorMod (θ : MonoidalTransformationData H₁ H₂) (A B : M) :
    S'.tensorHom (θ.app A) (𝟙 (H₁.obj B)) ≫ S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B) ≫
        H₂.χ.hom.app (A, B) ≅
      H₁.χ.hom.app (A, B) ≫ θ.app (S.tensorObj A B) :=
  TensorComparison.splitTensorMod θ.toStrongTrans θ.tensorMod A B

/-- The side of (MBTA1) through the associativity cell of the source. -/
def mbta1a (θ : MonoidalTransformationData H₁ H₂) (A B C : M) :
    S'.tensorHom (S'.tensorHom (θ.app A) (𝟙 (H₁.obj B))) (𝟙 (H₁.obj C)) ≫
        S'.tensorHom (S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B)) (𝟙 (H₁.obj C)) ≫
        S'.assocApp (H₂.obj A) (H₂.obj B) (H₁.obj C) ≫
        S'.tensorHom (𝟙 (H₂.obj A)) (S'.tensorHom (𝟙 (H₂.obj B)) (θ.app C)) ≫
        S'.assocInvApp (H₂.obj A) (H₂.obj B) (H₂.obj C) ≫
        S'.tensorHom (H₂.χ.hom.app (A, B)) (𝟙 (H₂.obj C)) ≫
        H₂.χ.hom.app (S.tensorObj A B, C) ≫ H₂.map (S.assocApp A B C) ≅
      S'.assocApp (H₁.obj A) (H₁.obj B) (H₁.obj C) ≫
        S'.tensorHom (𝟙 (H₁.obj A)) (H₁.χ.hom.app (B, C)) ≫
        H₁.χ.hom.app (A, S.tensorObj B C) ≫ θ.app (S.tensorObj A (S.tensorObj B C)) :=
  TensorComparison.mbta1a θ.toStrongTrans θ.tensorMod H₁.ω A B C

/-- The side of (MBTA1) through the associativity cell of the target. -/
def mbta1b (θ : MonoidalTransformationData H₁ H₂) (A B C : M) :
    S'.tensorHom (S'.tensorHom (θ.app A) (𝟙 (H₁.obj B))) (𝟙 (H₁.obj C)) ≫
        S'.tensorHom (S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B)) (𝟙 (H₁.obj C)) ≫
        S'.assocApp (H₂.obj A) (H₂.obj B) (H₁.obj C) ≫
        S'.tensorHom (𝟙 (H₂.obj A)) (S'.tensorHom (𝟙 (H₂.obj B)) (θ.app C)) ≫
        S'.assocInvApp (H₂.obj A) (H₂.obj B) (H₂.obj C) ≫
        S'.tensorHom (H₂.χ.hom.app (A, B)) (𝟙 (H₂.obj C)) ≫
        H₂.χ.hom.app (S.tensorObj A B, C) ≫ H₂.map (S.assocApp A B C) ≅
      S'.assocApp (H₁.obj A) (H₁.obj B) (H₁.obj C) ≫
        S'.tensorHom (𝟙 (H₁.obj A)) (H₁.χ.hom.app (B, C)) ≫
        H₁.χ.hom.app (A, S.tensorObj B C) ≫ θ.app (S.tensorObj A (S.tensorObj B C)) :=
  TensorComparison.mbta1b θ.toStrongTrans θ.tensorMod H₂.ω A B C

/-- The axiom (MBTA1) for the cells of a record. -/
def MBTA1 (θ : MonoidalTransformationData H₁ H₂) : Prop :=
  TensorComparison.MBTA1 θ.toStrongTrans θ.tensorMod H₁.ω H₂.ω

/-- The side of (MBTA2) through the left unit cell of the source. -/
def mbta2a (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    S'.tensorHom H₁.ι.hom (𝟙 (H₁.obj A)) ≫ S'.tensorHom (θ.app U.unit) (𝟙 (H₁.obj A)) ≫
        S'.tensorHom (𝟙 (H₂.obj U.unit)) (θ.app A) ≫ H₂.χ.hom.app (U.unit, A) ≫
        H₂.map (U.lApp A) ≅
      S'.tensorHom (𝟙 U'.unit) (θ.app A) ≫ U'.lApp (H₂.obj A) :=
  TensorComparison.mbta2a θ.toStrongTrans θ.tensorMod H₁.γ A

/-- The side of (MBTA2) through the left unit cell of the target. -/
def mbta2b (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    S'.tensorHom H₁.ι.hom (𝟙 (H₁.obj A)) ≫ S'.tensorHom (θ.app U.unit) (𝟙 (H₁.obj A)) ≫
        S'.tensorHom (𝟙 (H₂.obj U.unit)) (θ.app A) ≫ H₂.χ.hom.app (U.unit, A) ≫
        H₂.map (U.lApp A) ≅
      S'.tensorHom (𝟙 U'.unit) (θ.app A) ≫ U'.lApp (H₂.obj A) :=
  TensorComparison.mbta2b θ.toStrongTrans θ.unitMod H₂.γ A

/-- The axiom (MBTA2) for the cells of a record. -/
def MBTA2 (θ : MonoidalTransformationData H₁ H₂) : Prop :=
  TensorComparison.MBTA2 θ.toStrongTrans θ.tensorMod θ.unitMod H₁.γ H₂.γ

/-- The side of (MBTA3) through the right unit cell of the source, for the unitors
`A ⊗ 1 ⟶ A`. -/
def mbta3a (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ S'.tensorHom (𝟙 (H₂.obj A)) H₁.ι.hom ≫
        S'.tensorHom (𝟙 (H₂.obj A)) (θ.app U.unit) ≫ H₂.χ.hom.app (A, U.unit) ≫
        H₂.map (U.rApp A) ≅
      S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ U'.rApp (H₂.obj A) :=
  TensorComparison.mbta3a θ.toStrongTrans θ.tensorMod H₁.δ A

/-- The side of (MBTA3) through the right unit cell of the target, for the unitors
`A ⊗ 1 ⟶ A`. -/
def mbta3b (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ S'.tensorHom (𝟙 (H₂.obj A)) H₁.ι.hom ≫
        S'.tensorHom (𝟙 (H₂.obj A)) (θ.app U.unit) ≫ H₂.χ.hom.app (A, U.unit) ≫
        H₂.map (U.rApp A) ≅
      S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ U'.rApp (H₂.obj A) :=
  TensorComparison.mbta3b θ.toStrongTrans θ.unitMod H₂.δ A

/-- The axiom (MBTA3) for the cells of a record, in the form transposed to the unitors
`A ⊗ 1 ⟶ A`. -/
def MBTA3 (θ : MonoidalTransformationData H₁ H₂) : Prop :=
  TensorComparison.MBTA3 θ.toStrongTrans θ.tensorMod θ.unitMod H₁.δ H₂.δ

/-- The cells of a record form a monoidal transformation: (MBTA1)–(MBTA3) hold. -/
structure IsMonoidalTransformation (θ : MonoidalTransformationData H₁ H₂) : Prop where
  /-- (MBTA1). -/
  mbta1 : θ.MBTA1
  /-- (MBTA2). -/
  mbta2 : θ.MBTA2
  /-- (MBTA3). -/
  mbta3 : θ.MBTA3

end MonoidalTransformationData

/-- The cells of a braided record form a braided monoidal transformation: (MBTA1)–(MBTA3) hold
besides (BTA1), which the record has. -/
def BraidedMonoidalTransformationData.IsBraidedMonoidalTransformation
    {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
    {H₁ H₂ : BraidedMonoidalHomomorphismData Br Br'}
    (θ : BraidedMonoidalTransformationData H₁ H₂) : Prop :=
  θ.toMonoidalTransformationData.IsMonoidalTransformation

/-- The horizontal composite of two monoidal modifications, as a modification of the composite
transformations. -/
def MonoidalModification.hcomp {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}
    {θ ξ : MonoidalTransformationData H₁ H₂} {θ' ξ' : MonoidalTransformationData H₂ H₃}
    (m : MonoidalModification θ ξ) (m' : MonoidalModification θ' ξ') :
    Pseudofunctor.StrongTrans.Modification (θ.toStrongTrans ≫ θ'.toStrongTrans)
      (ξ.toStrongTrans ≫ ξ'.toStrongTrans) :=
  Pseudofunctor.StrongTrans.Modification.hcomp m.toModification m'.toModification

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

/-- The cells of a monoidal homomorphism. -/
def MonoidalHomomorphism.toMonoidalHomomorphismData (H : MonoidalHomomorphism MB MB') :
    MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit :=
  { H with }

/-- A monoidal homomorphism from cells that satisfy (HTA1) and (HTA2). -/
def MonoidalHomomorphism.ofData (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit)
    (h₁ : H.HTA1 MB MB') (h₂ : H.HTA2 MB MB') : MonoidalHomomorphism MB MB' :=
  { H with hta1 := h₁, hta2 := h₂ }

variable
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- The cells of a braided monoidal homomorphism. -/
def BraidedMonoidalHomomorphism.toBraidedMonoidalHomomorphismData
    (H : BraidedMonoidalHomomorphism Br Br') : BraidedMonoidalHomomorphismData Br Br' :=
  { H with }

/-- A braided monoidal homomorphism from cells that satisfy the four axioms. -/
def BraidedMonoidalHomomorphism.ofData (H : BraidedMonoidalHomomorphismData Br Br')
    (h₁ : H.toMonoidalHomomorphismData.HTA1 MB MB') (h₂ : H.toMonoidalHomomorphismData.HTA2 MB MB')
    (b₁ : H.BHA1) (b₂ : H.BHA2) : BraidedMonoidalHomomorphism Br Br' :=
  { H with hta1 := h₁, hta2 := h₂, bha1 := b₁, bha2 := b₂ }

variable
  {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Sy' : SyllepticMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- The cells of a sylleptic monoidal homomorphism. -/
def SyllepticMonoidalBicategory.Homomorphism.toSyllepticMonoidalHomomorphismData
    (H : Sy.Homomorphism Sy') : SyllepticMonoidalHomomorphismData Sy Sy' :=
  { H with }

/-- A sylleptic monoidal homomorphism from cells that satisfy the five axioms. -/
def SyllepticMonoidalBicategory.Homomorphism.ofData (H : SyllepticMonoidalHomomorphismData Sy Sy')
    (h₁ : H.toMonoidalHomomorphismData.HTA1 MB MB') (h₂ : H.toMonoidalHomomorphismData.HTA2 MB MB')
    (b₁ : H.toBraidedMonoidalHomomorphismData.BHA1)
    (b₂ : H.toBraidedMonoidalHomomorphismData.BHA2) : Sy.Homomorphism Sy' :=
  { H with hta1 := h₁, hta2 := h₂, bha1 := b₁, bha2 := b₂ }

/-- The braided cells `H` between sylleptic monoidal bicategories are *sylleptic* if they are the
cells of a sylleptic monoidal homomorphism. -/
def BraidedMonoidalHomomorphismData.IsSylleptic
    (H : BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory) : Prop :=
  ∃ K : Sy.Homomorphism Sy',
    K.toSyllepticMonoidalHomomorphismData.toBraidedMonoidalHomomorphismData = H

/-- The cells of a monoidal transformation. -/
def MonoidalTransformation.toMonoidalTransformationData {H₁ H₂ : MonoidalHomomorphism MB MB'}
    (θ : MonoidalTransformation H₁ H₂) :
    MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData :=
  { θ with }

/-- The cells of a monoidal transformation satisfy (MBTA1)–(MBTA3). -/
theorem MonoidalTransformation.isMonoidalTransformation {H₁ H₂ : MonoidalHomomorphism MB MB'}
    (θ : MonoidalTransformation H₁ H₂) :
    θ.toMonoidalTransformationData.IsMonoidalTransformation :=
  ⟨θ.mbta1, θ.mbta2, θ.mbta3⟩

/-- A monoidal transformation from cells that satisfy (MBTA1)–(MBTA3). -/
def MonoidalTransformation.ofData {H₁ H₂ : MonoidalHomomorphism MB MB'}
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData)
    (h : θ.IsMonoidalTransformation) : MonoidalTransformation H₁ H₂ :=
  { θ with mbta1 := h.mbta1, mbta2 := h.mbta2, mbta3 := h.mbta3 }

/-- The cells of a braided monoidal transformation. -/
def BraidedMonoidalTransformation.toBraidedMonoidalTransformationData
    {H₁ H₂ : BraidedMonoidalHomomorphism Br Br'} (θ : BraidedMonoidalTransformation H₁ H₂) :
    BraidedMonoidalTransformationData H₁.toBraidedMonoidalHomomorphismData
      H₂.toBraidedMonoidalHomomorphismData :=
  { θ with }

/-- A braided monoidal transformation from cells that satisfy (MBTA1)–(MBTA3). -/
def BraidedMonoidalTransformation.ofData {H₁ H₂ : BraidedMonoidalHomomorphism Br Br'}
    (θ : BraidedMonoidalTransformationData H₁.toBraidedMonoidalHomomorphismData
      H₂.toBraidedMonoidalHomomorphismData)
    (h : θ.IsBraidedMonoidalTransformation) : BraidedMonoidalTransformation H₁ H₂ :=
  { θ with mbta1 := h.mbta1, mbta2 := h.mbta2, mbta3 := h.mbta3 }

end CategoryTheory.Bicategory
