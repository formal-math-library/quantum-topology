import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Pointed
import Canon.Lemmas.Bicategory.ChaoticSymmetric
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA2
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Lemmas.Bicategory.ConnectedIntegerData
import Canon.Lemmas.Bicategory.DeloopFour
import Canon.Lemmas.Bicategory.DeloopFourCochain
import Canon.Lemmas.Bicategory.DeloopFourData
import Canon.Lemmas.Bicategory.DeloopFourPairing
import Canon.Lemmas.Bicategory.DeloopFourShifted
import Canon.Lemmas.Bicategory.DeloopFourStrict
import Canon.Lemmas.Bicategory.DeloopPermBoolIdentity
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.Bicategory.PrintedUnitAxiom
import Canon.Lemmas.Bicategory.SplitTensorMod
import Canon.Lemmas.Bicategory.StrictnessModels
import Canon.Lemmas.Bicategory.ThinSymmetric
import Canon.Lemmas.Bicategory.TwistedIntegerModel
import Canon.Lemmas.Bicategory.UMateNaturality
import Canon.Lemmas.Bicategory.WhiskeredTransformation
import Canon.Models.SymBicatWhisker
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.HomomorphismSanity

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'}
  {U : TensorUnit S} {U' : TensorUnit S'}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron}

section Braided

variable {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

/-- Into a locally subsingleton target, monoidal homomorphism data with any family
`u_{A,B} : b′ ≫ χ ≅ χ ≫ H(b)` are braided monoidal homomorphism data with that `u`. -/
theorem exists_braided_of_subsingleton (hs : ∀ (a b : M') (f g : a ⟶ b), Subsingleton (f ⟶ g))
    (H : MonoidalHomomorphismData U U')
    (u : ∀ A B : M, Br'.braiding.bApp (H.obj A) (H.obj B) ≫ H.χ.hom.app (B, A) ≅
      H.χ.hom.app (A, B) ≫ H.map (Br.braiding.bApp A B)) :
    ∃ K : BraidedMonoidalHomomorphismData Br Br', K.toMonoidalHomomorphismData = H :=
  ⟨⟨H, u, fun _ _ => (hs _ _ _ _).elim _ _⟩, rfl⟩

/-- Into a locally subsingleton target, monoidal transformation data between braided
homomorphism data are braided: (BTA1) holds. -/
theorem exists_braidedTransformation_of_subsingleton
    (hs : ∀ (a b : M') (f g : a ⟶ b), Subsingleton (f ⟶ g))
    {H₁ H₂ : BraidedMonoidalHomomorphismData Br Br'}
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData
      H₂.toMonoidalHomomorphismData) :
    ∃ θ' : BraidedMonoidalTransformationData H₁ H₂, θ'.toMonoidalTransformationData = θ :=
  ⟨⟨θ, fun _ _ => (hs _ _ _ _).elim _ _⟩, rfl⟩

end Braided

section Sylleptic

variable {Sy : SyllepticMonoidalBicategory S π hπ U ν}
  {Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν'}

/-- Into a locally subsingleton target, braided homomorphism data between sylleptic
bicategories satisfy (SHA1), so are sylleptic. -/
theorem exists_sylleptic_of_subsingleton (hs : ∀ (a b : M') (f g : a ⟶ b), Subsingleton (f ⟶ g))
    (H : BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory) :
    ∃ K : SyllepticMonoidalHomomorphismData Sy Sy', K.toBraidedMonoidalHomomorphismData = H :=
  ⟨⟨H, fun _ _ => (hs _ _ _ _).elim _ _⟩, rfl⟩

end Sylleptic

section Symmetric

variable {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}

/-- Into a locally subsingleton target, braided homomorphism data between symmetric monoidal
bicategories are symmetric monoidal homomorphism data. -/
theorem exists_symmetric_of_subsingleton (hs : ∀ (a b : M') (f g : a ⟶ b), Subsingleton (f ⟶ g))
    (H : BraidedMonoidalHomomorphismData Sm.toBraidedMonoidalBicategory
      Sm'.toBraidedMonoidalBicategory) :
    ∃ K : SymmetricMonoidalHomomorphismData Sm Sm', K.toBraidedMonoidalHomomorphismData = H :=
  exists_sylleptic_of_subsingleton hs H

variable {H : SymmetricMonoidalHomomorphismData Sm Sm'}

/-- A strict homomorphism preserves the tensor of 1-cells on the nose: `H(f ⊗ g)` is
`Hf ⊗ Hg` transported along `H(A) ⊗ H(B) = H(A ⊗ B)`. -/
theorem IsStrict.map_tensorHom (h : H.IsStrict) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    H.map (S.tensorHom f g) = transportHom (h.tensor_obj A B) (h.tensor_obj A' B')
      (S'.tensorHom (H.map f) (H.map g)) := by
  obtain ⟨e, -⟩ := h.χ_naturality f g
  exact e

/-- A strict homomorphism preserves the braiding on the nose. -/
theorem IsStrict.map_bApp (h : H.IsStrict) (A B : M) :
    H.map (Sm.braiding.bApp A B) = transportHom (h.tensor_obj A B) (h.tensor_obj B A)
      (Sm'.braiding.bApp (H.obj A) (H.obj B)) := by
  obtain ⟨e, -⟩ := h.u_eq A B
  exact e

/-- A strict homomorphism preserves the associator on the nose. -/
theorem IsStrict.map_assocApp (h : H.IsStrict) (A B C : M) :
    H.map (S.assocApp A B C) = transportHom
      ((congrArg (S'.tensorObj · (H.obj C)) (h.tensor_obj A B)).trans
        (h.tensor_obj (S.tensorObj A B) C))
      ((congrArg (S'.tensorObj (H.obj A) ·) (h.tensor_obj B C)).trans
        (h.tensor_obj A (S.tensorObj B C)))
      (S'.assocApp (H.obj A) (H.obj B) (H.obj C)) := by
  obtain ⟨e, -⟩ := h.ω_eq A B C
  exact e

end Symmetric

/-- The canonical cell of the identity data, `ρ ≪≫ λ⁻¹ : x ≫ 𝟙 ≅ 𝟙 ≫ x`, is a transport square
(the cells a non-strict identity homomorphism has). -/
theorem isTransportSquare_idNat {X Y : M'} (x : X ⟶ Y) :
    IsTransportSquare (x := x) (y := x) rfl rfl (Iso.refl (𝟙 X)) (Iso.refl (𝟙 Y)) (idNat x) :=
  ⟨rfl, Iso.ext <| by
    change (ρ_ x).hom ≫ (λ_ x).inv =
      x ◁ 𝟙 (𝟙 Y) ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ 𝟙 (𝟙 X) ▷ x ≫ 𝟙 X ◁ 𝟙 x
    simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]⟩

section Transformations

variable {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- The unit component of a monoidal transformation is determined by the unit comparisons:
`θ_I ≅ ι₁• ≫ ι₂`. -/
theorem unit_component (θ : MonoidalTransformationData H₁ H₂) :
    Nonempty (θ.app U.unit ≅ H₁.ι.inv ≫ H₂.ι.hom) :=
  ⟨(λ_ _).symm ≪≫ whiskerRightIso H₁.ι.counit.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ θ.unitMod⟩

/-- A square `t ≫ χ₂ ⟶ χ₁ ≫ s` with identity sides commutes (Fig. 2.14 for the identity). -/
private theorem square_id {X Y W Z : M'} {t : X ⟶ Y} {χ₂ : Y ⟶ Z} {χ₁ : X ⟶ W} {s : W ⟶ Z}
    (T : t ≫ χ₂ ⟶ χ₁ ≫ s) (p : t ⟶ t) (q : s ⟶ s) (hp : p = 𝟙 t) (hq : q = 𝟙 s) :
    p ▷ χ₂ ≫ T = T ≫ χ₁ ◁ q := by
  subst hp hq
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]

/-- The identity modification of monoidal transformation data is monoidal (Def. 2.8). -/
theorem id_isMonoidal (θ : MonoidalTransformationData H₁ H₂) :
    ∃ m : MonoidalModification θ θ,
      m.toModification = Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans :=
  ⟨⟨Pseudofunctor.StrongTrans.Modification.id _, fun _ _ =>
      square_id _ _ _ (S'.tensor.map₂_id _) rfl,
    by simp only [Pseudofunctor.StrongTrans.Modification.id, whiskerLeft_id, Category.id_comp]⟩,
    rfl⟩

/-- Into a locally subsingleton target every modification is monoidal. -/
theorem exists_monoidalModification_of_subsingleton
    (hs : ∀ (a b : M') (f g : a ⟶ b), Subsingleton (f ⟶ g))
    {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans) :
    ∃ n : MonoidalModification θ θ', n.toModification = m :=
  ⟨⟨m, fun _ _ => (hs _ _ _ _).elim _ _, (hs _ _ _ _).elim _ _⟩, rfl⟩

/-- The horizontal composite of identity monoidal modifications is the identity. -/
theorem hcomp_id {θ : MonoidalTransformationData H₁ H₂} {θ' : MonoidalTransformationData H₂ H₃}
    (m : MonoidalModification θ θ) (m' : MonoidalModification θ' θ')
    (hm : m.toModification = Pseudofunctor.StrongTrans.Modification.id θ.toStrongTrans)
    (hm' : m'.toModification = Pseudofunctor.StrongTrans.Modification.id θ'.toStrongTrans) :
    m.hcomp m' =
      Pseudofunctor.StrongTrans.Modification.id (θ.toStrongTrans ≫ θ'.toStrongTrans) := by
  ext a
  simp only [Pseudofunctor.StrongTrans.comp_app, MonoidalModification.hcomp,
    Pseudofunctor.StrongTrans.Modification.hcomp, hm, Pseudofunctor.StrongTrans.Modification.id,
    hm', Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, id_whiskerRight,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, whiskerLeft_id, Category.comp_id]

/-- Fig. 2.15 for the horizontal composite: `ι ◁ (m̃ ∗ m)_I ≫ M^{ξ̃ξ} = M^{θ̃θ}`. -/
theorem hcomp_unit_comm {θ ξ : MonoidalTransformationData H₁ H₂}
    {θ' ξ' : MonoidalTransformationData H₂ H₃}
    (m : MonoidalModification θ ξ) (m' : MonoidalModification θ' ξ') :
    H₁.ι.hom ◁ (m.hcomp m').app U.unit ≫ (ξ.compUnitMod ξ').hom = (θ.compUnitMod θ').hom := by
  show H₁.ι.hom ◁ (m.app U.unit ▷ θ'.app U.unit ≫ ξ.app U.unit ◁ m'.app U.unit) ≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ξ.unitMod _ ≪≫ ξ'.unitMod).hom =
    ((α_ _ _ _).symm ≪≫ whiskerRightIso θ.unitMod _ ≪≫ θ'.unitMod).hom
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, m.unit_comm,
    m'.unit_comm]

/-- The data `idMTD H` and `compMTD θ θ̃` of the tests `isMonoidalTransformation_idMTD` and
`isMonoidalTransformation_compMTD`: the identity transformation has the identity 1-cells as
components; the composite is that of Definition 2.10, with components `θ_A ≫ θ̃_A` and the
pasted cells `compTensorMod` (Fig. 2.16) and `compUnitMod` (Fig. 2.17). -/
theorem idMTD_compMTD_spec (H : MonoidalHomomorphismData U U')
    (θ : MonoidalTransformationData H₁ H₂) (θ' : MonoidalTransformationData H₂ H₃) :
    (∀ A : M, (SymBicatGeneral.idMTD H).app A = 𝟙 (H.obj A)) ∧
      (∀ A : M, (SymBicatGeneral.compMTD θ θ').app A = θ.app A ≫ θ'.app A) ∧
      (SymBicatGeneral.compMTD θ θ').tensorMod = θ.compTensorMod θ' ∧
      (SymBicatGeneral.compMTD θ θ').unitMod = θ.compUnitMod θ' :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- The cell `Π` with the type of Fig. 2.14, the field `tensorMod`, is recovered from the cell
with the type of Fig. 2.7, `splitTensorMod`: the two differ by the interchange isomorphism
`(θ_A ⊗ 1) ≫ (1 ⊗ θ_B) ≅ θ_A ⊗ θ_B` (the tensorator, then the unitors), whiskered by `χ̄_{A,B}`,
so that each of the two cells determines the other. -/
theorem tensorMod_eq_splitTensorMod (θ : MonoidalTransformationData H₁ H₂) (A B : M) :
    (θ.tensorMod A B).hom =
      (tensorator S'.tensor (θ.app A) (𝟙 (H₂.obj A)) (𝟙 (H₁.obj B)) (θ.app B) ≪≫
        S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app B))).inv ▷ H₂.χ.hom.app (A, B) ≫
      (α_ _ _ _).hom ≫ (θ.splitTensorMod A B).hom :=
  have core : ∀ {C : Type u₂} [Bicategory.{w₂, v₂} C] {a b c d : C} {f₁ : a ⟶ b} {f₂ : b ⟶ c}
      {g : a ⟶ c} {χ : c ⟶ d} {k : a ⟶ d} (X : f₁ ≫ f₂ ≅ g) (T : g ≫ χ ≅ k),
      T.hom = X.inv ▷ χ ≫ (α_ f₁ f₂ χ).hom ≫
        ((α_ f₁ f₂ χ).symm ≪≫ whiskerRightIso X χ ≪≫ T).hom := by
    intro C _ a b c d f₁ f₂ g χ k X T
    simp
  core _ (θ.tensorMod A B)

/-- The structure cell `δ`, typed for the right unitor `r : A ⊗ I → A`, is recovered from the
cell `δ⁻¹` of Figs. 2.12 and 2.13, typed for `r• : a → a ⊗ 1` (the inverse of `δFig`): the two
are transposes of each other under the adjunctions `r′ ⊣ r′•` and `H(r) ⊣ H(r•)`. -/
theorem δ_eq_transpose_δFig_inv (H : MonoidalHomomorphismData U U') (A : M) :
    (H.δ A).hom = (α_ _ _ _).inv ≫
      (H.mapAdjunction (U.rAdjunction A)).homEquiv₂.symm
        ((U'.rAdjunction (H.obj A)).homEquiv₁.symm (H.δFig A).inv) := by
  rw [MonoidalHomomorphismData.δFig_inv, PrintedUnitAxiom.transpose, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- (MBTA3), stated in this library for the right unitor `r : A ⊗ I → A`, is the axiom that
Figs. 2.12 and 2.13 draw for a right unitor `a → a ⊗ 1`, read as the adjoint inverse `r•`:
it holds exactly when the two printed pastings agree at every object. -/
theorem mbta3_iff_printed (θ : MonoidalTransformationData H₁ H₂) :
    θ.MBTA3 ↔ ∀ A : M, θ.mbta3aPrinted A = θ.mbta3bPrinted A :=
  forall_congr' fun A => θ.mbta3_iff_printed A

/-- A monoidal transformation in terms of the printed axioms: (MBTA1), (MBTA2), and the
equation of the two pastings of Figs. 2.12 and 2.13 at every object. -/
theorem isMonoidalTransformation_iff_printed (θ : MonoidalTransformationData H₁ H₂) :
    θ.IsMonoidalTransformation ↔
      θ.MBTA1 ∧ θ.MBTA2 ∧ ∀ A : M, θ.mbta3aPrinted A = θ.mbta3bPrinted A :=
  ⟨fun h => ⟨h.mbta1, h.mbta2, (mbta3_iff_printed θ).1 h.mbta3⟩,
    fun h => ⟨h.1, h.2.1, (mbta3_iff_printed θ).2 h.2.2⟩⟩

end Transformations

/-- Pointed modifications (§2.1) out of a pointed bicategory with a single object form a
subsingleton: the only component is the one at the basepoint, which is the identity. -/
theorem pointedModification_subsingleton {A : Type u₁} [Bicategory.{w₁, v₁} A]
    [Bicategory.Pointed A] [Subsingleton A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
    [Bicategory.Pointed B] {F G : PointedPseudofunctor A B}
    (σ θ : PointedPseudofunctor.PointedTrans F G) :
    Subsingleton (PointedPseudofunctor.PointedModification σ θ) := by
  constructor
  rintro ⟨Γ, hΓ⟩ ⟨Δ, hΔ⟩
  congr 1
  ext a
  obtain rfl : a = Bicategory.Pointed.pt := Subsingleton.elim _ _
  rw [hΓ, hΔ]

section LocallyContractible

variable {C : Type*} [Bicategory C] (hC : ∀ (a b : C) (f g : a ⟶ b), Unique (f ⟶ g))
include hC

/-- Two parallel 2-cells in a locally contractible bicategory are equal. -/
private theorem eq₂ {a b : C} {f g : a ⟶ b} (x y : f ⟶ g) : x = y :=
  ((hC a b f g).uniq x).trans ((hC a b f g).uniq y).symm

/-- Parallel 1-cells in a locally contractible bicategory are isomorphic. -/
private def iso₂ {a b : C} (f g : a ⟶ b) : f ≅ g :=
  ⟨(hC a b f g).default, (hC a b g f).default, eq₂ hC _ _, eq₂ hC _ _⟩

/-- A pair of 1-cells in a locally contractible bicategory is an equivalence. -/
private def equiv₁ {a b : C} (f : a ⟶ b) (g : b ⟶ a) : a ≌ b where
  hom := f
  inv := g
  unit := iso₂ hC _ _
  counit := iso₂ hC _ _
  left_triangle := Iso.ext (eq₂ hC _ _)

/-- Into a locally contractible target, strong transformations form a locally contractible
bicategory. -/
@[reducible] private def uniqueMod {B : Type*} [Bicategory B] {F G : B ⥤ᵖ C} (η θ : F ⟶ G) :
    Unique (η ⟶ θ) where
  default := ⟨{ app := fun _ => (hC _ _ _ _).default, naturality := fun _ => eq₂ hC _ _ }⟩
  uniq _ := Pseudofunctor.StrongTrans.homCategory.ext fun _ => eq₂ hC _ _

/-- Into a locally contractible target, components determine a strong transformation. -/
private def strongTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ C)
    (app : ∀ a, F.obj a ⟶ G.obj a) : F ⟶ G where
  app := app
  naturality _ := iso₂ hC _ _
  naturality_naturality _ := eq₂ hC _ _
  naturality_id _ := eq₂ hC _ _
  naturality_comp _ _ := eq₂ hC _ _

end LocallyContractible

/-- Non-vacuity: into a locally contractible target (exactly one 2-cell between parallel
1-cells), a pseudofunctor with object-level equivalences for `χ`, `ι` extends to monoidal
homomorphism data. -/
theorem nonempty_of_locallyContractible (hs : ∀ (a b : M') (f g : a ⟶ b), Unique (f ⟶ g))
    (F : M ⥤ᵖ M') (hχ : ∀ A B : M,
      Nonempty (S'.tensorObj (F.obj A) (F.obj B) ≌ F.obj (S.tensorObj A B)))
    (hι : Nonempty (U'.unit ≌ F.obj U.unit)) :
    ∃ H : MonoidalHomomorphismData U U', H.toPseudofunctor = F :=
  ⟨{ toPseudofunctor := F
     χ := equiv₁ (fun _ _ _ _ => uniqueMod hs _ _)
       (strongTrans hs _ _ fun p => (hχ p.1 p.2).some.hom)
       (strongTrans hs _ _ fun p => (hχ p.1 p.2).some.inv)
     ι := hι.some
     ω := fun _ _ _ => iso₂ hs _ _
     ω_naturality := fun _ _ _ => eq₂ hs _ _
     γ := fun _ => iso₂ hs _ _
     γ_naturality := fun _ => eq₂ hs _ _
     δ := fun _ => iso₂ hs _ _
     δ_naturality := fun _ => eq₂ hs _ _ }, rfl⟩

/-- The identity symmetric monoidal homomorphism data of a locally contractible symmetric monoidal
bicategory, with `χ`, `ι` identities, exist and are strict. -/
theorem id_isStrict_of_locallyContractible (hs : ∀ (a b : M) (f g : a ⟶ b), Unique (f ⟶ g))
    {Sm : SymmetricMonoidalBicategory S π hπ U ν} :
    ∃ H : SymmetricMonoidalHomomorphismData Sm Sm,
      H.toPseudofunctor = Pseudofunctor.id M ∧ H.IsStrict := by
  let H : SymmetricMonoidalHomomorphismData Sm Sm :=
    { toPseudofunctor := Pseudofunctor.id M
      χ := equiv₁ (fun _ _ _ _ => uniqueMod hs _ _)
        (strongTrans hs _ _ fun _ => 𝟙 _) (strongTrans hs _ _ fun _ => 𝟙 _)
      ι := Equivalence.id U.unit
      ω := fun _ _ _ => iso₂ hs _ _
      ω_naturality := fun _ _ _ => eq₂ hs _ _
      γ := fun _ => iso₂ hs _ _
      γ_naturality := fun _ => eq₂ hs _ _
      δ := fun _ => iso₂ hs _ _
      δ_naturality := fun _ => eq₂ hs _ _
      u := fun _ _ => iso₂ hs _ _
      u_naturality := fun _ _ => eq₂ hs _ _
      sha1 := fun _ _ => eq₂ hs _ _ }
  exact ⟨H, rfl,
    { mapId_eq := fun _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩
      mapComp_eq := fun _ _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩
      tensor_obj := fun _ _ => rfl
      χ_app := fun _ _ => rfl
      χ_naturality := fun _ _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩
      unit_obj := rfl
      ι_hom := rfl
      u_eq := fun _ _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩
      ω_eq := fun _ _ _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩
      γ_eq := fun _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩
      δ_eq := fun _ => ⟨rfl, Iso.ext (eq₂ hs _ _)⟩ }⟩

/-- Each component `χ_{A,B}` is the forward 1-cell of an equivalence in `M′`. -/
theorem exists_equivalence_χ_app (H : MonoidalHomomorphismData U U') (A B : M) :
    ∃ e : S'.tensorObj (H.obj A) (H.obj B) ≌ H.obj (S.tensorObj A B),
      e.hom = H.χ.hom.app (A, B) :=
  ⟨Equivalence.mkOfAdjointifyCounit (f := H.χ.hom.app (A, B)) (g := H.χ.inv.app (A, B))
    ⟨H.χ.unit.hom.as.app (A, B), H.χ.unit.inv.as.app (A, B),
      congrArg (fun m => m.as.app (A, B)) H.χ.unit.hom_inv_id,
      congrArg (fun m => m.as.app (A, B)) H.χ.unit.inv_hom_id⟩
    ⟨H.χ.counit.hom.as.app (A, B), H.χ.counit.inv.as.app (A, B),
      congrArg (fun m => m.as.app (A, B)) H.χ.counit.hom_inv_id,
      congrArg (fun m => m.as.app (A, B)) H.χ.counit.inv_hom_id⟩, rfl⟩

/-- The component at `(A, B)` of the counit `χ• ≫ χ ≅ 1`. -/
private def χCounitApp (H : MonoidalHomomorphismData U U') (A B : M) :
    H.χ.inv.app (A, B) ≫ H.χ.hom.app (A, B) ≅ 𝟙 (H.obj (S.tensorObj A B)) :=
  ⟨H.χ.counit.hom.as.app (A, B), H.χ.counit.inv.as.app (A, B),
    congrArg (fun m => m.as.app (A, B)) H.χ.counit.hom_inv_id,
    congrArg (fun m => m.as.app (A, B)) H.χ.counit.inv_hom_id⟩

/-- The component at `(A, B)` of the unit `1 ≅ χ ≫ χ•`. -/
private def χUnitApp (H : MonoidalHomomorphismData U U') (A B : M) :
    𝟙 (S'.tensorObj (H.obj A) (H.obj B)) ≅ H.χ.hom.app (A, B) ≫ H.χ.inv.app (A, B) :=
  ⟨H.χ.unit.hom.as.app (A, B), H.χ.unit.inv.as.app (A, B),
    congrArg (fun m => m.as.app (A, B)) H.χ.unit.hom_inv_id,
    congrArg (fun m => m.as.app (A, B)) H.χ.unit.inv_hom_id⟩

section Braided

variable {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

/-- Braided data preserve the braiding up to conjugation by `χ`:
`H(b_{A,B}) ≅ χ•_{A,B} ≫ b′_{HA,HB} ≫ χ_{B,A}`. -/
theorem nonempty_map_bApp_iso (H : BraidedMonoidalHomomorphismData Br Br') (A B : M) :
    Nonempty (H.map (Br.braiding.bApp A B) ≅
      H.χ.inv.app (A, B) ≫ Br'.braiding.bApp (H.obj A) (H.obj B) ≫ H.χ.hom.app (B, A)) :=
  ⟨(λ_ _).symm ≪≫ whiskerRightIso (χCounitApp H.toMonoidalHomomorphismData A B).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (H.u A B).symm⟩

/-- Into a locally contractible target, monoidal homomorphism data extend to braided data. -/
theorem exists_braided_of_locallyContractible
    (hs : ∀ (a b : M') (f g : a ⟶ b), Unique (f ⟶ g)) (H : MonoidalHomomorphismData U U') :
    ∃ K : BraidedMonoidalHomomorphismData Br Br', K.toMonoidalHomomorphismData = H :=
  ⟨⟨H, fun _ _ => iso₂ hs _ _, fun _ _ => eq₂ hs _ _⟩, rfl⟩

/-- Into a locally contractible target, the identity transformation of braided homomorphism
data carries braided monoidal transformation data. -/
theorem exists_id_braidedTransformation_of_locallyContractible
    (hs : ∀ (a b : M') (f g : a ⟶ b), Unique (f ⟶ g))
    (H : BraidedMonoidalHomomorphismData Br Br') :
    ∃ θ : BraidedMonoidalTransformationData H H,
      θ.toStrongTrans = Pseudofunctor.StrongTrans.id _ :=
  ⟨{ toStrongTrans := Pseudofunctor.StrongTrans.id _
     tensorMod := fun _ _ => iso₂ hs _ _
     tensorMod_naturality := fun _ _ => eq₂ hs _ _
     unitMod := iso₂ hs _ _
     bta1 := fun _ _ => eq₂ hs _ _ }, rfl⟩

end Braided

/-- If an equivalence's forward 1-cell is `eqToHom p`, its inverse is isomorphic to
`eqToHom p.symm`. -/
private theorem nonempty_inv_iso {X Y : M'} (p : X = Y) {f : X ⟶ Y} {g : Y ⟶ X}
    (c : g ≫ f ≅ 𝟙 Y) (hf : f = eqToHom p) : Nonempty (g ≅ eqToHom p.symm) := by
  subst p hf
  exact ⟨(ρ_ g).symm ≪≫ c⟩

/-- An adjoint equivalence whose forward 1-cell is `eqToHom p` is the identity adjoint
equivalence: there is exactly one 2-cell from its inverse to `eqToHom p.symm` that carries its
unit and its counit to the canonical ones. -/
private theorem existsUnique_inv_iso {X Y : M'} (p : X = Y) {f : X ⟶ Y} {g : Y ⟶ X}
    (η : 𝟙 X ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 Y)
    (tri : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm) (hf : f = eqToHom p) :
    ∃! e : g ≅ eqToHom p.symm,
      η ≪≫ whiskerRightIso (eqToIso hf) _ ≪≫ whiskerLeftIso _ e =
          eqToIso (eqToHom_refl X rfl).symm ≪≫ eqToHomTransIso p p.symm ∧
        ε = whiskerLeftIso _ (eqToIso hf) ≪≫ whiskerRightIso e _ ≪≫
          (eqToHomTransIso p.symm p).symm ≪≫ eqToIso (eqToHom_refl Y rfl) := by
  subst p hf
  suffices key : ∀ (η : 𝟙 X ≅ 𝟙 X ≫ g) (ε : g ≫ 𝟙 X ≅ 𝟙 X),
      leftZigzagIso η ε = λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm →
      ∃! e : g ≅ 𝟙 X, η ≪≫ whiskerLeftIso _ e = (λ_ _).symm ∧
        ε = whiskerRightIso e _ ≪≫ λ_ _ by
    show ∃! e : g ≅ 𝟙 X,
      η ≪≫ whiskerRightIso (Iso.refl (𝟙 X)) g ≪≫ whiskerLeftIso (𝟙 X) e =
          Iso.refl (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm ∧
        ε = whiskerLeftIso g (Iso.refl (𝟙 X)) ≪≫ whiskerRightIso e (𝟙 X) ≪≫
          (λ_ (𝟙 X)).symm.symm ≪≫ Iso.refl (𝟙 X)
    have hr : whiskerRightIso (Iso.refl (𝟙 X)) g = Iso.refl _ := by ext; simp
    have hl : whiskerLeftIso g (Iso.refl (𝟙 X)) = Iso.refl _ := by ext; simp
    simpa [hr, hl] using key η ε tri
  intro η ε tri
  have ht : η.hom ▷ 𝟙 X ⊗≫ 𝟙 X ◁ ε.hom = (λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv := by
    simpa [leftZigzagIso, bicategoricalIsoComp, bicategoricalComp] using congrArg Iso.hom tri
  refine ⟨(ρ_ g).symm ≪≫ ε, ⟨Iso.ext ?_, Iso.ext ?_⟩, fun e he => Iso.ext ?_⟩
  · calc η.hom ≫ 𝟙 X ◁ ((ρ_ g).inv ≫ ε.hom)
        = (ρ_ (𝟙 X)).inv ≫ (η.hom ▷ 𝟙 X ⊗≫ 𝟙 X ◁ ε.hom) := by bicategory
      _ = (λ_ (𝟙 X)).inv := by rw [ht]; bicategory
  · simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    bicategory
  · simp only [Iso.trans_hom, Iso.symm_hom, he.2, whiskerRightIso_hom]
    bicategory

section Symmetric

variable {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {H : SymmetricMonoidalHomomorphismData Sm Sm'}

/-- `ι` is the identity adjoint equivalence: there is exactly one 2-cell from `ι•` to the
identity that carries the unit and the counit of `ι` to the canonical ones. -/
theorem IsStrict.existsUnique_ι_inv_iso (h : H.IsStrict) :
    ∃! e : H.ι.inv ≅ eqToHom h.unit_obj.symm,
      H.ι.unit ≪≫ whiskerRightIso (eqToIso h.ι_hom) _ ≪≫ whiskerLeftIso _ e =
          eqToIso (eqToHom_refl _ rfl).symm ≪≫ eqToHomTransIso h.unit_obj h.unit_obj.symm ∧
        H.ι.counit = whiskerLeftIso _ (eqToIso h.ι_hom) ≪≫ whiskerRightIso e _ ≪≫
          (eqToHomTransIso h.unit_obj.symm h.unit_obj).symm ≪≫ eqToIso (eqToHom_refl _ rfl) :=
  existsUnique_inv_iso h.unit_obj H.ι.unit H.ι.counit H.ι.left_triangle h.ι_hom

/-- `χ_{A,B}` is the identity adjoint equivalence: there is exactly one 2-cell from `χ•_{A,B}`
to the identity that carries the unit and the counit of `χ` at `(A, B)` to the canonical ones. -/
theorem IsStrict.existsUnique_χ_inv_iso (h : H.IsStrict) (A B : M) :
    ∃! e : H.χ.inv.app (A, B) ≅ eqToHom (h.tensor_obj A B).symm,
      χUnitApp H.toMonoidalHomomorphismData A B ≪≫ whiskerRightIso (eqToIso (h.χ_app A B)) _ ≪≫
            whiskerLeftIso _ e =
          eqToIso (eqToHom_refl _ rfl).symm ≪≫
            eqToHomTransIso (h.tensor_obj A B) (h.tensor_obj A B).symm ∧
        χCounitApp H.toMonoidalHomomorphismData A B =
          whiskerLeftIso _ (eqToIso (h.χ_app A B)) ≪≫ whiskerRightIso e _ ≪≫
          (eqToHomTransIso (h.tensor_obj A B).symm (h.tensor_obj A B)).symm ≪≫
          eqToIso (eqToHom_refl _ rfl) :=
  existsUnique_inv_iso (h.tensor_obj A B) _ _
    (Iso.ext (congrArg (fun m => m.hom.as.app (A, B)) H.χ.left_triangle)) (h.χ_app A B)

/-- For strict data the chosen inverse `ι•` is isomorphic to the identity 1-cell. -/
theorem IsStrict.nonempty_ι_inv_iso (h : H.IsStrict) :
    Nonempty (H.ι.inv ≅ eqToHom h.unit_obj.symm) :=
  nonempty_inv_iso h.unit_obj H.ι.counit h.ι_hom

/-- For strict data the chosen inverse `χ•_{A,B}` is isomorphic to the identity 1-cell. -/
theorem IsStrict.nonempty_χ_inv_iso (h : H.IsStrict) (A B : M) :
    Nonempty (H.χ.inv.app (A, B) ≅ eqToHom (h.tensor_obj A B).symm) :=
  nonempty_inv_iso (h.tensor_obj A B) (χCounitApp H.toMonoidalHomomorphismData A B)
    (h.χ_app A B)

end Symmetric

section Transformations

variable {H₁ H₂ : MonoidalHomomorphismData U U'}

/-- Into a locally contractible target, the identity transformation carries monoidal
transformation data. -/
theorem exists_id_monoidalTransformation_of_locallyContractible
    (hs : ∀ (a b : M') (f g : a ⟶ b), Unique (f ⟶ g)) (H : MonoidalHomomorphismData U U') :
    ∃ θ : MonoidalTransformationData H H, θ.toStrongTrans = Pseudofunctor.StrongTrans.id _ :=
  ⟨{ toStrongTrans := Pseudofunctor.StrongTrans.id _
     tensorMod := fun _ _ => iso₂ hs _ _
     tensorMod_naturality := fun _ _ => eq₂ hs _ _
     unitMod := iso₂ hs _ _ }, rfl⟩

/-- Pointed behaviour (§2.1): the unit component of a monoidal modification is fixed by the unit
modifications, `ι₁ ◁ m_I = M ≫ M̃⁻¹`. -/
theorem monoidalModification_whiskerLeft_app_unit {θ θ' : MonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ θ') :
    H₁.ι.hom ◁ m.app U.unit = θ.unitMod.hom ≫ θ'.unitMod.inv := by
  rw [← m.unit_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Since `ι₁` is an equivalence, two monoidal modifications `θ ⇛ θ̃` have the same unit
component. -/
theorem monoidalModification_app_unit_eq {θ θ' : MonoidalTransformationData H₁ H₂}
    (m n : MonoidalModification θ θ') : m.app U.unit = n.app U.unit := by
  have h : H₁.ι.hom ◁ m.app U.unit = H₁.ι.hom ◁ n.app U.unit := by
    rw [monoidalModification_whiskerLeft_app_unit m,
      monoidalModification_whiskerLeft_app_unit n]
  have h2 : (H₁.ι.inv ≫ H₁.ι.hom) ◁ m.app U.unit = (H₁.ι.inv ≫ H₁.ι.hom) ◁ n.app U.unit := by
    rw [comp_whiskerLeft, comp_whiskerLeft, h]
  have h3 : 𝟙 _ ◁ m.app U.unit ≫ H₁.ι.counit.inv ▷ _ =
      𝟙 _ ◁ n.app U.unit ≫ H₁.ι.counit.inv ▷ _ := by
    rw [whisker_exchange, whisker_exchange, h2]
  rw [cancel_mono] at h3
  simpa using h3

end Transformations

section HComp

variable {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- The pasting behind Fig. 2.14 for horizontal composites, for abstract cells. -/
private theorem hcomp_tensor_aux {C : Type*} [Bicategory C] {x y z w v v' : C}
    {tθ tξ : x ⟶ y} {a b : x ⟶ z} {a' b' : z ⟶ y} {χ₁ : x ⟶ w} {χ₂ : z ⟶ v} {χ₃ : y ⟶ v'}
    {θ ξ : w ⟶ v} {θ' ξ' : v ⟶ v'} (μθ : tθ ≅ a ≫ a') (μξ : tξ ≅ b ≫ b')
    (X : a ⟶ b) (Y : a' ⟶ b') (Z : tθ ⟶ tξ) (hZ : Z = μθ.hom ≫ (X ▷ a' ≫ b ◁ Y) ≫ μξ.inv)
    (Pθ : a ≫ χ₂ ⟶ χ₁ ≫ θ) (Pξ : b ≫ χ₂ ⟶ χ₁ ≫ ξ) (Pθ' : a' ≫ χ₃ ⟶ χ₂ ≫ θ')
    (Pξ' : b' ≫ χ₃ ⟶ χ₂ ≫ ξ') (n : θ ⟶ ξ) (n' : θ' ⟶ ξ')
    (hm : X ▷ χ₂ ≫ Pξ = Pθ ≫ χ₁ ◁ n) (hm' : Y ▷ χ₃ ≫ Pξ' = Pθ' ≫ χ₂ ◁ n') :
    Z ▷ χ₃ ≫ μξ.hom ▷ χ₃ ≫ (α_ _ _ _).hom ≫ b ◁ Pξ' ≫ (α_ _ _ _).inv ≫ Pξ ▷ ξ' ≫
        (α_ _ _ _).hom =
      (μθ.hom ▷ χ₃ ≫ (α_ _ _ _).hom ≫ a ◁ Pθ' ≫ (α_ _ _ _).inv ≫ Pθ ▷ θ' ≫ (α_ _ _ _).hom) ≫
        χ₁ ◁ (n ▷ θ' ≫ ξ ◁ n') := by
  subst hZ
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_comp]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hm', whiskerLeft_comp_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, hm, comp_whiskerRight_assoc,
    ← associator_naturality_middle_assoc, ← associator_naturality_right]

/-- `hcomp_tensor_aux` with the middle cell the image under a pseudofunctor `T` of a horizontal
composite. -/
private theorem hcomp_tensor_aux' {D C : Type*} [Bicategory D] [Bicategory C] (T : D ⥤ᵖ C)
    {d₀ d₁ d₂ : D} {p r : d₀ ⟶ d₁} {q s : d₁ ⟶ d₂} (X : p ⟶ r) (Y : q ⟶ s) {w v v' : C}
    {χ₁ : T.obj d₀ ⟶ w} {χ₂ : T.obj d₁ ⟶ v} {χ₃ : T.obj d₂ ⟶ v'}
    {θ ξ : w ⟶ v} {θ' ξ' : v ⟶ v'}
    (Pθ : T.map p ≫ χ₂ ⟶ χ₁ ≫ θ) (Pξ : T.map r ≫ χ₂ ⟶ χ₁ ≫ ξ) (Pθ' : T.map q ≫ χ₃ ⟶ χ₂ ≫ θ')
    (Pξ' : T.map s ≫ χ₃ ⟶ χ₂ ≫ ξ') (n : θ ⟶ ξ) (n' : θ' ⟶ ξ')
    (hm : T.map₂ X ▷ χ₂ ≫ Pξ = Pθ ≫ χ₁ ◁ n) (hm' : T.map₂ Y ▷ χ₃ ≫ Pξ' = Pθ' ≫ χ₂ ◁ n') :
    T.map₂ (X ▷ q ≫ r ◁ Y) ▷ χ₃ ≫ (T.mapComp r s).hom ▷ χ₃ ≫ (α_ _ _ _).hom ≫ T.map r ◁ Pξ' ≫
        (α_ _ _ _).inv ≫ Pξ ▷ ξ' ≫ (α_ _ _ _).hom =
      ((T.mapComp p q).hom ▷ χ₃ ≫ (α_ _ _ _).hom ≫ T.map p ◁ Pθ' ≫ (α_ _ _ _).inv ≫
        Pθ ▷ θ' ≫ (α_ _ _ _).hom) ≫ χ₁ ◁ (n ▷ θ' ≫ ξ ◁ n') :=
  hcomp_tensor_aux (T.mapComp p q) (T.mapComp r s) _ _ _
    (by simp only [T.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc]) _ _ _ _ _ _ hm hm'

/-- Fig. 2.14 for the horizontal composite:
`⊗((m̃ ∗ m)_A, (m̃ ∗ m)_B) ▷ χ₃ ≫ Π^{ξ̃ξ} = Π^{θ̃θ} ≫ χ₁ ◁ (m̃ ∗ m)_{A⊗B}`. -/
theorem hcomp_tensor_comm {θ ξ : MonoidalTransformationData H₁ H₂}
    {θ' ξ' : MonoidalTransformationData H₂ H₃}
    (m : MonoidalModification θ ξ) (m' : MonoidalModification θ' ξ') (A B : M) :
    S'.tensor.map₂ ((m.hcomp m').app A ×ₘ (m.hcomp m').app B) ▷ H₃.χ.hom.app (A, B) ≫
        (ξ.compTensorMod ξ' A B).hom =
      (θ.compTensorMod θ' A B).hom ≫
        H₁.χ.hom.app (A, B) ◁ (m.hcomp m').app (S.tensorObj A B) := by
  exact hcomp_tensor_aux' S'.tensor (d₀ := (H₁.obj A, H₁.obj B)) (d₁ := (H₂.obj A, H₂.obj B))
    (d₂ := (H₃.obj A, H₃.obj B)) (m.app A ×ₘ m.app B) (m'.app A ×ₘ m'.app B)
    (θ.tensorMod A B).hom (ξ.tensorMod A B).hom (θ'.tensorMod A B).hom (ξ'.tensorMod A B).hom
    (m.app (S.tensorObj A B)) (m'.app (S.tensorObj A B)) (m.tensor_comm A B) (m'.tensor_comm A B)

end HComp

section Mate

variable {C : Type*} [Bicategory C] {P Q X Y : C} {l : Q ⟶ P} {r : P ⟶ Q} {χ : P ⟶ X}
  {χ' : Q ⟶ Y} {k : Y ⟶ X} {k' : X ⟶ Y} (ε : r ≫ l ⟶ 𝟙 P) (adj : k ⊣ k') (w : l ≫ χ ≅ χ' ≫ k)

/-- The mate of `w⁻¹` in the shape of `uMate`. -/
private abbrev mateHom : r ≫ χ' ⟶ χ ≫ k' :=
  (ρ_ _).inv ≫ (r ≫ χ') ◁ adj.unit ≫ (α_ _ _ _).hom ≫ r ◁ (α_ _ _ _).inv ≫
    r ◁ (w.inv ▷ k') ≫ r ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ ε ▷ (χ ≫ k') ≫ (λ_ _).hom

/-- The counit form of the mate correspondence. -/
private theorem mateHom_counit :
    mateHom ε adj w ▷ k ≫ (α_ _ _ _).hom ≫ χ ◁ adj.counit ≫ (ρ_ χ).hom =
      (α_ _ _ _).hom ≫ r ◁ w.inv ≫ (α_ _ _ _).inv ≫ ε ▷ χ ≫ (λ_ χ).hom := by
  calc _ = 𝟙 ((r ≫ χ') ≫ k) ⊗≫ r ◁ χ' ◁ adj.unit ▷ k ⊗≫ r ◁ w.inv ▷ (k' ≫ k) ⊗≫
        (ε ▷ (χ ≫ k' ≫ k) ≫ 𝟙 P ◁ χ ◁ adj.counit) ⊗≫ 𝟙 χ := by bicategory
    _ = 𝟙 ((r ≫ χ') ≫ k) ⊗≫ r ◁ χ' ◁ adj.unit ▷ k ⊗≫ r ◁ w.inv ▷ (k' ≫ k) ⊗≫
        ((r ≫ l) ◁ χ ◁ adj.counit ≫ ε ▷ (χ ≫ 𝟙 X)) ⊗≫ 𝟙 χ := by rw [whisker_exchange]
    _ = 𝟙 ((r ≫ χ') ≫ k) ⊗≫ r ◁ χ' ◁ adj.unit ▷ k ⊗≫
        (r ◁ (w.inv ▷ (k' ≫ k) ≫ (l ≫ χ) ◁ adj.counit)) ⊗≫ ε ▷ χ ⊗≫ 𝟙 χ := by bicategory
    _ = 𝟙 ((r ≫ χ') ≫ k) ⊗≫ r ◁ χ' ◁ adj.unit ▷ k ⊗≫
        (r ◁ ((χ' ≫ k) ◁ adj.counit ≫ w.inv ▷ 𝟙 X)) ⊗≫ ε ▷ χ ⊗≫ 𝟙 χ := by
        rw [whisker_exchange]
    _ = 𝟙 ((r ≫ χ') ≫ k) ⊗≫ r ◁ χ' ◁ leftZigzag adj.unit adj.counit ⊗≫ r ◁ w.inv ⊗≫
        ε ▷ χ ⊗≫ 𝟙 χ := by
        simp only [leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- McCrudden's form of (SHA1) is the full-twist form, for abstract cells. -/
private theorem sha1_aux {b : P ⟶ Q} {h : X ⟶ Y} (v : b ⟶ r) (u : b ≫ χ' ≅ χ ≫ h)
    (hv' : h ⟶ k') :
    v ▷ χ' ≫ mateHom ε adj w = u.hom ≫ χ ◁ hv' ↔
      (v ▷ l ≫ ε) ▷ χ ≫ (λ_ χ).hom = (α_ _ _ _).hom ≫ b ◁ w.hom ≫ (α_ _ _ _).inv ≫
        u.hom ▷ k ≫ (α_ _ _ _).hom ≫ χ ◁ (hv' ▷ k ≫ adj.counit) ≫ (ρ_ χ).hom := by
  have e : (v ▷ l ≫ ε) ▷ χ ≫ (λ_ χ).hom = (α_ _ _ _).hom ≫ b ◁ w.hom ≫ (α_ _ _ _).inv ≫
      adj.homEquiv₂.symm (v ▷ χ' ≫ mateHom ε adj w) :=
    calc _ = (v ▷ l) ▷ χ ≫ ((α_ _ _ _).hom ≫ r ◁ w.hom ≫ (α_ _ _ _).inv) ≫
          ((α_ _ _ _).hom ≫ r ◁ w.inv ≫ (α_ _ _ _).inv ≫ ε ▷ χ ≫ (λ_ χ).hom) := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
            Iso.hom_inv_id_assoc, comp_whiskerRight]
      _ = (v ▷ l) ▷ χ ≫ ((α_ _ _ _).hom ≫ r ◁ w.hom ≫ (α_ _ _ _).inv) ≫
          (mateHom ε adj w ▷ k ≫ (α_ _ _ _).hom ≫ χ ◁ adj.counit ≫ (ρ_ χ).hom) := by
          rw [mateHom_counit]
      _ = (α_ _ _ _).hom ≫ (v ▷ (l ≫ χ) ≫ r ◁ w.hom) ≫ (α_ _ _ _).inv ≫
          mateHom ε adj w ▷ k ≫ (α_ _ _ _).hom ≫ χ ◁ adj.counit ≫ (ρ_ χ).hom := by bicategory
      _ = _ := by rw [← whisker_exchange, Adjunction.homEquiv₂_symm_apply]; bicategory
  have e' : u.hom ▷ k ≫ (α_ _ _ _).hom ≫ χ ◁ (hv' ▷ k ≫ adj.counit) ≫ (ρ_ χ).hom =
      adj.homEquiv₂.symm (u.hom ≫ χ ◁ hv') := by
    rw [Adjunction.homEquiv₂_symm_apply]; bicategory
  rw [e, e', cancel_epi, cancel_epi, cancel_epi, adj.homEquiv₂.symm.apply_eq_iff_eq]

end Mate

section SyllepticV

variable {Sy : SyllepticMonoidalBicategory S π hπ U ν}
  {Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν'}

/-- The axiom (SHA1) in the form with the mate of `u` is the same as (SHA1) with the full twists
of the two syllepses. -/
theorem sha1_mate_iff_syllepsisCompatible
    (H : BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory) :
    (∀ A B : M, (Sy'.syllepsis.app (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (B, A) ≫
        (H.uMate A B).hom =
          (H.u A B).hom ≫ H.χ.hom.app (A, B) ◁ H.map₂ (Sy.syllepsis.app A B).hom) ↔
      TensorComparison.SyllepsisCompatible H.χ.hom H.u := by
  refine forall₂_congr fun A B => ?_
  have e : (H.mapComp (Sy.braiding.bApp A B) (Sy.braiding.bApp B A)).inv ≫
      H.map₂ (Sy.syllepsis.fullTwistIso A B).hom ≫ (H.mapId (S.tensorObj A B)).hom =
      H.map₂ (Sy.syllepsis.app A B).hom ▷ H.map (Sy.braiding.bApp B A) ≫
        (H.mapAdjunction (Sy.braiding.bAdjunction B A)).counit := by
    simp only [Syllepsis.fullTwistIso, Iso.trans_hom, whiskerRightIso_hom,
      H.map₂_comp, Pseudofunctor.map₂_whisker_right, Category.assoc,
      Iso.inv_hom_id_assoc, Pseudofunctor.mapAdjunction_counit]
    rfl
  have h := sha1_aux (Sy'.braiding.bCounitIso (H.obj B) (H.obj A)).hom
    (H.mapAdjunction (Sy.braiding.bAdjunction B A)) (H.u B A)
    (Sy'.syllepsis.app (H.obj A) (H.obj B)).hom (H.u A B)
    (H.map₂ (Sy.syllepsis.app A B).hom)
  rw [← e] at h
  exact h

end SyllepticV

section SyllepticHomomorphism

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Sy' : SyllepticMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- The source's notion is recovered: the cells of a braided record satisfy `IsSylleptic` exactly
when they satisfy (HTA1), (HTA2), (BHA1), (BHA2) and (SHA1). -/
theorem isSylleptic_iff_fullTwist
    (H : BraidedMonoidalHomomorphismData Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory) :
    H.IsSylleptic ↔
      H.toMonoidalHomomorphismData.HTA1 MB MB' ∧ H.toMonoidalHomomorphismData.HTA2 MB MB' ∧
        H.BHA1 ∧ H.BHA2 ∧ TensorComparison.SyllepsisCompatible H.χ.hom H.u := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨K.hta1, K.hta2, K.bha1, K.bha2, K.sha1⟩
  · rintro ⟨h₁, h₂, b₁, b₂, s⟩
    exact ⟨SyllepticMonoidalBicategory.Homomorphism.ofData ⟨H, s⟩ h₁ h₂ b₁ b₂, rfl⟩

end SyllepticHomomorphism

section SyllepticPairing

/-- The cells of the identity of `DiscDeloop (ℤ × ℤ) ℤ`, between the sylleptic structures of two
pairings, with the braiding cell `c a b` at `(a, b)`. -/
def pairingCells (v v' : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) (c : ℤ × ℤ → ℤ × ℤ → ℤ) :
    BraidedMonoidalHomomorphismData (DiscDeloop.syllepticOfPairing v).toBraidedMonoidalBicategory
      (DiscDeloop.syllepticOfPairing v').toBraidedMonoidalBicategory where
  toPseudofunctor := Pseudofunctor.id _
  χ := DiscDeloop.idComparison (ℤ × ℤ) ℤ
  ι := Bicategory.Equivalence.id (⟨0⟩ : DiscDeloop (ℤ × ℤ) ℤ)
  ω _ _ _ := DiscDeloop.isoOf 0
  ω_naturality _ _ _ := DiscDeloop.val_injective rfl
  γ _ := DiscDeloop.isoOf 0
  γ_naturality _ := DiscDeloop.val_injective rfl
  δ _ := DiscDeloop.isoOf 0
  δ_naturality _ := DiscDeloop.val_injective rfl
  u X Y := DiscDeloop.isoOf (c X.pt Y.pt)
  u_naturality f g := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    apply DiscDeloop.val_injective
    show c _ _ + (0 : ℤ) = 0 + c _ _
    simp

/-- The naturality cells of the identity comparison of `DiscDeloop (ℤ × ℤ) ℤ` are zero. -/
@[simp] theorem val_idComparison_naturality {X X' : DiscDeloop (ℤ × ℤ) ℤ × DiscDeloop (ℤ × ℤ) ℤ}
    (f : X ⟶ X') :
    DiscDeloop.val ℤ ((DiscDeloop.idComparison (ℤ × ℤ) ℤ).hom.naturality f).hom = 0 := rfl

/-- The sides of (BHA1) for `pairingCells`. -/
theorem pairingCells_bha1_val (v v' : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) (c : ℤ × ℤ → ℤ × ℤ → ℤ)
    (X Y Z : DiscDeloop (ℤ × ℤ) ℤ) :
    DiscDeloop.val ℤ ((pairingCells v v' c).bha1a X Y Z).hom = -c X.pt (Y.pt + Z.pt) ∧
      DiscDeloop.val ℤ ((pairingCells v v' c).bha1b X Y Z).hom = -c X.pt Y.pt - c X.pt Z.pt := by
  constructor
  · simp [BraidedMonoidalHomomorphismData.bha1a, TensorComparison.bha1a, pairingCells,
      whiskerLeftIso, whiskerRightIso, DiscDeloop.syllepticOfPairing, DiscDeloop.braided]
    set_option backward.isDefEq.respectTransparency false in simp [Pseudofunctor.mapComp₃]
  · simp [BraidedMonoidalHomomorphismData.bha1b, TensorComparison.bha1b, tensorComparisonNat,
      pairingCells, whiskerLeftIso, whiskerRightIso, DiscDeloop.syllepticOfPairing,
      DiscDeloop.braided]
    set_option backward.isDefEq.respectTransparency false in simp [sub_eq_add_neg]

/-- The sides of (BHA2) for `pairingCells`. -/
theorem pairingCells_bha2_val (v v' : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) (c : ℤ × ℤ → ℤ × ℤ → ℤ)
    (X Y Z : DiscDeloop (ℤ × ℤ) ℤ) :
    DiscDeloop.val ℤ ((pairingCells v v' c).bha2a X Y Z).hom = -c (X.pt + Y.pt) Z.pt ∧
      DiscDeloop.val ℤ ((pairingCells v v' c).bha2b X Y Z).hom = -c Y.pt Z.pt - c X.pt Z.pt := by
  constructor
  · simp [BraidedMonoidalHomomorphismData.bha2a, TensorComparison.bha2a, TensorComparison.ωStar,
      pairingCells, whiskerLeftIso, whiskerRightIso, DiscDeloop.syllepticOfPairing,
      DiscDeloop.braided]
    set_option backward.isDefEq.respectTransparency false in simp [Pseudofunctor.mapComp₃]
  · simp [BraidedMonoidalHomomorphismData.bha2b, TensorComparison.bha2b, TensorComparison.ωStar,
      tensorComparisonNat, pairingCells, whiskerLeftIso, whiskerRightIso,
      DiscDeloop.syllepticOfPairing, DiscDeloop.braided]
    set_option backward.isDefEq.respectTransparency false in simp [sub_eq_add_neg]

/-- The sides of (SHA1) for `pairingCells`. -/
theorem pairingCells_sha1_val (v v' : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) (c : ℤ × ℤ → ℤ × ℤ → ℤ)
    (X Y : DiscDeloop (ℤ × ℤ) ℤ) :
    DiscDeloop.val ℤ (((DiscDeloop.syllepticOfPairing v').syllepsis.app X Y).hom ▷ _ ≫
        ((pairingCells v v' c).uMate X Y).hom) = v' X.pt Y.pt - c Y.pt X.pt ∧
      DiscDeloop.val ℤ (((pairingCells v v' c).u X Y).hom ≫ _ ◁
        ((DiscDeloop.syllepticOfPairing v).syllepsis.app X Y).hom) = c X.pt Y.pt + v X.pt Y.pt := by
  have h : DiscDeloop.val ℤ ((DiscDeloop.syllepticOfPairing v).braiding.unit.hom.as.app (Y, X)) = 0 :=
    rfl
  have h' : DiscDeloop.val ℤ ((DiscDeloop.syllepticOfPairing v').syllepsis.app X Y).hom =
    v' X.pt Y.pt := rfl
  have h'' : DiscDeloop.val ℤ ((DiscDeloop.syllepticOfPairing v').braiding.bCounitIso Y X).hom = 0 :=
    DiscDeloop.val_bCounitIso_hom Y X
  refine ⟨?_, rfl⟩
  simp [BraidedMonoidalHomomorphismData.uMate, pairingCells, whiskerLeftIso, whiskerRightIso]
  set_option backward.isDefEq.respectTransparency false in simp [h, h', sub_eq_add_neg]
  exact h''

/-- With the braiding cell `c`, the identity is sylleptic exactly when `c` is additive in the
second variable (BHA1) and in the first (BHA2), and `v' a b = v a b + c a b + c b a` (SHA1). -/
theorem pairingCells_isSylleptic_iff (v v' : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) (c : ℤ × ℤ → ℤ × ℤ → ℤ) :
    BraidedMonoidalHomomorphismData.IsSylleptic (MB := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
        (MB' := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) (Sy := DiscDeloop.syllepticOfPairing v)
        (Sy' := DiscDeloop.syllepticOfPairing v') (pairingCells v v' c) ↔
      (∀ a b b', c a (b + b') = c a b + c a b') ∧ (∀ a a' b, c (a + a') b = c a b + c a' b) ∧
        ∀ a b, v' a b = v a b + c a b + c b a := by
  refine (isSylleptic_iff_fullTwist (MB := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ)
    (MB' := DiscDeloop.strictMonoidal (ℤ × ℤ) ℤ) (Sy := DiscDeloop.syllepticOfPairing v)
    (Sy' := DiscDeloop.syllepticOfPairing v') (pairingCells v v' c)).trans ?_
  constructor
  · rintro ⟨-, -, bha1, bha2, sha1⟩
    replace sha1 := (sha1_mate_iff_syllepsisCompatible (Sy := DiscDeloop.syllepticOfPairing v)
      (Sy' := DiscDeloop.syllepticOfPairing v') (pairingCells v v' c)).2 sha1
    refine ⟨fun a b b' => ?_, fun a a' b => ?_, fun a b => ?_⟩
    · have e := congrArg (DiscDeloop.val ℤ) (bha1 ⟨a⟩ ⟨b⟩ ⟨b'⟩)
      have := (pairingCells_bha1_val v v' c ⟨a⟩ ⟨b⟩ ⟨b'⟩).1.symm.trans
        (e.trans (pairingCells_bha1_val v v' c ⟨a⟩ ⟨b⟩ ⟨b'⟩).2)
      dsimp only at this
      omega
    · have e := congrArg (DiscDeloop.val ℤ) (bha2 ⟨a⟩ ⟨a'⟩ ⟨b⟩)
      have := (pairingCells_bha2_val v v' c ⟨a⟩ ⟨a'⟩ ⟨b⟩).1.symm.trans
        (e.trans (pairingCells_bha2_val v v' c ⟨a⟩ ⟨a'⟩ ⟨b⟩).2)
      dsimp only at this
      omega
    · have e := congrArg (DiscDeloop.val ℤ) (sha1 ⟨a⟩ ⟨b⟩)
      have := (pairingCells_sha1_val v v' c ⟨a⟩ ⟨b⟩).1.symm.trans
        (e.trans (pairingCells_sha1_val v v' c ⟨a⟩ ⟨b⟩).2)
      dsimp only at this
      omega
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun _ _ _ _ => DiscDeloop.val_injective rfl, fun _ _ => DiscDeloop.val_injective rfl,
      fun X Y Z => DiscDeloop.val_injective ?_, fun X Y Z => DiscDeloop.val_injective ?_,
      (sha1_mate_iff_syllepsisCompatible (Sy := DiscDeloop.syllepticOfPairing v)
        (Sy' := DiscDeloop.syllepticOfPairing v') (pairingCells v v' c)).1 fun X Y =>
          DiscDeloop.val_injective ?_⟩
    · refine (pairingCells_bha1_val v v' c X Y Z).1.trans
        (Eq.trans ?_ (pairingCells_bha1_val v v' c X Y Z).2.symm)
      rw [h₁]; omega
    · refine (pairingCells_bha2_val v v' c X Y Z).1.trans
        (Eq.trans ?_ (pairingCells_bha2_val v v' c X Y Z).2.symm)
      rw [h₂]; omega
    · refine (pairingCells_sha1_val v v' c X Y).1.trans
        (Eq.trans ?_ (pairingCells_sha1_val v v' c X Y).2.symm)
      rw [h₃]; omega

end SyllepticPairing

section PrepWitnesses

open PrepWitness

/-- The identity symmetric monoidal homomorphism data of `symmetricDeloop` are strict: `χ`, `ι`
are identities and the cells `u, ω, γ, δ` and the naturality cells of `χ` are the canonical
transport squares. Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem symHomId_isStrict_prepWitness : symHomId_prepWitness.IsStrict where
  mapId_eq _ := ⟨rfl, rfl⟩
  mapComp_eq _ _ := ⟨rfl, rfl⟩
  tensor_obj _ _ := rfl
  χ_app _ _ := Subsingleton.elim _ _
  χ_naturality _ _ := ⟨Subsingleton.elim _ _, Iso.ext rfl⟩
  unit_obj := rfl
  ι_hom := Subsingleton.elim _ _
  u_eq _ _ := ⟨Subsingleton.elim _ _, Iso.ext rfl⟩
  ω_eq _ _ _ := ⟨Subsingleton.elim _ _, Iso.ext rfl⟩
  γ_eq _ := ⟨Subsingleton.elim _ _, Iso.ext rfl⟩
  δ_eq _ := ⟨Subsingleton.elim _ _, Iso.ext rfl⟩

end PrepWitnesses

end CategoryTheory.Bicategory.HomomorphismSanity

namespace CategoryTheory.Bicategory.HomomorphismSanity

open PrepWitness

/-- The adjoint self-equivalence of `pt` with unit and counit `swap` (left triangle
`swap · swap = 1`). -/
def swapEquivDeloop : Bicategory.Equivalence pt pt where
  hom := 𝟙 pt
  inv := 𝟙 pt
  unit := isoOf (Equiv.swap false true)
  counit := isoOf (Equiv.swap false true)
  left_triangle := Iso.ext (Equiv.ext fun b => by cases b <;> rfl)

/-- Monoidal homomorphism data on the identity of `Deloop` with `ι` the `swap` equivalence and
`ω = γ = δ = swap`: the modification laws hold since `Perm Bool` is commutative. Non-identity
structure cells. Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
def monoidalHomSwapCells : MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := swapEquivDeloop
  ω _ _ _ := isoOf (Equiv.swap false true)
  ω_naturality _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  γ _ := isoOf (Equiv.swap false true)
  γ_naturality _ := Equiv.ext fun b => by cases b <;> rfl
  δ _ := isoOf (Equiv.swap false true)
  δ_naturality _ := Equiv.ext fun b => by cases b <;> rfl

/-- Braided monoidal homomorphism data on the identity of `braidedDeloop` with `u = swap`.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
def braidedHomSwapU : BraidedMonoidalHomomorphismData braidedDeloop braidedDeloop where
  toMonoidalHomomorphismData := monoidalHomId_prepWitness
  u _ _ := isoOf (Equiv.swap false true)
  u_naturality _ _ := Equiv.ext fun b => by cases b <;> rfl

/-- `braidedHomSwapU` as sylleptic data: (SHA1) reads `swap · swap = 1`.
Catalogue: qt-def-sylleptic-monoidal-homomorphism-of-sylleptic-monoidal-bicate. -/
def syllepticHomSwapU : SyllepticMonoidalHomomorphismData syllepticDeloop syllepticDeloop where
  toBraidedMonoidalHomomorphismData := braidedHomSwapU
  sha1 _ _ := Equiv.ext fun b => by cases b <;> rfl

/-- `syllepticHomSwapU` as symmetric monoidal homomorphism data of `symmetricDeloop`.
Catalogue: qt-def-symmetric-monoidal-2-functor-homomorphism-between-symmetric. -/
def symHomSwapU : SymmetricMonoidalHomomorphismData symmetricDeloop symmetricDeloop :=
  syllepticHomSwapU

/-- `F.mapSquare n` for `F` the identity of `Deloop` and `n = swap` is `swap`: the square is
carried through `F.map₂`, not replaced by the identity cell `1`.
Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
theorem mapSquare_id_swap :
    (show Equiv.Perm Bool from (Pseudofunctor.mapSquare (Pseudofunctor.id Deloop)
      (p := 𝟙 pt) (x' := 𝟙 pt) (x := 𝟙 pt) (q := 𝟙 pt)
      (isoOf (Equiv.swap false true))).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `F.mapComp₃` of the identity of `Deloop` is the identity cell `1`: in this model every
composition comparison is `1`, so the value coincides with the identity fallback.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem mapComp₃_id_deloop :
    (show Equiv.Perm Bool from (Pseudofunctor.mapComp₃ (Pseudofunctor.id Deloop)
      (𝟙 pt) (𝟙 pt) (𝟙 pt)).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

/-- The naturality cell of `χ` of the identity data of `Deloop` is `1` (the strict model forces
it), coinciding with the identity fallback.
Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
theorem tensorComparisonNat_id_deloop :
    (show Equiv.Perm Bool from (tensorComparisonNat (S := tensorAssociatorDeloop)
      (S' := tensorAssociatorDeloop) monoidalHomId_prepWitness.χ.hom (𝟙 pt) (𝟙 pt)).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

/-- Conjugation by `swap` is trivial in `Perm Bool` (used by `swapPF`). -/
theorem swap_conj (p : Equiv.Perm Bool) :
    p = (Equiv.swap false true)⁻¹ * (p * Equiv.swap false true) := by
  revert p; decide

/-- The non-strict pseudofunctor `Deloop ⥤ᵖ Deloop`: identity on 2-cells, unit and composition
comparisons `swap` (the unitor laws read `swap · swap = 1`). -/
def swapPF : Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := SingleObj.star _
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := isoOf (Equiv.swap false true)
  mapComp _ _ := isoOf (Equiv.swap false true)
  map₂_whisker_left := by intros; exact swap_conj _
  map₂_whisker_right η _ := swap_conj (show Equiv.Perm Bool from η)
  map₂_associator _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  map₂_left_unitor _ := Equiv.ext fun b => by cases b <;> rfl
  map₂_right_unitor _ := Equiv.ext fun b => by cases b <;> rfl

/-- A tensor comparison `χ : swapPF(-) ⊗ swapPF(-) ⟶ swapPF(- ⊗ -)`: its naturality cells are
forced to be `swap` by the constraint cells of `swapPF`. -/
def swapChi : Pseudofunctor.StrongTrans ((swapPF.prod swapPF).comp tensorDeloop)
    (tensorDeloop.comp swapPF) where
  app _ := SingleObj.star _
  naturality _ := isoOf (Equiv.swap false true)
  naturality_naturality _ := permBool_mul_comm _ _
  naturality_id _ := Equiv.ext fun b => by cases b <;> rfl
  naturality_comp _ _ := Equiv.ext fun b => by cases b <;> rfl

/-- The naturality cell of `swapChi` at `(𝟙, 𝟙)` is `swap`, not the identity cell `1`.
Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
theorem tensorComparisonNat_swapChi :
    (show Equiv.Perm Bool from (tensorComparisonNat (F := swapPF) (S := tensorAssociatorDeloop)
      (S' := tensorAssociatorDeloop) swapChi (𝟙 pt) (𝟙 pt)).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- The mate `u•` of `u = swap` is `swap` (it carries `u⁻¹`), not the identity cell `1`.
Catalogue: qt-def-sylleptic-monoidal-homomorphism-of-sylleptic-monoidal-bicate. -/
theorem uMate_braidedHomSwapU :
    (show Equiv.Perm Bool from
      (BraidedMonoidalHomomorphismData.uMate braidedHomSwapU pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `braidedHomSwapU` (with `u = swap`) satisfies (SHA1) in the form with the mate of `u`, which
reads `u⁻¹ = u` for the identity syllepsis of `syllepticDeloop`, true in `ℤ/2`.
Catalogue: qt-def-sylleptic-monoidal-homomorphism-of-sylleptic-monoidal-bicate. -/
theorem sha1_mate_swapU :
    (syllepticDeloop.syllepsis.app pt pt).hom ▷ braidedHomSwapU.χ.hom.app (pt, pt) ≫
        (BraidedMonoidalHomomorphismData.uMate braidedHomSwapU pt pt).hom =
      (braidedHomSwapU.u pt pt).hom ≫ braidedHomSwapU.χ.hom.app (pt, pt) ◁
        braidedHomSwapU.map₂ (syllepticDeloop.syllepsis.app pt pt).hom :=
  Equiv.ext fun b => by cases b <;> rfl

/-- The type of symmetric monoidal homomorphism data of `symmetricDeloop` has two distinct
elements (`u = 1` and `u = swap`): it is neither empty nor a point.
Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem nontrivial_symHomData :
    Nontrivial (SymmetricMonoidalHomomorphismData symmetricDeloop symmetricDeloop) :=
  ⟨⟨symHomId_prepWitness, symHomSwapU, fun h => swap_ne_one (congrArg
    (fun H : SymmetricMonoidalHomomorphismData symmetricDeloop symmetricDeloop =>
      (show Equiv.Perm Bool from (H.u pt pt).hom)) h).symm⟩⟩

/-- `tensorEqToHomLeft` on `Deloop` is the tensor's unit comparison, the identity cell `1` in this
strict model: coincident with the identity fallback.
Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem tensorEqToHomLeft_deloop :
    (show Equiv.Perm Bool from
      (TensorAssociator.tensorEqToHomLeft tensorAssociatorDeloop (rfl : pt = pt) pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `tensorEqToHomRight` on `Deloop` is the identity cell `1`: coincident, as for the left form.
Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem tensorEqToHomRight_deloop :
    (show Equiv.Perm Bool from
      (TensorAssociator.tensorEqToHomRight tensorAssociatorDeloop pt (rfl : pt = pt)).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `transportHom` on `Deloop`: the model has one 1-cell, so the value is that 1-cell whatever
the fallback. Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem transportHom_deloop : transportHom (rfl : pt = pt) (rfl : pt = pt) (𝟙 pt) = 𝟙 pt :=
  rfl

/-- `transportSquare` on `Deloop` is the unitor cell `ρ ≪≫ λ⁻¹ = 1` (the model's unitors are
identities): coincident with the identity fallback.
Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem transportSquare_deloop :
    (show Equiv.Perm Bool from (transportSquare (rfl : pt = pt) (rfl : pt = pt) (𝟙 pt)).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

/-- On `Deloop` with trivial transport, the cell `1` is a transport square and the cell `swap` is
not: `IsTransportSquare` is neither ⸤always True⸥ nor ⸤always False⸥.
Catalogue: qt-def-strict-symmetric-monoidal-functor-bicategorical. -/
theorem isTransportSquare_deloop :
    IsTransportSquare (x := 𝟙 pt) (y := 𝟙 pt) (c := 𝟙 pt) (c' := 𝟙 pt) rfl rfl
        (Iso.refl _) (Iso.refl _) (isoOf 1) ∧
      ¬ IsTransportSquare (x := 𝟙 pt) (y := 𝟙 pt) (c := 𝟙 pt) (c' := 𝟙 pt) rfl rfl
        (Iso.refl _) (Iso.refl _) (isoOf (Equiv.swap false true)) :=
  ⟨⟨rfl, Iso.ext (Equiv.ext fun b => by cases b <;> rfl)⟩, fun ⟨_, hn⟩ => swap_ne_one
    ((congrArg (fun i => (show Equiv.Perm Bool from i.hom)) hn).trans
      (Equiv.ext fun b => by cases b <;> rfl))⟩

/-- `χ_{KH}` on `Deloop` is the model's unique 1-cell: coincident with any fallback.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem compTensorApp_deloop :
    MonoidalHomomorphismData.compTensorApp monoidalHomSwapCells monoidalHomId_prepWitness pt pt =
      𝟙 pt :=
  Subsingleton.elim _ _

/-- The naturality cell of `χ_{KH}` on `Deloop` is `1` (both `χ` have identity naturality cells in
the model): coincident with the identity fallback.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem compTensorNat_deloop :
    (show Equiv.Perm Bool from (MonoidalHomomorphismData.compTensorNat monoidalHomSwapCells
      monoidalHomId_prepWitness (𝟙 pt) (𝟙 pt)).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

/-- The unit of `ι_{KH}` for `H` with `ι` the `swap` equivalence and `K` the identity data is
`swap`: it carries `K(unit of ι_H)`, not the identity cell `1`.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem compUnit_swapCells_unit :
    (show Equiv.Perm Bool from (MonoidalHomomorphismData.compUnit monoidalHomSwapCells
      monoidalHomId_prepWitness).unit.hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `ω_{KH}` for `ω_H = swap`, `K` the identity data, is `swap`: it carries `K(ω_H)`.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem compAssoc_swapCells :
    (show Equiv.Perm Bool from (MonoidalHomomorphismData.compAssoc monoidalHomSwapCells
      monoidalHomId_prepWitness pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `γ_{KH}` for `γ_H = swap`, `K` the identity data, is `swap`: it carries `K(γ_H)`.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem compLeftUnit_swapCells :
    (show Equiv.Perm Bool from (MonoidalHomomorphismData.compLeftUnit monoidalHomSwapCells
      monoidalHomId_prepWitness pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- `δ_{KH}` for `δ_H = swap`, `K` the identity data, is `swap`: it carries `K(δ_H)`.
Catalogue: qt-def-composition-of-symmetric-monoidal-homomorphisms-functors. -/
theorem compRightUnit_swapCells :
    (show Equiv.Perm Bool from (MonoidalHomomorphismData.compRightUnit monoidalHomSwapCells
      monoidalHomId_prepWitness pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> rfl

/-- Monoidal homomorphism data on the identity of `Deloop` with identity `χ`, `ι` and `ω = swap`,
`γ = δ = 1`. Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
def homSwapOmega : MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf (Equiv.swap false true)
  ω_naturality _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  γ _ := isoOf 1
  γ_naturality _ := Equiv.ext fun b => by cases b <;> rfl
  δ _ := isoOf 1
  δ_naturality _ := Equiv.ext fun b => by cases b <;> rfl

/-- Monoidal homomorphism data on the identity of `Deloop` with identity `χ`, `ι` and `γ = swap`,
`ω = δ = 1`. Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
def homSwapGamma : MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 1
  ω_naturality _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  γ _ := isoOf (Equiv.swap false true)
  γ_naturality _ := Equiv.ext fun b => by cases b <;> rfl
  δ _ := isoOf 1
  δ_naturality _ := Equiv.ext fun b => by cases b <;> rfl

/-- Monoidal homomorphism data on the identity of `Deloop` with identity `χ`, `ι` and `δ = swap`,
`ω = γ = 1`. Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
def homSwapDelta : MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 1
  ω_naturality _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  γ _ := isoOf 1
  γ_naturality _ := Equiv.ext fun b => by cases b <;> rfl
  δ _ := isoOf (Equiv.swap false true)
  δ_naturality _ := Equiv.ext fun b => by cases b <;> rfl

/-- Monoidal homomorphism data on the identity of `Deloop` with identity `χ`, `ι` and
`γ = δ = swap`, `ω = 1`. Catalogue: qt-def-monoidal-homomorphism-of-monoidal-bicategories. -/
def homSwapGammaDelta : MonoidalHomomorphismData tensorUnitDeloop tensorUnitDeloop where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf 1
  ω_naturality _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  γ _ := isoOf (Equiv.swap false true)
  γ_naturality _ := Equiv.ext fun b => by cases b <;> rfl
  δ _ := isoOf (Equiv.swap false true)
  δ_naturality _ := Equiv.ext fun b => by cases b <;> rfl

/-- The identity transformation with `Π = 1`, `M = 1` from the identity data to `homSwapOmega`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
def transToSwapOmega : MonoidalTransformationData monoidalHomId_prepWitness homSwapOmega where
  toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id Deloop)
  tensorMod _ _ := isoOf 1
  tensorMod_naturality _ _ := Equiv.ext fun b => by cases b <;> rfl
  unitMod := isoOf 1

/-- The identity transformation with `Π = 1`, `M = 1` from the identity data to `homSwapGamma`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
def transToSwapGamma : MonoidalTransformationData monoidalHomId_prepWitness homSwapGamma where
  toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id Deloop)
  tensorMod _ _ := isoOf 1
  tensorMod_naturality _ _ := Equiv.ext fun b => by cases b <;> rfl
  unitMod := isoOf 1

/-- The identity transformation with `Π = 1`, `M = 1` from the identity data to `homSwapDelta`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
def transToSwapDelta : MonoidalTransformationData monoidalHomId_prepWitness homSwapDelta where
  toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id Deloop)
  tensorMod _ _ := isoOf 1
  tensorMod_naturality _ _ := Equiv.ext fun b => by cases b <;> rfl
  unitMod := isoOf 1

/-- The identity transformation with `Π = swap`, `M = 1` from the identity data to
`homSwapGammaDelta`. Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
def transSwapPi : MonoidalTransformationData monoidalHomId_prepWitness homSwapGammaDelta where
  toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id Deloop)
  tensorMod _ _ := isoOf (Equiv.swap false true)
  tensorMod_naturality _ _ := Equiv.ext fun b => by cases b <;> rfl
  unitMod := isoOf 1

/-- The identity transformation with `Π = 1`, `M = 1` from `homSwapOmega` to itself.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
def transSwapOmegaId : MonoidalTransformationData homSwapOmega homSwapOmega where
  toStrongTrans := Pseudofunctor.StrongTrans.id (Pseudofunctor.id Deloop)
  tensorMod _ _ := isoOf 1
  tensorMod_naturality _ _ := Equiv.ext fun b => by cases b <;> rfl
  unitMod := isoOf 1

/-- The identity monoidal transformation data of `Deloop` satisfy (MBTA1)–(MBTA3): they are a
monoidal transformation (the source's standing example, the identity of `id_M`).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem monoidalTransId_prepWitness_isMonoidalTransformation :
    monoidalTransId_prepWitness.IsMonoidalTransformation where
  mbta1 := by
    intro A B C; cases A; cases B; cases C
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  mbta2 := by
    intro A; cases A
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  mbta3 := by
    intro A; cases A
    exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The identity braided monoidal transformation data of `braidedDeloop` are a braided monoidal
transformation. Catalogue: qt-def-symmetric-monoidal-natural-transformation-bicategorical. -/
theorem braidedTransId_prepWitness_isBraidedMonoidalTransformation :
    braidedTransId_prepWitness.IsBraidedMonoidalTransformation :=
  monoidalTransId_prepWitness_isMonoidalTransformation

/-- `splitTensorMod` of `transSwapPi` is `swap`: it carries `Π`, not the identity cell `1`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem splitTensorMod_transSwapPi :
    (show Equiv.Perm Bool from (transSwapPi.splitTensorMod pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA1.a) of the identity transformation of `homSwapOmega` is `swap`: it carries `ω`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta1a_transSwapOmegaId :
    (show Equiv.Perm Bool from (transSwapOmegaId.mbta1a pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA1.b) of the identity transformation of `homSwapOmega` is `swap`: it carries `ω̄`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta1b_transSwapOmegaId :
    (show Equiv.Perm Bool from (transSwapOmegaId.mbta1b pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA2.a) of `transSwapPi` is `swap`: it carries `Π` (`γ = 1` at the source).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta2a_transSwapPi :
    (show Equiv.Perm Bool from (transSwapPi.mbta2a pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA2.b) of `transSwapPi` is `swap`: it carries `γ̄` (`M = 1`).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta2b_transSwapPi :
    (show Equiv.Perm Bool from (transSwapPi.mbta2b pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA3.a) of `transSwapPi` is `swap`: it carries `Π` (`δ = 1` at the source).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta3a_transSwapPi :
    (show Equiv.Perm Bool from (transSwapPi.mbta3a pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA3.b) of `transSwapPi` is `swap`: it carries `δ̄` (`M = 1`).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta3b_transSwapPi :
    (show Equiv.Perm Bool from (transSwapPi.mbta3b pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- Transformation data with the non-identity cell `Π = swap` that are a monoidal
transformation: `transSwapPi`, from the identity data to data with `γ̄ = δ̄ = swap`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transSwapPi_isMonoidalTransformation : transSwapPi.IsMonoidalTransformation where
  mbta1 := by
    intro A B C; cases A; cases B; cases C
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  mbta2 := by
    intro A; cases A
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  mbta3 := by
    intro A; cases A
    exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA1.a) of `transToSwapOmega` is `1` (`ω = 1` at the source).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta1a_transToSwapOmega :
    (show Equiv.Perm Bool from (transToSwapOmega.mbta1a pt pt pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA1.b) of `transToSwapOmega` is `swap` (`ω̄ = swap` at the target).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta1b_transToSwapOmega :
    (show Equiv.Perm Bool from (transToSwapOmega.mbta1b pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- `transToSwapOmega` fails (MBTA1): its two sides are `1` and `swap`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapOmega_not_mbta1 : ¬ transToSwapOmega.MBTA1 := fun h =>
  swap_ne_one (mbta1b_transToSwapOmega.symm.trans
    ((show (show Equiv.Perm Bool from (transToSwapOmega.mbta1b pt pt pt).hom) =
        (show Equiv.Perm Bool from (transToSwapOmega.mbta1a pt pt pt).hom)
        from (h pt pt pt).symm).trans
      mbta1a_transToSwapOmega))

/-- `transToSwapOmega` satisfies (MBTA2).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapOmega_mbta2 : transToSwapOmega.MBTA2 := by
  intro A; cases A
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- `transToSwapOmega` satisfies (MBTA3).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapOmega_mbta3 : transToSwapOmega.MBTA3 := by
  intro A; cases A
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- SEPARATION for (MBTA1): `transToSwapOmega` satisfies (MBTA2) and (MBTA3)
(`transToSwapOmega_mbta2`, `transToSwapOmega_mbta3`) and is not a monoidal transformation.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapOmega_not_isMonoidalTransformation :
    ¬ transToSwapOmega.IsMonoidalTransformation :=
  fun h => transToSwapOmega_not_mbta1 h.mbta1

/-- (MBTA2.a) of `transToSwapGamma` is `1` (`γ = 1` at the source).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta2a_transToSwapGamma :
    (show Equiv.Perm Bool from (transToSwapGamma.mbta2a pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA2.b) of `transToSwapGamma` is `swap` (`γ̄ = swap` at the target).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta2b_transToSwapGamma :
    (show Equiv.Perm Bool from (transToSwapGamma.mbta2b pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- `transToSwapGamma` fails (MBTA2): its two sides are `1` and `swap`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapGamma_not_mbta2 : ¬ transToSwapGamma.MBTA2 := fun h =>
  swap_ne_one (mbta2b_transToSwapGamma.symm.trans
    ((show (show Equiv.Perm Bool from (transToSwapGamma.mbta2b pt).hom) =
        (show Equiv.Perm Bool from (transToSwapGamma.mbta2a pt).hom) from (h pt).symm).trans
      mbta2a_transToSwapGamma))

/-- `transToSwapGamma` satisfies (MBTA1).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapGamma_mbta1 : transToSwapGamma.MBTA1 := by
  intro A B C; cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- `transToSwapGamma` satisfies (MBTA3).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapGamma_mbta3 : transToSwapGamma.MBTA3 := by
  intro A; cases A
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- SEPARATION for (MBTA2): `transToSwapGamma` satisfies (MBTA1) and (MBTA3)
(`transToSwapGamma_mbta1`, `transToSwapGamma_mbta3`) and is not a monoidal transformation.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapGamma_not_isMonoidalTransformation :
    ¬ transToSwapGamma.IsMonoidalTransformation :=
  fun h => transToSwapGamma_not_mbta2 h.mbta2

/-- (MBTA3.a) of `transToSwapDelta` is `1` (`δ = 1` at the source).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta3a_transToSwapDelta :
    (show Equiv.Perm Bool from (transToSwapDelta.mbta3a pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- (MBTA3.b) of `transToSwapDelta` is `swap` (`δ̄ = swap` at the target).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem mbta3b_transToSwapDelta :
    (show Equiv.Perm Bool from (transToSwapDelta.mbta3b pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- `transToSwapDelta` fails (MBTA3): its two sides are `1` and `swap`.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapDelta_not_mbta3 : ¬ transToSwapDelta.MBTA3 := fun h =>
  swap_ne_one (mbta3b_transToSwapDelta.symm.trans
    ((show (show Equiv.Perm Bool from (transToSwapDelta.mbta3b pt).hom) =
        (show Equiv.Perm Bool from (transToSwapDelta.mbta3a pt).hom) from (h pt).symm).trans
      mbta3a_transToSwapDelta))

/-- `transToSwapDelta` satisfies (MBTA1).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapDelta_mbta1 : transToSwapDelta.MBTA1 := by
  intro A B C; cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- `transToSwapDelta` satisfies (MBTA2).
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapDelta_mbta2 : transToSwapDelta.MBTA2 := by
  intro A; cases A
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- SEPARATION for (MBTA3): `transToSwapDelta` satisfies (MBTA1) and (MBTA2)
(`transToSwapDelta_mbta1`, `transToSwapDelta_mbta2`) and is not a monoidal transformation.
Catalogue: qt-def-monoidal-natural-transformation-bicategorical. -/
theorem transToSwapDelta_not_isMonoidalTransformation :
    ¬ transToSwapDelta.IsMonoidalTransformation :=
  fun h => transToSwapDelta_not_mbta3 h.mbta3

/-- `ω*` of the identity data of `Deloop` is `1` (every cell it pastes is `1`): coincident with
the identity fallback.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem ωStar_monoidalHomId :
    (show Equiv.Perm Bool from (monoidalHomId_prepWitness.ωStar pt pt pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- `ω*` of `homSwapOmega` (`ω = swap`) is `swap`: it carries `ω⁻¹`, not the identity cell `1`.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem ωStar_homSwapOmega :
    (show Equiv.Perm Bool from (homSwapOmega.ωStar pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- The identity braided data of `braidedDeloop` satisfy (BHA1).
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem braidedHomId_prepWitness_bha1 : braidedHomId_prepWitness.BHA1 := by
  intro A B C; cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The identity braided data of `braidedDeloop` satisfy (BHA2).
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem braidedHomId_prepWitness_bha2 : braidedHomId_prepWitness.BHA2 := by
  intro A B C; cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The first 2-cell of (BHA1) of `braidedHomSwapU` (`u = swap`) is `swap`: it carries `u⁻¹` once.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem bha1a_braidedHomSwapU :
    (show Equiv.Perm Bool from (braidedHomSwapU.bha1a pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- The second 2-cell of (BHA1) of `braidedHomSwapU` (`u = swap`) is `1`: it carries `u⁻¹` twice.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem bha1b_braidedHomSwapU :
    (show Equiv.Perm Bool from (braidedHomSwapU.bha1b pt pt pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- SEPARATION for (BHA1): `braidedHomSwapU` fails it (its two sides are `swap` and `1`).
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem braidedHomSwapU_not_bha1 : ¬ braidedHomSwapU.BHA1 := fun h =>
  swap_ne_one (bha1a_braidedHomSwapU.symm.trans
    ((show (show Equiv.Perm Bool from (braidedHomSwapU.bha1a pt pt pt).hom) =
        (show Equiv.Perm Bool from (braidedHomSwapU.bha1b pt pt pt).hom) from h pt pt pt).trans
      bha1b_braidedHomSwapU))

/-- The first 2-cell of (BHA2) of `braidedHomSwapU` (`u = swap`) is `swap`: it carries `u⁻¹` once.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem bha2a_braidedHomSwapU :
    (show Equiv.Perm Bool from (braidedHomSwapU.bha2a pt pt pt).hom) = Equiv.swap false true :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- The second 2-cell of (BHA2) of `braidedHomSwapU` (`u = swap`) is `1`: it carries `u⁻¹` twice.
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem bha2b_braidedHomSwapU :
    (show Equiv.Perm Bool from (braidedHomSwapU.bha2b pt pt pt).hom) = 1 :=
  Equiv.ext fun b => by cases b <;> decide +kernel

/-- SEPARATION for (BHA2): `braidedHomSwapU` fails it (its two sides are `swap` and `1`).
Catalogue: qt-def-braided-monoidal-homomorphism-of-braided-monoidal-bicategori. -/
theorem braidedHomSwapU_not_bha2 : ¬ braidedHomSwapU.BHA2 := fun h =>
  swap_ne_one (bha2a_braidedHomSwapU.symm.trans
    ((show (show Equiv.Perm Bool from (braidedHomSwapU.bha2a pt pt pt).hom) =
        (show Equiv.Perm Bool from (braidedHomSwapU.bha2b pt pt pt).hom) from h pt pt pt).trans
      bha2b_braidedHomSwapU))

end CategoryTheory.Bicategory.HomomorphismSanity

namespace CategoryTheory.Bicategory.HomomorphismSanity

section DeloopFour

open DeloopFour

/-- What the parameters of the homomorphism data `homData k w g d` on the double delooping of
`ℤ/4` are: 2-cells are multiplied by `k`, and the three structure cells are `ω = w`, `γ = g`,
`δ = d`, each read in the direction of its field. -/
theorem homData_spec (k w g d : ZMod 4) :
    (∀ x : ZMod 4,
        val ((homData k w g d).map₂ (isoOf (x := 𝟙 pt) (y := 𝟙 pt) x).hom) = k * x) ∧
      val ((homData k w g d).ω pt pt pt).hom = w ∧ val ((homData k w g d).γ pt).hom = g ∧
      val ((homData k w g d).δ pt).hom = d :=
  ⟨fun _ => rfl, rfl, rfl, rfl⟩

/-- What the parameters of the braided data `braidedData p m y p' m' y' k w g d v` are: the
underlying data are `homData k w g d`, and the braiding cell is `u = v`. -/
theorem braidedData_spec (p m y p' m' y' k w g d v : ZMod 4) :
    (braidedData p m y p' m' y' k w g d v).toMonoidalHomomorphismData = homData k w g d ∧
      val ((braidedData p m y p' m' y' k w g d v).u pt pt).hom = v :=
  ⟨rfl, rfl⟩

/-- What the parameters of the transformation data `transData k w g d w' g' d' q e` are: they
run from `homData k w g d` (cells `ω`, `γ`, `δ`) to `homData k w' g' d'` (cells `ω̄`, `γ̄`,
`δ̄`), their naturality cell is zero, the tensor cell is `Π = q`, read from `(θ ⊗ θ) ≫ χ̄` to
`χ ≫ θ`, and the unit cell is `M = e`, read from `ι ≫ θ_I` to `ῑ`. -/
theorem transData_spec (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).naturality (𝟙 pt)).hom = 0 ∧
      val ((transData k w g d w' g' d' q e).tensorMod pt pt).hom = q ∧
      val (transData k w g d w' g' d' q e).unitMod.hom = e :=
  ⟨rfl, rfl, rfl⟩

/-- What the parameters of the braided transformation data are: the underlying data are
`transData k w g d w' g' d' q e`, between braided data with the same braiding cell `u = v`. -/
theorem braidedTransData_spec (p m y p' m' y' k w g d w' g' d' v q e : ZMod 4) :
    (braidedTransData p m y p' m' y' k w g d w' g' d' v q e).toMonoidalTransformationData =
      transData k w g d w' g' d' q e :=
  rfl

/-- The cells of the composite of Definition 2.10 in the double delooping of `ℤ/4`: the tensor
cells add, `Π = q + q′` (Fig. 2.16), and so do the unit cells, `M = e + e′` (Fig. 2.17). -/
theorem comp_val (k w g d w' g' d' w'' g'' d'' q e q' e' : ZMod 4) :
    val (((transData k w g d w' g' d' q e).compTensorMod
        (transData k w' g' d' w'' g'' d'' q' e') pt pt).hom) = q + q' ∧
      val ((transData k w g d w' g' d' q e).compUnitMod
        (transData k w' g' d' w'' g'' d'' q' e')).hom = e + e' :=
  have core : ∀ q e q' e' : ZMod 4,
      val (((transData 0 0 0 0 0 0 0 q e).compTensorMod
          (transData 0 0 0 0 0 0 0 q' e') pt pt).hom) = q + q' ∧
        val ((transData 0 0 0 0 0 0 0 q e).compUnitMod
          (transData 0 0 0 0 0 0 0 q' e')).hom = e + e' := by
    decide +kernel
  core q e q' e'

/-- In the double delooping of `ℤ/4`, the cell `ω*` of the data with `ω = w` is `-w`: the
mate is taken of the inverse of `ω`, and the units and counits of the associators are zero. -/
theorem ωStar_val (k w g d : ZMod 4) : val ((homData k w g d).ωStar pt pt pt).hom = -w :=
  have core : ∀ w : ZMod 4, val ((homData 0 w 0 0).ωStar pt pt pt).hom = -w := by
    decide +kernel
  core w

/-- The cells `ω = w`, `γ = δ = 0` on the identity of the double delooping of `ℤ/4`, between
associators whose units have the values `t` and `t'`. -/
def shiftedCells (t t' w : ZMod 4) : MonoidalHomomorphismData (shiftedUnit t) (shiftedUnit t') where
  toPseudofunctor := Pseudofunctor.id Deloop
  χ := trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := Bicategory.Equivalence.id pt
  ω _ _ _ := isoOf w
  ω_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert t t' w
    decide +kernel
  γ _ := isoOf 0
  γ_naturality {A A'} f := by
    cases A; cases A'; cases f
    revert t t'
    decide +kernel
  δ _ := isoOf 0
  δ_naturality {A A'} f := by
    cases A; cases A'; cases f
    revert t t'
    decide +kernel

/-- The mate `ω*` is pasted from the inverse of `ω`, the unit of the associator of the source and
the counit of that of the target, both inverted: between associators with units `t` and `t'` it
has the value `t' - t - ω`. -/
theorem ωStar_shifted (t t' w : ZMod 4) :
    val ((shiftedCells t t' w).ωStar pt pt pt).hom = t' - t - w := by
  revert t t' w
  decide +kernel

/-- The first side of (BHA1) in the double delooping of `ℤ/4`: two cells `ω`, the inverse of
`u`, and the inverse of the image of the hexagonator `R = 2π + S` of the source. -/
theorem bha1a_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha1a pt pt pt).hom =
      2 * w - v - k * (2 * p + y) :=
  DeloopFour.bha1a_val p m y p' m' y' k w g d v

/-- The second side of (BHA1) in the double delooping of `ℤ/4`: one cell `ω`, two inverses of
`u` (`-2u = 2u`), and the inverse of the hexagonator `R′ = 2π′ + S′` of the target. -/
theorem bha1b_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha1b pt pt pt).hom =
      w + 2 * v - (2 * p' + y') :=
  DeloopFour.bha1b_val p m y p' m' y' k w g d v

/-- (BHA1) in the double delooping of `ℤ/4` determines `u` from `ω` and the hexagonators `R`. -/
theorem bha1_iff (p m y p' m' y' k w g d v : ZMod 4) :
    (braidedData p m y p' m' y' k w g d v).BHA1 ↔ v = k * (2 * p + y) - (2 * p' + y') - w :=
  DeloopFour.bha1_iff p m y p' m' y' k w g d v

/-- The first side of (BHA2) in the double delooping of `ℤ/4`: two cells `ω*` (`-2ω = 2ω`),
the inverse of `u`, and the inverse of the image of the hexagonator `S` of the source. -/
theorem bha2a_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha2a pt pt pt).hom = 2 * w - v - k * y :=
  DeloopFour.bha2a_val p m y p' m' y' k w g d v

/-- The second side of (BHA2) in the double delooping of `ℤ/4`: one cell `ω*`, two inverses of
`u`, and the inverse of the hexagonator `S′` of the target. -/
theorem bha2b_val (p m y p' m' y' k w g d v : ZMod 4) :
    val ((braidedData p m y p' m' y' k w g d v).bha2b pt pt pt).hom = 2 * v - w - y' :=
  DeloopFour.bha2b_val p m y p' m' y' k w g d v

/-- (BHA2) in the double delooping of `ℤ/4` determines `u` from `ω` and the hexagonators `S`. -/
theorem bha2_iff (p m y p' m' y' k w g d v : ZMod 4) :
    (braidedData p m y p' m' y' k w g d v).BHA2 ↔ v = k * y - y' + w :=
  DeloopFour.bha2_iff p m y p' m' y' k w g d v

/-- (BHA1) and (BHA2) are independent: on the identity between the structures with zero
cells, `ω = 1` and `u = 1` satisfy (BHA2) and not (BHA1), and `ω = 1`, `u = 3` satisfy (BHA1)
and not (BHA2). -/
theorem bha1_bha2_independent :
    ((braidedData 0 0 0 0 0 0 1 1 0 0 1).BHA2 ∧ ¬ (braidedData 0 0 0 0 0 0 1 1 0 0 1).BHA1) ∧
      (braidedData 0 0 0 0 0 0 1 1 0 0 3).BHA1 ∧ ¬ (braidedData 0 0 0 0 0 0 1 1 0 0 3).BHA2 := by
  simp only [bha1_iff, bha2_iff]
  decide

/-- The cell `Π` with the type of Figure 2.7 has the value of the field `Π = q` in the double
delooping of `ℤ/4`: the tensorator and the unitors that move it are zero there. -/
theorem splitTensorMod_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).splitTensorMod pt pt).hom = q :=
  have core : ∀ q : ZMod 4,
      val ((transData 0 0 0 0 0 0 0 q 0).splitTensorMod pt pt).hom = q := by
    decide +kernel
  core q

/-- The first side of (MBTA1) in the double delooping of `ℤ/4`: two cells `Π` and the cell `ω`
of the source homomorphism. -/
theorem mbta1a_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta1a pt pt pt).hom = w + 2 * q :=
  DeloopFour.mbta1a_val k w g d w' g' d' q e

/-- The second side of (MBTA1) in the double delooping of `ℤ/4`: two cells `Π` and the cell
`ω̄` of the target homomorphism. -/
theorem mbta1b_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta1b pt pt pt).hom = w' + 2 * q :=
  DeloopFour.mbta1b_val k w g d w' g' d' q e

/-- The first side of (MBTA2) in the double delooping of `ℤ/4`: the cell `Π` and the inverse
of the cell `γ` of the source homomorphism. -/
theorem mbta2a_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta2a pt).hom = q - g :=
  DeloopFour.mbta2a_val k w g d w' g' d' q e

/-- The second side of (MBTA2) in the double delooping of `ℤ/4`: the cell `M` and the inverse
of the cell `γ̄` of the target homomorphism. -/
theorem mbta2b_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta2b pt).hom = e - g' :=
  DeloopFour.mbta2b_val k w g d w' g' d' q e

/-- The first side of (MBTA3) in the double delooping of `ℤ/4`: the cell `Π` and the cell `δ`
of the source homomorphism. -/
theorem mbta3a_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta3a pt).hom = d + q :=
  DeloopFour.mbta3a_val k w g d w' g' d' q e

/-- The second side of (MBTA3) in the double delooping of `ℤ/4`: the cell `M` and the cell
`δ̄` of the target homomorphism. -/
theorem mbta3b_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta3b pt).hom = d' + e :=
  DeloopFour.mbta3b_val k w g d w' g' d' q e

/-- The cell `δ⁻¹` of Figs. 2.12 and 2.13, the inverse of `δFig`, has the value `d` of the
structure cell `δ` in the double delooping of `ℤ/4`: it is the transpose of `δ`, and the units
and counits of the unitors are zero there. -/
theorem δFig_inv_val (k w g d : ZMod 4) : val ((homData k w g d).δFig pt).inv = d :=
  have core : ∀ d : ZMod 4, val ((homData 0 0 0 d).δFig pt).inv = d := by
    decide +kernel
  core d

/-- The printed cells `ω` and `γ` of a record are the inverses of its fields: in the double
delooping of `ℤ/4` the fields `ω = w` and `γ = g` print as `-w` and `-g`. -/
theorem ωFig_γFig_val (k w g d : ZMod 4) :
    val ((homData k w g d).ωFig pt pt pt).hom = -w ∧ val ((homData k w g d).γFig pt).hom = -g :=
  ⟨rfl, rfl⟩

/-- The side of (HTA1) through the pentagonator of the target has the value `π′ + 3ω`: the
pentagonator and three cells `ω`, none of them inverted. -/
theorem hta1Left_val (p' k w g d : ZMod 4) :
    val ((homData k w g d).hta1Left (pentagonator p') pt pt pt pt) = p' + 3 * w :=
  (DeloopFour.hta1Left_val p' k w g d).trans (by revert p' w; decide)

/-- The pasting of Fig. 2.12 in the double delooping of `ℤ/4`: the cell `Π` and the printed
cell `δ⁻¹` of the source homomorphism; the value of `mbta3a`. -/
theorem mbta3aPrinted_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta3aPrinted pt) = d + q :=
  have core : ∀ d q : ZMod 4, val ((transData 0 0 0 d 0 0 0 q 0).mbta3aPrinted pt) = d + q := by
    decide +kernel
  core d q

/-- The pasting of Fig. 2.13 in the double delooping of `ℤ/4`: the cell `M` and the printed
cell `δ̄⁻¹` of the target homomorphism; the value of `mbta3b`. -/
theorem mbta3bPrinted_val (k w g d w' g' d' q e : ZMod 4) :
    val ((transData k w g d w' g' d' q e).mbta3bPrinted pt) = d' + e :=
  have core : ∀ d' e : ZMod 4,
      val ((transData 0 0 0 0 0 0 d' 0 e).mbta3bPrinted pt) = d' + e := by
    decide +kernel
  core d' e

/-- Which transformation data on the identity of multiplication by `k` are monoidal
transformations: the two homomorphisms have the same `ω`, and `M - Π` is both `γ̄ - γ` and
`δ - δ̄`. -/
theorem isMonoidalTransformation_iff (k w g d w' g' d' q e : ZMod 4) :
    (transData k w g d w' g' d' q e).IsMonoidalTransformation ↔
      w = w' ∧ e - q = g' - g ∧ e - q = d - d' :=
  ⟨fun h => ⟨(mbta1_iff k w g d w' g' d' q e).1 h.mbta1, (mbta2_iff k w g d w' g' d' q e).1 h.mbta2,
    (mbta3_iff k w g d w' g' d' q e).1 h.mbta3⟩,
   fun h => ⟨(mbta1_iff k w g d w' g' d' q e).2 h.1, (mbta2_iff k w g d w' g' d' q e).2 h.2.1,
    (mbta3_iff k w g d w' g' d' q e).2 h.2.2⟩⟩

/-- Transformation data with zero cells between homomorphism data with different `ω` satisfy
(MBTA2) and (MBTA3) and are no monoidal transformation: (MBTA1) fails. -/
theorem not_isMonoidalTransformation_of_not_mbta1 :
    ¬ (transData 0 1 0 0 0 0 0 0 0).IsMonoidalTransformation := fun h =>
  absurd ((isMonoidalTransformation_iff 0 1 0 0 0 0 0 0 0).1 h).1 (by decide)

/-- Transformation data with zero cells between homomorphism data with different `γ` satisfy
(MBTA1) and (MBTA3) and are no monoidal transformation: (MBTA2) fails. -/
theorem not_isMonoidalTransformation_of_not_mbta2 :
    ¬ (transData 0 0 0 0 0 1 0 0 0).IsMonoidalTransformation := fun h =>
  absurd ((isMonoidalTransformation_iff 0 0 0 0 0 1 0 0 0).1 h).2.1 (by decide)

/-- Transformation data with zero cells between homomorphism data with different `δ` satisfy
(MBTA1) and (MBTA2) and are no monoidal transformation: (MBTA3) fails. -/
theorem not_isMonoidalTransformation_of_not_mbta3 :
    ¬ (transData 0 0 0 1 0 0 0 0 0).IsMonoidalTransformation := fun h =>
  absurd ((isMonoidalTransformation_iff 0 0 0 1 0 0 0 0 0).1 h).2.2 (by decide)

/-- Which braided transformation data on the identity of multiplication by `k` are braided
monoidal transformations: the three conditions of a monoidal transformation, the braiding axiom
being part of the data. -/
theorem isBraidedMonoidalTransformation_iff
    (p m y p' m' y' k w g d w' g' d' v q e : ZMod 4) :
    (braidedTransData p m y p' m' y' k w g d w' g' d' v q e).IsBraidedMonoidalTransformation ↔
      w = w' ∧ e - q = g' - g ∧ e - q = d - d' :=
  isMonoidalTransformation_iff k w g d w' g' d' q e

/-- A braided monoidal transformation with nonzero cells `Π = 1`, `M = 2` between different
homomorphism data (`γ = 0`, `δ = 1` and `γ̄ = 1`, `δ̄ = 0`). -/
theorem isBraidedMonoidalTransformation_example :
    (braidedTransData 0 0 0 0 0 0 1 0 0 1 0 1 0 0 1 2).IsBraidedMonoidalTransformation :=
  (isBraidedMonoidalTransformation_iff 0 0 0 0 0 0 1 0 0 1 0 1 0 0 1 2).2 (by decide)

/-- Braided transformation data with zero cells from data with `δ = 1` to data with `δ̄ = 0`
satisfy (MBTA1) and (MBTA2) and are no braided monoidal transformation: (MBTA3) fails. -/
theorem not_isBraidedMonoidalTransformation_of_not_mbta3 :
    ¬ (braidedTransData 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0).IsBraidedMonoidalTransformation :=
  fun h => absurd ((isBraidedMonoidalTransformation_iff 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0).1 h)
    (by decide)

/-- Transformation data on the identity of the homomorphism from the discrete bicategory of `ℤ/4`
with zero cells, with `Π_{a,b} = c a b` and `M = e`, are a monoidal transformation exactly when
`c` is a 2-cocycle, by (MBTA1), with `c 0 a = e`, by (MBTA2), and `c a 0 = e`, by (MBTA3). -/
theorem isMonoidalTransformation_cochain_iff (c : Disc → Disc → ZMod 4) (e : ZMod 4) :
    (cochainTransData c e).IsMonoidalTransformation ↔
      (∀ a b d : Disc, c a b + c (a + b) d = c b d + c a (b + d)) ∧
        (∀ a : Disc, c 0 a = e) ∧ ∀ a : Disc, c a 0 = e :=
  ⟨fun h => ⟨(cochain_mbta1_iff c e).1 h.mbta1, (cochain_mbta2_iff c e).1 h.mbta2,
    (cochain_mbta3_iff c e).1 h.mbta3⟩,
   fun h => ⟨(cochain_mbta1_iff c e).2 h.1, (cochain_mbta2_iff c e).2 h.2.1,
    (cochain_mbta3_iff c e).2 h.2.2⟩⟩

/-- For symmetric `c` the same data are braided, and they are a braided monoidal transformation
under the same conditions: `c` is a symmetric 2-cocycle with the value `e` at zero. -/
theorem isBraidedMonoidalTransformation_cochain_iff (t : ZMod 4) (c : Disc → Disc → ZMod 4)
    (hc : ∀ a b, c a b = c b a) (e : ZMod 4) :
    (cochainBraidedTransData t c hc e).IsBraidedMonoidalTransformation ↔
      (∀ a b d : Disc, c a b + c (a + b) d = c b d + c a (b + d)) ∧
        (∀ a : Disc, c 0 a = e) ∧ ∀ a : Disc, c a 0 = e :=
  isMonoidalTransformation_cochain_iff c e

/-- A monoidal modification between transformation data in the double delooping of `ℤ/4` has
as value the difference of the tensor cells `Π` of its source and its target. -/
theorem monoidalModification_val (k w g d w' g' d' q e q' e' : ZMod 4)
    (μ : MonoidalModification (transData k w g d w' g' d' q e)
      (transData k w g d w' g' d' q' e')) :
    val (μ.app pt) = q - q' ∧ val (μ.app pt) = e - e' := by
  have h : (val (μ.app pt) + val (μ.app pt)) + q' = q + val (μ.app pt) := μ.tensor_comm pt pt
  have h' : val (μ.app pt) + e' = e := μ.unit_comm
  have key : ∀ c q q' : ZMod 4, c + c + q' = q + c → c = q - q' := by decide
  exact ⟨key _ _ _ h, eq_sub_of_add_eq h'⟩

/-- There is a monoidal modification between transformation data on the identity of
multiplication by `k` exactly when the differences of their cells `Π` and of their cells `M`
agree. -/
theorem nonempty_monoidalModification_iff (k w g d w' g' d' q e q' e' : ZMod 4) :
    Nonempty (MonoidalModification (transData k w g d w' g' d' q e)
      (transData k w g d w' g' d' q' e')) ↔ q - q' = e - e' := by
  constructor
  · rintro ⟨μ⟩
    obtain ⟨h₁, h₂⟩ := monoidalModification_val k w g d w' g' d' q e q' e' μ
    exact h₁.symm.trans h₂
  · intro h
    exact ⟨{ toModification := scaleMod k (q - q')
             tensor_comm := fun A B => by
               cases A; cases B
               exact (by decide : ∀ q q' : ZMod 4, (q - q') + (q - q') + q' = q + (q - q')) q q'
             unit_comm := by
               show (q - q' : ZMod 4) + e' = e
               rw [h]
               exact sub_add_cancel e e' }⟩

/-- There is no monoidal modification between transformation data with the same `Π` and
different `M`: the compatibility with `Π` forces the value `0`, that with `M` the value `1`. -/
theorem isEmpty_monoidalModification_of_unit :
    IsEmpty (MonoidalModification (transData 0 0 0 0 0 0 0 0 1) (transData 0 0 0 0 0 0 0 0 0)) :=
  ⟨fun μ => absurd ((nonempty_monoidalModification_iff 0 0 0 0 0 0 0 0 1 0 0).1 ⟨μ⟩) (by decide)⟩

/-- There is no monoidal modification between transformation data with the same `M` and
different `Π`: the compatibility with `M` forces the value `0`, that with `Π` the value `1`. -/
theorem isEmpty_monoidalModification_of_tensor :
    IsEmpty (MonoidalModification (transData 0 0 0 0 0 0 0 1 0) (transData 0 0 0 0 0 0 0 0 0)) :=
  ⟨fun μ => absurd ((nonempty_monoidalModification_iff 0 0 0 0 0 0 0 1 0 0 0).1 ⟨μ⟩) (by decide)⟩

/-- (SHA1) in the double delooping of `ℤ/4`: the braided data with `u = v` carry sylleptic
monoidal homomorphism data exactly when `2u = 2(k(π + S) + π′ + S′)`, the full twists of the
source and of the target having the values `2(π + S)` and `2(π′ + S′)`. -/
theorem exists_sylleptic_iff (p m y p' m' y' k w g d v : ZMod 4) :
    (∃ H : SyllepticMonoidalHomomorphismData (symmetricOver p m y).toSyllepticMonoidalBicategory
        (symmetricOver p' m' y').toSyllepticMonoidalBicategory,
      H.toBraidedMonoidalHomomorphismData = braidedData p m y p' m' y' k w g d v) ↔
      2 * v = 2 * (k * (p + y) + p' + y') := by
  constructor
  · rintro ⟨⟨B, sha1⟩, hB⟩
    change B = _ at hB
    subst hB
    have key : ∀ a b v : ZMod 4, a = 2 * v + 2 * b → 2 * v = 2 * b + a := by decide
    rw [add_assoc, mul_add]
    exact key _ _ _ ((sha1Left_val p m y p' m' y' k w g d v).symm.trans
      ((congrArg val (sha1 pt pt)).trans (sha1Right_val p m y p' m' y' k w g d v)))
  · intro h
    exact ⟨syllepticData p m y p' m' y' k w g d v h, rfl⟩

/-- Between the structures with zero cells, the braided data on the identity with `u = 1` and
all other cells zero are not sylleptic: (SHA1) asks for `2u = 0`. -/
theorem not_sylleptic_of_not_sha1 :
    ¬ ∃ H : SyllepticMonoidalHomomorphismData (symmetricOver 0 0 0).toSyllepticMonoidalBicategory
        (symmetricOver 0 0 0).toSyllepticMonoidalBicategory,
      H.toBraidedMonoidalHomomorphismData = braidedData 0 0 0 0 0 0 1 0 0 0 1 :=
  fun h => absurd ((exists_sylleptic_iff 0 0 0 0 0 0 1 0 0 0 1).1 h) (by decide)

/-- Which cells in the double delooping of `ℤ/4` are those of a sylleptic monoidal homomorphism:
(HTA1) determines `ω` from the pentagonators, (HTA2) the sum of `γ` and `δ` from the middle
2-unitors, and the other axioms `u` from the pentagonators and the hexagonators `S`. -/
theorem isSylleptic_iff (p m y p' m' y' k w g d v : ZMod 4) :
    BraidedMonoidalHomomorphismData.IsSylleptic (MB := monoidal p m) (MB' := monoidal p' m')
        (Sy := (symmetricOver p m y).toSyllepticMonoidalBicategory)
        (Sy' := (symmetricOver p' m' y').toSyllepticMonoidalBicategory)
        (braidedData p m y p' m' y' k w g d v) ↔
      w = k * p - p' ∧ g + d = w - k * m + m' ∧ v = k * (p + y) - p' - y' := by
  have sha1 : TensorComparison.SyllepsisCompatible (braidedData p m y p' m' y' k w g d v).χ.hom
      (braidedData p m y p' m' y' k w g d v).u ↔ 2 * v = 2 * (k * (p + y) + p' + y') := by
    rw [← exists_sylleptic_iff p m y p' m' y' k w g d v]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨⟨_, h⟩, e⟩ => e ▸ h⟩
  rw [isSylleptic_iff_fullTwist, bha1_iff, bha2_iff, sha1]
  refine ((DeloopFour.hta1_iff p m p' m' k w g d).and
    ((DeloopFour.hta2_iff p m p' m' k w g d).and Iff.rfl)).trans ?_
  constructor
  · rintro ⟨hw, hg, -, hv, -⟩
    exact ⟨hw, hg, by rw [hv, hw]; ring⟩
  · rintro ⟨hw, hg, hv⟩
    have h2 : ∀ a b c : ZMod 4, 2 * (a - b - c) = 2 * (a + b + c) := by decide
    exact ⟨hw, hg, by rw [hv, hw]; ring, by rw [hv, hw]; ring, by rw [hv, h2]⟩

/-- Symmetric monoidal homomorphism data in the double delooping of `ℤ/4` satisfy (SHA1): on
the data `homData k w g d`, whatever the cell `u`, twice its value is
`2(k(π + S) + π′ + S′)`. -/
theorem symmetric_sha1_val (p m y p' m' y' k w g d : ZMod 4)
    (H : SymmetricMonoidalHomomorphismData (symmetricOver p m y) (symmetricOver p' m' y'))
    (h : H.toMonoidalHomomorphismData = homData k w g d) :
    2 * val (H.u pt pt).hom = 2 * (k * (p + y) + p' + y') := by
  obtain ⟨⟨M, u, un⟩, sha1⟩ := H
  change M = _ at h
  subst h
  have key : ∀ a b v : ZMod 4, a = 2 * v + 2 * b → 2 * v = 2 * b + a := by decide
  show 2 * val (u pt pt).hom = 2 * (k * (p + y) + p' + y')
  rw [add_assoc, mul_add]
  exact key _ _ _ ((sha1Left_val p m y p' m' y' k w g d 0).symm.trans
    ((congrArg val (sha1 pt pt)).trans
      (sha1Right_val p m y p' m' y' k w g d (val (u pt pt).hom))))

/-- (BTA1) in the double delooping of `ℤ/4`: the transformation data with `Π = q` on the
identity of multiplication by `k` carry braided monoidal transformation data between the braided
data with `u = v` and with `ū = v′` exactly when `v = v′`: the two sides of the axiom have the
values `ū + Π` and `u + Π`. -/
theorem exists_braidedTransformationData_iff (k v v' q : ZMod 4) :
    (∃ θ : BraidedMonoidalTransformationData (braidedData 0 0 0 0 0 0 k 0 0 0 v)
        (braidedData 0 0 0 0 0 0 k 0 0 0 v'),
      θ.toMonoidalTransformationData = transData k 0 0 0 0 0 0 q 0) ↔ v = v' := by
  constructor
  · rintro ⟨⟨T, bta1⟩, hT⟩
    change T = _ at hT
    subst hT
    have e := bta1 pt pt
    clear bta1
    revert e
    revert k v v' q
    decide +kernel
  · rintro rfl
    exact ⟨braidedTransData 0 0 0 0 0 0 k 0 0 0 0 0 0 v q 0, rfl⟩

/-- The transformation data with zero cells on the identity are not braided monoidal
transformation data from the braided data with `u = 0` to those with `ū = 1`: (BTA1) fails. -/
theorem not_braidedTransformationData_of_not_bta1 :
    ¬ ∃ θ : BraidedMonoidalTransformationData (braidedData 0 0 0 0 0 0 0 0 0 0 0)
        (braidedData 0 0 0 0 0 0 0 0 0 0 1),
      θ.toMonoidalTransformationData = transData 0 0 0 0 0 0 0 0 0 :=
  fun h => absurd ((exists_braidedTransformationData_iff 0 0 1 0).1 h) (by decide)

/-- Symmetric monoidal transformation data compare the cells `u` of their source and of their
target: between the symmetric monoidal homomorphism data with `u = v` and with `ū = v′` on the
identity of the double delooping of `ℤ/4` there are such data exactly when `v = v′`. The
naturality cell of a transformation at the identity 1-cell has value `0`, so the two sides of
(BTA1) have the values `ū + Π` and `Π + u`. -/
theorem nonempty_symmetricMonoidalTransformationData_iff (v v' : ZMod 4)
    (h : 2 * v = 2 * (1 * (0 + 0) + 0 + 0)) (h' : 2 * v' = 2 * (1 * (0 + 0) + 0 + 0)) :
    Nonempty (SymmetricMonoidalTransformationData (syllepticData 0 0 0 0 0 0 1 0 0 0 v h)
      (syllepticData 0 0 0 0 0 0 1 0 0 0 v' h')) ↔ v = v' := by
  constructor
  · rintro ⟨θ⟩
    have hn : val (θ.naturality (𝟙 pt)).hom + 0 = 0 + (0 + 0) := θ.naturality_id pt
    have hi : val (θ.naturality (𝟙 pt)).hom + val (θ.naturality (𝟙 pt)).inv = 0 :=
      (θ.naturality (𝟙 pt)).hom_inv_id
    have e : v' + (0 + (val (θ.tensorMod pt pt).hom + (0 + val (θ.naturality (𝟙 pt)).inv))) =
        0 + (0 + (0 + (val (θ.tensorMod pt pt).hom + (0 + (v + 0))))) := θ.bta1 pt pt
    have key : ∀ v v' c n i : ZMod 4, n + 0 = 0 + (0 + 0) → n + i = 0 →
        v' + (0 + (c + (0 + i))) = 0 + (0 + (0 + (c + (0 + (v + 0))))) → v = v' := by decide
    exact key _ _ _ _ _ hn hi e
  · rintro rfl
    exact ⟨braidedTransData 0 0 0 0 0 0 1 0 0 0 0 0 0 v 0 0⟩

/-- Symmetric monoidal modifications in the double delooping of `ℤ/4`: from the symmetric
monoidal transformation data with cells `Π = q`, `M = e` to those with `Π = q′`, `M = e′` there
is one exactly when `q - q′ = e - e′`; its value is then this difference. -/
theorem nonempty_symmetricMonoidalModification_iff (q e q' e' : ZMod 4) :
    Nonempty (MonoidalModification
      (braidedTransData 0 0 0 0 0 0 1 0 0 0 0 0 0 0 q e).toMonoidalTransformationData
      (braidedTransData 0 0 0 0 0 0 1 0 0 0 0 0 0 0 q' e').toMonoidalTransformationData) ↔ q - q' = e - e' :=
  nonempty_monoidalModification_iff 1 0 0 0 0 0 0 q e q' e'

/-- In the double delooping of `ℤ/4`, with identities for the object equalities and for the
side 1-cells, the square of value `n` on the identity 1-cell is a transport square exactly when
`n = 0`: the canonical cell `ρ ≪≫ λ⁻¹` has value `0`, and a transport square is that cell and no
other. -/
theorem isTransportSquare_val_iff (n : ZMod 4) :
    IsTransportSquare (x := 𝟙 pt) (y := 𝟙 pt) (c := 𝟙 pt) (c' := 𝟙 pt) rfl rfl
        (Iso.refl _) (Iso.refl _) (isoOf n) ↔ n = 0 :=
  ⟨fun ⟨_, hn⟩ => congrArg val (congrArg Iso.hom hn), fun h => ⟨rfl, Iso.ext (h ▸ rfl)⟩⟩

/-- Strictness fixes the 2-cells, not only the 1-cells. Between two of the symmetric structures
on the double delooping of `ℤ/4`, strict symmetric monoidal homomorphism data have the cells
`ω = γ = δ = u = 0`, the values of the coherence cells there; data with `u = 2` exist (on the
identity, between the structures with zero cells) and are not strict. -/
theorem cells_eq_zero_of_isStrict (p m y p' m' y' : ZMod 4)
    (K : SymmetricMonoidalHomomorphismData (symmetricOver p m y) (symmetricOver p' m' y'))
    (h : K.IsStrict) :
    val (K.ω pt pt pt).hom = 0 ∧ val (K.γ pt).hom = 0 ∧ val (K.δ pt).hom = 0 ∧
      val (K.u pt pt).hom = 0 :=
  cells_of_isStrict p m y p' m' y' K h

/-- Each of the cells alone breaks strictness: the data on the identity of the double delooping
of `ℤ/4` are not strict when one of `ω = 1`, `γ = 1`, `δ = 1`, `u = 2` holds and the other three
cells are zero. -/
theorem not_isStrict_syllepticData :
    ¬ SymmetricMonoidalHomomorphismData.IsStrict (syllepticData 0 0 0 0 0 0 1 1 0 0 0 (by decide)) ∧
    ¬ SymmetricMonoidalHomomorphismData.IsStrict (syllepticData 0 0 0 0 0 0 1 0 1 0 0 (by decide)) ∧
    ¬ SymmetricMonoidalHomomorphismData.IsStrict (syllepticData 0 0 0 0 0 0 1 0 0 1 0 (by decide)) ∧
    ¬ SymmetricMonoidalHomomorphismData.IsStrict
      (syllepticData 0 0 0 0 0 0 1 0 0 0 2 (by decide)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact fun h => absurd ((syllepticData_isStrict_iff _ _ _ _ _ _ _ _ _ _ _ _).1 h) (by decide)

end DeloopFour

section ConnectedInteger

open ConnectedIntegerModel

/-- In the connected bicategory of integers, whose objects are all joined by 1-cells, the
identity with the comparison `kχ` and arbitrary constant cells `ω = w`, `γ = g`, `δ = d` is
monoidal homomorphism data: the hypotheses of the four tests below hold for it, with any
values. -/
theorem kHom_spec (w g d : ℤ) :
    (kHom w g d).toPseudofunctor = Pseudofunctor.id KObj ∧
      (∀ {A B A' B' : KObj} (f : A ⟶ A') (g' : B ⟶ B'),
        val (tensorComparisonNat (kHom w g d).χ.hom f g').hom = 0) ∧
      ∀ A B C : KObj, val ((kHom w g d).ω A B C).hom = w ∧ val ((kHom w g d).γ A).hom = g ∧
        val ((kHom w g d).δ A).hom = d :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- The law of the modification `ω` has content: on the identity of the connected bicategory
of integers, with a comparison `χ` whose naturality cells have value `0`, the cell `ω` has the
same value at all triples of objects (every two objects are joined by a 1-cell). -/
theorem omega_const (H : MonoidalHomomorphismData kU kU)
    (hF : H.toPseudofunctor = Pseudofunctor.id KObj)
    (hχ : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat H.χ.hom f g).hom = 0) (A B C A' B' C' : KObj) :
    val (H.ω A' B' C').hom = val (H.ω A B C).hom := by
  obtain ⟨F, χ, ι, ω, ωn, γ, γn, δ, δn⟩ := H
  change F = _ at hF
  subst hF
  have hχ' : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat χ.hom f g).hom = 0 := hχ
  exact (val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_pasteNat_zero (val_assocNat _ _ _)
      (val_pasteNat_zero (val_tensorNat_zero (val_idNat _) (hχ' _ _)) (hχ' _ _)))).symm.trans
    ((congrArg val (ωn (oneCell A A' 0) (oneCell B B' 0) (oneCell C C' 0))).trans
      (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (hχ' _ _) (val_idNat _))
        (val_pasteNat_zero (hχ' _ _) (val_mapSquare_id_zero (val_assocNat _ _ _))))
        (val_whiskerRight_eq rfl _)))

/-- The law of the modification `γ` has content: on the identity of the connected bicategory
of integers, with a comparison `χ` whose naturality cells have value `0`, the cell `γ` has the
same value at all objects. -/
theorem gamma_const (H : MonoidalHomomorphismData kU kU)
    (hF : H.toPseudofunctor = Pseudofunctor.id KObj)
    (hχ : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat H.χ.hom f g).hom = 0) (A A' : KObj) :
    val (H.γ A').hom = val (H.γ A).hom := by
  obtain ⟨F, χ, ι, ω, ωn, γ, γn, δ, δn⟩ := H
  change F = _ at hF
  subst hF
  have hχ' : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat χ.hom f g).hom = 0 := hχ
  exact (val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_pasteNat_zero
      (val_tensorNat_zero rfl (val_idNat _))
      (val_pasteNat_zero (hχ' _ _) (val_mapSquare_id_zero (val_lNat _))))).symm.trans
    ((congrArg val (γn (oneCell A A' 0))).trans
      (val_comp_right_eq (val_lNat _) (val_whiskerRight_eq rfl _)))

/-- The law of the modification `δ` has content: on the identity of the connected bicategory
of integers, with a comparison `χ` whose naturality cells have value `0`, the cell `δ` has the
same value at all objects. -/
theorem delta_const (H : MonoidalHomomorphismData kU kU)
    (hF : H.toPseudofunctor = Pseudofunctor.id KObj)
    (hχ : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat H.χ.hom f g).hom = 0) (A A' : KObj) :
    val (H.δ A').hom = val (H.δ A).hom := by
  obtain ⟨F, χ, ι, ω, ωn, γ, γn, δ, δn⟩ := H
  change F = _ at hF
  subst hF
  have hχ' : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat χ.hom f g).hom = 0 := hχ
  exact (val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_rNat _)).symm.trans
    ((congrArg val (δn (oneCell A A' 0))).trans
      (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (val_idNat _) rfl)
        (val_pasteNat_zero (hχ' _ _) (val_mapSquare_id_zero (val_rNat _))))
        (val_whiskerRight_eq rfl _)))

/-- The braided data `kBraided w g d v` on the identity of the connected bicategory of integers
have the constant cell `u = v`, for any value: the hypotheses of the next test hold for them. -/
theorem kBraided_spec (w g d v : ℤ) :
    (kBraided w g d v).toMonoidalHomomorphismData = kHom w g d ∧
      ∀ A B : KObj, val ((kBraided w g d v).u A B).hom = v :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The law of the modification `u` has content: on the identity of the connected bicategory
of integers, with a comparison `χ` whose naturality cells have value `0`, the cell `u` of
braided monoidal homomorphism data has the same value at all pairs of objects. -/
theorem u_const
    (H : BraidedMonoidalHomomorphismData kSm.toBraidedMonoidalBicategory
      kSm.toBraidedMonoidalBicategory)
    (hF : H.toPseudofunctor = Pseudofunctor.id KObj)
    (hχ : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat H.χ.hom f g).hom = 0) (A B A' B' : KObj) :
    val (H.u A' B').hom = val (H.u A B).hom := by
  obtain ⟨⟨F, χ, ι, ω, ωn, γ, γn, δ, δn⟩, u, un⟩ := H
  change F = _ at hF
  subst hF
  have hχ' : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat χ.hom f g).hom = 0 := hχ
  exact (val_comp_left_eq (val_whiskerLeft_eq _ rfl) (val_pasteNat_zero (hχ' _ _)
      (val_mapSquare_id_zero (val_bNat _ _)))).symm.trans
    ((congrArg val (un (oneCell A A' 0) (oneCell B B' 0))).trans
      (val_comp_right_eq (val_pasteNat_zero (val_bNat _ _) (hχ' _ _))
        (val_whiskerRight_eq rfl _)))

/-- The transformation data `kTransData` on the identity transformation of the connected
bicategory of integers have the constant cells `Π = q`, `M = e`, for any values, and naturality
cells of value `0`: the hypotheses of the next test hold for them. -/
theorem kTransData_spec (w g d w' g' d' q e : ℤ) :
    (∀ {A A' : KObj} (f : A ⟶ A'),
        val ((kTransData w g d w' g' d' q e).naturality f).hom = 0) ∧
      (∀ A B : KObj, val ((kTransData w g d w' g' d' q e).tensorMod A B).hom = q) ∧
      val (kTransData w g d w' g' d' q e).unitMod.hom = e :=
  ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- The law of the modification `Π` has content: between monoidal homomorphism data on the
identity of the connected bicategory of integers whose comparisons have naturality cells of
value `0`, the cell `Π` of transformation data with naturality cells of value `0` has the same
value at all pairs of objects. -/
theorem tensorMod_const (H₁ H₂ : MonoidalHomomorphismData kU kU)
    (h₁ : H₁.toPseudofunctor = Pseudofunctor.id KObj)
    (h₂ : H₂.toPseudofunctor = Pseudofunctor.id KObj)
    (hχ₁ : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat H₁.χ.hom f g).hom = 0)
    (hχ₂ : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat H₂.χ.hom f g).hom = 0)
    (θ : MonoidalTransformationData H₁ H₂)
    (hθ : ∀ {A A' : KObj} (f : A ⟶ A'), val (θ.naturality f).hom = 0) (A B A' B' : KObj) :
    val (θ.tensorMod A' B').hom = val (θ.tensorMod A B).hom := by
  obtain ⟨F₁, χ₁, ι₁, ω₁, ωn₁, γ₁, γn₁, δ₁, δn₁⟩ := H₁
  obtain ⟨F₂, χ₂, ι₂, ω₂, ωn₂, γ₂, γn₂, δ₂, δn₂⟩ := H₂
  change F₁ = _ at h₁
  change F₂ = _ at h₂
  subst h₁ h₂
  obtain ⟨T, P, Pn, M⟩ := θ
  have hχ₁' : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat χ₁.hom f g).hom = 0 := hχ₁
  have hχ₂' : ∀ {A B A' B' : KObj} (f : A ⟶ A') (g : B ⟶ B'),
      val (tensorComparisonNat χ₂.hom f g).hom = 0 := hχ₂
  have hθ' : ∀ {A A' : KObj} (f : A ⟶ A'), val (T.naturality f).hom = 0 := hθ
  exact (val_comp_left_eq (val_whiskerLeft_eq _ rfl)
      (val_pasteNat_zero (hχ₁' _ _) (hθ' _))).symm.trans
    ((congrArg val (Pn (oneCell A A' 0) (oneCell B B' 0))).trans
      (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (hθ' _) (hθ' _)) (hχ₂' _ _))
        (val_whiskerRight_eq rfl _)))

end ConnectedInteger

section Chaotic

open ChaoticSymmetric

/-- The identity of the chaotic bicategory of `ℕ` (one object, the natural numbers as 1-cells,
one 2-cell between any two 1-cells), with identity 1-cells for `χ` and `ι`, as symmetric monoidal
homomorphism data between any two of the symmetric monoidal structures `sm t a b` (tensor of
1-cells `t`, associator 1-cell `a`, braiding 1-cell `b`): every law holds, the 2-cells being
unique. -/
def chaoticHom (t : ℕ → ℕ → ℕ) (a b : ℕ) (t' : ℕ → ℕ → ℕ) (a' b' : ℕ) :
    SymmetricMonoidalHomomorphismData (sm t a b) (sm t' a' b') where
  toPseudofunctor := Pseudofunctor.id _
  χ := equiv _ _ (fun _ => 𝟙 _) (fun _ => 𝟙 _)
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := twoCellIso _ _
  ω_naturality _ _ _ := twoCell_eq _ _
  γ _ := twoCellIso _ _
  γ_naturality _ := twoCell_eq _ _
  δ _ := twoCellIso _ _
  δ_naturality _ := twoCell_eq _ _
  u _ _ := twoCellIso _ _
  u_naturality _ _ := twoCell_eq _ _
  sha1 _ _ := twoCell_eq _ _

/-- Strictness is a condition on 1-cells too. The data `chaoticHom`, whose homomorphism, `χ` and
`ι` are identities and whose 2-cells are the only ones there are, are strict exactly when the two
structures have the same tensor of 1-cells, the same associator 1-cell and the same braiding
1-cell: `H(f ⊗ g) = Hf ⊗ Hg`, `H(a) = a′` and `H(b) = b′` each fail alone otherwise. -/
theorem chaoticHom_isStrict_iff (t : ℕ → ℕ → ℕ) (a b : ℕ) (t' : ℕ → ℕ → ℕ) (a' b' : ℕ) :
    (chaoticHom t a b t' a' b').IsStrict ↔ t = t' ∧ a = a' ∧ b = b' := by
  constructor
  · intro h
    refine ⟨funext fun x => funext fun y => ?_, ?_, ?_⟩
    · obtain ⟨e, -⟩ := h.χ_naturality (A := MonoidalSingleObj.star _)
        (B := MonoidalSingleObj.star _) (A' := MonoidalSingleObj.star _)
        (B' := MonoidalSingleObj.star _) (cell x) (cell y)
      exact congrArg elt e
    · obtain ⟨e, -⟩ := h.ω_eq (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
        (MonoidalSingleObj.star _)
      exact congrArg elt e
    · obtain ⟨e, -⟩ := h.u_eq (MonoidalSingleObj.star _) (MonoidalSingleObj.star _)
      exact congrArg elt e
  · rintro ⟨rfl, rfl, rfl⟩
    exact
      { mapId_eq := fun _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩
        mapComp_eq := fun _ _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩
        tensor_obj := fun _ _ => rfl
        χ_app := fun _ _ => rfl
        χ_naturality := fun _ _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩
        unit_obj := rfl
        ι_hom := rfl
        u_eq := fun _ _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩
        ω_eq := fun _ _ _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩
        γ_eq := fun _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩
        δ_eq := fun _ => ⟨rfl, Iso.ext (twoCell_eq _ _)⟩ }

/-- A function `φ` on the 1-cells of the chaotic bicategory of `ℕ`, as a pseudofunctor: its
comparison 2-cells are the only ones there are. -/
def chaoticMap (φ : ℕ → ℕ) :
    MonoidalSingleObj (ChaoticMonoid ℕ) ⥤ᵖ MonoidalSingleObj (ChaoticMonoid ℕ) where
  obj x := x
  map f := cell (φ (elt f))
  map₂ _ := (twoCellIso _ _).hom
  mapId _ := twoCellIso _ _
  mapComp _ _ := twoCellIso _ _
  map₂_id _ := twoCell_eq _ _
  map₂_comp _ _ := twoCell_eq _ _
  map₂_whisker_left _ _ _ _ := twoCell_eq _ _
  map₂_whisker_right _ _ := twoCell_eq _ _
  map₂_associator _ _ _ := twoCell_eq _ _
  map₂_left_unitor _ := twoCell_eq _ _
  map₂_right_unitor _ := twoCell_eq _ _

/-- Symmetric monoidal homomorphism data on `chaoticMap φ`, with identity `χ` and `ι`, for the
structure whose tensor of 1-cells, associator and braiding are constantly the identity 1-cell. -/
def chaoticMapHom (φ : ℕ → ℕ) :
    SymmetricMonoidalHomomorphismData (sm (fun _ _ => 1) 1 1) (sm (fun _ _ => 1) 1 1) where
  toPseudofunctor := chaoticMap φ
  χ := equiv _ _ (fun _ => 𝟙 _) (fun _ => 𝟙 _)
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := twoCellIso _ _
  ω_naturality _ _ _ := twoCell_eq _ _
  γ _ := twoCellIso _ _
  γ_naturality _ := twoCell_eq _ _
  δ _ := twoCellIso _ _
  δ_naturality _ := twoCell_eq _ _
  u _ _ := twoCellIso _ _
  u_naturality _ _ := twoCell_eq _ _
  sha1 _ _ := twoCell_eq _ _

/-- The underlying homomorphism of strict data is strict. Composition of 1-cells is the product
of `ℕ`, and the data on `chaoticMap φ` are strict exactly when `φ` is multiplicative: `φ` with
`φ 1 = 1` alone does not suffice, though every other condition then holds. -/
theorem chaoticMapHom_isStrict_iff (φ : ℕ → ℕ) :
    (chaoticMapHom φ).IsStrict ↔ φ 1 = 1 ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  constructor
  · intro h
    refine ⟨?_, fun x y => ?_⟩
    · obtain ⟨e, -⟩ := h.mapId_eq (MonoidalSingleObj.star _)
      exact congrArg elt e
    · obtain ⟨e, -⟩ := h.mapComp_eq (a := MonoidalSingleObj.star _)
        (b := MonoidalSingleObj.star _) (c := MonoidalSingleObj.star _) (cell x) (cell y)
      exact congrArg elt e
  · rintro ⟨h₁, hm⟩
    exact
      { mapId_eq := fun _ => ⟨congrArg cell h₁, Iso.ext (twoCell_eq _ _)⟩
        mapComp_eq := fun _ _ => ⟨congrArg cell (hm _ _), Iso.ext (twoCell_eq _ _)⟩
        tensor_obj := fun _ _ => rfl
        χ_app := fun _ _ => rfl
        χ_naturality := fun _ _ => ⟨congrArg cell h₁, Iso.ext (twoCell_eq _ _)⟩
        unit_obj := rfl
        ι_hom := rfl
        u_eq := fun _ _ => ⟨congrArg cell h₁, Iso.ext (twoCell_eq _ _)⟩
        ω_eq := fun _ _ _ => ⟨congrArg cell h₁, Iso.ext (twoCell_eq _ _)⟩
        γ_eq := fun _ => ⟨congrArg cell h₁, Iso.ext (twoCell_eq _ _)⟩
        δ_eq := fun _ => ⟨congrArg cell h₁, Iso.ext (twoCell_eq _ _)⟩ }

end Chaotic

section Canonical

open DiscDeloop in
/-- Symmetric monoidal homomorphism data on `shift t`: `χ` and `ι` are identities and the cells
`ω`, `γ`, `δ`, `u` are `0`. -/
def shiftHom (t : ZMod 2) :
    SymmetricMonoidalHomomorphismData
      (symmetricOfPairing (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2) fun _ _ => rfl)
      (symmetricOfPairing (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2) fun _ _ => rfl) where
  toPseudofunctor := shift t
  χ := shiftComparison t
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := DiscDeloop.isoOf 0
  ω_naturality {A B C A' B' C'} f g h := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    obtain ⟨rfl⟩ := h
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain ⟨c⟩ := C
    apply DiscDeloop.val_injective
    revert t a b c
    decide +kernel
  γ _ := DiscDeloop.isoOf 0
  γ_naturality {A A'} f := by
    obtain ⟨rfl⟩ := f
    obtain ⟨a⟩ := A
    apply DiscDeloop.val_injective
    revert t a
    decide +kernel
  δ _ := DiscDeloop.isoOf 0
  δ_naturality {A A'} f := by
    obtain ⟨rfl⟩ := f
    obtain ⟨a⟩ := A
    apply DiscDeloop.val_injective
    revert t a
    decide +kernel
  u _ _ := DiscDeloop.isoOf 0
  u_naturality {A B A' B'} f g := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    apply DiscDeloop.val_injective
    revert t a b
    decide +kernel
  sha1 A B := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    apply DiscDeloop.val_injective
    revert t a b
    decide +kernel

open ConnectedIntegerModel in
/-- Symmetric monoidal homomorphism data on the identity of the connected bicategory of integers,
with the comparison `productComparison t`, the identity `ι` and all of `ω`, `γ`, `δ`, `u` zero. -/
def productHom (t : ℤ) : SymmetricMonoidalHomomorphismData kSm kSm where
  toPseudofunctor := Pseudofunctor.id KObj
  χ := productComparison t
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := ConnectedIntegerModel.iso₀ rfl
  ω_naturality {A B C A' B' C'} f g h := hom₂_ext
    ((val_comp_sum (p := 0) rfl (val_pasteNat_sum (val_assocNat _ _ _) (val_pasteNat_sum
      (val_tensorNat_sum (val_idNat _) (val_productComparison_naturality t (g ×ₘ h)))
      (val_productComparison_naturality t (f ×ₘ kS.tensorHom g h))))).trans (Eq.trans
    (by
      show _ = t * (A'.n * B'.n - A.n * B.n) + 0 +
        (t * ((A'.n + B'.n) * C'.n - (A.n + B.n) * C.n) + 0) + 0
      show 0 + (0 + (0 + t * (B'.n * C'.n - B.n * C.n) +
        t * (A'.n * (B'.n + C'.n) - A.n * (B.n + C.n)))) = _
      ring)
    (val_comp_sum (val_pasteNat_sum (val_tensorNat_sum
      (val_productComparison_naturality t (f ×ₘ g)) (val_idNat _))
      (val_pasteNat_sum (val_productComparison_naturality t (kS.tensorHom f g ×ₘ h))
        (val_mapSquare_id_sum (val_assocNat _ _ _)))) (q := 0) rfl).symm))
  γ _ := ConnectedIntegerModel.iso₀ rfl
  γ_naturality {A A'} f := hom₂_ext
    ((val_comp_sum (p := 0) rfl (val_pasteNat_sum (val_tensorNat_sum (p := 0) rfl (val_idNat _))
      (val_pasteNat_sum (val_productComparison_naturality t (𝟙 kU.unit ×ₘ f))
        (val_mapSquare_id_sum (val_lNat _))))).trans (Eq.trans
    (by
      show 0 + (0 + 0 + (t * (0 * A'.n - 0 * A.n) + 0)) = 0 + 0
      ring)
    (val_comp_sum (val_lNat _) (q := 0) rfl).symm))
  δ _ := ConnectedIntegerModel.iso₀ rfl
  δ_naturality {A A'} f := hom₂_ext
    ((val_comp_sum (p := 0) rfl (val_rNat _)).trans (Eq.trans
    (by
      show 0 + 0 = 0 + 0 + (t * (A'.n * 0 - A.n * 0) + 0) + 0
      ring)
    (val_comp_sum (val_pasteNat_sum (val_tensorNat_sum (val_idNat _) (q := 0) rfl)
      (val_pasteNat_sum (val_productComparison_naturality t (f ×ₘ 𝟙 kU.unit))
        (val_mapSquare_id_sum (val_rNat _)))) (q := 0) rfl).symm))
  u _ _ := ConnectedIntegerModel.iso₀ rfl
  u_naturality {A B A' B'} f g := hom₂_ext
    ((val_comp_sum (p := 0) rfl (val_pasteNat_sum (val_productComparison_naturality t (f ×ₘ g))
      (val_mapSquare_id_sum (val_bNat _ _)))).trans (Eq.trans
    (by
      show 0 + (t * (A'.n * B'.n - A.n * B.n) + 0) = 0 + t * (B'.n * A'.n - B.n * A.n) + 0
      ring)
    (val_comp_sum (val_pasteNat_sum (val_bNat _ _)
      (val_productComparison_naturality t (g ×ₘ f))) (q := 0) rfl).symm))
  sha1 _ _ := hom₂_ext (by rfl)

/-- The underlying homomorphism must be strict on 2-cells too. `shift t`
preserves every composite and identity 1-cell, commutes with the tensor and leaves `ω`, `γ`, `δ`,
`u` zero; the data on it are strict exactly when its constraints vanish, that is, when `t = 0`. -/
theorem shiftHom_isStrict_iff (t : ZMod 2) : (shiftHom t).IsStrict ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨_, he⟩ := h.mapId_eq ⟨1⟩
    have e' := congrArg Iso.hom he
    have e : -(t * 1) = 0 :=
      Eq.trans (b := DiscDeloop.val (ZMod 2) ((shiftHom t).mapId ⟨1⟩).hom) rfl
        ((congrArg (DiscDeloop.val (ZMod 2)) e').trans (by simp))
    simpa using e
  · rintro rfl
    exact
      { mapId_eq := fun ⟨a⟩ => ⟨rfl, Iso.ext (DiscDeloop.val_injective
          ((neg_eq_zero.2 (zero_mul a)).trans (by simp)))⟩
        mapComp_eq := fun {_ b _} _ _ =>
          ⟨rfl, Iso.ext (DiscDeloop.val_injective
            ((zero_mul b.pt).trans (by simp)))⟩
        tensor_obj := fun _ _ => rfl
        χ_app := fun _ _ => rfl
        χ_naturality := fun f g => by
          obtain ⟨rfl⟩ := f
          obtain ⟨rfl⟩ := g
          exact ⟨rfl, Iso.ext rfl⟩
        unit_obj := rfl
        ι_hom := rfl
        u_eq := fun _ _ => ⟨rfl, Iso.ext rfl⟩
        ω_eq := fun _ _ _ => ⟨rfl, Iso.ext rfl⟩
        γ_eq := fun _ => ⟨rfl, Iso.ext rfl⟩
        δ_eq := fun _ => ⟨rfl, Iso.ext rfl⟩ }

/-- `χ` must be an identity transformation on 2-cells too. On the identity homomorphism, with
`χ` of identity components and naturality cell `t * (A' * B' - A * B)`, every tensor of 1-cells
is preserved and `ω`, `γ`, `δ`, `u` are zero; the data are strict exactly when `t = 0`. -/
theorem productHom_isStrict_iff (t : ℤ) : (productHom t).IsStrict ↔ t = 0 := by
  open ConnectedIntegerModel in
  constructor
  · intro h
    obtain ⟨_, he⟩ := h.χ_naturality (oneCell ⟨0⟩ ⟨1⟩ 0) (oneCell ⟨0⟩ ⟨1⟩ 0)
    have e' := congrArg Iso.hom he
    have e : t * (1 * 1 - 0 * 0) = 0 := congrArg ConnectedIntegerModel.val e'
    simpa using e
  · rintro rfl
    exact
      { mapId_eq := fun _ => ⟨rfl, Iso.ext rfl⟩
        mapComp_eq := fun _ _ => ⟨rfl, Iso.ext rfl⟩
        tensor_obj := fun _ _ => rfl
        χ_app := fun _ _ => rfl
        χ_naturality := fun _ _ => ⟨rfl, Iso.ext (hom₂_ext (zero_mul _))⟩
        unit_obj := rfl
        ι_hom := rfl
        u_eq := fun _ _ => ⟨rfl, Iso.ext rfl⟩
        ω_eq := fun _ _ _ => ⟨rfl, Iso.ext rfl⟩
        γ_eq := fun _ => ⟨rfl, Iso.ext rfl⟩
        δ_eq := fun _ => ⟨rfl, Iso.ext rfl⟩ }

end Canonical

section Thin

/-- The direction of a symmetric monoidal transformation. Between the symmetric monoidal
homomorphism data of two monotone additive maps `f`, `g : ℕ → ℕ` (on the thin bicategory of the
ordered monoid `ℕ`, whose 1-cells `a ⟶ b` are the inequalities `a ≤ b`), transformation data
from those of `f` to those of `g` exist exactly when `f ≤ g` pointwise: the component at `a` is
a 1-cell from `f a` to `g a`. -/
theorem nonempty_symmetricMonoidalTransformationData_thin_iff (f g : ℕ →+o ℕ) :
    Nonempty (SymmetricMonoidalTransformationData (ThinModel.syllepticData f)
      (ThinModel.syllepticData g)) ↔ ∀ a, f a ≤ g a :=
  ⟨fun ⟨θ⟩ => ThinModel.le_of_strongTrans θ.toStrongTrans,
    fun h => ⟨ThinModel.transDataOfLE _ _ fun a => h a.as⟩⟩

end Thin

section Closure

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- Over arbitrary bicategories with a tensor product and a unit, with no strictness and no
commutativity of 2-cells assumed, the identity transformation data of monoidal homomorphism
data `H` (identity 1-cells, with the unit constraints as the cells `Π` and `M`) satisfy
(MBTA1), (MBTA2) and (MBTA3): they are a monoidal transformation `H ⇒ H`. -/
theorem isMonoidalTransformation_idMTD (H : MonoidalHomomorphismData U U') :
    (SymBicatGeneral.idMTD H).IsMonoidalTransformation :=
  SymBicatGeneral.isMonoidalTransformation_idMTD H

/-- Over arbitrary bicategories with a tensor product and a unit the monoidal transformations
are closed under composition: if `θ : H₁ ⇒ H₂` and `θ' : H₂ ⇒ H₃` satisfy (MBTA1)–(MBTA3),
so do the pasted data of the composite `θ' ∘ θ`. Here the order of the pasted cells matters:
no 2-cells are assumed to commute. -/
theorem isMonoidalTransformation_compMTD (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (h : θ.IsMonoidalTransformation)
    (h' : θ'.IsMonoidalTransformation) :
    (SymBicatGeneral.compMTD θ θ').IsMonoidalTransformation :=
  SymBicatGeneral.isMonoidalTransformation_compMTD θ θ' h h'

end Closure

section OmegaStar

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U')

/-- `ω*` is a modification, over arbitrary bicategories with tensor and unit: its components are
natural in `(A, B, C)`. The law has the form of the modification law of `ω` (the field
`ω_naturality`), with the naturality cells of `a•` in the place of those of `a`. -/
theorem ωStar_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S'.tensorHom (H.map f) (S'.tensorHom (H.map g) (H.map h)) ◁ (H.ωStar A' B' C').hom ≫
        (pasteNat (S'.assocInvNat (H.map f) (H.map g) (H.map h))
          (pasteNat (S'.tensorNat (tensorComparisonNat H.χ.hom f g) (idNat (H.map h)))
            (tensorComparisonNat H.χ.hom (S.tensorHom f g) h))).hom =
      (pasteNat (S'.tensorNat (idNat (H.map f)) (tensorComparisonNat H.χ.hom g h))
          (pasteNat (tensorComparisonNat H.χ.hom f (S.tensorHom g h))
            (H.mapSquare (S.assocInvNat f g h)))).hom ≫
        (H.ωStar A B C).hom ▷ H.map (S.tensorHom (S.tensorHom f g) h) :=
  H.ωStar_naturality f g h

/-- The inverse of `ω*_{A,B,C}` is Mathlib's mate (`Bicategory.mateEquiv`) of `ω_{A,B,C}` under
the adjunctions `a′ ⊣ a′•` and `H(a) ⊣ H(a•)`, over arbitrary bicategories with tensor and
unit; the two associators bracket `(χ ⊗ 1) ≫ χ` and `(1 ⊗ χ) ≫ χ`. -/
theorem ωStar_inv_eq_mateEquiv (A B C : M) :
    (H.ωStar A B C).inv =
      mateEquiv (S'.assocAdjunction (H.obj A) (H.obj B) (H.obj C))
        (H.mapAdjunction (S.assocAdjunction A B C))
        ((α_ _ _ _).hom ≫ (H.ω A B C).hom) ≫ (α_ _ _ _).hom :=
  H.ωStar_inv_eq_mateEquiv A B C

end OmegaStar

section SymmetricModificationExamples

universe w₄ v₄ u₄

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {M''' : Type u₄} [Bicategory.{w₄, v₄} M''']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {S''' : TensorAssociator M'''}
  {π : Pentagonator S} {π' : Pentagonator S'} {π'' : Pentagonator S''} {π''' : Pentagonator S'''}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {hπ'' : π''.Associahedron}
  {hπ''' : π'''.Associahedron}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''} {U''' : TensorUnit S'''}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {ν'' : TwoUnitors U''} {ν''' : TwoUnitors U'''}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}
  {Sm''' : SymmetricMonoidalBicategory S''' π''' hπ''' U''' ν'''}

/-- Over arbitrary symmetric monoidal bicategories, the identity modification of symmetric
monoidal transformation data is a symmetric monoidal modification (Def. 2.8). -/
theorem exists_symmetricMonoidalModification_id
    {H₁ H₂ : SymmetricMonoidalHomomorphismData Sm Sm'}
    (θ : SymmetricMonoidalTransformationData H₁ H₂) :
    ∃ m : MonoidalModification θ.toMonoidalTransformationData θ.toMonoidalTransformationData,
      ∀ A, m.app A = 𝟙 (θ.app A) :=
  ⟨SymBicatGeneral.idMod θ.toMonoidalTransformationData, fun _ => rfl⟩

/-- Over arbitrary symmetric monoidal bicategories, the vertical composite of symmetric
monoidal modifications, with components `m_A ≫ m′_A`, is a symmetric monoidal modification
(Def. 2.9). -/
theorem exists_symmetricMonoidalModification_vcomp
    {H₁ H₂ : SymmetricMonoidalHomomorphismData Sm Sm'}
    {θ θ' θ'' : SymmetricMonoidalTransformationData H₁ H₂}
    (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (m' : MonoidalModification θ'.toMonoidalTransformationData θ''.toMonoidalTransformationData) :
    ∃ n : MonoidalModification θ.toMonoidalTransformationData θ''.toMonoidalTransformationData,
      ∀ A, n.app A = m.app A ≫ m'.app A :=
  ⟨SymBicatGeneral.vcompMod m m', fun _ => rfl⟩

/-- Def. 2.13 over arbitrary symmetric monoidal bicategories: the whiskering
`KmF : KθF ⇛ Kθ̃F` of a symmetric monoidal modification `m : θ ⇛ θ̃` by symmetric monoidal
homomorphism data `K` and `F` is a symmetric monoidal modification between the whiskered
transformation data; its underlying modification is the whiskering of the underlying
modifications, with components `K(m_{F(A)})`. -/
theorem exists_symmetricMonoidalModification_whisker
    (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    {θ θ' : SymmetricMonoidalTransformationData G G'}
        (m : MonoidalModification θ.toMonoidalTransformationData θ'.toMonoidalTransformationData)
    (K : SymmetricMonoidalHomomorphismData Sm'' Sm''') :
    ∃ n : MonoidalModification (SymBicatTri.postSMTD (SymBicatTri.preSMTD F θ) K).toMonoidalTransformationData
        
        (SymBicatTri.postSMTD (SymBicatTri.preSMTD F θ') K).toMonoidalTransformationData,
      n.toModification = MonoidalModification.whisker F.toMonoidalHomomorphismData m
        K.toMonoidalHomomorphismData ∧ ∀ A, n.app A = K.map₂ (m.app (F.obj A)) :=
  ⟨SymBicatTri.whiskerMod F m K, rfl, fun _ => rfl⟩

end SymmetricModificationExamples

section SplitTensorMod

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ : MonoidalHomomorphismData U U'}

/-- The split `Π` of Fig. 2.7 is a modification, over arbitrary bicategories with tensor and
unit: the components `splitTensorMod A B` are natural in `(A, B)`, for the pasted naturality
squares of `(θ_A ⊗ 1) ≫ (1 ⊗ θ_B) ≫ χ̄_{A,B}` and of `χ_{A,B} ≫ θ_{A⊗B}`. -/
theorem splitTensorMod_naturality (θ : MonoidalTransformationData H₁ H₂) {A B A' B' : M}
    (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (H₁.map f) (H₁.map g) ◁ (θ.splitTensorMod A' B').hom ≫
        (pasteNat (tensorComparisonNat H₁.χ.hom f g) (θ.naturality (S.tensorHom f g))).hom =
      (pasteNat (S'.tensorNat (θ.naturality f) (idNat (H₁.map g)))
          (pasteNat (S'.tensorNat (idNat (H₂.map f)) (θ.naturality g))
            (tensorComparisonNat H₂.χ.hom f g))).hom ≫
        (θ.splitTensorMod A B).hom ▷ H₂.map (S.tensorHom f g) :=
  θ.splitTensorMod_naturality f g

/-- The identification of the two drawings of `Π` loses nothing: a family of 2-cells
`m_A : θ_A ⟶ θ̃_A` satisfies the condition of Fig. 2.14 for `Π`, `Π̃` (drawn with `θ_A ⊗ θ_B`)
if and only if it satisfies it for the split cells of Fig. 2.7, with `m_A ⊗ 1` and `1 ⊗ m_B`
in the place of `m_A ⊗ m_B`. -/
theorem tensor_comm_iff_split (θ θ' : MonoidalTransformationData H₁ H₂)
    (m : ∀ A : M, θ.app A ⟶ θ'.app A) (A B : M) :
    (S'.tensor.map₂ (m A ×ₘ m B) ▷ H₂.χ.hom.app (A, B) ≫ (θ'.tensorMod A B).hom =
        (θ.tensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ m (S.tensorObj A B)) ↔
      S'.tensor.map₂ (m A ×ₘ 𝟙 (𝟙 (H₁.obj B))) ▷
            (S'.tensorHom (𝟙 (H₂.obj A)) (θ.app B) ≫ H₂.χ.hom.app (A, B)) ≫
          S'.tensorHom (θ'.app A) (𝟙 (H₁.obj B)) ◁
            S'.tensor.map₂ (𝟙 (𝟙 (H₂.obj A)) ×ₘ m B) ▷ H₂.χ.hom.app (A, B) ≫
          (θ'.splitTensorMod A B).hom =
        (θ.splitTensorMod A B).hom ≫ H₁.χ.hom.app (A, B) ◁ m (S.tensorObj A B) :=
  MonoidalTransformationData.tensor_comm_iff_split θ θ' m A B

/-- For the identity transformation data of `H` the split `Π` consists of the unit comparisons
`1 ⊗ 1 ≅ 1` of the tensor and of unitors only: each of the two factors `1 ⊗ 1` is replaced by
an identity, one after the other. -/
theorem splitTensorMod_idMTD (H : MonoidalHomomorphismData U U') (A B : M) :
    ((SymBicatGeneral.idMTD H).splitTensorMod A B).hom =
      S'.tensorHom (𝟙 (H.obj A)) (𝟙 (H.obj B)) ◁
          ((S'.tensorIdIso (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (A, B) ≫ (λ_ _).hom) ≫
        (S'.tensorIdIso (H.obj A) (H.obj B)).hom ▷ H.χ.hom.app (A, B) ≫ (λ_ _).hom ≫
        (ρ_ _).inv :=
  MonoidalTransformationData.splitTensorMod_idMTD H A B

end SplitTensorMod

section UMate

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {π : Pentagonator S}
  {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S}
  {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
  (H : BraidedMonoidalHomomorphismData Br Br')

/-- `u•` is a modification, over arbitrary braided monoidal bicategories: its components are
natural in `(A, B)`, for the pasted naturality squares of `b′• ≫ χ` and of `χ ≫ H(b•)`. -/
theorem uMate_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (H.map f) (H.map g) ◁ (H.uMate A' B').hom ≫
        (pasteNat (tensorComparisonNat H.χ.hom f g)
          (H.mapSquare (Br.braiding.bInvNat g f))).hom =
      (pasteNat (Br'.braiding.bInvNat (H.map g) (H.map f))
          (tensorComparisonNat H.χ.hom g f)).hom ≫
        (H.uMate A B).hom ▷ H.map (S.tensorHom g f) :=
  H.uMate_naturality f g

/-- `u•_{A,B}` is Mathlib's mate (`Bicategory.mateEquiv`) of the inverse of `u_{B,A}` under the
adjunctions `b′ ⊣ b′•` and `H(b) ⊣ H(b•)`, over arbitrary braided monoidal bicategories. -/
theorem uMate_hom_eq_mateEquiv (A B : M) :
    (H.uMate A B).hom =
      mateEquiv (Br'.braiding.bAdjunction (H.obj B) (H.obj A))
        (H.mapAdjunction (Br.braiding.bAdjunction B A)) (H.u B A).inv :=
  H.uMate_hom_eq_mateEquiv A B

end UMate

section Twisted

open ConnectedIntegerModel

/-- The twisted associator on the connected bicategory of integers (objects joined by 1-cells
of every degree, 2-cells with integer values that add under every composition), for a twist
`T`: its naturality cell at `(f, f', f'')` has value `c₁ deg f + c₂ deg f' + c₃ deg f''`, its
components have degree `a`, its unit has value `u` and its counit `-u`. The homomorphism data
`kHomX T x w g d` over it have the constant cell `ω = w`. -/
theorem kHomX_assoc_spec (T : Twist) (x w g d : ℤ) :
    (∀ {X Y Z X' Y' Z' : KObj} (f : X ⟶ X') (f' : Y ⟶ Y') (f'' : Z ⟶ Z'),
        val ((kSt T).assocNat f f' f'').hom =
          T.c₁ * deg f + T.c₂ * deg f' + T.c₃ * deg f'') ∧
      (∀ X Y Z : KObj, deg ((kSt T).assocApp X Y Z) = T.a ∧
        val ((kSt T).assocUnitIso X Y Z).hom = T.u ∧
        val ((kSt T).assocCounitIso X Y Z).hom = -T.u) ∧
      ∀ A B C : KObj, val ((kHomX T x w g d).ω A B C).hom = w :=
  ⟨fun _ _ _ => rfl, fun X Y Z => ⟨rfl, rfl, val_assocCounitIso_tw T X Y Z⟩, fun _ _ _ => rfl⟩

/-- The twisted unitors: their naturality cells at `f` have values `cl deg f` and `cr deg f`,
their components degrees `dl` and `dr`. The homomorphism data `kHomX T x w g d` over them have
the constant cells `γ = g` and `δ = d`. -/
theorem kHomX_unit_spec (T : Twist) (x w g d : ℤ) :
    (∀ {X X' : KObj} (f : X ⟶ X'), val ((kUt T).lNat f).hom = T.cl * deg f ∧
        val ((kUt T).rNat f).hom = T.cr * deg f) ∧
      (∀ X : KObj, deg ((kUt T).lApp X) = T.dl ∧ deg ((kUt T).rApp X) = T.dr) ∧
      ∀ A : KObj, val ((kHomX T x w g d).γ A).hom = g ∧ val ((kHomX T x w g d).δ A).hom = d :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- The transformation data `kTransX` from `kHomX T x₁ w₁ g₁ d₁` to `kHomX T x₂ w₂ g₂ d₂` have
components of degree `x₁ - x₂`, naturality cells of value `s deg f` and the constant cells
`Π = q`, `M = e`. -/
theorem kTransX_spec (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) :
    (∀ A : KObj, deg ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).app A) = x₁ - x₂) ∧
      (∀ {A A' : KObj} (f : A ⟶ A'),
        val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).naturality f).hom = s * deg f) ∧
      (∀ A B : KObj, val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).tensorMod A B).hom = q) ∧
      val (kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).unitMod.hom = e :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- The pasting (MBTA1.a) of Fig. 2.8 in the twisted model, region by region: the cell `ω` of
the source; `Π ⊗ 1` and `Π_{AB,C}`, each of value `q`; the naturality cell of the associator
at `(1, 1, θ_C)`, inverted, `-c₃ (x₁ - x₂)`; the naturality cell of `θ` at the associator,
inverted, `-s a`; the unit of the associator, inverted, `-u`. A pasting with one of these
regions left out, doubled, not inverted, or with the associator cell taken at another slot has
another value. -/
theorem mbta1a_twisted (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) (A B C : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1a A B C).hom =
      w₁ + 2 * q - T.c₃ * (x₁ - x₂) - s * T.a - T.u :=
  ConnectedIntegerModel.mbta1a_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A B C

/-- The pasting (MBTA1.b) of Fig. 2.9 in the twisted model, region by region: the cell `ω̄` of
the target; `1 ⊗ Π` and `Π_{A,BC}`, each of value `q`; the naturality cells of the associator
at `(1, θ_B, 1)` and at `(θ_A, 1, 1)`, `c₂ (x₁ - x₂)` and `c₁ (x₁ - x₂)`; the counit of the
associator, `-u`. -/
theorem mbta1b_twisted (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) (A B C : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta1b A B C).hom =
      w₂ + 2 * q + (T.c₁ + T.c₂) * (x₁ - x₂) - T.u :=
  ConnectedIntegerModel.mbta1b_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A B C

/-- The two sides of (MBTA2), Figs. 2.10 and 2.11, in the twisted model, region by region. The
first: `Π_{I,A}`; the naturality cell of `θ` at the left unitor, inverted, `-s dl`; the cell
`γ` of the source, inverted; the naturality cell of the left unitor at `θ_A`, inverted,
`-cl (x₁ - x₂)`. The second: the cell `M` and the cell `γ̄` of the target, inverted. -/
theorem mbta2_twisted (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2a A).hom =
        q - s * T.dl - g₁ - T.cl * (x₁ - x₂) ∧
      val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta2b A).hom = e - g₂ :=
  ⟨ConnectedIntegerModel.mbta2a_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A,
    ConnectedIntegerModel.mbta2b_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A⟩

/-- The two sides of (MBTA3) in the twisted model, region by region. The first: `Π_{A,I}`; the
naturality cell of `θ` at the right unitor, inverted, `-s dr`; the cell `δ` of the source; the
naturality cell of the right unitor at `θ_A`, inverted, `-cr (x₁ - x₂)`. The second: the cell
`M` and the cell `δ̄` of the target. -/
theorem mbta3_twisted (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) (A : KObj) :
    val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3a A).hom =
        q - s * T.dr + d₁ - T.cr * (x₁ - x₂) ∧
      val ((kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).mbta3b A).hom = e + d₂ :=
  ⟨ConnectedIntegerModel.mbta3a_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A,
    ConnectedIntegerModel.mbta3b_twisted T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e A⟩

/-- In the twisted model the transformation data `kTransX` are a monoidal transformation
exactly when three equations between the parameters hold, one for each of (MBTA1), (MBTA2),
(MBTA3); every naturality cell of the associator, of the unitors and of `θ` that the figures
paste enters them. -/
theorem isMonoidalTransformation_twisted_iff (T : Twist) (x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e : ℤ) :
    (kTransX T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).IsMonoidalTransformation ↔
      w₁ - w₂ = (T.c₁ + T.c₂ + T.c₃) * (x₁ - x₂) + s * T.a ∧
        q - s * T.dl - g₁ - T.cl * (x₁ - x₂) = e - g₂ ∧
        q - s * T.dr + d₁ - T.cr * (x₁ - x₂) = e + d₂ :=
  ⟨fun h => ⟨(mbta1_twisted_iff T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).1 h.mbta1,
      (mbta2_twisted_iff T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).1 h.mbta2,
      (mbta3_twisted_iff T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).1 h.mbta3⟩,
    fun h => ⟨(mbta1_twisted_iff T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).2 h.1,
      (mbta2_twisted_iff T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).2 h.2.1,
      (mbta3_twisted_iff T x₁ w₁ g₁ d₁ x₂ w₂ g₂ d₂ s q e).2 h.2.2⟩⟩

end Twisted

section GeneralBraided

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {π : Pentagonator S} {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron}
  {U'' : TensorUnit S''} {ν'' : TwoUnitors U''} {π'' : Pentagonator S''}
  {hπ'' : π''.Associahedron}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}

/-- In every symmetric monoidal bicategory the two sides of (BHA1) of the identity homomorphism
agree at all objects: the image of the hexagonator on the one side is its own hexagonator on
the other, the cells `ω` and `u` being units. -/
theorem bha1a_eq_bha1b_braidedId (A B C : M) :
    ((SymBicatId.braidedId Sm).bha1a A B C).hom = ((SymBicatId.braidedId Sm).bha1b A B C).hom :=
  SymBicatId.braidedId_bha1 A B C

/-- In every symmetric monoidal bicategory the two sides of (BHA2) of the identity homomorphism
agree at all objects, the associators here being traversed backwards. -/
theorem bha2a_eq_bha2b_braidedId (A B C : M) :
    ((SymBicatId.braidedId Sm).bha2a A B C).hom = ((SymBicatId.braidedId Sm).bha2b A B C).hom :=
  SymBicatId.braidedId_bha2 Sm A B C

/-- If the two sides of (BHA1) agree for `H` and for `K`, they agree for the composite `KH`,
whose `χ`, `ω` and `u` are pasted from those of the factors: the axiom is the one under which
braided homomorphisms compose, in arbitrary symmetric monoidal bicategories. -/
theorem bha1a_eq_bha1b_comp {H : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (hH : ∀ A B C, (H.bha1a A B C).hom = (H.bha1b A B C).hom)
    (hK : ∀ A B C, (K.bha1a A B C).hom = (K.bha1b A B C).hom) (A B C : M) :
    ((SymBicatComp.compBraided H K).bha1a A B C).hom =
      ((SymBicatComp.compBraided H K).bha1b A B C).hom :=
  SymBicatComp.compBraided_bha1 H K hH hK A B C

/-- If the two sides of (BHA2) agree for `H` and for `K`, they agree for the composite `KH`. -/
theorem bha2a_eq_bha2b_comp {H : SymmetricMonoidalHomomorphismData Sm Sm'}
    {K : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (hH : ∀ A B C, (H.bha2a A B C).hom = (H.bha2b A B C).hom)
    (hK : ∀ A B C, (K.bha2a A B C).hom = (K.bha2b A B C).hom) (A B C : M) :
    ((SymBicatComp.compBraided H K).bha2a A B C).hom =
      ((SymBicatComp.compBraided H K).bha2b A B C).hom :=
  SymBicatComp.compBraided_bha2 H K hH hK A B C

/-- A source with many objects: from the discrete bicategory of the group `ℤ/4` into its double
delooping, `u_{a,b} = t·a·b` makes the sides of both braiding axioms agree at every triple of
objects, by bilinearity of the pairing. -/
theorem bha_sides_pairing (t : ZMod 4) (A B C : LocallyDiscrete DeloopFour.Disc) :
    ((DeloopFour.pairingData t).bha1a A B C).hom = ((DeloopFour.pairingData t).bha1b A B C).hom ∧
      ((DeloopFour.pairingData t).bha2a A B C).hom =
        ((DeloopFour.pairingData t).bha2b A B C).hom :=
  ⟨DeloopFour.pairing_bha1 t A B C, DeloopFour.pairing_bha2 t A B C⟩

end GeneralBraided


section Genuine

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} {H₁ H₂ : MonoidalHomomorphism MB MB'}

/-- Between monoidal homomorphisms of monoidal bicategories, with their pentagonators, 2-unitors
and axioms, the source's notion is recovered: data `(θ, Π, M)` underlie a monoidal
transformation exactly when the two sides agree in each of the three axioms. -/
theorem exists_monoidalTransformation_iff_sides
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData) :
    (∃ θ' : MonoidalTransformation H₁ H₂, θ'.toMonoidalTransformationData = θ) ↔
      (∀ A B C : M, (θ.mbta1a A B C).hom = (θ.mbta1b A B C).hom) ∧
        (∀ A : M, (θ.mbta2a A).hom = (θ.mbta2b A).hom) ∧
        ∀ A : M, (θ.mbta3a A).hom = (θ.mbta3b A).hom :=
  ⟨fun ⟨θ', e⟩ => e ▸ ⟨θ'.mbta1, θ'.mbta2, θ'.mbta3⟩,
    fun h => ⟨.ofData θ ⟨h.1, h.2.1, h.2.2⟩, rfl⟩⟩

/-- In that setting the same data underlie a monoidal transformation exactly when they satisfy
`IsMonoidalTransformation`. -/
theorem exists_monoidalTransformation_iff_isMonoidalTransformation
    (θ : MonoidalTransformationData H₁.toMonoidalHomomorphismData H₂.toMonoidalHomomorphismData) :
    (∃ θ' : MonoidalTransformation H₁ H₂, θ'.toMonoidalTransformationData = θ) ↔
      θ.IsMonoidalTransformation :=
  (exists_monoidalTransformation_iff_sides θ).trans
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.mbta1, h.mbta2, h.mbta3⟩⟩

variable
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}
  {K₁ K₂ : BraidedMonoidalHomomorphism Br Br'}

/-- Between braided monoidal homomorphisms the source's notion is recovered: monoidal
transformation data underlie a braided monoidal transformation exactly when they satisfy (BTA1),
so form braided data, and those braided data satisfy `IsBraidedMonoidalTransformation`. -/
theorem exists_braidedMonoidalTransformation_iff
    (θ : MonoidalTransformationData
      K₁.toBraidedMonoidalHomomorphismData.toMonoidalHomomorphismData
      K₂.toBraidedMonoidalHomomorphismData.toMonoidalHomomorphismData) :
    (∃ θ' : BraidedMonoidalTransformation K₁ K₂,
        θ'.toBraidedMonoidalTransformationData.toMonoidalTransformationData = θ) ↔
      ∃ h : TensorComparison.BraidingCompatible θ.toStrongTrans θ.tensorMod K₁.u K₂.u,
        BraidedMonoidalTransformationData.IsBraidedMonoidalTransformation
          (H₁ := K₁.toBraidedMonoidalHomomorphismData)
          (H₂ := K₂.toBraidedMonoidalHomomorphismData) ⟨θ, h⟩ :=
  ⟨fun ⟨θ', e⟩ => e ▸ ⟨θ'.bta1, ⟨θ'.mbta1, θ'.mbta2, θ'.mbta3⟩⟩,
    fun ⟨_, hθ⟩ => ⟨.ofData _ hθ, rfl⟩⟩

end Genuine

section BraidedClosure

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'} {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  {Sm' : SymmetricMonoidalBicategory S' π' hπ' U' ν'}
  {H₁ H₂ H₃ : SymmetricMonoidalHomomorphismData Sm Sm'}

/-- The identity of a symmetric monoidal homomorphism is a braided monoidal transformation. -/
theorem isBraidedMonoidalTransformation_idData :
    (SymBicatGeneral.idData H₁).IsBraidedMonoidalTransformation :=
  SymBicatGeneral.isMonoidalTransformation_idMTD _

/-- The composite of two braided monoidal transformations is one: its `Π` and `M` are pasted
from those of the factors and satisfy (BTA1) and (MBTA1)–(MBTA3). -/
theorem isBraidedMonoidalTransformation_compData (θ : SymmetricMonoidalTransformationData H₁ H₂)
    (θ' : SymmetricMonoidalTransformationData H₂ H₃) (h : θ.IsBraidedMonoidalTransformation)
    (h' : θ'.IsBraidedMonoidalTransformation) :
    (SymBicatGeneral.compData θ θ').IsBraidedMonoidalTransformation :=
  SymBicatGeneral.isMonoidalTransformation_compMTD _ _ h h'

variable {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S'' : TensorAssociator M''}
  {U'' : TensorUnit S''} {ν'' : TwoUnitors U''} {π'' : Pentagonator S''}
  {hπ'' : π''.Associahedron} {Sm'' : SymmetricMonoidalBicategory S'' π'' hπ'' U'' ν''}

/-- Whiskered with a homomorphism after it, a braided monoidal transformation is one: it
satisfies (BTA1) and (MBTA1)–(MBTA3). -/
theorem exists_postWhisker_isBraidedMonoidalTransformation
    (θ : SymmetricMonoidalTransformationData H₁ H₂) (h : θ.IsBraidedMonoidalTransformation)
    (K : SymmetricMonoidalHomomorphismData Sm' Sm'') :
    ∃ ψ : SymmetricMonoidalTransformationData (SymBicatComp.compositeData H₁ K)
        (SymBicatComp.compositeData H₂ K),
      ψ.toMonoidalTransformationData =
          SymBicatTri.postMTD θ.toMonoidalTransformationData K.toMonoidalHomomorphismData ∧
        ψ.IsBraidedMonoidalTransformation :=
  ⟨⟨_, SymBicatTri.law_post_bta1 θ K⟩, rfl, θ.postMTD_mbta1 _ h.mbta1, θ.postMTD_mbta2 _ h.mbta2,
    θ.postMTD_mbta3 _ h.mbta3⟩

/-- Whiskered with a homomorphism before it, a braided monoidal transformation is one: it
satisfies (BTA1) and (MBTA1)–(MBTA3). -/
theorem exists_preWhisker_isBraidedMonoidalTransformation
    (F : SymmetricMonoidalHomomorphismData Sm Sm')
    {G G' : SymmetricMonoidalHomomorphismData Sm' Sm''}
    (θ : SymmetricMonoidalTransformationData G G') (h : θ.IsBraidedMonoidalTransformation) :
    ∃ ψ : SymmetricMonoidalTransformationData (SymBicatComp.compositeData F G)
        (SymBicatComp.compositeData F G'),
      ψ.toMonoidalTransformationData =
          SymBicatTri.preMTD F.toMonoidalHomomorphismData θ.toMonoidalTransformationData ∧
        ψ.IsBraidedMonoidalTransformation :=
  ⟨⟨_, SymBicatTri.law_pre_bta1 F θ⟩, rfl, θ.preMTD_mbta1 _ h.mbta1, θ.preMTD_mbta2 _ h.mbta2,
    θ.preMTD_mbta3 _ h.mbta3⟩

end BraidedClosure

end CategoryTheory.Bicategory.HomomorphismSanity
