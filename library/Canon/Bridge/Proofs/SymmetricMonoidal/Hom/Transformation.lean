/-
Symmetric monoidal transformations, bundled and unbundled.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Homomorphism
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Transformation

/-!
# Symmetric monoidal transformations as unbundled transformations

The symmetric monoidal transformations between two bundled homomorphisms are, with the same
components and cells, those between the homomorphisms read unbundled.

## Main definitions

* `Canon.Bridge.Hom.transEquiv`: the bijection of transformations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory SymBicatGeneral
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

/-- A compatibility with two inverted cells, with the cells moved across. -/
theorem isCompatible_inv_iff {B : Type*} [Bicategory B] {a a' b b' : B} {u u' : a ⟶ b}
    {v v' : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} (s : f ≫ v ≅ u ≫ g) (t : f ≫ v' ≅ u' ≫ g)
    (p : u' ≅ u) (p' : v' ≅ v) :
    f ◁ p'.inv ≫ t.hom = s.hom ≫ p.inv ▷ g ↔ t.hom ≫ p.hom ▷ g = f ◁ p'.hom ≫ s.hom := by
  rw [← cancel_epi (f ◁ p'.hom), ← cancel_mono (p.hom ▷ g)]
  simp

/-- The prism of (MBTA1) as a compatibility of two pasted squares. -/
theorem assocPrism_iff {C : Type*} [Bicategory C] {O₀ O₄ O₅ O₆ O₇ O₈ R₁ R₂ R₃ V₂ V₃ W₁ : C}
    {m₃ : O₀ ⟶ O₅} {c₂ : O₅ ⟶ O₆}
    {χ₂' : O₆ ⟶ O₇} {h₂ : O₇ ⟶ O₈} {a₁ : O₀ ⟶ R₁} {d₁ : R₁ ⟶ R₂} {χ₁'' : R₂ ⟶ R₃}
    {k : R₃ ⟶ O₈} {c₁ : O₀ ⟶ V₂} {m₁₂ : V₂ ⟶ O₆} {χ₁' : V₂ ⟶ V₃} {n : V₃ ⟶ O₇} {h₁ : V₃ ⟶ R₃}
    {a₂ : O₅ ⟶ O₄} {d₂ : O₄ ⟶ W₁} {χ₂'' : W₁ ⟶ O₈} {m₃' : R₁ ⟶ O₄} {m₂₃ : R₂ ⟶ W₁}
    (E₁ : m₃ ≫ c₂ ≅ c₁ ≫ m₁₂) (P' : m₁₂ ≫ χ₂' ≅ χ₁' ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂)
    (ω₁ : c₁ ≫ χ₁' ≫ h₁ ≅ a₁ ≫ d₁ ≫ χ₁'') (ω₂ : c₂ ≫ χ₂' ≫ h₂ ≅ a₂ ≫ d₂ ≫ χ₂'')
    (A : m₃ ≫ a₂ ≅ a₁ ≫ m₃') (E₂ : m₃' ≫ d₂ ≅ d₁ ≫ m₂₃) (P'' : m₂₃ ≫ χ₂'' ≅ χ₁'' ≫ k) :
    AssocAxiomPrism E₁ P' N ω₁ ω₂ A E₂ P'' ↔
      BicatSquare.IsCompatible (BicatSquare.paste A (BicatSquare.paste E₂ P''))
        (BicatSquare.paste E₁ (BicatSquare.paste P' N.symm)) ω₁.symm ω₂.symm := by
  refine Iff.trans ?_ (isCompatible_inv_iff _ _ ω₁ ω₂).symm
  rw [AssocAxiomPrism, ← cancel_mono ((α_ a₁ (d₁ ≫ χ₁'') k).hom ≫ a₁ ◁ (α_ d₁ χ₁'' k).hom)]
  simp

/-- The prism of a unit axiom as a compatibility of two pasted squares. -/
theorem unitPrism_iff {C : Type*} [Bicategory C] {P₀ Q₀ P₁ P₂ X₁ X₂ Y₁ Y₂ : C} {a₁ : P₀ ⟶ P₁}
    {m : P₁ ⟶ P₂} {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂} {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂}
    {k : Y₁ ⟶ Y₂} {t : P₀ ⟶ Q₀} {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂}
    (P : m ≫ χ₂ ≅ χ₁ ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂) (g₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁)
    (g₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂) (L : t ≫ l₂ ≅ l₁ ≫ k) (μ : a₁ ≫ m ≅ t ≫ a₂) :
    UnitAxiomPrism P N g₁ g₂ L μ ↔
      BicatSquare.IsCompatible (BicatSquare.paste μ.symm (BicatSquare.paste P N.symm)) L g₁ g₂ := by
  rw [UnitAxiomPrism,
    ← cancel_epi ((α_ t a₂ (χ₂ ≫ h₂)).inv ≫ μ.inv ▷ (χ₂ ≫ h₂) ≫ (α_ a₁ m (χ₂ ≫ h₂)).hom),
    ← cancel_mono L.hom]
  simp [BicatSquare.IsCompatible, eq_comm]

/-- The printed pastings of (MBTA3) over plain cells agree exactly when the unit axiom prism for
the adjoint inverses of the unitors commutes. -/
theorem printed_unit_iff {C : Type*} [Bicategory C] {A₁ A₂ P₀ Q₀ Q₁ P₁ P₂ X₁ X₂ : C}
    {k : A₁ ⟶ A₂} {r₁ : A₁ ⟶ P₀} {r₂ : A₂ ⟶ Q₀} {t : P₀ ⟶ Q₀} {b : Q₀ ⟶ Q₁} {q : Q₁ ⟶ P₂}
    {a₁ : P₀ ⟶ P₁} {p : P₁ ⟶ Q₁} {m : P₁ ⟶ P₂} {a₂ : Q₀ ⟶ P₂} {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂}
    {n : X₁ ⟶ X₂} {h₁ : A₁ ⟶ X₁} {h₂ : A₂ ⟶ X₂} (R : k ≫ r₂ ≅ r₁ ≫ t) (W : t ≫ b ≅ a₁ ≫ p)
    (s : p ≫ q ≅ m) (P : m ≫ χ₂ ≅ χ₁ ≫ n) (δ₁ : h₁ ≅ r₁ ≫ a₁ ≫ χ₁) (δ₂ : h₂ ≅ r₂ ≫ a₂ ≫ χ₂)
    (N : h₁ ≫ n ≅ k ≫ h₂) (Z : b ≫ q ≅ a₂) (μ : a₁ ≫ m ≅ t ≫ a₂)
    (hμ : t ◁ Z.hom = (α_ t b q).inv ≫ W.hom ▷ q ≫ (α_ a₁ p q).hom ≫ a₁ ◁ s.hom ≫ μ.hom) :
    (α_ _ _ _).inv ≫ R.hom ▷ _ ≫ (α_ _ _ _).hom ≫
          r₁ ◁ ((α_ _ _ _).inv ≫ W.hom ▷ _ ≫ (α_ _ _ _).hom ≫
            a₁ ◁ ((α_ p q χ₂).symm ≪≫ whiskerRightIso s χ₂ ≪≫ P).hom ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv ≫ δ₁.inv ▷ n ≫ N.hom =
        k ◁ (r₂ ◁ ((α_ _ _ _).inv ≫ Z.hom ▷ χ₂) ≫ δ₂.inv) ↔
      BicatSquare.IsCompatible N.symm
        (BicatSquare.paste R (BicatSquare.paste μ.symm P)) δ₁ δ₂ := by
  have e : (α_ _ _ _).inv ≫ R.hom ▷ _ ≫ (α_ _ _ _).hom ≫
          r₁ ◁ ((α_ _ _ _).inv ≫ W.hom ▷ _ ≫ (α_ _ _ _).hom ≫
            a₁ ◁ ((α_ p q χ₂).symm ≪≫ whiskerRightIso s χ₂ ≪≫ P).hom ≫ (α_ _ _ _).inv) ≫
          (α_ _ _ _).inv ≫ δ₁.inv ▷ n ≫ N.hom =
      (k ◁ r₂ ◁ ((α_ b q χ₂).inv ≫ Z.hom ▷ χ₂)) ≫
        (BicatSquare.paste R (BicatSquare.paste μ.symm P)).hom ≫ δ₁.inv ▷ n ≫ N.hom := by
    calc _ = 𝟙 _ ⊗≫ R.hom ▷ (b ≫ q ≫ χ₂) ⊗≫
          r₁ ◁ ((α_ t b q).inv ≫ W.hom ▷ q ≫ (α_ a₁ p q).hom ≫ a₁ ◁ s.hom ≫
            μ.hom ≫ μ.inv) ▷ χ₂ ⊗≫ r₁ ◁ a₁ ◁ P.hom ⊗≫ (δ₁.inv ▷ n ≫ N.hom) := by
          rw [μ.hom_inv_id]
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (R.hom ▷ (b ≫ q) ≫ (r₁ ≫ t) ◁ Z.hom) ▷ χ₂ ⊗≫ r₁ ◁ μ.inv ▷ χ₂ ⊗≫
          r₁ ◁ a₁ ◁ P.hom ⊗≫ (δ₁.inv ▷ n ≫ N.hom) := by
          rw [← reassoc_of% hμ]
          bicategory
      _ = _ := by
          rw [← whisker_exchange]
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
          bicategory
  rw [e, whiskerLeft_comp k _ δ₂.inv, cancel_epi, ← cancel_epi (k ◁ δ₂.hom)]
  simp only [BicatSquare.IsCompatible, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  rw [← cancel_mono (δ₁.inv ▷ n), ← cancel_mono N.hom]
  simp

/-- The equation of (BTA1) over plain cells as a compatibility of two pasted squares. -/
theorem braidPrism_iff {C : Type*} [Bicategory C] {O O₁ O' O₁' X X₁ Y Y₁ : C} {f : O ⟶ O'}
    {g : O₁ ⟶ O₁'} {b : O ⟶ O₁} {b' : O' ⟶ O₁'} {χ : O ⟶ X} {χ' : O' ⟶ X₁} {ψ : O₁ ⟶ Y}
    {ψ' : O₁' ⟶ Y₁} {n : X ⟶ X₁} {n' : Y ⟶ Y₁} {h : X ⟶ Y} {h' : X₁ ⟶ Y₁} (P : f ≫ χ' ≅ χ ≫ n)
    (N : h ≫ n' ≅ n ≫ h') (B : f ≫ b' ≅ b ≫ g) (P' : g ≫ ψ' ≅ ψ ≫ n') (u₁ : b ≫ ψ ≅ χ ≫ h)
    (u₂ : b' ≫ ψ' ≅ χ' ≫ h') :
    f ◁ u₂.hom ≫ (α_ _ _ _).inv ≫ P.hom ▷ h' ≫ (α_ _ _ _).hom ≫ χ ◁ N.inv =
        (α_ _ _ _).inv ≫ B.hom ▷ ψ' ≫ (α_ _ _ _).hom ≫ b ◁ P'.hom ≫ (α_ _ _ _).inv ≫
          u₁.hom ▷ n' ≫ (α_ _ _ _).hom ↔
      (BicatSquare.paste B P').hom ≫ u₁.hom ▷ n' =
        f ◁ u₂.hom ≫ (BicatSquare.paste P N.symm).hom := by
  rw [← cancel_mono (α_ χ h n').inv]
  simp [eq_comm]

/-- The inverse of a tensor of squares is the tensor of their inverses. -/
theorem tensorNat_symm {B : Type*} [Bicategory B] (S : TensorAssociator B) {a b a' b' c d c' d' : B}
    {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    (S.tensorNat σ τ).symm = S.tensorNat σ.symm τ.symm := by
  ext
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso]

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMonData

variable {H K : OurData M N}

/-- Transformation data between bundled homomorphism data, read unbundled. -/
def transData (θ : MonoidalTransformationData H.toMonoidalHomomorphismData
      K.toMonoidalHomomorphismData) :
    Canon.SymmetricMonoidalTransformationData (homData H) (homData K) where
  toStrongTrans := θ.toStrongTrans
  tensorCell := θ.tensorMod
  unitCell := θ.unitMod
  tensorCell_natural f g := θ.tensorMod_naturality f g

/-- Transformation data between homomorphism data read unbundled, bundled. -/
def ofTransData (θ : Canon.SymmetricMonoidalTransformationData (homData H) (homData K)) :
    MonoidalTransformationData H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData where
  toStrongTrans := θ.toStrongTrans
  tensorMod := θ.tensorCell
  tensorMod_naturality f g := θ.tensorCell_natural f g
  unitMod := θ.unitCell

variable (θ : MonoidalTransformationData H.toMonoidalHomomorphismData
  K.toMonoidalHomomorphismData)

/-- (MBTA1) of transformation data is that of the data read unbundled. -/
theorem transData_mbta1 :
    θ.MBTA1 ↔ ∀ a b c : M.carrier, (transData θ).MBTA1 a b c :=
  forall₃_congr fun a b c => (mbta1_iff_prism θ a b c).trans (assocPrism_iff ..)

/-- (MBTA2) of transformation data is that of the data read unbundled. -/
theorem transData_mbta2 : θ.MBTA2 ↔ ∀ a : M.carrier, (transData θ).MBTA2 a :=
  forall_congr' fun a => by
    refine ((mbta2_iff_prism θ a).trans (unitPrism_iff ..)).trans ?_
    rw [unitSquareL, tensorNat_symm]
    exact Iff.rfl

/-- (MBTA3) of transformation data is that of the data read unbundled. -/
theorem transData_mbta3 : θ.MBTA3 ↔ ∀ a : M.carrier, (transData θ).MBTA3 a :=
  forall_congr' fun a => by
    refine (θ.mbta3_iff_printed a).trans ?_
    refine (printed_unit_iff (N.monoidal.tensorUnit.rInvNat (θ.app a))
      (N.monoidal.tensorNat (idNat (θ.app a)) (idNat H.ι.hom).symm) _
      (θ.tensorMod a M.monoidal.tensorUnit.unit) (H.δFig a) (K.δFig a)
      (θ.naturality (M.monoidal.tensorUnit.rInvApp a)) _ (unitSquareR θ a) ?_).trans ?_
    · have key := map₂_assoc_split' N.monoidal.tensor
        (f := θ.app a ×ₘ 𝟙 N.monoidal.tensorUnit.unit) (g := 𝟙 (K.obj a) ×ₘ H.ι.hom)
        (h := 𝟙 (K.obj a) ×ₘ θ.app M.monoidal.tensorUnit.unit) (e := 𝟙 (K.obj a) ×ₘ K.ι.hom)
        (f' := 𝟙 (H.obj a) ×ₘ H.ι.hom) (g' := θ.app a ×ₘ 𝟙 (H.obj M.monoidal.tensorUnit.unit))
        (e' := θ.app a ×ₘ θ.app M.monoidal.tensorUnit.unit)
        ((λ_ (𝟙 (K.obj a))).hom ×ₘ θ.unitMod.hom)
        ((idNat (θ.app a)).hom ×ₘ (idNat H.ι.hom).inv)
        ((ρ_ (θ.app a)).hom ×ₘ (λ_ (θ.app M.monoidal.tensorUnit.unit)).hom)
        ((idNat (θ.app a)).inv ×ₘ (θ.unitMod ≪≫ (λ_ _).symm).hom)
        (by apply Prod.ext <;> simp [idNat])
      simp only [unitSquareR, TensorAssociator.tensorNat, TensorAssociator.tensorHomIso,
        tensorator, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
      exact key
    · rw [unitSquareR, tensorNat_symm]
      exact Iff.rfl

/-- (BTA1) of braided transformation data is that of the data read unbundled. -/
theorem transData_bta1 :
    SymBicatGeneral.BTA1 (Sm := M.symmetric) (Sm' := N.symmetric) θ ↔
      ∀ a b : M.carrier, (transData θ).BTA1 a b :=
  forall₂_congr fun a b => by
    refine Iff.trans ?_ (isCompatible_inv_iff _ _ (H.u a b) (K.u a b)).symm
    exact braidPrism_iff (θ.tensorMod a b) (θ.naturality (M.symmetric.braiding.bApp a b))
      (N.symmetric.braiding.bNat (θ.app a) (θ.app b)) (θ.tensorMod b a) (H.u a b) (K.u a b)

section Bundled

variable {H₁ H₂ : Bicategory.SymmetricMonoidalHomomorphism M N}

/-- A bundled transformation, read unbundled. -/
def trans (θ : Bicategory.SymmetricMonoidalTransformation H₁ H₂) :
    Canon.SymmetricMonoidalTransformation (hom H₁) (hom H₂) where
  toSymmetricMonoidalTransformationData := transData θ.toMonoidalTransformationData
  mbta1 := (transData_mbta1 _).1 θ.mbta1
  mbta2 := (transData_mbta2 _).1 θ.mbta2
  mbta3 := (transData_mbta3 _).1 θ.mbta3
  bta1 := (transData_bta1 _).1 θ.bta1

/-- A transformation between homomorphisms read unbundled, bundled. -/
def ofTrans (θ : Canon.SymmetricMonoidalTransformation (hom H₁) (hom H₂)) :
    Bicategory.SymmetricMonoidalTransformation H₁ H₂ where
  __ := ofTransData θ.toSymmetricMonoidalTransformationData
  bta1 := (transData_bta1 (ofTransData θ.toSymmetricMonoidalTransformationData)).2 θ.bta1
  mbta1 := (transData_mbta1 (ofTransData θ.toSymmetricMonoidalTransformationData)).2 θ.mbta1
  mbta2 := (transData_mbta2 (ofTransData θ.toSymmetricMonoidalTransformationData)).2 θ.mbta2
  mbta3 := (transData_mbta3 (ofTransData θ.toSymmetricMonoidalTransformationData)).2 θ.mbta3

/-- The bundled transformations between two homomorphisms are the transformations between the
homomorphisms read unbundled. -/
def transEquiv : Bicategory.SymmetricMonoidalTransformation H₁ H₂ ≃
    Canon.SymmetricMonoidalTransformation (hom H₁) (hom H₂) where
  toFun := trans
  invFun := ofTrans
  left_inv _ := rfl
  right_inv _ := rfl

end Bundled

end Canon.Bridge.Hom
