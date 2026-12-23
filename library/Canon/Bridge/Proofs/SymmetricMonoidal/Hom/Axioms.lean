/-
The braiding and syllepsis axioms of homomorphism data, in unbundled form.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Data

/-!
# The braiding axioms of a symmetric monoidal homomorphism, unbundled

The axioms (SHA1), (BHA1) and (BHA2) of a homomorphism between bundled symmetric monoidal
bicategories are those of its unbundled data.

## Main results

* `Canon.Bridge.Hom.homData_sha1`, `Canon.Bridge.Hom.homData_bha1`,
  `Canon.Bridge.Hom.homData_bha2`: (SHA1) holds for the unbundled data, and
  (BHA1), (BHA2) pass to and from them.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

/-- The two readings of (SHA1) over plain cells: with the double braiding read downwards to the
identity, and with the syllepsis read upwards from it. -/
theorem sha1_core {C : Type*} [Bicategory C] {p q r r' : C} {b₁ : p ⟶ q} {b₂ : q ⟶ p}
    {χ : p ⟶ r} {χ' : q ⟶ r'} {d₁ : r ⟶ r'} {d₂ : r' ⟶ r} (ε : b₁ ≫ b₂ ≅ 𝟙 p)
    (εH : d₁ ≫ d₂ ≅ 𝟙 r) (u₁ : b₁ ≫ χ' ≅ χ ≫ d₁) (u₂ : b₂ ≫ χ ≅ χ' ≫ d₂) :
    ε.hom ▷ χ ≫ (λ_ χ).hom = (α_ _ _ _).hom ≫ b₁ ◁ u₂.hom ≫ (α_ _ _ _).inv ≫
        u₁.hom ▷ d₂ ≫ (α_ _ _ _).hom ≫ χ ◁ εH.hom ≫ (ρ_ χ).hom ↔
      𝟙 χ ⊗≫ ε.inv ▷ χ ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ χ) =
        𝟙 χ ⊗≫ χ ◁ εH.inv ⊗≫ u₁.inv ▷ d₂ ⊗≫ b₁ ◁ u₂.inv ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ χ) := by
  let L := whiskerRightIso ε χ ≪≫ λ_ χ
  let R := α_ _ _ _ ≪≫ whiskerLeftIso b₁ u₂ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso u₁ d₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso χ εH ≪≫ ρ_ χ
  constructor
  · intro h
    have h' := congrArg Iso.inv (Iso.ext h : L = R)
    simp [L, R] at h'
    calc _ = ((λ_ χ).inv ≫ ε.inv ▷ χ) ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ χ) := by bicategory
      _ = _ := by rw [h']; bicategory
  · intro h
    refine congrArg Iso.hom (Iso.ext_inv (α := L) (β := R) ?_)
    simp only [L, R, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
    calc _ = (𝟙 χ ⊗≫ ε.inv ▷ χ ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ χ)) ⊗≫ 𝟙 ((b₁ ≫ b₂) ≫ χ) := by bicategory
      _ = _ := by rw [h]; bicategory

/-- The two readings of (BHA1) over plain cells, in opposite directions. -/
theorem bha1_core {C : Type*} [Bicategory C]
    {O O₁ O₂ O₃ O₄ A₁ A₂ B₁ B₂ P₁ P₂ Q₁ Q₂ Q₃ R₁ R₂ R₃ Z : C}
    {t₁ : O ⟶ A₁} {t₂ : A₁ ⟶ A₂} {t₃ : A₂ ⟶ B₁} {t₄ : B₁ ⟶ B₂} {t₅ : B₂ ⟶ Z}
    {u₁ : O ⟶ O₁} {u₂ : O₁ ⟶ O₂} {u₃ : O₂ ⟶ O₃} {u₄ : O₃ ⟶ O₄} {u₅ : O₄ ⟶ Z}
    {x₁ : O₁ ⟶ P₁} {x₂ : P₁ ⟶ B₁} {bR : P₁ ⟶ P₂} {x₃ : P₂ ⟶ B₂} {x₄ : O₂ ⟶ P₂}
    {s₁ : A₂ ⟶ Q₁} {s₂ : Q₁ ⟶ Q₂} {s₃ : Q₂ ⟶ Z}
    {m₁ : O ⟶ R₁} {m₂ : R₁ ⟶ R₂} {n₃ : R₂ ⟶ O₃} {z₁ : R₁ ⟶ Q₃} {z₂ : Q₃ ⟶ Q₁} {q : A₁ ⟶ Q₃}
    {y₁ : R₂ ⟶ R₃} {y₂ : R₃ ⟶ O₄} {y₃ : R₃ ⟶ Q₂}
    (W : t₁ ≫ t₂ ≫ t₃ ≅ u₁ ≫ x₁ ≫ x₂) (Ua : bR ≫ x₃ ≅ x₂ ≫ t₄) (BN : x₁ ≫ bR ≅ u₂ ≫ x₄)
    (W' : x₄ ≫ x₃ ≫ t₅ ≅ u₃ ≫ u₄ ≫ u₅) (K : s₁ ≫ s₂ ≫ s₃ ≅ t₃ ≫ t₄ ≫ t₅)
    (X₁ : q ≫ z₂ ≅ t₂ ≫ s₁) (Q : t₁ ≫ q ≅ m₁ ≫ z₁) (W'' : z₁ ≫ z₂ ≫ s₂ ≅ m₂ ≫ y₁ ≫ y₃)
    (X₂ : y₂ ≫ u₅ ≅ y₃ ≫ s₃) (P : y₁ ≫ y₂ ≅ n₃ ≫ u₄) (N : u₁ ≫ u₂ ≫ u₃ ≅ m₁ ≫ m₂ ≫ n₃)
    :
    (whiskerLeftIso t₁ (whiskerLeftIso t₂ K) ≪≫ whiskerLeftIso t₁ (α_ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso W _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso Ua.symm _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso BN _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ W')).hom =
      (whiskerLeftIso t₁ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso X₁.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Q _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso W'' _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ X₂.symm)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso P _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso N.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _)).hom ↔
    𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ u₁ ◁ u₂ ◁ W'.inv ⊗≫ u₁ ◁ BN.inv ▷ (x₃ ≫ t₅) ⊗≫
        u₁ ◁ x₁ ◁ Ua.hom ▷ t₅ ⊗≫ W.inv ▷ (t₄ ≫ t₅) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) =
      𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ N.hom ▷ (u₄ ≫ u₅) ⊗≫ m₁ ◁ m₂ ◁ P.inv ▷ u₅ ⊗≫
        m₁ ◁ m₂ ◁ y₁ ◁ X₂.hom ⊗≫ m₁ ◁ W''.inv ▷ s₃ ⊗≫ Q.inv ▷ (z₂ ≫ s₂ ≫ s₃) ⊗≫
        t₁ ◁ X₁.hom ▷ (s₂ ≫ s₃) ⊗≫ t₁ ◁ t₂ ◁ K.hom ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) := by
  let L := (whiskerLeftIso t₁ (whiskerLeftIso t₂ K) ≪≫ whiskerLeftIso t₁ (α_ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso W _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso Ua.symm _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso BN _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ W'))
  let R := (whiskerLeftIso t₁ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso X₁.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Q _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso W'' _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ X₂.symm)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso P _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso N.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _))
  have hL : 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ u₁ ◁ u₂ ◁ W'.inv ⊗≫ u₁ ◁ BN.inv ▷ (x₃ ≫ t₅) ⊗≫
        u₁ ◁ x₁ ◁ Ua.hom ▷ t₅ ⊗≫ W.inv ▷ (t₄ ≫ t₅) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) = L.inv ≫ t₁ ◁ t₂ ◁ K.hom := by
    rw [← cancel_mono (t₁ ◁ t₂ ◁ K.inv), Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      K.hom_inv_id]
    simp only [L, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    bicategory
  have hR : 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ u₄ ≫ u₅) ⊗≫ N.hom ▷ (u₄ ≫ u₅) ⊗≫ m₁ ◁ m₂ ◁ P.inv ▷ u₅ ⊗≫
        m₁ ◁ m₂ ◁ y₁ ◁ X₂.hom ⊗≫ m₁ ◁ W''.inv ▷ s₃ ⊗≫ Q.inv ▷ (z₂ ≫ s₂ ≫ s₃) ⊗≫
        t₁ ◁ X₁.hom ▷ (s₂ ≫ s₃) ⊗≫ t₁ ◁ t₂ ◁ K.hom ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅) = R.inv ≫ t₁ ◁ t₂ ◁ K.hom := by
    simp only [R, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    bicategory
  rw [hL, hR, cancel_mono]
  exact ⟨fun h => congrArg Iso.inv (Iso.ext h : L = R),
    fun h => congrArg Iso.hom (Iso.ext_inv h : L = R)⟩

/-- A tensor with an identity on the right, pasted from the tensorator. -/
theorem tensorNat_refl_right {B : Type*} [Bicategory B] (S : TensorAssociator B) {a a' b b' c : B}
    {f : a ⟶ b} {g : b ⟶ a'} {f' : a ⟶ b'} {g' : b' ⟶ a'} (η : f ≫ g ≅ f' ≫ g') :
    (tensorator S.tensor f' g' (𝟙 c) (𝟙 c) ≪≫
          S.tensorHomIso (Iso.refl _) (λ_ (𝟙 c))).hom ≫
        S.tensor.map₂ (η.inv ×ₘ 𝟙 (𝟙 c)) ≫
        (tensorator S.tensor f g (𝟙 c) (𝟙 c) ≪≫ S.tensorHomIso (Iso.refl _) (λ_ (𝟙 c))).inv =
      (S.tensorNat (u := f) (x' := g) η (Iso.refl (𝟙 c ≫ 𝟙 c))).inv := by
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, ← S.tensor.map₂_comp_assoc]

/-- A tensor with an identity on the left, pasted from the tensorator. -/
theorem tensorNat_refl_left {B : Type*} [Bicategory B] (S : TensorAssociator B) {a a' b b' c : B}
    {f : a ⟶ b} {g : b ⟶ a'} {f' : a ⟶ b'} {g' : b' ⟶ a'} (η : f ≫ g ≅ f' ≫ g') :
    (tensorator S.tensor (𝟙 c) (𝟙 c) f' g' ≪≫
          S.tensorHomIso (λ_ (𝟙 c)) (Iso.refl _)).hom ≫
        S.tensor.map₂ (𝟙 (𝟙 c) ×ₘ η.inv) ≫
        (tensorator S.tensor (𝟙 c) (𝟙 c) f g ≪≫ S.tensorHomIso (λ_ (𝟙 c)) (Iso.refl _)).inv =
      (S.tensorNat (v := f) (y' := g) (Iso.refl (𝟙 c ≫ 𝟙 c)) η).inv := by
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, ← S.tensor.map₂_comp_assoc]

/-- The reversed associativity cell over plain cells, read from either end. -/
theorem omega_inv_core {C : Type*} [Bicategory C] {P P' A₁ A₂ B₁ Z : C} {a : P ⟶ P'}
    {ai : P' ⟶ P} {t₁ : P ⟶ A₁} {t₂ : A₁ ⟶ A₂} {h : A₂ ⟶ Z} {hi : Z ⟶ A₂} {x₁ : P' ⟶ B₁}
    {x₂ : B₁ ⟶ Z} (ε : ai ≫ a ≅ 𝟙 P') (η : 𝟙 A₂ ≅ h ≫ hi)
    (η' : h ≫ hi ≅ 𝟙 A₂) (hη : η.symm = η') (W : t₁ ≫ t₂ ≫ h ≅ a ≫ x₁ ≫ x₂) :
    ((whiskerLeftIso ai (whiskerLeftIso t₁ ((ρ_ t₂).symm ≪≫ whiskerLeftIso t₂ η))) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso W hi) ≪⊗≫
        whiskerRightIso ε (x₁ ≫ x₂ ≫ hi) ≪≫ λ_ (x₁ ≫ x₂ ≫ hi)).hom =
      ((λ_ (x₁ ≫ x₂ ≫ hi)).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        whiskerLeftIso _ (whiskerRightIso W.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ η')) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))).inv := by
  subst hη
  simp [bicategoricalIsoComp]

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}} (H : OurData M N)

/-- (SHA1) for the unbundled data of homomorphism data. -/
theorem homData_sha1 (a b : M.carrier) :
    @Canon.SymmetricMonoidalHomomorphismData.SHA1 M.carrier _ (symMonData M) N.carrier _
      (symMonData N) (homData H) a b := by
  have := (sha1_core (N.symmetric.syllepsis.fullTwistIso (H.obj a) (H.obj b))
    ((H.mapComp _ _).symm ≪≫ H.map₂Iso (M.symmetric.syllepsis.fullTwistIso a b) ≪≫ H.mapId _)
    (H.u a b) (H.u b a)).1 (H.sha1 a b)
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_inv] at this
  exact this

/-- (BHA1) holds for homomorphism data exactly when it holds for their unbundled data. -/
theorem homData_bha1 : H.toBraidedMonoidalHomomorphismData.BHA1 ↔ ∀ a b c : M.carrier,
    @Canon.SymmetricMonoidalHomomorphismData.BHA1 M.carrier _ (symMonData M) N.carrier _
      (symMonData N) (homData H) a b c := by
  refine forall₃_congr fun a b c => ?_
  have := (bha1_core (H.ω a b c) (H.u a (M.monoidal.tensorObj b c))
    (N.symmetric.braiding.bNat (𝟙 (H.obj a)) (H.χ.hom.app (b, c))) (H.ω b c a)
    ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (M.symmetric.hexagonators.hexR a b c).symm ≪≫
      H.mapComp₃ _ _ _)
    (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (H.map (M.symmetric.braiding.bApp a b)))
      (H.mapId c).symm) (H.χ.hom.app (M.monoidal.tensorObj b a, c)) ≪≫
      tensorComparisonNat H.χ.hom (M.symmetric.braiding.bApp a b) (𝟙 c))
    (N.monoidal.tensorNat (H.u a b).symm (Iso.refl (𝟙 (H.obj c) ≫ 𝟙 (H.obj c)))) (H.ω b a c)
    (whiskerRightIso (N.monoidal.tensorHomIso (H.mapId b).symm
      (Iso.refl (H.map (M.symmetric.braiding.bApp a c))))
      (H.χ.hom.app (b, M.monoidal.tensorObj c a)) ≪≫
      tensorComparisonNat H.χ.hom (𝟙 b) (M.symmetric.braiding.bApp a c))
    (N.monoidal.tensorNat (Iso.refl (𝟙 (H.obj b) ≫ 𝟙 (H.obj b))) (H.u a c).symm)
    (N.symmetric.hexagonators.hexR (H.obj a) (H.obj b) (H.obj c)))
  erw [← tensorNat_refl_left, ← tensorNat_refl_right] at this
  exact this

/-- The reversed associativity cell of the unbundled data is the inverse of `ω*`. -/
theorem homData_associativityCellInv (a b c : M.carrier) :
    (@Canon.SymmetricMonoidalHomomorphismData.associativityCellInv M.carrier _ (symMonData M)
      N.carrier _ (symMonData N) (homData H) a b c).hom = (H.ωStar a b c).inv := by
  have := omega_inv_core (N.monoidal.assocCounitIso (H.obj a) (H.obj b) (H.obj c))
    ((H.mapId _).symm ≪≫ H.map₂Iso (M.monoidal.assocUnitIso a b c) ≪≫ H.mapComp _ _)
    ((H.mapComp _ _).symm ≪≫ H.map₂Iso (M.monoidal.assocUnitIso a b c).symm ≪≫ H.mapId _)
    (Iso.ext (Category.assoc _ _ _)) (H.ω a b c).symm.symm
  exact this

set_option maxHeartbeats 1000000 in
-- the pastings on both sides are compared cell by cell
/-- (BHA2) holds for homomorphism data exactly when it holds for their unbundled data. -/
theorem homData_bha2 : H.toBraidedMonoidalHomomorphismData.BHA2 ↔ ∀ a b c : M.carrier,
    @Canon.SymmetricMonoidalHomomorphismData.BHA2 M.carrier _ (symMonData M) N.carrier _
      (symMonData N) (homData H) a b c := by
  refine forall₃_congr fun a b c => ?_
  have := (bha1_core (H.ωStar a b c) (H.u (M.monoidal.tensorObj a b) c)
    (N.symmetric.braiding.bNat (H.χ.hom.app (a, b)) (𝟙 (H.obj c))) (H.ωStar c a b)
    ((H.mapComp₃ _ _ _).symm ≪≫ H.map₂Iso (M.symmetric.hexagonators.hexS a b c).symm ≪≫
      H.mapComp₃ _ _ _)
    (whiskerRightIso (N.monoidal.tensorHomIso (H.mapId a).symm
      (Iso.refl (H.map (M.symmetric.braiding.bApp b c))))
      (H.χ.hom.app (a, M.monoidal.tensorObj c b)) ≪≫
      tensorComparisonNat H.χ.hom (𝟙 a) (M.symmetric.braiding.bApp b c))
    (N.monoidal.tensorNat (Iso.refl (𝟙 (H.obj a) ≫ 𝟙 (H.obj a))) (H.u b c).symm)
    (H.ωStar a c b)
    (whiskerRightIso (N.monoidal.tensorHomIso (Iso.refl (H.map (M.symmetric.braiding.bApp a c)))
      (H.mapId b).symm) (H.χ.hom.app (M.monoidal.tensorObj c a, b)) ≪≫
      tensorComparisonNat H.χ.hom (M.symmetric.braiding.bApp a c) (𝟙 b))
    (N.monoidal.tensorNat (H.u a c).symm (Iso.refl (𝟙 (H.obj b) ≫ 𝟙 (H.obj b))))
    (N.symmetric.hexagonators.hexS (H.obj a) (H.obj b) (H.obj c)))
  erw [← tensorNat_refl_left, ← tensorNat_refl_right] at this
  rw [← homData_associativityCellInv, ← homData_associativityCellInv,
    ← homData_associativityCellInv] at this
  exact this

end Canon.Bridge.Hom
