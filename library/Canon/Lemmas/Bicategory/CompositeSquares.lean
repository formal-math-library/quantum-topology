/-
The cells of monoidal homomorphism data as squares, and the cells of a composite as pastings of
those of the two factors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# The cells of a composite homomorphism as squares

The associativity cell `ω` of homomorphism data is read as a square `ωSquare` whose top is the
associator of the target, whose bottom is the image of that of the source and whose ends are
`χLeft = (χ ⊗ 1) ≫ χ` and `χRight = (1 ⊗ χ) ≫ χ`.  For a composite `KH` each end is compared with
the end of `K` followed by the image under `K` of that of `H` (`compEndLeft`, `compEndRight`), and
`ωSquare` of `KH` is, through these comparisons, the pasting of `ωSquare` of `K` with the image of
`ωSquare` of `H` (`compωSquare`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

namespace MonoidalHomomorphismData

variable (H : MonoidalHomomorphismData U U')

/-- The end `(χ ⊗ 1) ≫ χ` of the associativity square. -/
abbrev χLeft (A B C : M) :
    S'.tensorObj (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) ⟶
      H.obj (S.tensorObj (S.tensorObj A B) C) :=
  S'.tensorHom (H.χApp A B) (𝟙 (H.obj C)) ≫ H.χApp (S.tensorObj A B) C

/-- The end `(1 ⊗ χ) ≫ χ` of the associativity square. -/
abbrev χRight (A B C : M) :
    S'.tensorObj (H.obj A) (S'.tensorObj (H.obj B) (H.obj C)) ⟶
      H.obj (S.tensorObj A (S.tensorObj B C)) :=
  S'.tensorHom (𝟙 (H.obj A)) (H.χApp B C) ≫ H.χApp A (S.tensorObj B C)

/-- The associativity cell `ω` as a square on the associators. -/
def ωSquare (A B C : M) :
    S'.assocApp (H.obj A) (H.obj B) (H.obj C) ≫ H.χRight A B C ≅
      H.χLeft A B C ≫ H.map (S.assocApp A B C) :=
  (H.ω A B C).symm ≪≫ (α_ _ _ _).symm

/-- The unit comparison as a square with identity ends. -/
def idSquare (X : M) : 𝟙 (H.obj X) ≫ 𝟙 (H.obj X) ≅ 𝟙 (H.obj X) ≫ H.map (𝟙 X) :=
  whiskerLeftIso _ (H.mapId X).symm

/-- The tensor of a square with a unit square on the right, through the identity square. -/
theorem tensorNat_idSquare_right {a b a' b' : M'} {p : a ⟶ a'} {p' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} (σ : p ≫ x' ≅ x ≫ p') (C : M) :
    S'.tensorNat σ (H.idSquare C) = S'.tensorNat σ (Iso.refl (𝟙 (H.obj C) ≫ 𝟙 (H.obj C))) ≪≫
      whiskerLeftIso _ (S'.tensorHomIso (Iso.refl p') (H.mapId C).symm) := by
  ext
  have h := S'.tensorNat_legs (σ := σ) (σ' := σ) (μ := 𝟙 p) (μ' := 𝟙 p')
    (τ := Iso.refl (𝟙 (H.obj C) ≫ 𝟙 (H.obj C))) (τ' := H.idSquare C) (ν := 𝟙 _)
    (ν' := (H.mapId C).inv) (by simp) (by simp [MonoidalHomomorphismData.idSquare])
  have e : S'.tensor.map₂ (𝟙 (p ×ₘ 𝟙 (H.obj C))) = 𝟙 _ := S'.tensor.map₂_id _
  erw [e] at h
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The tensor of a square with a unit square on the left, through the identity square. -/
theorem tensorNat_idSquare_left {a b a' b' : M'} {p : a ⟶ a'} {p' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} (A : M) (σ : p ≫ x' ≅ x ≫ p') :
    S'.tensorNat (H.idSquare A) σ = S'.tensorNat (Iso.refl (𝟙 (H.obj A) ≫ 𝟙 (H.obj A))) σ ≪≫
      whiskerLeftIso _ (S'.tensorHomIso (H.mapId A).symm (Iso.refl p')) := by
  ext
  have h := S'.tensorNat_legs (τ := σ) (τ' := σ) (ν := 𝟙 p) (ν' := 𝟙 p')
    (σ := Iso.refl (𝟙 (H.obj A) ≫ 𝟙 (H.obj A))) (σ' := H.idSquare A) (μ := 𝟙 _)
    (μ' := (H.mapId A).inv) (by simp [MonoidalHomomorphismData.idSquare]) (by simp)
  have e : S'.tensor.map₂ (𝟙 (𝟙 (H.obj A) ×ₘ p)) = 𝟙 _ := S'.tensor.map₂_id _
  erw [e] at h
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

variable (K : MonoidalHomomorphismData U' U'')

/-- The unit square of `K` followed by the image of that of `H` is the unit square of the
composite. -/
theorem compIdSquare (X : M) :
    SquareComm (pasteNat (K.idSquare (H.obj X)) (K.mapSquare (H.idSquare X)))
      ((SymBicatComp.compMonoidal H K).idSquare X)
      (λ_ (K.map (𝟙 (H.obj X))) ≪≫ K.mapId (H.obj X)).hom
      (λ_ (K.map (𝟙 (H.obj X))) ≪≫ K.mapId (H.obj X)).hom := by
  change 𝟙 (K.obj (H.obj X)) ◁ ((λ_ _).hom ≫ (K.mapId _).hom) ≫
      𝟙 (K.obj (H.obj X)) ◁ (K.map₂Iso (H.mapId X) ≪≫ K.mapId (H.obj X)).inv =
    (pasteNat (K.idSquare (H.obj X)) (K.mapSquare (H.idSquare X))).hom ≫
      ((λ_ _).hom ≫ (K.mapId _).hom) ▷ K.map (H.map (𝟙 X))
  simp only [pasteNat, idSquare, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Pseudofunctor.map₂_whisker_left, Category.assoc]
  rw [← whiskerLeft_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
    comp_whiskerRight]
  have key : K.map (𝟙 (H.obj X)) ◁ K.map₂ (H.mapId X).inv ≫
      (K.mapId (H.obj X)).hom ▷ K.map (H.map (𝟙 X)) =
      (K.mapId (H.obj X)).hom ▷ K.map (𝟙 (H.obj X)) ≫
        𝟙 (K.obj (H.obj X)) ◁ K.map₂ (H.mapId X).inv :=
    whisker_exchange (K.mapId (H.obj X)).hom (K.map₂ (H.mapId X).inv)
  simp [key]

/-- The comparison of the end `χ_K ≫ K(χ_H)` at the left with that of the composite. -/
def compEndLeft (A B C : M) :
    K.χLeft (H.obj A) (H.obj B) (H.obj C) ≫ K.map (H.χLeft A B C) ≅
      (SymBicatComp.compMonoidal H K).χLeft A B C :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom (H.χApp A B) (𝟙 (H.obj C))).symm _ ≪≫
        α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso (Iso.refl _) (λ_ _ ≪≫ K.mapId (H.obj C))) _

/-- The comparison of the end `χ_K ≫ K(χ_H)` at the right with that of the composite. -/
def compEndRight (A B C : M) :
    K.χRight (H.obj A) (H.obj B) (H.obj C) ≫ K.map (H.χRight A B C) ≅
      (SymBicatComp.compMonoidal H K).χRight A B C :=
  whiskerLeftIso _ (K.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) (H.χApp B C)).symm _ ≪≫
        α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S''.tensor _ _ _ _ ≪≫
      S''.tensorHomIso (λ_ _ ≪≫ K.mapId (H.obj A)) (Iso.refl _)) _

/-- The tensorator is natural in 2-cells of its second pair of arguments. -/
theorem whiskerLeft_tensorator {a b c d e f : M''} (x : a ⟶ b) {x' x'' : b ⟶ c} (y : d ⟶ e)
    {z z' : e ⟶ f} (s : x' ⟶ x'') (t : z ⟶ z') :
    S''.tensorHom x y ◁ S''.tensor.map₂ (s ×ₘ t) ≫ (tensorator S''.tensor x x'' y z').hom =
      (tensorator S''.tensor x x' y z).hom ≫ S''.tensor.map₂ (x ◁ s ×ₘ y ◁ t) := by
  have h := S''.tensor.map₂_whisker_left (a := (a, d)) (b := (b, e)) (c := (c, f))
    (x ×ₘ y) (g := x' ×ₘ z) (h := x'' ×ₘ z') (s ×ₘ t)
  change _ = (tensorator S''.tensor x x' y z).hom ≫
    S''.tensor.map₂ ((x ×ₘ y) ◁ (s ×ₘ t : x' ×ₘ z ⟶ x'' ×ₘ z'))
  rw [h]
  simp [tensorator]

/-- The associativity pasting of a composite, over plain cells: the pasting of the definition
against the conjugate of the pasting of two squares. -/
theorem core_compωSquare {D : Type*} [Bicategory D] {P P' Q₁ Q₂ Q₃ R₂ R₃ T S₁ S₂ S₃ S₄ : D}
    {t₁ : P ⟶ Q₁} {t₂ t₂' : Q₁ ⟶ Q₂} {κ₁ : Q₁ ⟶ Q₃} {κ₂ : Q₂ ⟶ R₂} {x₂ : Q₃ ⟶ R₂}
    {x₃ : R₂ ⟶ R₃} {q : R₃ ⟶ T} {xL : P ⟶ Q₂} {xl : Q₃ ⟶ R₃} {a : P ⟶ P'} {u₁ : P' ⟶ S₁}
    {u₂ u₂' : S₁ ⟶ S₂} {l₁ : S₁ ⟶ S₃} {l₂ : S₂ ⟶ S₄} {y₂ : S₃ ⟶ S₄} {y₃ : S₄ ⟶ T}
    {xR : P' ⟶ S₂} {xr : S₃ ⟶ T} {ka : Q₃ ⟶ S₃}
    (e₀ : xL ⟶ t₁ ≫ t₂') (e₁ : t₂' ⟶ t₂) (n : t₂ ≫ κ₂ ≅ κ₁ ≫ x₂) (W : x₂ ≫ x₃ ≫ q ≅ ka ≫ y₂ ≫ y₃)
    (w : t₁ ≫ κ₁ ≫ ka ≅ a ≫ u₁ ≫ l₁) (m : u₂ ≫ l₂ ≅ l₁ ≫ y₂) (e₂ : u₂ ⟶ u₂')
    (e₃ : u₁ ≫ u₂' ⟶ xR) (F : t₁ ≫ t₂ ≅ xL) (G : u₁ ≫ u₂ ≅ xR) (cl : xl ≅ x₂ ≫ x₃)
    (cr : xr ≅ y₂ ≫ y₃) (σ : ka ≫ xr ≅ xl ≫ q)
    (hF : F.inv = e₀ ≫ t₁ ◁ e₁) (hG : G.hom = u₁ ◁ e₂ ≫ e₃)
    (hW : W.hom = (α_ _ _ _).inv ≫ cl.inv ▷ q ≫ σ.inv ≫ ka ◁ cr.hom) :
    e₀ ▷ ((κ₂ ≫ x₃) ≫ q) ≫ (α_ _ _ _).hom ≫
        t₁ ◁ (t₂' ◁ (α_ κ₂ x₃ q).hom ≫ (α_ _ _ _).inv) ≫
        t₁ ◁ (e₁ ▷ κ₂ ≫ n.hom) ▷ (x₃ ≫ q) ≫ t₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (t₁ ≫ κ₁) ◁ W.hom ≫ (α_ _ _ _).hom ≫ t₁ ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        w.hom ▷ (y₂ ≫ y₃) ≫ (α_ _ _ _).hom ≫ a ◁ (α_ _ _ _).hom ≫
        a ◁ u₁ ◁ ((α_ _ _ _).inv ≫ m.inv ▷ y₃) ≫ a ◁ (u₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        a ◁ (u₁ ◁ e₂ ≫ e₃) ▷ (l₂ ≫ y₃) =
      (α_ _ _ _).inv ≫
        (whiskerLeftIso _ cl ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t₁ ((α_ κ₁ x₂ x₃).symm ≪≫
          whiskerRightIso n.symm x₃ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso F (κ₂ ≫ x₃)).inv ▷ q ≫
        (pasteNat (w.symm ≪≫ (α_ _ _ _).symm) σ).inv ≫
        a ◁ (whiskerLeftIso _ cr ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso u₁ ((α_ l₁ y₂ y₃).symm ≪≫
          whiskerRightIso m.symm y₃ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso G (l₂ ≫ y₃)).hom := by
  simp only [pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, hF, hG, hW]
  calc
    _ = 𝟙 _ ⊗≫ e₀ ▷ (κ₂ ≫ x₃ ≫ q) ⊗≫ t₁ ◁ e₁ ▷ (κ₂ ≫ x₃ ≫ q) ⊗≫ t₁ ◁ n.hom ▷ (x₃ ≫ q) ⊗≫
          (t₁ ≫ κ₁) ◁ cl.inv ▷ q ⊗≫ (t₁ ≫ κ₁) ◁ σ.inv ⊗≫
          ((t₁ ≫ κ₁ ≫ ka) ◁ cr.hom ≫ w.hom ▷ (y₂ ≫ y₃)) ⊗≫
          a ◁ u₁ ◁ m.inv ▷ y₃ ⊗≫ a ◁ u₁ ◁ e₂ ▷ (l₂ ≫ y₃) ⊗≫ a ◁ e₃ ▷ (l₂ ≫ y₃) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

/-- The image of an associativity cell, read on three images and on a square. -/
theorem map₂_ternary (F : M' ⥤ᵖ M'') {a b c d e f : M'} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d}
    {s : a ⟶ e} {t : e ⟶ f} {u : f ⟶ d} (ω : p ≫ q ≫ r ≅ s ≫ t ≫ u) :
    ((F.mapComp₃ p q r).symm ≪≫ F.map₂Iso ω ≪≫ F.mapComp₃ s t u).hom =
      (α_ _ _ _).inv ≫ (F.mapComp p q).inv ▷ F.map r ≫
        (F.mapSquare (ω.symm ≪≫ (α_ p q r).symm)).inv ≫ F.map s ◁ (F.mapComp t u).hom := by
  simp only [Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂_comp, Category.assoc,
    Pseudofunctor.map₂_associator]
  simp

/-- The tensorator absorbs a unit comparison in the second variable. -/
theorem tensorator_unit_right {a b c d : M''} (x : a ⟶ b) (x' : b ⟶ c) {z : d ⟶ d}
    (φ : z ≅ 𝟙 d) :
    (tensorator S''.tensor x x' (𝟙 d) z ≪≫
        S''.tensorHomIso (Iso.refl _) (λ_ z ≪≫ φ)).inv =
      (S''.tensorHomIso (Iso.refl _) (λ_ (𝟙 d)).symm ≪≫
          (tensorator S''.tensor x x' (𝟙 d) (𝟙 d)).symm).hom ≫
        S''.tensorHom x (𝟙 d) ◁ (S''.tensorHomIso (Iso.refl x') φ.symm).hom := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, TensorAssociator.tensorHomIso,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  simp only [Iso.prod_hom, Iso.prod_inv, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
  rw [← cancel_mono (tensorator S''.tensor x x' (𝟙 d) z).hom, Category.assoc, Category.assoc,
    Category.assoc, whiskerLeft_tensorator, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- The tensorator absorbs a unit comparison in the first variable. -/
theorem tensorator_unit_left {a b c d : M''} (y : a ⟶ b) (y' : b ⟶ c) {z : d ⟶ d}
    (φ : z ≅ 𝟙 d) :
    (tensorator S''.tensor (𝟙 d) z y y' ≪≫
        S''.tensorHomIso (λ_ z ≪≫ φ) (Iso.refl _)).hom =
      S''.tensorHom (𝟙 d) y ◁ (S''.tensorHomIso φ (Iso.refl y')).hom ≫
        (tensorator S''.tensor (𝟙 d) (𝟙 d) y y' ≪≫
          S''.tensorHomIso (λ_ (𝟙 d)) (Iso.refl _)).hom := by
  simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.trans_hom, Iso.refl_hom]
  rw [← Category.assoc (S''.tensorHom (𝟙 d) y ◁ _), whiskerLeft_tensorator, Category.assoc,
    ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_ <;> simp

/-- `ω` of the composite is the pasting of the squares of `K` and of `K` applied to `H`. -/
theorem compωSquare (A B C : M) :
    SquareComm (pasteNat (K.ωSquare (H.obj A) (H.obj B) (H.obj C)) (K.mapSquare (H.ωSquare A B C)))
      ((SymBicatComp.compMonoidal H K).ωSquare A B C) (H.compEndLeft K A B C).hom
      (H.compEndRight K A B C).hom := by
  have key : (H.compAssoc K A B C).hom =
      (α_ _ _ _).inv ≫ (H.compEndLeft K A B C).inv ▷ K.map (H.map (S.assocApp A B C)) ≫
        (pasteNat (K.ωSquare (H.obj A) (H.obj B) (H.obj C))
          (K.mapSquare (H.ωSquare A B C))).inv ≫
        S''.assocApp (K.obj (H.obj A)) (K.obj (H.obj B)) (K.obj (H.obj C)) ◁
          (H.compEndRight K A B C).hom :=
    core_compωSquare
      ((S''.tensorHomIso (Iso.refl _) (λ_ _).symm ≪≫ (tensorator S''.tensor _ _ _ _).symm).hom)
      ((S''.tensorHomIso (Iso.refl _) (K.mapId (H.obj C)).symm).hom)
      (tensorComparisonNat K.χ.hom (H.χApp A B) (𝟙 (H.obj C)))
      ((K.mapComp₃ _ _ _).symm ≪≫ K.map₂Iso (H.ω A B C) ≪≫ K.mapComp₃ _ _ _)
      (K.ω (H.obj A) (H.obj B) (H.obj C))
      (tensorComparisonNat K.χ.hom (𝟙 (H.obj A)) (H.χApp B C))
      ((S''.tensorHomIso (K.mapId (H.obj A)) (Iso.refl _)).hom)
      ((tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (λ_ _) (Iso.refl _)).hom)
      (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (Iso.refl _) (λ_ _ ≪≫ K.mapId _))
      (tensorator S''.tensor _ _ _ _ ≪≫ S''.tensorHomIso (λ_ _ ≪≫ K.mapId _) (Iso.refl _))
      (K.mapComp _ _) (K.mapComp _ _) (K.mapSquare (H.ωSquare A B C))
      (tensorator_unit_right _ _ _) (tensorator_unit_left _ _ _) (map₂_ternary _ _)
  exact SquareComm.of_inv_eq _ _ (((congrArg ((α_ _ _ _).hom ≫ ·) key).trans
    (Iso.hom_inv_id_assoc _ _)))

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
