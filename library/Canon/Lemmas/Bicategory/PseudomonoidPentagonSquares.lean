/-
The pentagon equation of a pseudomonoid as a relation between pasted squares.
-/
import Canon.Lemmas.Bicategory.PseudomonoidSquares

/-!
# The pentagon equation of a pseudomonoid as a relation between squares

Let `m : A ⊗ A → A` be a multiplication with an associator `α`.  The squares of `α ⊗ 1` and of
`1 ⊗ α` are tensors of `assocSquare m α` with an identity; the three other squares of the pentagon
are `assocSquare m α` transported along `1, m, 1` (`assocSquareAt`), along `m, 1, 1`
(`assocSecond`) and along `1, 1, m` (`assocFourth`).  The pentagon equation says that the pasting
of the first three commutes with the pasting of the last two and the pentagonator
(`pentagonLaw_iff_legsComm`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.PseudomonoidSquares

/-- The pastings of the pentagon, over plain cells. -/
theorem core_pentagon {D : Type*} [Bicategory D] {P₀ P₁ P₂ P₃ P₄ Q₀ Q₁ R G : D}
    {x₀ : P₀ ⟶ Q₀} {x₁ : P₁ ⟶ Q₀} {x₂ : P₂ ⟶ Q₁} {x₃ : P₃ ⟶ Q₁} {x₄ : P₄ ⟶ Q₁} {x₅ : P₄ ⟶ Q₀}
    {y₀ : Q₀ ⟶ R} {y₁ : Q₁ ⟶ R} {mm : R ⟶ G} {aM : Q₀ ⟶ Q₁} {p₁ : P₀ ⟶ P₁} {p₂ : P₁ ⟶ P₂}
    {p₃ : P₂ ⟶ P₃} {p₄ : P₀ ⟶ P₄} {p₅ : P₄ ⟶ P₃} {X₀ : P₀ ⟶ R} {X₁ : P₁ ⟶ R} {X₂ : P₂ ⟶ R}
    {X₃ : P₃ ⟶ R} {W : P₄ ⟶ R} (α : y₀ ≫ mm ≅ aM ≫ y₁ ≫ mm)
    (s₀ : x₀ ≫ y₀ ≅ X₀) (s₁ : x₁ ≫ y₀ ≅ X₁) (s₂ : x₂ ≫ y₁ ≅ X₂) (s₃ : x₃ ≫ y₁ ≅ X₃)
    (s₄ : x₄ ≫ y₁ ≅ W) (s₅ : x₅ ≫ y₀ ≅ W) (N₁ : x₁ ≫ aM ≅ p₂ ≫ x₂) (N₂ : x₀ ≫ aM ≅ p₄ ≫ x₄)
    (N₃ : x₅ ≫ aM ≅ p₅ ≫ x₃) (β₁ : X₀ ≅ p₁ ≫ X₁) (β₃ : X₂ ≅ p₃ ≫ X₃)
    (π : p₁ ≫ p₂ ≫ p₃ ≅ p₄ ≫ p₅)
    (first : p₁ ≫ X₁ ≫ mm ≅ (X₀ ≫ mm) ≫ 𝟙 G) (last : p₃ ≫ X₃ ≫ mm ≅ (X₂ ≫ mm) ≫ 𝟙 G)
    (hfirst : first.inv = (ρ_ _).hom ≫ β₁.hom ▷ mm ≫ (α_ _ _ _).hom)
    (hlast : last.inv = (ρ_ _).hom ≫ β₃.hom ▷ mm ≫ (α_ _ _ _).hom) :
    LegsComm
        (sqVPaste first (sqVPaste (conjSquare (pasteNat N₁.symm (α.symm ≪≫ (ρ_ _).symm))
          ((α_ x₁ y₀ mm).symm ≪≫ whiskerRightIso s₁ mm)
          ((α_ x₂ y₁ mm).symm ≪≫ whiskerRightIso s₂ mm)) last))
        (sqVPaste
          (conjSquare (pasteNat N₂.symm (α.symm ≪≫ (ρ_ _).symm))
            ((α_ x₀ y₀ mm).symm ≪≫ whiskerRightIso s₀ mm)
            ((α_ x₄ y₁ mm).symm ≪≫ whiskerRightIso s₄ mm))
          (conjSquare (pasteNat N₃.symm (α.symm ≪≫ (ρ_ _).symm))
            ((α_ x₅ y₀ mm).symm ≪≫ whiskerRightIso s₅ mm)
            ((α_ x₃ y₁ mm).symm ≪≫ whiskerRightIso s₃ mm)))
        π.hom (λ_ (𝟙 G ≫ 𝟙 G)).hom ↔
      𝟙 (x₀ ≫ y₀ ≫ mm) ⊗≫ (s₀.hom ≫ β₁.hom ≫ p₁ ◁ s₁.inv) ▷ mm ⊗≫ (p₁ ≫ x₁) ◁ α.hom ⊗≫
          p₁ ◁ N₁.hom ▷ (y₁ ≫ mm) ⊗≫
          (p₁ ≫ p₂) ◁ (s₂.hom ≫ β₃.hom ≫ p₃ ◁ s₃.inv) ▷ mm ⊗≫ π.hom ▷ (x₃ ≫ y₁ ≫ mm) ⊗≫
          𝟙 (p₄ ≫ p₅ ≫ x₃ ≫ y₁ ≫ mm) =
        x₀ ◁ α.hom ⊗≫ N₂.hom ▷ (y₁ ≫ mm) ⊗≫ p₄ ◁ (s₄.hom ≫ s₅.inv) ▷ mm ⊗≫
          (p₄ ≫ x₅) ◁ α.hom ⊗≫ p₄ ◁ N₃.hom ▷ (y₁ ≫ mm) ⊗≫ 𝟙 (p₄ ≫ p₅ ≫ x₃ ≫ y₁ ≫ mm) := by
  rw [legsComm_iff_inv]
  let p : (X₀ ≫ mm) ≫ 𝟙 G ≫ 𝟙 G ≫ 𝟙 G ≅ x₀ ≫ y₀ ≫ mm :=
    whiskerLeftIso _ (λ_ _ ≪≫ λ_ _) ≪≫ ρ_ _ ≪≫ whiskerRightIso s₀.symm mm ≪≫ α_ _ _ _
  let q : p₄ ≫ p₅ ≫ x₃ ≫ y₁ ≫ mm ≅ (p₄ ≫ p₅) ≫ X₃ ≫ mm :=
    (α_ _ _ _).symm ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso s₃ mm)
  have h₁ : (sqVPaste first (sqVPaste (conjSquare (pasteNat N₁.symm (α.symm ≪≫ (ρ_ _).symm))
          ((α_ x₁ y₀ mm).symm ≪≫ whiskerRightIso s₁ mm)
          ((α_ x₂ y₁ mm).symm ≪≫ whiskerRightIso s₂ mm)) last)).inv ≫ π.hom ▷ (X₃ ≫ mm) =
      p.hom ≫ (𝟙 (x₀ ≫ y₀ ≫ mm) ⊗≫ (s₀.hom ≫ β₁.hom ≫ p₁ ◁ s₁.inv) ▷ mm ⊗≫
        (p₁ ≫ x₁) ◁ α.hom ⊗≫ p₁ ◁ N₁.hom ▷ (y₁ ≫ mm) ⊗≫
        (p₁ ≫ p₂) ◁ (s₂.hom ≫ β₃.hom ≫ p₃ ◁ s₃.inv) ▷ mm ⊗≫ π.hom ▷ (x₃ ≫ y₁ ≫ mm) ⊗≫
        𝟙 (p₄ ≫ p₅ ≫ x₃ ≫ y₁ ≫ mm)) ≫ q.hom := by
    simp only [p, q, sqVPaste, conjSquare, pasteNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerLeftIso_hom, hfirst, hlast]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (s₀.inv ≫ s₀.hom) ▷ mm ⊗≫ β₁.hom ▷ mm ⊗≫ p₁ ◁ s₁.inv ▷ mm ⊗≫
            (p₁ ≫ x₁) ◁ α.hom ⊗≫ p₁ ◁ N₁.hom ▷ (y₁ ≫ mm) ⊗≫ (p₁ ≫ p₂) ◁ s₂.hom ▷ mm ⊗≫
            (p₁ ≫ p₂) ◁ β₃.hom ▷ mm ⊗≫
            ((p₁ ≫ p₂ ≫ p₃) ◁ s₃.inv ≫ π.hom ▷ (x₃ ≫ y₁)) ▷ mm ⊗≫ (p₄ ≫ p₅) ◁ s₃.hom ▷ mm := by
        bicategory
      _ = 𝟙 _ ⊗≫ β₁.hom ▷ mm ⊗≫ p₁ ◁ s₁.inv ▷ mm ⊗≫
            (p₁ ≫ x₁) ◁ α.hom ⊗≫ p₁ ◁ N₁.hom ▷ (y₁ ≫ mm) ⊗≫ (p₁ ≫ p₂) ◁ s₂.hom ▷ mm ⊗≫
            (p₁ ≫ p₂) ◁ β₃.hom ▷ mm ⊗≫
            π.hom ▷ X₃ ▷ mm ⊗≫ (p₄ ≫ p₅) ◁ (s₃.inv ≫ s₃.hom) ▷ mm := by
        rw [whisker_exchange, Iso.inv_hom_id]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory
  have h₂ : (X₀ ≫ mm) ◁ (λ_ (𝟙 G ≫ 𝟙 G)).hom ≫ (sqVPaste
          (conjSquare (pasteNat N₂.symm (α.symm ≪≫ (ρ_ _).symm))
            ((α_ x₀ y₀ mm).symm ≪≫ whiskerRightIso s₀ mm)
            ((α_ x₄ y₁ mm).symm ≪≫ whiskerRightIso s₄ mm))
          (conjSquare (pasteNat N₃.symm (α.symm ≪≫ (ρ_ _).symm))
            ((α_ x₅ y₀ mm).symm ≪≫ whiskerRightIso s₅ mm)
            ((α_ x₃ y₁ mm).symm ≪≫ whiskerRightIso s₃ mm))).inv =
      p.hom ≫ (x₀ ◁ α.hom ⊗≫ N₂.hom ▷ (y₁ ≫ mm) ⊗≫ p₄ ◁ (s₄.hom ≫ s₅.inv) ▷ mm ⊗≫
          (p₄ ≫ x₅) ◁ α.hom ⊗≫ p₄ ◁ N₃.hom ▷ (y₁ ≫ mm) ⊗≫ 𝟙 (p₄ ≫ p₅ ≫ x₃ ≫ y₁ ≫ mm)) ≫
        q.hom := by
    simp only [p, q, sqVPaste, conjSquare, pasteNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
      Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerLeftIso_hom]
    bicategory
  rw [h₁, h₂, cancel_epi, cancel_mono]

/-- The inverse of the image of a square to an identity, pasted with a unit square, over plain
cells. -/
theorem core_mulSquare_inv {D E : Type*} [Bicategory D] [Bicategory E] (T : D ⥤ᵖ E) {a a' b : D}
    {G : E} {p : a ⟶ a'} {x : a ⟶ b} {x' : a' ⟶ b} (σ : p ≫ x' ≅ x ≫ 𝟙 b) (m : T.obj b ⟶ G) :
    (pasteNat (T.mapSquare σ) ((whiskerRightIso (T.mapId b) m ≪≫ λ_ m) ≪≫ (ρ_ m).symm)).inv =
      (ρ_ _).hom ≫ (T.map₂ ((ρ_ x).inv ≫ σ.inv) ≫ (T.mapComp p x').hom) ▷ m ≫
        (α_ _ _ _).hom := by
  have hρ : T.map x ◁ (T.mapId b).inv ≫ (T.mapComp x (𝟙 b)).inv =
      (ρ_ (T.map x)).hom ≫ T.map₂ (ρ_ x).inv := by
    rw [← cancel_mono (T.map₂ (ρ_ x).hom), Category.assoc, Category.assoc, ← T.map₂_comp,
      Iso.inv_hom_id, Pseudofunctor.map₂_right_unitor]
    simp
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (T.map x ◁ (T.mapId b).inv ≫ (T.mapComp x (𝟙 b)).inv) ▷ m ⊗≫
          (T.map₂ σ.inv ≫ (T.mapComp p x').hom) ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [hρ, T.map₂_comp]
      bicategory

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {A : B}
  (m : S.tensorObj A A ⟶ A)

/-- The inverse of the tensor of two squares on the identity of `A`. -/
theorem mulSquare_inv {P P' Q Q' : B} {p : P ⟶ P'} {q : Q ⟶ Q'} {X : P ⟶ A} {X' : P' ⟶ A}
    {Y : Q ⟶ A} {Y' : Q' ⟶ A} (σ : p ≫ X' ≅ X ≫ 𝟙 A) (τ : q ≫ Y' ≅ Y ≫ 𝟙 A) :
    (mulSquare m σ τ).inv = (ρ_ _).hom ≫
      (S.tensorHomIso ((ρ_ X).symm ≪≫ σ.symm) ((ρ_ Y).symm ≪≫ τ.symm) ≪≫
        (tensorator S.tensor p X' q Y').symm).hom ▷ m ≫ (α_ _ _ _).hom :=
  core_mulSquare_inv S.tensor (a := (P, Q)) (a' := (P', Q')) (b := (A, A)) (p := p ×ₘ q)
    (x := X ×ₘ Y) (x' := X' ×ₘ Y') (Iso.prod σ τ) m

/-- The isomorphism of two ends. -/
abbrev mulEndIso {P Q : B} {Y Y' : P ⟶ A} {Z Z' : Q ⟶ A} (e : Y ≅ Y') (d : Z ≅ Z') :
    mulEnd m Y Z ≅ mulEnd m Y' Z' :=
  whiskerRightIso (S.tensorHomIso e d) m

variable (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)

/-- The square of the associator along `m`, `1`, `1`. -/
def assocSecond : S.assocApp (S.tensorObj A A) A A ≫ mulEnd m m m ≅
    mulEnd m (mulEnd m m (𝟙 A)) (𝟙 A) ≫ 𝟙 A :=
  conjSquare (assocSquareAt m α m (𝟙 A) (𝟙 A)) (Iso.refl _)
    (mulEndIso m (Iso.refl m) (mulUnitEnd m))

/-- The square of the associator along `1`, `1`, `m`. -/
def assocFourth : S.assocApp A A (S.tensorObj A A) ≫ mulEnd m (𝟙 A) (mulEnd m (𝟙 A) m) ≅
    mulEnd m m m ≫ 𝟙 A :=
  conjSquare (assocSquareAt m α (𝟙 A) (𝟙 A) m) (mulEndIso m (mulUnitEnd m) (Iso.refl m))
    (Iso.refl _)

/-- The square along `m`, `1`, `1` as a single conjugate. -/
theorem assocSecond_eq : assocSecond m α =
    conjSquare (pasteNat (S.assocNat m (𝟙 A) (𝟙 A)).symm (assocSquare m α))
      (mulSplitLeft m m (𝟙 A) (𝟙 A))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((tensorator S.tensor _ _ _ _ ≪≫
        S.tensorHomIso (ρ_ m) (Iso.refl _)) ≪≫ S.tensorHomIso (Iso.refl m) (mulUnitEnd m)) m) := by
  refine (conjSquare_trans _ _ _ _ _).trans ?_
  congr 1
  · exact Iso.trans_refl _
  · exact whiskerRightIso_merge _ _ _

/-- The square along `1`, `1`, `m` as a single conjugate. -/
theorem assocFourth_eq : assocFourth m α =
    conjSquare (pasteNat (S.assocNat (𝟙 A) (𝟙 A) m).symm (assocSquare m α))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso ((tensorator S.tensor _ _ _ _ ≪≫
        S.tensorHomIso (Iso.refl _) (ρ_ m)) ≪≫ S.tensorHomIso (mulUnitEnd m) (Iso.refl m)) m)
      (mulSplitRight m (𝟙 A) (𝟙 A) m) := by
  refine (conjSquare_trans _ _ _ _ _).trans ?_
  congr 1
  · exact whiskerRightIso_merge _ _ _
  · exact Iso.trans_refl _

/-- The interchanger of `m` with `m` through `m ⊗ m`. -/
theorem tensorInterchange₂_mul :
    (S.tensorInterchange₂ m m).hom =
      ((tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ m) (Iso.refl _)) ≪≫
          S.tensorHomIso (Iso.refl m) (mulUnitEnd m)).hom ≫
        ((tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ m)) ≪≫
          S.tensorHomIso (mulUnitEnd m) (Iso.refl m)).inv :=
  core_tensor_interchange S.tensor
    (x := (m ×ₘ S.tensorHom (𝟙 A) (𝟙 A))) (l := (m ×ₘ 𝟙 (S.tensorObj A A)))
    (j := (𝟙 A ×ₘ m)) (m := (𝟙 (S.tensorObj A A) ×ₘ m))
    (x' := (S.tensorHom (𝟙 A) (𝟙 A) ×ₘ m)) (n := (m ×ₘ 𝟙 A))
    (Iso.prod (Iso.refl m) (S.tensorIdIso A A)).hom
    (Iso.prod (ρ_ m ≪≫ (λ_ m).symm) (λ_ m ≪≫ (ρ_ m).symm)).hom
    (Iso.prod (S.tensorIdIso A A).symm (Iso.refl m)).hom
    (Iso.prod (ρ_ m) (Iso.refl _)).hom (Iso.prod (Iso.refl m) (mulUnitEnd m)).hom
    (Iso.prod (mulUnitEnd m) (Iso.refl m)).inv (Iso.prod (Iso.refl _) (ρ_ m)).inv
    (Prod.ext (by simp [mulUnitEnd]) (by simp [mulUnitEnd]))

/-- The 2-cell `α ⊗ 1` between composites, through tensor products of composites. -/
theorem tensorRightIso₂₃_assoc :
    (S.tensorRightIso₂₃ α A).hom =
      (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A))).hom ≫
        (S.tensorHomIso ((ρ_ _).symm ≪≫ (assocSquare m α).symm)
            ((ρ_ (𝟙 A)).symm ≪≫ (Iso.refl (𝟙 A ≫ 𝟙 A)).symm) ≪≫
          (tensorator S.tensor _ _ _ _).symm).hom ≫
        _ ◁ (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A))).inv := by
  have h : (S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A))).hom ≫
      (S.tensorHomIso ((ρ_ _).symm ≪≫ (assocSquare m α).symm)
        ((ρ_ (𝟙 A)).symm ≪≫ (Iso.refl (𝟙 A ≫ 𝟙 A)).symm)).hom =
      (S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A))).hom ≫ (S.tensorHomIso α (Iso.refl _)).hom ≫
        (S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A)).symm).hom := by
    simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [assocSquare]
  have hu : λ_ (𝟙 A) = ρ_ (𝟙 A) := Iso.ext unitors_equal
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, reassoc_of% h]
  simp only [TensorAssociator.tensorRightIso₂₃, TensorAssociator.tensorCompRight, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, Category.assoc, hu]
  rfl

/-- The 2-cell `1 ⊗ α` between composites, through tensor products of composites. -/
theorem tensorLeftIso₂₃_assoc :
    (S.tensorLeftIso₂₃ A α).hom =
      (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _)).hom ≫
        (S.tensorHomIso ((ρ_ (𝟙 A)).symm ≪≫ (Iso.refl (𝟙 A ≫ 𝟙 A)).symm)
            ((ρ_ _).symm ≪≫ (assocSquare m α).symm) ≪≫
          (tensorator S.tensor _ _ _ _).symm).hom ≫
        _ ◁ (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _)).inv := by
  have h : (S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _)).hom ≫
      (S.tensorHomIso ((ρ_ (𝟙 A)).symm ≪≫ (Iso.refl (𝟙 A ≫ 𝟙 A)).symm)
        ((ρ_ _).symm ≪≫ (assocSquare m α).symm)).hom =
      (S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _)).hom ≫ (S.tensorHomIso (Iso.refl _) α).hom ≫
        (S.tensorHomIso (ρ_ (𝟙 A)).symm (Iso.refl _)).hom := by
    simp only [TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [assocSquare]
  have hu : λ_ (𝟙 A) = ρ_ (𝟙 A) := Iso.ext unitors_equal
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, reassoc_of% h]
  simp only [TensorAssociator.tensorLeftIso₂₃, TensorAssociator.tensorCompLeft, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, Category.assoc, hu]
  rfl

/-- The pentagon equation as a relation between squares. -/
theorem pentagonLaw_iff_legsComm (π : Pentagonator S) :
    Pseudomonoid.PentagonLaw π m α ↔
      LegsComm
        (sqVPaste (mulSquare m (assocSquare m α) (Iso.refl (𝟙 A ≫ 𝟙 A)))
          (sqVPaste (assocSquareAt m α (𝟙 A) m (𝟙 A))
            (mulSquare m (Iso.refl (𝟙 A ≫ 𝟙 A)) (assocSquare m α))))
        (sqVPaste (assocSecond m α) (assocFourth m α))
        (π.app A A A A).hom (λ_ (𝟙 A ≫ 𝟙 A)).hom := by
  rw [assocSecond_eq, assocFourth_eq]
  refine (iff_of_eq ?_).trans (core_pentagon α
    (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A)))
    (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (Iso.refl _) (ρ_ (𝟙 A)))
    (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _))
    (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (ρ_ (𝟙 A)) (Iso.refl _))
    _ _ (S.assocNat (𝟙 A) m (𝟙 A)) (S.assocNat m (𝟙 A) (𝟙 A)) (S.assocNat (𝟙 A) (𝟙 A) m) _ _
    (π.app A A A A) _ _ (mulSquare_inv m _ _) (mulSquare_inv m _ _)).symm
  rw [← tensorInterchange₂_mul, ← tensorRightIso₂₃_assoc, ← tensorLeftIso₂₃_assoc]
  rfl

end CategoryTheory.Bicategory.PseudomonoidSquares
