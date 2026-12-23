/-
Composites of monoidal transformation data satisfy the unit axioms of a monoidal
transformation, over arbitrary monoidal bicategories.
-/
import Canon.Lemmas.Bicategory.IdentityTransformation

/-!
# The composite of monoidal transformations: the unit axioms

For monoidal transformation data `θ : H₁ → H₂` and `θ' : H₂ → H₃` between monoidal homomorphism
data over arbitrary bicategories with tensor, associator and unit data, the composite data
`SymBicatGeneral.compMTD θ θ'` satisfy (MBTA2) and (MBTA3) as soon as `θ` and `θ'` do:
`SymBicatGeneral.compMTD_mbta2`, `SymBicatGeneral.compMTD_mbta3`.

Both axioms are first put in an *unsplit* form (`mbta2_iff_prism`, `mbta3_iff_prism`), in which
the tensor `θ_I ⊗ θ_A` is not split into `(θ_I ⊗ 1) ≫ (1 ⊗ θ_A)`: the commutation of a prism
(`UnitAxiomPrism`) whose faces are `Π`, the naturality square of `θ` at the unitor, the two
unit cells `γ` (or `δ`), the naturality square of the unitor of `M′` at `θ_A` and the square
`unitSquareL` (or `unitSquareR`), the tensor of the unit modification `M` with an identity
square. Two such prisms paste to a prism (`UnitAxiomPrism.comp`), and each face of the prism
of the composite is the pasting of the faces of the factors: `Π` and the naturality square by
definition, the square of the unitor by `lNat_comp`, `rNat_comp`, and the tensor square by
`unitSquareL_comp`, `unitSquareR_comp`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

section Core

variable {C : Type*} [Bicategory C]

/-- The unsplit form of the axioms (MBTA2) and (MBTA3) over plain cells of a bicategory: the
prism with faces `P`, `N`, `g₁`, `g₂`, `L` and `μ` commutes. -/
def UnitAxiomPrism {P₀ Q₀ P₁ P₂ X₁ X₂ Y₁ Y₂ : C} {a₁ : P₀ ⟶ P₁} {m : P₁ ⟶ P₂} {χ₁ : P₁ ⟶ X₁}
    {χ₂ : P₂ ⟶ X₂} {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂} {t : P₀ ⟶ Q₀}
    {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂} (P : m ≫ χ₂ ≅ χ₁ ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂)
    (g₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁) (g₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂) (L : t ≫ l₂ ≅ l₁ ≫ k)
    (μ : a₁ ≫ m ≅ t ≫ a₂) : Prop :=
  a₁ ◁ ((α_ m χ₂ h₂).inv ≫ P.hom ▷ h₂ ≫ (α_ χ₁ n h₂).hom ≫ χ₁ ◁ N.inv ≫ (α_ χ₁ h₁ k).inv) ≫
      (α_ a₁ (χ₁ ≫ h₁) k).inv ≫ g₁.hom ▷ k ≫ L.inv =
    (α_ a₁ m (χ₂ ≫ h₂)).inv ≫ μ.hom ▷ (χ₂ ≫ h₂) ≫ (α_ t a₂ (χ₂ ≫ h₂)).hom ≫ t ◁ g₂.hom

/-- Two commuting prisms paste to a commuting prism. -/
theorem UnitAxiomPrism.comp {P₀ Q₀ R₀ P₁ P₂ P₃ X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} {a₁ : P₀ ⟶ P₁} {m : P₁ ⟶ P₂}
    {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂} {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂}
    {t : P₀ ⟶ Q₀} {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂} {m' : P₂ ⟶ P₃} {χ₃ : P₃ ⟶ X₃}
    {n' : X₂ ⟶ X₃} {h₃ : X₃ ⟶ Y₃} {k' : Y₂ ⟶ Y₃} {t' : Q₀ ⟶ R₀} {a₃ : R₀ ⟶ P₃} {l₃ : R₀ ⟶ Y₃}
    {mc : P₁ ⟶ P₃} {tc : P₀ ⟶ R₀}
    {P : m ≫ χ₂ ≅ χ₁ ≫ n} {N : h₁ ≫ k ≅ n ≫ h₂} {g₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁}
    {g₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂} {L : t ≫ l₂ ≅ l₁ ≫ k} {μ : a₁ ≫ m ≅ t ≫ a₂}
    {P' : m' ≫ χ₃ ≅ χ₂ ≫ n'} {N' : h₂ ≫ k' ≅ n' ≫ h₃} {g₃ : a₃ ≫ χ₃ ≫ h₃ ≅ l₃}
    {L' : t' ≫ l₃ ≅ l₂ ≫ k'} {μ' : a₂ ≫ m' ≅ t' ≫ a₃}
    (h : UnitAxiomPrism P N g₁ g₂ L μ) (h' : UnitAxiomPrism P' N' g₂ g₃ L' μ')
    (τ : m ≫ m' ≅ mc) (τt : t ≫ t' ≅ tc) :
    UnitAxiomPrism
      (whiskerRightIso τ.symm χ₃ ≪≫ α_ m m' χ₃ ≪≫ whiskerLeftIso m P' ≪≫ (α_ m χ₂ n').symm ≪≫
        whiskerRightIso P n' ≪≫ α_ χ₁ n n')
      (pasteNat N N') g₁ g₃
      (whiskerRightIso τt.symm l₃ ≪≫ α_ t t' l₃ ≪≫ whiskerLeftIso t L' ≪≫ (α_ t l₂ k').symm ≪≫
        whiskerRightIso L k' ≪≫ α_ l₁ k k')
      (whiskerLeftIso a₁ τ.symm ≪≫ (α_ a₁ m m').symm ≪≫ whiskerRightIso μ m' ≪≫ α_ t a₂ m' ≪≫
        whiskerLeftIso t μ' ≪≫ (α_ t t' a₃).symm ≪≫ whiskerRightIso τt a₃) := by
  unfold UnitAxiomPrism at h h' ⊢
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ (a₁ ≫ m) ◁ P'.hom ▷ h₃ ⊗≫
          a₁ ◁ (P.hom ▷ (n' ≫ h₃) ≫ (χ₁ ≫ n) ◁ N'.inv) ⊗≫ a₁ ◁ χ₁ ◁ N.inv ▷ k' ⊗≫
          g₁.hom ▷ k ▷ k' ⊗≫ L.inv ▷ k' ⊗≫ t ◁ L'.inv ⊗≫ τt.hom ▷ l₃ := by
        bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫
          (a₁ ≫ m) ◁ ((α_ _ _ _).inv ≫ P'.hom ▷ h₃ ≫ (α_ _ _ _).hom ≫ χ₂ ◁ N'.inv ≫
            (α_ _ _ _).inv) ⊗≫
          (a₁ ◁ ((α_ m χ₂ h₂).inv ≫ P.hom ▷ h₂ ≫ (α_ χ₁ n h₂).hom ≫ χ₁ ◁ N.inv ≫
            (α_ χ₁ h₁ k).inv) ≫ (α_ a₁ (χ₁ ≫ h₁) k).inv ≫ g₁.hom ▷ k ≫ L.inv) ▷ k' ⊗≫
          t ◁ L'.inv ⊗≫ τt.hom ▷ l₃ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫
          ((a₁ ≫ m) ◁ ((α_ _ _ _).inv ≫ P'.hom ▷ h₃ ≫ (α_ _ _ _).hom ≫ χ₂ ◁ N'.inv ≫
            (α_ _ _ _).inv) ≫ μ.hom ▷ ((χ₂ ≫ h₂) ≫ k')) ⊗≫ t ◁ g₂.hom ▷ k' ⊗≫
          t ◁ L'.inv ⊗≫ τt.hom ▷ l₃ := by
        rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ μ.hom ▷ (m' ≫ χ₃ ≫ h₃) ⊗≫
          t ◁ (a₂ ◁ ((α_ _ _ _).inv ≫ P'.hom ▷ h₃ ≫ (α_ _ _ _).hom ≫ χ₂ ◁ N'.inv ≫
            (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ g₂.hom ▷ k' ≫ L'.inv) ⊗≫ τt.hom ▷ l₃ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ τ.inv ▷ (χ₃ ≫ h₃) ⊗≫ μ.hom ▷ (m' ≫ χ₃ ≫ h₃) ⊗≫
          t ◁ μ'.hom ▷ (χ₃ ≫ h₃) ⊗≫ ((t ≫ t') ◁ g₃.hom ≫ τt.hom ▷ l₃) := by
        rw [h']; bicategory
    _ = _ := by
        rw [whisker_exchange]; bicategory

end Core

section Tensor

/-- A pseudofunctor carries the two ways of composing three 1-cells, `(f ≫ g) ≫ h` through
`x`, `y` and `f ≫ (g ≫ h)` through `z`, `w`, to the same 2-cell, up to its composition
constraints. -/
theorem map₂_assoc_split {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D) {a b c d : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {k : a ⟶ c} {e : b ⟶ d} {r : a ⟶ d} (x : f ≫ g ⟶ k)
    (y : k ≫ h ⟶ r) (z : g ≫ h ⟶ e) (w : f ≫ e ⟶ r)
    (hyp : (α_ f g h).inv ≫ x ▷ h ≫ y = f ◁ z ≫ w) :
    (α_ (T.map f) (T.map g) (T.map h)).inv ≫ ((T.mapComp f g).inv ≫ T.map₂ x) ▷ T.map h ≫
        (T.mapComp k h).inv ≫ T.map₂ y =
      T.map f ◁ ((T.mapComp g h).inv ≫ T.map₂ z) ≫ (T.mapComp f e).inv ≫ T.map₂ w := by
  have := congrArg T.map₂ hyp
  simp only [PrelaxFunctor.map₂_comp, aux2_map₂_associator_inv, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc] at this
  rw [← cancel_epi (T.map f ◁ (T.mapComp g h).hom), ← cancel_epi (T.mapComp f (g ≫ h)).hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  exact this

/-- A pseudofunctor carries a 2-cell `z` on the last two of three 1-cells to the pasting of
the images of `x`, `z'` and `w`, when `z` is so pasted. -/
theorem map₂_assoc_split' {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b b' c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {e : b ⟶ d} {f' : a ⟶ b'}
    {g' : b' ⟶ c} {e' : b' ⟶ d} (z : g ≫ h ⟶ e) (x : f ≫ g ⟶ f' ≫ g') (z' : g' ≫ h ⟶ e')
    (w : f' ≫ e' ⟶ f ≫ e)
    (hyp : f ◁ z = (α_ f g h).inv ≫ x ▷ h ≫ (α_ f' g' h).hom ≫ f' ◁ z' ≫ w) :
    T.map f ◁ ((T.mapComp g h).inv ≫ T.map₂ z) =
      (α_ (T.map f) (T.map g) (T.map h)).inv ≫
        ((T.mapComp f g).inv ≫ T.map₂ x ≫ (T.mapComp f' g').hom) ▷ T.map h ≫
        (α_ (T.map f') (T.map g') (T.map h)).hom ≫
        T.map f' ◁ ((T.mapComp g' h).inv ≫ T.map₂ z') ≫ (T.mapComp f' e').inv ≫ T.map₂ w ≫
        (T.mapComp f e).hom := by
  have := congrArg T.map₂ hyp
  simp only [PrelaxFunctor.map₂_comp, aux2_map₂_associator_inv, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc] at this
  rw [← cancel_mono (T.mapComp f e).inv, ← cancel_epi (T.map f ◁ (T.mapComp g h).hom),
    ← cancel_epi (T.mapComp f (g ≫ h)).hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact this

/-- A pseudofunctor carries a 2-cell into a composite, followed by a 2-cell on the first
factor, to the corresponding pasting. -/
theorem map₂_comp_whiskerRight {C D : Type*} [Bicategory C] [Bicategory D] (T : C ⥤ᵖ D)
    {a b c : C} {f : a ⟶ c} {g₁ g₂ : a ⟶ b} {h : b ⟶ c} (x₁ : f ⟶ g₁ ≫ h) (x₂ : f ⟶ g₂ ≫ h)
    (e : g₁ ⟶ g₂) (hyp : x₂ = x₁ ≫ e ▷ h) :
    T.map₂ x₂ ≫ (T.mapComp g₂ h).hom =
      T.map₂ x₁ ≫ (T.mapComp g₁ h).hom ≫ T.map₂ e ▷ T.map h := by
  subst hyp
  simp

/-- The tensor of two naturality squares is natural in their upper edges. -/
theorem tensorNat_whiskerRight {M : Type*} [Bicategory M] (S : TensorAssociator M)
    {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {x₁ x₂ : a ⟶ b} {x' : a' ⟶ b'}
    {v : c ⟶ c'} {v' : d ⟶ d'} {y₁ y₂ : c ⟶ d} {y' : c' ⟶ d'} (σ₁ : u ≫ x' ≅ x₁ ≫ u')
    (σ₂ : u ≫ x' ≅ x₂ ≫ u') (τ₁ : v ≫ y' ≅ y₁ ≫ v') (τ₂ : v ≫ y' ≅ y₂ ≫ v') (e : x₁ ≅ x₂)
    (e' : y₁ ≅ y₂) (hσ : σ₂.hom = σ₁.hom ≫ e.hom ▷ u') (hτ : τ₂.hom = τ₁.hom ≫ e'.hom ▷ v') :
    (S.tensorNat σ₂ τ₂).hom =
      (S.tensorNat σ₁ τ₁).hom ≫ (S.tensorHomIso e e').hom ▷ S.tensorHom u' v' := by
  simp only [TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  exact congrArg (_ ≫ ·) (map₂_comp_whiskerRight S.tensor (f := (u ×ₘ v) ≫ (x' ×ₘ y'))
    (g₁ := x₁ ×ₘ y₁) (g₂ := x₂ ×ₘ y₂) (h := u' ×ₘ v') (σ₁.hom ×ₘ τ₁.hom) (σ₂.hom ×ₘ τ₂.hom)
    (e.hom ×ₘ e'.hom) (by apply Prod.ext <;> simp [hσ, hτ]))

end Tensor

section Unit

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H₁ H₂ H₃ : MonoidalHomomorphismData U U'}

/-- The square `(ι ⊗ 1) ≫ (θ_I ⊗ θ_A) ≅ (1 ⊗ θ_A) ≫ (ι̂ ⊗ 1)` of the unsplit (MBTA2): the
tensor of the unit modification `M` with the identity square of `θ_A`. -/
def unitSquareL (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    S'.tensorHom H₁.ι.hom (𝟙 (H₁.obj A)) ≫ S'.tensorHom (θ.app U.unit) (θ.app A) ≅
      S'.tensorHom (𝟙 U'.unit) (θ.app A) ≫ S'.tensorHom H₂.ι.hom (𝟙 (H₂.obj A)) :=
  S'.tensorNat (θ.unitMod ≪≫ (λ_ _).symm) (idNat (θ.app A)).symm

/-- (MBTA2) over plain cells is the commutation of the unsplit prism: `s` merges the two legs
of the split tensor, `X`, `Y` are the two squares of (MBTA2.b) and `μ` the square they paste
to. -/
theorem core_mbta2_iff {C : Type*} [Bicategory C] {P₀ Q₀ P₁ P₁' P₂ X₁ X₂ Y₁ Y₂ : C}
    {a : P₀ ⟶ P₁} {p : P₁ ⟶ P₁'} {q : P₁' ⟶ P₂} {m : P₁ ⟶ P₂} {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂}
    {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂} {t : P₀ ⟶ Q₀} {a₂ : Q₀ ⟶ P₂}
    {a₂' : P₀ ⟶ P₁'} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂} (s : p ≫ q ≅ m) (P : m ≫ χ₂ ≅ χ₁ ≫ n)
    (N : h₁ ≫ k ≅ n ≫ h₂) (γ₁ : l₁ ≅ a ≫ χ₁ ≫ h₁) (γ₂ : l₂ ≅ a₂ ≫ χ₂ ≫ h₂)
    (L : t ≫ l₂ ≅ l₁ ≫ k) (X : a ≫ p ≅ a₂') (Y : a₂' ≫ q ≅ t ≫ a₂) (μ : a ≫ m ≅ t ≫ a₂)
    (hμ : (α_ a p q).inv ≫ X.hom ▷ q ≫ Y.hom = a ◁ s.hom ≫ μ.hom) :
    (whiskerLeftIso a (whiskerLeftIso p (α_ q χ₂ h₂).symm) ≪≫
        whiskerLeftIso a (α_ p (q ≫ χ₂) h₂).symm ≪≫
        whiskerLeftIso a (whiskerRightIso ((α_ p q χ₂).symm ≪≫ whiskerRightIso s χ₂ ≪≫ P) h₂) ≪≫
        whiskerLeftIso a (α_ χ₁ n h₂) ≪≫ whiskerLeftIso a (whiskerLeftIso χ₁ N.symm) ≪≫
        whiskerLeftIso a (α_ χ₁ h₁ k).symm ≪≫ (α_ a (χ₁ ≫ h₁) k).symm ≪≫
        whiskerRightIso γ₁.symm k ≪≫ L.symm).hom =
      ((α_ a p (q ≫ χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso X (q ≫ χ₂ ≫ h₂) ≪≫
        (α_ a₂' q (χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso Y (χ₂ ≫ h₂) ≪≫ α_ t a₂ (χ₂ ≫ h₂) ≪≫
        whiskerLeftIso t γ₂.symm).hom ↔
    UnitAxiomPrism P N γ₁.symm γ₂.symm L μ := by
  have e₁ : (whiskerLeftIso a (whiskerLeftIso p (α_ q χ₂ h₂).symm) ≪≫
        whiskerLeftIso a (α_ p (q ≫ χ₂) h₂).symm ≪≫
        whiskerLeftIso a (whiskerRightIso ((α_ p q χ₂).symm ≪≫ whiskerRightIso s χ₂ ≪≫ P) h₂) ≪≫
        whiskerLeftIso a (α_ χ₁ n h₂) ≪≫ whiskerLeftIso a (whiskerLeftIso χ₁ N.symm) ≪≫
        whiskerLeftIso a (α_ χ₁ h₁ k).symm ≪≫ (α_ a (χ₁ ≫ h₁) k).symm ≪≫
        whiskerRightIso γ₁.symm k ≪≫ L.symm).hom =
      a ◁ ((α_ p q (χ₂ ≫ h₂)).inv ≫ s.hom ▷ (χ₂ ≫ h₂)) ≫
        (a ◁ ((α_ m χ₂ h₂).inv ≫ P.hom ▷ h₂ ≫ (α_ χ₁ n h₂).hom ≫ χ₁ ◁ N.inv ≫
          (α_ χ₁ h₁ k).inv) ≫ (α_ a (χ₁ ≫ h₁) k).inv ≫ γ₁.symm.hom ▷ k ≫ L.inv) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  have e₂ : ((α_ a p (q ≫ χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso X (q ≫ χ₂ ≫ h₂) ≪≫
        (α_ a₂' q (χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso Y (χ₂ ≫ h₂) ≪≫ α_ t a₂ (χ₂ ≫ h₂) ≪≫
        whiskerLeftIso t γ₂.symm).hom =
      a ◁ ((α_ p q (χ₂ ≫ h₂)).inv ≫ s.hom ▷ (χ₂ ≫ h₂)) ≫
        ((α_ a m (χ₂ ≫ h₂)).inv ≫ μ.hom ▷ (χ₂ ≫ h₂) ≫ (α_ t a₂ (χ₂ ≫ h₂)).hom ≫
          t ◁ γ₂.symm.hom) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ ((α_ a p q).inv ≫ X.hom ▷ q ≫ Y.hom) ▷ (χ₂ ≫ h₂) ⊗≫ t ◁ γ₂.inv := by
          bicategory
      _ = _ := by
          rw [hμ]; bicategory
  rw [e₁, e₂, cancel_epi]
  rfl

/-- (MBTA2) of monoidal transformation data in its unsplit form. -/
theorem mbta2_iff_prism (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (θ.mbta2a A).hom = (θ.mbta2b A).hom ↔
      UnitAxiomPrism (θ.tensorMod U.unit A) (θ.naturality (U.lApp A)) (H₁.γ A).symm (H₂.γ A).symm
        (U'.lNat (θ.app A)) (unitSquareL θ A) := by
  refine core_mbta2_iff (tensorator S'.tensor (θ.app U.unit) (𝟙 _) (𝟙 _) (θ.app A) ≪≫
      S'.tensorHomIso (ρ_ (θ.app U.unit)) (λ_ (θ.app A))) (θ.tensorMod U.unit A)
    (θ.naturality (U.lApp A)) (H₁.γ A) (H₂.γ A) (U'.lNat (θ.app A)) _ _ (unitSquareL θ A) ?_
  have key := map₂_assoc_split S'.tensor (f := H₁.ι.hom ×ₘ 𝟙 (H₁.obj A))
    (g := θ.app U.unit ×ₘ 𝟙 (H₁.obj A)) (h := 𝟙 (H₂.obj U.unit) ×ₘ θ.app A)
    (k := H₂.ι.hom ×ₘ 𝟙 (H₁.obj A)) (e := θ.app U.unit ×ₘ θ.app A)
    (r := (𝟙 U'.unit ×ₘ θ.app A) ≫ (H₂.ι.hom ×ₘ 𝟙 (H₂.obj A)))
    (θ.unitMod.hom ×ₘ (λ_ (𝟙 (H₁.obj A))).hom) ((idNat H₂.ι.hom).hom ×ₘ (idNat (θ.app A)).inv)
    ((ρ_ (θ.app U.unit)).hom ×ₘ (λ_ (θ.app A)).hom)
    ((θ.unitMod ≪≫ (λ_ _).symm).hom ×ₘ (idNat (θ.app A)).inv)
    (by apply Prod.ext <;> simp [idNat])
  have key' := congrArg
    (· ≫ (S'.tensor.mapComp (𝟙 U'.unit ×ₘ θ.app A) (H₂.ι.hom ×ₘ 𝟙 (H₂.obj A))).hom) key
  simp only [Category.assoc] at key'
  simp only [unitSquareL, TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  exact key'

/-- The comparison `(1 ⊗ f) ≫ (1 ⊗ g) ≅ 1 ⊗ (f ≫ g)`. -/
def tensorLeftIdComp (S : TensorAssociator M) (X : M) {Y Y' Y'' : M} (f : Y ⟶ Y')
    (g : Y' ⟶ Y'') : S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g ≅ S.tensorHom (𝟙 X) (f ≫ g) :=
  tensorator S.tensor (𝟙 X) (𝟙 X) f g ≪≫ S.tensorHomIso (ρ_ (𝟙 X)) (Iso.refl _)

/-- The naturality square of the left unitor at a composite. -/
theorem lNat_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    U.lNat (f ≫ g) = whiskerRightIso (tensorLeftIdComp S U.unit f g).symm (U.lApp Z) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (U.lNat g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (U.lNat f) g ≪≫ α_ _ _ _ := by
  ext
  have := Pseudofunctor.StrongTrans.naturality_comp_hom U.leftUnitor.hom f g
  refine this.trans ?_
  simp [tensorLeftIdComp, tensorator, TensorUnit.lNat, TensorUnit.lApp]
  erw [whiskerLeft_id, Category.comp_id]
  rfl

/-- The square `μ` of the unsplit (MBTA2) for a composite is the pasting of the squares of the
factors. -/
theorem unitSquareL_comp (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (A : M) :
    unitSquareL (compMTD θ θ') A =
      whiskerLeftIso _
          (tensorator S'.tensor (θ.app U.unit) (θ'.app U.unit) (θ.app A) (θ'.app A)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (unitSquareL θ A) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (unitSquareL θ' A) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftIdComp S' U'.unit (θ.app A) (θ'.app A)) _ := by
  ext
  have h₁ := tensorNat_whiskerRight S'
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.unitMod ≪≫ (λ_ _).symm) (θ'.app U.unit) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 U'.unit) (θ'.unitMod ≪≫ (λ_ _).symm) ≪≫ (α_ _ _ _).symm)
    ((compMTD θ θ').unitMod ≪≫ (λ_ _).symm)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (idNat (θ.app A)).symm (θ'.app A) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (θ.app A) (idNat (θ'.app A)).symm ≪≫ (α_ _ _ _).symm)
    (idNat ((compMTD θ θ').app A)).symm (ρ_ (𝟙 U'.unit)) (Iso.refl _)
    (by
      show ((α_ _ _ _).inv ≫ θ.unitMod.hom ▷ θ'.app U.unit ≫ θ'.unitMod.hom) ≫ (λ_ _).inv =
        ((α_ _ _ _).inv ≫ (θ.unitMod.hom ≫ (λ_ _).inv) ▷ θ'.app U.unit ≫ (α_ _ _ _).hom ≫
          𝟙 U'.unit ◁ (θ'.unitMod.hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv) ≫
          (ρ_ (𝟙 U'.unit)).hom ▷ H₃.ι.hom
      bicategory)
    (by
      simp only [compMTD_app, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv]
      bicategory)
  have h₂ := aux2_tensorNat_paste S' (θ.unitMod ≪≫ (λ_ _).symm) (θ'.unitMod ≪≫ (λ_ _).symm)
    (idNat (θ.app A)).symm (idNat (θ'.app A)).symm
  refine h₁.trans ?_
  rw [h₂]
  simp [tensorLeftIdComp, unitSquareL]

/-- The composite of monoidal transformation data satisfying (MBTA2) satisfies (MBTA2). -/
theorem compMTD_mbta2 (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (h : θ.MBTA2) (h' : θ'.MBTA2) :
    (compMTD θ θ').MBTA2 := by
  intro A
  refine (mbta2_iff_prism _ A).2 ?_
  rw [unitSquareL_comp]
  have key := UnitAxiomPrism.comp ((mbta2_iff_prism θ A).1 (h A)) ((mbta2_iff_prism θ' A).1 (h' A))
    (tensorator S'.tensor (θ.app U.unit) (θ'.app U.unit) (θ.app A) (θ'.app A))
    (tensorLeftIdComp S' U'.unit (θ.app A) (θ'.app A))
  rw [← lNat_comp] at key
  exact key

/-- The square `(1 ⊗ ι) ≫ (θ_A ⊗ θ_I) ≅ (θ_A ⊗ 1) ≫ (1 ⊗ ι̂)` of the unsplit (MBTA3): the
tensor of the identity square of `θ_A` with the unit modification `M`. -/
def unitSquareR (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    S'.tensorHom (𝟙 (H₁.obj A)) H₁.ι.hom ≫ S'.tensorHom (θ.app A) (θ.app U.unit) ≅
      S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ S'.tensorHom (𝟙 (H₂.obj A)) H₂.ι.hom :=
  S'.tensorNat (idNat (θ.app A)).symm (θ.unitMod ≪≫ (λ_ _).symm)

/-- (MBTA3) over plain cells is the commutation of the unsplit prism: `W` is the interchange
square of (MBTA3.a), `s` merges the two legs of the split tensor, `Z` is the square of
(MBTA3.b) and `μ` the square it is pasted from. -/
theorem core_mbta3_iff {C : Type*} [Bicategory C] {P₀ Q₀ Q₁ P₁ P₂ X₁ X₂ Y₁ Y₂ : C}
    {a₁ : P₀ ⟶ P₁} {p : P₁ ⟶ Q₁} {q : Q₁ ⟶ P₂} {m : P₁ ⟶ P₂} {χ₁ : P₁ ⟶ X₁} {χ₂ : P₂ ⟶ X₂}
    {n : X₁ ⟶ X₂} {h₁ : X₁ ⟶ Y₁} {h₂ : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂} {t : P₀ ⟶ Q₀} {b : Q₀ ⟶ Q₁}
    {a₂ : Q₀ ⟶ P₂} {l₁ : P₀ ⟶ Y₁} {l₂ : Q₀ ⟶ Y₂} (W : t ≫ b ≅ a₁ ≫ p) (s : p ≫ q ≅ m)
    (P : m ≫ χ₂ ≅ χ₁ ≫ n) (N : h₁ ≫ k ≅ n ≫ h₂) (δ₁ : a₁ ≫ χ₁ ≫ h₁ ≅ l₁)
    (δ₂ : a₂ ≫ χ₂ ≫ h₂ ≅ l₂) (R : t ≫ l₂ ≅ l₁ ≫ k) (Z : b ≫ q ≅ a₂) (μ : a₁ ≫ m ≅ t ≫ a₂)
    (hμ : t ◁ Z.hom =
      (α_ t b q).inv ≫ W.hom ▷ q ≫ (α_ a₁ p q).hom ≫ a₁ ◁ s.hom ≫ μ.hom) :
    ((α_ t b (q ≫ χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso W (q ≫ χ₂ ≫ h₂) ≪≫
        α_ a₁ p (q ≫ χ₂ ≫ h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso p (α_ q χ₂ h₂).symm) ≪≫
        whiskerLeftIso a₁ (α_ p (q ≫ χ₂) h₂).symm ≪≫
        whiskerLeftIso a₁ (whiskerRightIso ((α_ p q χ₂).symm ≪≫ whiskerRightIso s χ₂ ≪≫ P) h₂) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ n h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso χ₁ N.symm) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ h₁ k).symm ≪≫ (α_ a₁ (χ₁ ≫ h₁) k).symm ≪≫
        whiskerRightIso δ₁ k ≪≫ R.symm).hom =
      (whiskerLeftIso t (α_ b q (χ₂ ≫ h₂)).symm ≪≫ whiskerLeftIso t (whiskerRightIso Z (χ₂ ≫ h₂)) ≪≫
        whiskerLeftIso t δ₂).hom ↔
    UnitAxiomPrism P N δ₁ δ₂ R μ := by
  have e₁ : ((α_ t b (q ≫ χ₂ ≫ h₂)).symm ≪≫ whiskerRightIso W (q ≫ χ₂ ≫ h₂) ≪≫
        α_ a₁ p (q ≫ χ₂ ≫ h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso p (α_ q χ₂ h₂).symm) ≪≫
        whiskerLeftIso a₁ (α_ p (q ≫ χ₂) h₂).symm ≪≫
        whiskerLeftIso a₁ (whiskerRightIso ((α_ p q χ₂).symm ≪≫ whiskerRightIso s χ₂ ≪≫ P) h₂) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ n h₂) ≪≫ whiskerLeftIso a₁ (whiskerLeftIso χ₁ N.symm) ≪≫
        whiskerLeftIso a₁ (α_ χ₁ h₁ k).symm ≪≫ (α_ a₁ (χ₁ ≫ h₁) k).symm ≪≫
        whiskerRightIso δ₁ k ≪≫ R.symm).hom =
      ((α_ t b (q ≫ χ₂ ≫ h₂)).inv ≫ W.hom ▷ (q ≫ χ₂ ≫ h₂) ≫ (α_ a₁ p (q ≫ χ₂ ≫ h₂)).hom ≫
          a₁ ◁ ((α_ p q (χ₂ ≫ h₂)).inv ≫ s.hom ▷ (χ₂ ≫ h₂))) ≫
        (a₁ ◁ ((α_ m χ₂ h₂).inv ≫ P.hom ▷ h₂ ≫ (α_ χ₁ n h₂).hom ≫ χ₁ ◁ N.inv ≫
          (α_ χ₁ h₁ k).inv) ≫ (α_ a₁ (χ₁ ≫ h₁) k).inv ≫ δ₁.hom ▷ k ≫ R.inv) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  have e₂ : (whiskerLeftIso t (α_ b q (χ₂ ≫ h₂)).symm ≪≫
        whiskerLeftIso t (whiskerRightIso Z (χ₂ ≫ h₂)) ≪≫ whiskerLeftIso t δ₂).hom =
      ((α_ t b (q ≫ χ₂ ≫ h₂)).inv ≫ W.hom ▷ (q ≫ χ₂ ≫ h₂) ≫ (α_ a₁ p (q ≫ χ₂ ≫ h₂)).hom ≫
          a₁ ◁ ((α_ p q (χ₂ ≫ h₂)).inv ≫ s.hom ▷ (χ₂ ≫ h₂))) ≫
        ((α_ a₁ m (χ₂ ≫ h₂)).inv ≫ μ.hom ▷ (χ₂ ≫ h₂) ≫ (α_ t a₂ (χ₂ ≫ h₂)).hom ≫
          t ◁ δ₂.hom) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ (t ◁ Z.hom) ▷ (χ₂ ≫ h₂) ⊗≫ t ◁ δ₂.hom := by
          bicategory
      _ = _ := by
          rw [hμ]; bicategory
  rw [e₁, e₂, cancel_epi]
  rfl

/-- (MBTA3) of monoidal transformation data in its unsplit form. -/
theorem mbta3_iff_prism (θ : MonoidalTransformationData H₁ H₂) (A : M) :
    (θ.mbta3a A).hom = (θ.mbta3b A).hom ↔
      UnitAxiomPrism (θ.tensorMod A U.unit) (θ.naturality (U.rApp A)) (H₁.δ A) (H₂.δ A)
        (U'.rNat (θ.app A)) (unitSquareR θ A) := by
  refine core_mbta3_iff _ (tensorator S'.tensor (θ.app A) (𝟙 _) (𝟙 _) (θ.app U.unit) ≪≫
      S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app U.unit))) (θ.tensorMod A U.unit)
    (θ.naturality (U.rApp A)) (H₁.δ A) (H₂.δ A) (U'.rNat (θ.app A)) _ (unitSquareR θ A) ?_
  have key := map₂_assoc_split' S'.tensor (f := θ.app A ×ₘ 𝟙 U'.unit)
    (g := 𝟙 (H₂.obj A) ×ₘ H₁.ι.hom) (h := 𝟙 (H₂.obj A) ×ₘ θ.app U.unit)
    (e := 𝟙 (H₂.obj A) ×ₘ H₂.ι.hom) (f' := 𝟙 (H₁.obj A) ×ₘ H₁.ι.hom)
    (g' := θ.app A ×ₘ 𝟙 (H₁.obj U.unit)) (e' := θ.app A ×ₘ θ.app U.unit)
    ((λ_ (𝟙 (H₂.obj A))).hom ×ₘ θ.unitMod.hom) ((idNat (θ.app A)).hom ×ₘ (idNat H₁.ι.hom).inv)
    ((ρ_ (θ.app A)).hom ×ₘ (λ_ (θ.app U.unit)).hom)
    ((idNat (θ.app A)).inv ×ₘ (θ.unitMod ≪≫ (λ_ _).symm).hom)
    (by apply Prod.ext <;> simp [idNat])
  simp only [unitSquareR, TensorAssociator.tensorNat, TensorAssociator.tensorHomIso, tensorator,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv]
  exact key

/-- The comparison `(f ⊗ 1) ≫ (g ⊗ 1) ≅ (f ≫ g) ⊗ 1`. -/
def tensorRightIdComp (S : TensorAssociator M) (X : M) {Y Y' Y'' : M} (f : Y ⟶ Y')
    (g : Y' ⟶ Y'') : S.tensorHom f (𝟙 X) ≫ S.tensorHom g (𝟙 X) ≅ S.tensorHom (f ≫ g) (𝟙 X) :=
  tensorator S.tensor f g (𝟙 X) (𝟙 X) ≪≫ S.tensorHomIso (Iso.refl _) (λ_ (𝟙 X))

/-- The naturality square of the right unitor at a composite. -/
theorem rNat_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    U.rNat (f ≫ g) = whiskerRightIso (tensorRightIdComp S U.unit f g).symm (U.rApp Z) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (U.rNat g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (U.rNat f) g ≪≫ α_ _ _ _ := by
  ext
  have := Pseudofunctor.StrongTrans.naturality_comp_hom U.rightUnitor.hom f g
  refine this.trans ?_
  simp [tensorRightIdComp, tensorator, TensorUnit.rNat, TensorUnit.rApp]
  erw [whiskerLeft_id, Category.comp_id]
  rfl

/-- The square `μ` of the unsplit (MBTA3) for a composite is the pasting of the squares of the
factors. -/
theorem unitSquareR_comp (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (A : M) :
    unitSquareR (compMTD θ θ') A =
      whiskerLeftIso _
          (tensorator S'.tensor (θ.app A) (θ'.app A) (θ.app U.unit) (θ'.app U.unit)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (unitSquareR θ A) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (unitSquareR θ' A) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorRightIdComp S' U'.unit (θ.app A) (θ'.app A)) _ := by
  ext
  have h₁ := tensorNat_whiskerRight S'
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (idNat (θ.app A)).symm (θ'.app A) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (θ.app A) (idNat (θ'.app A)).symm ≪≫ (α_ _ _ _).symm)
    (idNat ((compMTD θ θ').app A)).symm
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.unitMod ≪≫ (λ_ _).symm) (θ'.app U.unit) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 U'.unit) (θ'.unitMod ≪≫ (λ_ _).symm) ≪≫ (α_ _ _ _).symm)
    ((compMTD θ θ').unitMod ≪≫ (λ_ _).symm) (Iso.refl _) (λ_ (𝟙 U'.unit))
    (by
      simp only [compMTD_app, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv]
      bicategory)
    (by
      show ((α_ _ _ _).inv ≫ θ.unitMod.hom ▷ θ'.app U.unit ≫ θ'.unitMod.hom) ≫ (λ_ _).inv =
        ((α_ _ _ _).inv ≫ (θ.unitMod.hom ≫ (λ_ _).inv) ▷ θ'.app U.unit ≫ (α_ _ _ _).hom ≫
          𝟙 U'.unit ◁ (θ'.unitMod.hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv) ≫
          (λ_ (𝟙 U'.unit)).hom ▷ H₃.ι.hom
      bicategory)
  have h₂ := aux2_tensorNat_paste S' (idNat (θ.app A)).symm (idNat (θ'.app A)).symm
    (θ.unitMod ≪≫ (λ_ _).symm) (θ'.unitMod ≪≫ (λ_ _).symm)
  refine h₁.trans ?_
  rw [h₂]
  simp [tensorRightIdComp, unitSquareR]

/-- The composite of monoidal transformation data satisfying (MBTA3) satisfies (MBTA3). -/
theorem compMTD_mbta3 (θ : MonoidalTransformationData H₁ H₂)
    (θ' : MonoidalTransformationData H₂ H₃) (h : θ.MBTA3) (h' : θ'.MBTA3) :
    (compMTD θ θ').MBTA3 := by
  intro A
  refine (mbta3_iff_prism _ A).2 ?_
  rw [unitSquareR_comp]
  have key := UnitAxiomPrism.comp ((mbta3_iff_prism θ A).1 (h A)) ((mbta3_iff_prism θ' A).1 (h' A))
    (tensorator S'.tensor (θ.app A) (θ'.app A) (θ.app U.unit) (θ'.app U.unit))
    (tensorRightIdComp S' U'.unit (θ.app A) (θ'.app A))
  rw [← rNat_comp] at key
  exact key

end Unit

end SymBicatGeneral
