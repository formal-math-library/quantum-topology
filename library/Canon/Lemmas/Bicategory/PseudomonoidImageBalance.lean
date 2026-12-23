/-
The balance equation and the unit equation of the image of a balanced pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage

/-!
# The equations of the twist of the image of a balanced pseudomonoid

For a multiplication `m : A ⊗ A → A` with a braiding `β` and a twist `θ`, the double braiding of
the image under a symmetric monoidal homomorphism `H` is the image of the double braiding of `m`,
whiskered by the tensor transformation `χ` of `H`: this is the axiom (SHA1).  The same holds for
`θ ⊗ θ`, by the naturality of `χ` on 2-cells.  Hence the image satisfies the balance equation if
`m`, `β` and `θ` do.

## Main results

* `SymmetricMonoidalHomomorphism.balanceLaw_image`: the balance equation of the image.
* `twistUnitLaw_image`: the unit equation of the image of a twist.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

namespace PseudomonoidImage

section Core

variable {D : Type u} [Bicategory.{w, v} D] {a c d : D} {χ : a ⟶ c} {m : c ⟶ d}

/-- The double braiding of the image of a multiplication, over plain cells. -/
theorem core_doubleBraid {b' : a ⟶ a} {b : c ⟶ c} (u : b' ≫ χ ≅ χ ≫ b) (β : m ≅ b ≫ m)
    (σ' : b' ≫ b' ≅ 𝟙 a) (σ : b ≫ b ⟶ 𝟙 c)
    (h : σ'.hom ▷ χ ≫ (λ_ χ).hom = (α_ _ _ _).hom ≫ b' ◁ u.hom ≫ (α_ _ _ _).inv ≫
      u.hom ▷ b ≫ (α_ _ _ _).hom ≫ χ ◁ σ ≫ (ρ_ χ).hom)
    (β' : χ ≫ m ≅ b' ≫ χ ≫ m)
    (hβ : β'.hom = χ ◁ β.hom ≫ (α_ _ _ _).inv ≫ u.inv ▷ m ≫ (α_ _ _ _).hom) :
    β'.hom ≫ b' ◁ β'.hom ≫ (α_ _ _ _).inv ≫ σ'.hom ▷ (χ ≫ m) ≫ (λ_ (χ ≫ m)).hom =
      χ ◁ (β.hom ≫ b ◁ β.hom ≫ (α_ _ _ _).inv ≫ σ ▷ m ≫ (λ_ m).hom) := by
  rw [hβ]
  calc
    _ = 𝟙 _ ⊗≫ χ ◁ β.hom ⊗≫ (u.inv ▷ m ≫ (b' ≫ χ) ◁ β.hom) ⊗≫ b' ◁ u.inv ▷ m ⊗≫
          (σ'.hom ▷ χ ≫ (λ_ χ).hom) ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ χ ◁ β.hom ⊗≫ (χ ≫ b) ◁ β.hom ⊗≫ u.inv ▷ b ▷ m ⊗≫
          b' ◁ (u.inv ≫ u.hom) ▷ m ⊗≫ u.hom ▷ b ▷ m ⊗≫ χ ◁ σ ▷ m ⊗≫ 𝟙 _ := by
      rw [h, ← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ χ ◁ β.hom ⊗≫ (χ ≫ b) ◁ β.hom ⊗≫ u.inv ▷ b ▷ m ⊗≫ u.hom ▷ b ▷ m ⊗≫
          χ ◁ σ ▷ m ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ χ ◁ β.hom ⊗≫ (χ ≫ b) ◁ β.hom ⊗≫ (u.inv ≫ u.hom) ▷ b ▷ m ⊗≫
          χ ◁ σ ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

/-- The tensor square of the image of a twist, over plain cells. -/
theorem core_tensorTwist {W W' : a ⟶ a} {g : c ⟶ c} (q : W ≅ W') (r : W' ≅ 𝟙 a) (e : g ≅ 𝟙 c)
    (N : W ≫ χ ≅ χ ≫ g) (hN : N.hom ≫ χ ◁ e.hom = (q.hom ≫ r.hom) ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv)
    (t : W ⟶ W) (s : g ⟶ g) (h : t ▷ χ ≫ N.hom = N.hom ≫ χ ◁ s) :
    ((λ_ (χ ≫ m)).inv ≫ r.inv ▷ (χ ≫ m)) ≫ (q.inv ≫ t ≫ q.hom) ▷ (χ ≫ m) ≫
        r.hom ▷ (χ ≫ m) ≫ (λ_ (χ ≫ m)).hom =
      χ ◁ (((λ_ m).inv ≫ e.inv ▷ m) ≫ s ▷ m ≫ e.hom ▷ m ≫ (λ_ m).hom) := by
  have h₁ : (q.hom ≫ r.hom) ▷ χ = N.hom ≫ χ ◁ e.hom ≫ (ρ_ χ).hom ≫ (λ_ χ).inv := by
    rw [reassoc_of% hN]
    simp
  have h₂ : (r.inv ≫ q.inv) ▷ χ ≫ N.hom = (λ_ χ).hom ≫ (ρ_ χ).inv ≫ χ ◁ e.inv := by
    rw [← cancel_mono (χ ◁ e.hom), Category.assoc, hN]
    simp
  calc
    _ = 𝟙 _ ⊗≫ ((r.inv ≫ q.inv) ▷ χ ≫ t ▷ χ ≫ (q.hom ≫ r.hom) ▷ χ) ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((r.inv ≫ q.inv) ▷ χ ≫ N.hom ≫ χ ◁ s ≫ χ ◁ e.hom ≫ (ρ_ χ).hom ≫ (λ_ χ).inv) ▷ m ⊗≫
          𝟙 _ := by
      rw [h₁, reassoc_of% h]
    _ = _ := by
      rw [reassoc_of% h₂]
      bicategory

end Core

section Map

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (F : B ⥤ᵖ B')
  {c d : B} {m : c ⟶ d}

/-- The image of a double braiding under a homomorphism of bicategories. -/
theorem map₂_doubleBraid {b : c ⟶ c} (β : m ≅ b ≫ m) (σ : b ≫ b ≅ 𝟙 c) :
    F.map₂ (β.hom ≫ b ◁ β.hom ≫ (α_ _ _ _).inv ≫ σ.hom ▷ m ≫ (λ_ m).hom) =
      (F.map₂Iso β ≪≫ F.mapComp b m).hom ≫ F.map b ◁ (F.map₂Iso β ≪≫ F.mapComp b m).hom ≫
        (α_ _ _ _).inv ≫ ((F.mapComp b b).inv ≫ F.map₂ σ.hom ≫ (F.mapId c).hom) ▷ F.map m ≫
        (λ_ (F.map m)).hom := by
  have h : (F.mapComp b (b ≫ m)).inv ≫ F.map₂ (α_ b b m).inv ≫ (F.mapComp (b ≫ b) m).hom =
      F.map b ◁ (F.mapComp b m).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp b b).inv ▷ F.map m := by
    rw [Iso.inv_comp_eq, F.mapComp_assoc_right_hom_assoc]
    simp
  simp [reassoc_of% h]

/-- The image of a twist whiskered by a 1-cell. -/
theorem map₂_conj_twist (θ : 𝟙 d ≅ 𝟙 d) :
    F.map₂ ((ρ_ m).inv ≫ m ◁ θ.hom ≫ (ρ_ m).hom) =
      (ρ_ (F.map m)).inv ≫ F.map m ◁ (F.mapTwist θ).hom ≫ (ρ_ (F.map m)).hom := by
  have h : F.map₂ (ρ_ m).inv ≫ (F.mapComp m (𝟙 d)).hom =
      (ρ_ (F.map m)).inv ≫ F.map m ◁ (F.mapId d).inv := by
    rw [F.mapComp_id_right_hom, F.map₂_inv_hom_assoc]
  simp [Pseudofunctor.mapTwist, reassoc_of% h]

/-- The image of a 2-cell whiskered by a 1-cell, for a 2-cell of an endomorphism isomorphic to the
identity. -/
theorem map₂_conj_unit {g : c ⟶ c} (e : g ≅ 𝟙 c) (s : g ⟶ g) :
    F.map₂ (((λ_ m).inv ≫ e.inv ▷ m) ≫ s ▷ m ≫ e.hom ▷ m ≫ (λ_ m).hom) =
      ((λ_ (F.map m)).inv ≫ (F.map₂Iso e ≪≫ F.mapId c).inv ▷ F.map m) ≫ F.map₂ s ▷ F.map m ≫
        (F.map₂Iso e ≪≫ F.mapId c).hom ▷ F.map m ≫ (λ_ (F.map m)).hom := by
  have h : F.map₂ (λ_ m).inv ≫ (F.mapComp (𝟙 c) m).hom =
      (λ_ (F.map m)).inv ≫ (F.mapId c).inv ▷ F.map m := by
    rw [F.mapComp_id_left_hom, F.map₂_inv_hom_assoc]
  simp [reassoc_of% h]

end Map

end PseudomonoidImage

open BalancedPseudomonoid PseudomonoidImage

/-- The image of a multiplication with a braiding and a twist under a symmetric monoidal
homomorphism satisfies the balance equation if these do. -/
theorem SymmetricMonoidalHomomorphism.balanceLaw_image {M : SymMonBicat.{w₁, v₁, u₁}}
    {M' : SymMonBicat.{w₂, v₂, u₂}} (H : SymmetricMonoidalHomomorphism M M') {A : M.carrier}
    {m : M.monoidal.tensorObj A A ⟶ A} (β : m ≅ M.symmetric.braiding.bApp A A ≫ m)
    (θ : 𝟙 A ≅ 𝟙 A) (h : BalanceLaw M.symmetric.syllepsis m β θ) :
    BalanceLaw M'.symmetric.syllepsis (H.χApp A A ≫ H.map m) (H.mapBraid β) (H.mapTwist θ) := by
  have hb : H.χApp A A ◁ H.map₂ (doubleBraid M.symmetric.syllepsis m β).hom =
      (doubleBraid M'.symmetric.syllepsis (H.χApp A A ≫ H.map m) (H.mapBraid β)).hom :=
    (congrArg (H.χApp A A ◁ ·) (map₂_doubleBraid H.toPseudofunctor β
      (M.symmetric.syllepsis.fullTwistIso A A))).trans
      (core_doubleBraid (H.u A A) (H.map₂Iso β ≪≫ H.mapComp _ m)
        (M'.symmetric.syllepsis.fullTwistIso (H.obj A) (H.obj A)) _ (H.sha1 A A) (H.mapBraid β)
        rfl).symm
  have hθ : (M'.monoidal.tensorHomIso (H.mapTwist θ) (H.mapTwist θ)).hom =
      (M'.monoidal.tensorHomIso (H.mapId A) (H.mapId A)).inv ≫
        M'.monoidal.tensor.map₂ (H.map₂ θ.hom ×ₘ H.map₂ θ.hom) ≫
        (M'.monoidal.tensorHomIso (H.mapId A) (H.mapId A)).hom := by
    simp [TensorAssociator.tensorHomIso, Pseudofunctor.mapTwist, ← PrelaxFunctor.map₂_comp]
  have ht := (congrArg (H.χApp A A ◁ ·) (map₂_conj_unit H.toPseudofunctor (m := m)
    (M.monoidal.tensorIdIso A A) (M.monoidal.tensorHomIso θ θ).hom)).trans
      (core_tensorTwist (M'.monoidal.tensorHomIso (H.mapId A) (H.mapId A))
        (M'.monoidal.tensorIdIso (H.obj A) (H.obj A))
        (H.map₂Iso (M.monoidal.tensorIdIso A A) ≪≫ H.mapId _) (H.χ.hom.naturality (𝟙 (A, A)))
        (H.χ.hom.naturality_id (A, A)) _ _
        (H.χ.hom.naturality_naturality (f := 𝟙 (A, A)) (g := 𝟙 (A, A)) (θ.hom ×ₘ θ.hom))).symm
  unfold BalanceLaw
  calc
    _ = H.χApp A A ◁ H.map₂ ((ρ_ m).inv ≫ m ◁ θ.hom ≫ (ρ_ m).hom) := by
      rw [map₂_conj_twist]
      bicategory
    _ = H.χApp A A ◁ H.map₂ (((λ_ m).inv ≫ (M.monoidal.tensorIdIso A A).inv ▷ m) ≫
          (M.monoidal.tensorHomIso θ θ).hom ▷ m ≫ (M.monoidal.tensorIdIso A A).hom ▷ m ≫
            (λ_ m).hom) ≫ H.χApp A A ◁ H.map₂ (doubleBraid M.symmetric.syllepsis m β).hom := by
      rw [h, ← whiskerLeft_comp, ← H.map₂_comp]
      simp
    _ = _ := by
      rw [hb, hθ]
      exact (congrArg (· ≫ _) ht).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- The image of a twist satisfies the unit equation if the twist does. -/
theorem twistUnitLaw_image {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂}
    [Bicategory.{w₂, v₂} B'] (F : B ⥤ᵖ B') {I A : B} {I' : B'} (ι : I' ⟶ F.obj I) {u : I ⟶ A}
    {θ : 𝟙 A ≅ 𝟙 A} (h : TwistUnitLaw u θ) : TwistUnitLaw (ι ≫ F.map u) (F.mapTwist θ) := by
  have hu : (ρ_ (F.map u)).inv ≫ F.map u ◁ (F.mapTwist θ).hom ≫ (ρ_ (F.map u)).hom =
      𝟙 (F.map u) := by
    rw [← map₂_conj_twist, show u ◁ θ.hom = 𝟙 _ from h]
    simp
  have hu' : F.map u ◁ (F.mapTwist θ).hom = 𝟙 _ := by
    rw [← cancel_mono (ρ_ (F.map u)).hom, ← cancel_epi (ρ_ (F.map u)).inv, hu]
    simp
  simp [TwistUnitLaw, hu']

end CategoryTheory.Bicategory
