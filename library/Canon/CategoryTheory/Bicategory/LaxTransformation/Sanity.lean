import Canon.CategoryTheory.Bicategory.LaxTransformation
import Canon.Lemmas.CategoryTheory.NatBicat
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Tests for lax transformations

The two axioms in the form in which both sides are composites of the structure 2-isomorphisms
read in the direction `F f ≫ F g ⟶ F (f ≫ g)` and `𝟙 (F a) ⟶ F (𝟙 a)`; lax transformations as
the data subject to these laws; the 2-morphisms as a natural transformation between two functors
on a category of 1-morphisms. The identity and composites. A strong (pseudonatural)
transformation is a lax transformation, and the lax transformations that arise so are those
whose 2-morphisms are all invertible. In the bicategory of natural numbers there is a lax
transformation from multiplication by `j` to multiplication by `k` exactly when `k ≤ j`; the one
from doubling to the identity has a 2-morphism that is not invertible.
-/

namespace CategoryTheory.Pseudofunctor.LaxTrans

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G H : Pseudofunctor B C}

/-! ### The data and the laws -/

/-- The 2-morphisms of a lax transformation are natural in the 1-morphism. -/
theorem naturality_whisker (σ : F.LaxTrans G) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    σ.naturality f ≫ F.map₂ η ▷ σ.app b = σ.app a ◁ G.map₂ η ≫ σ.naturality g :=
  Lax.LaxTrans.naturality_naturality σ η

/-- The composition axiom: for composable `f` and `g` the two 2-morphisms from
`σ.app a ≫ G f ≫ G g` to `F (f ≫ g) ≫ σ.app c`, one through `G (f ≫ g)`, the other through
the 2-morphisms of `f` and of `g` and through `F f ≫ F g`, are equal. -/
theorem naturality_mapComp (σ : F.LaxTrans G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    σ.app a ◁ (G.mapComp f g).inv ≫ σ.naturality (f ≫ g) =
      (α_ _ _ _).inv ≫ σ.naturality f ▷ G.map g ≫ (α_ _ _ _).hom ≫
        F.map f ◁ σ.naturality g ≫ (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ σ.app c :=
  Lax.LaxTrans.naturality_comp σ f g

set_option backward.isDefEq.respectTransparency false in
/-- The unit axiom: the 2-morphism of an identity 1-morphism, between `𝟙 (G a) ⟶ G (𝟙 a)` and
the inverse of `𝟙 (F a) ⟶ F (𝟙 a)`, is the composite of the unitors
`σ.app a ≫ 𝟙 ⟶ σ.app a ⟶ 𝟙 ≫ σ.app a`. -/
theorem naturality_mapId (σ : F.LaxTrans G) (a : B) :
    σ.app a ◁ (G.mapId a).inv ≫ σ.naturality (𝟙 a) ≫ (F.mapId a).hom ▷ σ.app a =
      (ρ_ (σ.app a)).hom ≫ (λ_ (σ.app a)).inv := by
  have h := Lax.LaxTrans.naturality_id σ a
  simp only [toLax_mapId] at h
  rw [← Category.assoc, h]
  simp [← comp_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- Lax transformations are exactly the data subject to the laws: 1-morphisms
`σ_a : F a ⟶ G a` and 2-morphisms `σ_f : σ_a ≫ G f ⟶ F f ≫ σ_b`, natural in `f` and subject to
the composition axiom and the unit axiom. -/
def equivData (F G : Pseudofunctor B C) :
    F.LaxTrans G ≃
      {σ : (Σ' app : ∀ a : B, F.obj a ⟶ G.obj a,
          ∀ (a b : B) (f : a ⟶ b), app a ≫ G.map f ⟶ F.map f ≫ app b) //
        (∀ (a b : B) (f g : a ⟶ b) (η : f ⟶ g),
          σ.2 a b f ≫ F.map₂ η ▷ σ.1 b = σ.1 a ◁ G.map₂ η ≫ σ.2 a b g) ∧
        (∀ a : B, σ.1 a ◁ (G.mapId a).inv ≫ σ.2 a a (𝟙 a) ≫ (F.mapId a).hom ▷ σ.1 a =
          (ρ_ (σ.1 a)).hom ≫ (λ_ (σ.1 a)).inv) ∧
        (∀ (a b c : B) (f : a ⟶ b) (g : b ⟶ c),
          σ.1 a ◁ (G.mapComp f g).inv ≫ σ.2 a c (f ≫ g) =
            (α_ _ _ _).inv ≫ σ.2 a b f ▷ G.map g ≫ (α_ _ _ _).hom ≫ F.map f ◁ σ.2 b c g ≫
              (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ σ.1 c)} where
  toFun σ := ⟨⟨σ.app, fun _ _ f => σ.naturality f⟩,
    fun _ _ _ _ η => naturality_whisker σ η, naturality_mapId σ,
    fun _ _ _ f g => naturality_mapComp σ f g⟩
  invFun σ :=
    { app := σ.1.1
      naturality := fun {a b} f => σ.1.2 a b f
      naturality_naturality := fun {a b f g} η => σ.2.1 a b f g η
      naturality_id := fun a => by
        have h := σ.2.2.1 a
        rw [← cancel_mono ((F.mapId a).hom ▷ σ.1.1 a)]
        simp only [toLax_mapId, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
          id_whiskerRight, Category.comp_id]
        exact h
      naturality_comp := fun {a b c} f g => σ.2.2.2 a b c f g }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The 2-morphisms `σ_f` of a lax transformation form a natural transformation between the
functors `f ↦ σ_a ≫ G f` and `f ↦ F f ≫ σ_b` from the category of 1-morphisms `a ⟶ b` to the
category of 1-morphisms `F a ⟶ G b`. -/
def naturalityNatTrans (σ : F.LaxTrans G) (a b : B) :
    G.mapFunctor a b ⋙ precomp (G.obj b) (σ.app a) ⟶
      F.mapFunctor a b ⋙ postcomp (F.obj a) (σ.app b) where
  app f := σ.naturality f
  naturality _ _ η := (Lax.LaxTrans.naturality_naturality σ η).symm

/-- The components of `naturalityNatTrans` are the 2-morphisms `σ_f`. -/
theorem naturalityNatTrans_app (σ : F.LaxTrans G) {a b : B} (f : a ⟶ b) :
    (naturalityNatTrans σ a b).app f = σ.naturality f :=
  rfl

/-! ### Identities, composites and strong transformations -/

/-- The identity lax transformation has identity 1-morphisms as components. -/
theorem id_app (F : Pseudofunctor B C) (a : B) :
    (Lax.LaxTrans.id F.toLax : F.LaxTrans F).app a = 𝟙 (F.obj a) :=
  rfl

/-- The 2-morphism of the identity lax transformation at `f` is the composite of the unitors
`𝟙 ≫ F f ⟶ F f ⟶ F f ≫ 𝟙`. -/
theorem id_naturality (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    (Lax.LaxTrans.id F.toLax : F.LaxTrans F).naturality f =
      (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv :=
  rfl

/-- Lax transformations compose, componentwise on 1-morphisms. -/
theorem vComp_app (σ : F.LaxTrans G) (τ : G.LaxTrans H) (a : B) :
    (Lax.LaxTrans.vComp σ τ : F.LaxTrans H).app a = σ.app a ≫ τ.app a :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strong (pseudonatural) transformation of pseudofunctors is a lax transformation: its
2-morphism at `f`, from `σ.app a ≫ G f` to `F f ≫ σ.app b`, is the inverse of the stored
isomorphism. -/
def ofStrongTrans (θ : StrongTrans F G) : F.LaxTrans G where
  app := θ.app
  naturality f := (θ.naturality f).inv
  naturality_naturality η := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact θ.naturality_naturality η
  naturality_id a := by
    have h : (θ.naturality (𝟙 a) ≪≫ whiskerLeftIso (θ.app a) (G.mapId a)).hom =
        (whiskerRightIso (F.mapId a) (θ.app a) ≪≫ λ_ (θ.app a) ≪≫ (ρ_ (θ.app a)).symm).hom := by
      simp
    simpa using congrArg Iso.inv (Iso.ext h)
  naturality_comp {a b c} f g := by
    have h : (θ.naturality (f ≫ g) ≪≫ whiskerLeftIso (θ.app a) (G.mapComp f g)).hom =
        (whiskerRightIso (F.mapComp f g) (θ.app c) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (F.map f) (θ.naturality g) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (θ.naturality f) (G.map g) ≪≫ α_ _ _ _).hom := by
      simp
    have h' := congrArg Iso.inv (Iso.ext h)
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc] at h'
    simp only [toLax_mapComp]
    exact h'

set_option backward.isDefEq.respectTransparency false in
/-- A lax transformation all of whose 2-morphisms are invertible gives a strong transformation,
with the inverses as stored isomorphisms. -/
noncomputable def toStrongTrans (σ : F.LaxTrans G)
    (hσ : ∀ (a b : B) (f : a ⟶ b), IsIso (σ.naturality f)) : StrongTrans F G where
  app := σ.app
  naturality f := (@asIso _ _ _ _ (σ.naturality f) (hσ _ _ f)).symm
  naturality_naturality {a b f g} η := by
    have := hσ a b f
    have := hσ a b g
    simp only [Iso.symm_hom, asIso_inv]
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact Lax.LaxTrans.naturality_naturality σ η
  naturality_id a := by
    have := hσ a a (𝟙 a)
    have h : (whiskerLeftIso (σ.app a) (G.mapId a).symm ≪≫ asIso (σ.naturality (𝟙 a))).hom =
        (ρ_ (σ.app a) ≪≫ (λ_ (σ.app a)).symm ≪≫ whiskerRightIso (F.mapId a).symm (σ.app a)).hom := by
      simpa using Lax.LaxTrans.naturality_id σ a
    simpa using congrArg Iso.inv (Iso.ext h)
  naturality_comp {a b c} f g := by
    have := hσ a c (f ≫ g)
    have := hσ a b f
    have := hσ b c g
    have h : (whiskerLeftIso (σ.app a) (G.mapComp f g).symm ≪≫ asIso (σ.naturality (f ≫ g))).hom =
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (asIso (σ.naturality f)) (G.map g) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (F.map f) (asIso (σ.naturality g)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (F.mapComp f g).symm (σ.app c)).hom := by
      have h0 := Lax.LaxTrans.naturality_comp σ f g
      simp only [toLax_mapComp] at h0
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, asIso_hom]
      exact h0
    have h' := congrArg Iso.inv (Iso.ext h)
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, asIso_inv,
      Category.assoc] at h'
    simp only [Iso.symm_hom, asIso_inv]
    exact h'

/-- A lax transformation comes from a strong transformation of pseudofunctors, whose 2-morphisms
are invertible by definition, exactly when all its 2-morphisms `σ_f` are invertible. -/
theorem exists_strongTrans_iff (σ : F.LaxTrans G) :
    (∃ θ : StrongTrans F G, ofStrongTrans θ = σ) ↔
      ∀ (a b : B) (f : a ⟶ b), IsIso (σ.naturality f) := by
  constructor
  · rintro ⟨θ, rfl⟩ a b f
    exact (inferInstance : IsIso (θ.naturality f).inv)
  · intro h
    exact ⟨toStrongTrans σ h, rfl⟩

/-! ### The bicategory of natural numbers -/

open NatBicat

/-- The lax transformation from `mulLeft j` to `mulLeft k`, for `k ≤ j`, with component `0`: its
2-morphism at `m` is the inequality `0 + k * m ≤ j * m + 0`. -/
def ofLE {j k : ℕ} (h : k ≤ j) : (mulLeft j).LaxTrans (mulLeft k) where
  app _ := (0 : ℕ)
  naturality m := @homOfLE ℕ _ (0 + k * (m : ℕ)) (j * (m : ℕ) + 0) (by
    have := Nat.mul_le_mul_right (m : ℕ) h
    omega)
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

/-- There is a lax transformation from multiplication by `j` to multiplication by `k` exactly
when `k ≤ j`. -/
theorem nonempty_laxTrans_mulLeft_iff (j k : ℕ) :
    Nonempty ((mulLeft j).LaxTrans (mulLeft k)) ↔ k ≤ j := by
  refine ⟨fun ⟨σ⟩ => ?_, fun h => ⟨ofLE h⟩⟩
  let s : ℕ := σ.app ()
  have h : s + k * 1 ≤ j * 1 + s := @leOfHom ℕ _ _ _ (σ.naturality (a := ()) (b := ()) (1 : ℕ))
  omega

/-- There is a lax transformation from the doubling `mulLeft 2` to the identity `mulLeft 1`. -/
theorem nonempty_laxTrans_two_one : Nonempty ((mulLeft 2).LaxTrans (mulLeft 1)) :=
  (nonempty_laxTrans_mulLeft_iff 2 1).2 (by decide)

/-- There is no lax transformation from the identity `mulLeft 1` to the doubling `mulLeft 2`,
the direction of the 2-morphisms being fixed. -/
theorem isEmpty_laxTrans_one_two : IsEmpty ((mulLeft 1).LaxTrans (mulLeft 2)) :=
  not_nonempty_iff.1 fun h => absurd ((nonempty_laxTrans_mulLeft_iff 1 2).1 h) (by decide)

/-- The lax transformation from the doubling `mulLeft 2` to the identity `mulLeft 1` with
component `0`. -/
def fromDouble : (mulLeft 2).LaxTrans (mulLeft 1) :=
  ofLE (by decide)

/-- The 2-morphisms of a lax transformation between pseudofunctors need not be invertible: the
2-morphism of `fromDouble` at the 1-morphism `1` is the strict inequality
`0 + 1 * 1 < 2 * 1 + 0`. -/
theorem not_isIso_fromDouble_naturality :
    ¬IsIso (fromDouble.naturality (a := ()) (b := ()) (1 : ℕ)) := fun h =>
  absurd (@leOfHom ℕ _ (2 * 1 + 0) (0 + 1 * 1)
    (@inv _ _ _ _ (fromDouble.naturality (a := ()) (b := ()) (1 : ℕ)) h)) (by decide)

/-- `fromDouble` does not come from any strong transformation. -/
theorem not_exists_strongTrans_fromDouble :
    ¬∃ θ : StrongTrans (mulLeft 2) (mulLeft 1), ofStrongTrans θ = fromDouble :=
  fun h => not_isIso_fromDouble_naturality ((exists_strongTrans_iff _).1 h () () (1 : ℕ))

end CategoryTheory.Pseudofunctor.LaxTrans
