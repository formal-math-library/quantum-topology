/-
Images of squares read through a 1-morphism of the base.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.RepinnedSquares
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Restrictions

/-!
# Images of squares read through a 1-morphism of the base

Let two composable arrows under an object be two others read through a 1-morphism `H` of the base,
up to isomorphisms, and let a pseudofunctor carry the others, up to strong arrows, to two lax
triangles. Then it carries the first two, up to strong arrows, to these triangles read through the
image of `H`.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_imageSquares`: **the squares of the images.**
-/

open CategoryTheory
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u'} [Bicategory.{w', v'} D]

/-- A triangle read through a 1-morphism of the base. -/
theorem precomp_map_homMk {o' o : B} (H : o' ⟶ o) {X Y : BicatCoslice o} (g : X.obj ⟶ Y.obj)
    (a : X.hom ≫ g ⟶ Y.hom) :
    (precomp H).map (homMk g a) =
      homMk (X := (precomp H).obj X) (Y := (precomp H).obj Y) g ((α_ H X.hom g).hom ≫ H ◁ a) :=
  rfl

/-- Strong arrows read through a 1-morphism of the base are strong. -/
theorem IsStrong.precomp {o' o : B} (H : o' ⟶ o) {X Y : BicatCoslice o} {r : X ⟶ Y}
    (hr : IsStrong r) : IsStrong ((BicatCoslice.precomp H).map r) := by
  obtain ⟨g, a, rfl, hg, _⟩ := hr
  exact ⟨_, _, precomp_map_homMk H g a, hg,
    inferInstanceAs (IsIso ((α_ H X.hom g).hom ≫ H ◁ a))⟩

/-- A composite of two triangles read through a 1-morphism of the base. -/
theorem precomp_paste {o' o p q : B} (H : o' ⟶ o) {G : o ⟶ p} {G₁ : o ⟶ q} {c : p ⟶ q}
    {d : q ⟶ p} (β : G ≫ c ⟶ G₁) (ε : G₁ ≫ d ⟶ G) (K : c ≫ d ⟶ 𝟙 p)
    (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ d ≫ ε) :
    (H ≫ G) ◁ K ≫ (ρ_ (H ≫ G)).hom =
      (α_ _ _ _).inv ≫ ((α_ H G c).hom ≫ H ◁ β) ▷ d ≫ (α_ H G₁ d).hom ≫ H ◁ ε := by
  have h := congrArg (H ◁ ·) hK
  simp only [Bicategory.whiskerLeft_comp] at h
  rw [← cancel_epi (α_ H G (c ≫ d)).inv]
  simp only [← Category.assoc]
  simp [← h, Bicategory.whiskerLeft_rightUnitor]

/-- A factorisation of two triangles read through a 1-morphism of the base. -/
theorem precomp_factor {o' o p q : B} (H : o' ⟶ o) {G : o ⟶ p} {G₁ : o ⟶ q} {c X : p ⟶ q}
    {d : q ⟶ p} {β : G ≫ c ⟶ G₁} {ε : G₁ ≫ d ⟶ G} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X}
    {δ₀ : X ≫ d ⟶ 𝟙 p} (hβ : G ◁ β₀ ≫ γ.hom = β)
    (hδ : G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ d ≫ ε) :
    ∃ γ' : (H ≫ G) ≫ X ≅ H ≫ G₁,
      (H ≫ G) ◁ β₀ ≫ γ'.hom = (α_ H G c).hom ≫ H ◁ β ∧
      (H ≫ G) ◁ δ₀ ≫ (ρ_ (H ≫ G)).hom =
        (α_ _ _ _).inv ≫ γ'.hom ▷ d ≫ (α_ H G₁ d).hom ≫ H ◁ ε :=
  ⟨α_ H G X ≪≫ Bicategory.whiskerLeftIso H γ, by simp [← hβ],
    precomp_paste H γ.hom ε δ₀ hδ⟩

variable (Φ : B ⥤ᵖ D) {o' o : B}

/-- The image of an object read through `H` is its image read through the image of `H`. -/
def mapPrecompIso (H : o' ⟶ o) (Z : BicatCoslice o) :
    (map Φ rfl).obj ((precomp H).obj Z) ≅ (precomp (Φ.map H)).obj ((map Φ rfl).obj Z) :=
  adjustIso (Φ.mapComp H Z.hom)

/-- These isomorphisms are natural. -/
theorem mapPrecompIso_naturality (H : o' ⟶ o) {X Y : BicatCoslice o} (r : X ⟶ Y) :
    (map Φ rfl).map ((precomp H).map r) ≫ (mapPrecompIso Φ H Y).hom =
      (mapPrecompIso Φ H X).hom ≫ (precomp (Φ.map H)).map ((map Φ rfl).map r) := by
  obtain ⟨g, a, rfl⟩ := exists_homMk r
  refine (homMk_comp_adjustHom (X := (map Φ rfl).obj ((precomp H).obj X)) (Φ.map g)
    ((Φ.mapComp (H ≫ X.hom) g).inv ≫ Φ.map₂ ((α_ H X.hom g).hom ≫ H ◁ a)) _).trans ?_
  refine Eq.trans ?_ (adjustHom_comp_homMk (f := Φ.map (H ≫ X.hom))
    (Y := (precomp (Φ.map H)).obj ((map Φ rfl).obj Y)) (Φ.map g)
    ((α_ (Φ.map H) (Φ.map X.hom) (Φ.map g)).hom ≫
      Φ.map H ◁ ((Φ.mapComp X.hom g).inv ≫ Φ.map₂ a)) _).symm
  refine congrArg (homMk (X := (map Φ rfl).obj ((precomp H).obj X))
    (Y := (precomp (Φ.map H)).obj ((map Φ rfl).obj Y)) (Φ.map g)) ?_
  change ((Φ.mapComp (H ≫ X.hom) g).inv ≫ Φ.map₂ ((α_ H X.hom g).hom ≫ H ◁ a)) ≫
      (Φ.mapComp H Y.hom).hom =
    (Φ.mapComp H X.hom).hom ▷ Φ.map g ≫ (α_ (Φ.map H) (Φ.map X.hom) (Φ.map g)).hom ≫
      Φ.map H ◁ ((Φ.mapComp X.hom g).inv ≫ Φ.map₂ a)
  simp only [PrelaxFunctor.map₂_comp, Φ.map₂_associator, Φ.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Bicategory.whiskerLeft_comp]

/-- **The squares of the images.** -/
theorem exists_imageSquares (H : o' ⟶ o) {X₀ X₁ X₂ : BicatCoslice o'} {Y₀ Y₁ Y₂ : BicatCoslice o}
    (k₀ : X₀ ≅ (precomp H).obj Y₀) (k₁ : X₁ ≅ (precomp H).obj Y₁) (k₂ : X₂ ≅ (precomp H).obj Y₂)
    {r : X₀ ⟶ X₁} {r' : X₁ ⟶ X₂} {s : Y₀ ⟶ Y₁} {s' : Y₁ ⟶ Y₂}
    (h : r ≫ k₁.hom = k₀.hom ≫ (precomp H).map s)
    (h' : r' ≫ k₂.hom = k₁.hom ≫ (precomp H).map s') {p q p' : D} {G : Φ.obj o ⟶ p}
    {G₁ : Φ.obj o ⟶ q} {G₂ : Φ.obj o ⟶ p'} {c : p ⟶ q} {d : q ⟶ p'} {β : G ≫ c ⟶ G₁}
    {ε : G₁ ≫ d ⟶ G₂} {l₀ : (map Φ rfl).obj Y₀ ⟶ ⟨p, G⟩} (hl₀ : IsStrong l₀)
    {l₁ : (map Φ rfl).obj Y₁ ⟶ ⟨q, G₁⟩} (hl₁ : IsStrong l₁)
    {l₂ : (map Φ rfl).obj Y₂ ⟶ ⟨p', G₂⟩} (hl₂ : IsStrong l₂)
    (hs : (map Φ rfl).map s ≫ l₁ = l₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨q, G₁⟩) c β)
    (hs' : (map Φ rfl).map s' ≫ l₂ = l₁ ≫ homMk (X := ⟨q, G₁⟩) (Y := ⟨p', G₂⟩) d ε) :
    ∃ (m₀ : (map Φ rfl).obj X₀ ⟶ ⟨p, Φ.map H ≫ G⟩) (m₁ : (map Φ rfl).obj X₁ ⟶ ⟨q, Φ.map H ≫ G₁⟩)
      (m₂ : (map Φ rfl).obj X₂ ⟶ ⟨p', Φ.map H ≫ G₂⟩),
      IsStrong m₀ ∧ IsStrong m₁ ∧ IsStrong m₂ ∧
      (map Φ rfl).map r ≫ m₁ = m₀ ≫ homMk (X := ⟨p, Φ.map H ≫ G⟩) (Y := ⟨q, Φ.map H ≫ G₁⟩) c
        ((α_ (Φ.map H) G c).hom ≫ Φ.map H ◁ β) ∧
      (map Φ rfl).map r' ≫ m₂ = m₁ ≫ homMk (X := ⟨q, Φ.map H ≫ G₁⟩) (Y := ⟨p', Φ.map H ≫ G₂⟩) d
        ((α_ (Φ.map H) G₁ d).hom ≫ Φ.map H ◁ ε) := by
  let e := fun {X : BicatCoslice o'} {Y : BicatCoslice o} (k : X ≅ (precomp H).obj Y) ↦
    (map Φ rfl).mapIso k ≪≫ mapPrecompIso Φ H Y
  have key : ∀ {X X' : BicatCoslice o'} {Y Y' : BicatCoslice o} (k : X ≅ (precomp H).obj Y)
      (k' : X' ≅ (precomp H).obj Y') {r : X ⟶ X'} {s : Y ⟶ Y'},
      r ≫ k'.hom = k.hom ≫ (precomp H).map s →
      (map Φ rfl).map r ≫ (e k').hom = (e k).hom ≫ (precomp (Φ.map H)).map ((map Φ rfl).map s) := by
    intro X X' Y Y' k k' r s hk
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, hk, Functor.map_comp_assoc, mapPrecompIso_naturality]
  refine ⟨(e k₀).hom ≫ (precomp (Φ.map H)).map l₀, (e k₁).hom ≫ (precomp (Φ.map H)).map l₁,
    (e k₂).hom ≫ (precomp (Φ.map H)).map l₂, (isStrong_of_isIso _).comp (hl₀.precomp _),
    (isStrong_of_isIso _).comp (hl₁.precomp _), (isStrong_of_isIso _).comp (hl₂.precomp _),
    ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (precomp (Φ.map H)).map l₁)
      (key k₀ k₁ h)).trans ((Category.assoc _ _ _).trans ?_))
    refine Eq.trans (congrArg ((e k₀).hom ≫ ·) (((precomp (Φ.map H)).map_comp _ _).symm.trans
      ((congrArg (precomp (Φ.map H)).map hs).trans ((precomp (Φ.map H)).map_comp _ _)))) ?_
    exact (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (precomp (Φ.map H)).map l₂)
      (key k₁ k₂ h')).trans ((Category.assoc _ _ _).trans ?_))
    refine Eq.trans (congrArg ((e k₁).hom ≫ ·) (((precomp (Φ.map H)).map_comp _ _).symm.trans
      ((congrArg (precomp (Φ.map H)).map hs').trans ((precomp (Φ.map H)).map_comp _ _)))) ?_
    exact (Category.assoc _ _ _).symm

end FusionFieldTheory.BicatCoslice
