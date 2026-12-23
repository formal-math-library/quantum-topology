/-
The universal property of the idempotent completion of a 2-category.
-/
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.Lemmas.FoamCategories.PresentedFunctor.IdempotentLift
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# The universal property of the idempotent completion of a 2-category

Khovanov and Lauda characterise the idempotent completion of a 2-category by its universal
property: a 2-functor to a 2-category in which idempotent 2-morphisms split extends to the
completion, uniquely. This is proved here for `gradedIdempotentCompletion`, for every bicategory.

* `Checks.LocalIdempotentCompletion.restrictLift`: the extension of a pseudofunctor restricts to it.
* `Checks.LocalIdempotentCompletion.existsUnique_restrict_eq`: a strong transformation between the
  restrictions of two pseudofunctors on the completion extends in exactly one way.
* `Checks.LocalIdempotentCompletion.existsUnique_modification`: so does a modification.
* `Checks.LocalIdempotentCompletion.exists_extension`: the universal property.
-/

set_option backward.isDefEq.respectTransparency false

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Checks.LocalIdempotentCompletion

open CategoryTheory Bicategory Bicategory.LocalIdempotentCompletion Idempotents FoamCat
open scoped Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Whiskering two squares of a bicategory along one another: the 2-morphisms on the outer sides
may be applied before or after. -/
theorem whisker_interchange {a b c a' b' c' : D} {p p' : a ⟶ b} {q q' : b ⟶ c} {r' r : a' ⟶ b'}
    {s' s : b' ⟶ c'} {A : a ⟶ a'} {B : b ⟶ b'} {C : c ⟶ c'} (x : p ⟶ p') (y : q ⟶ q')
    (m : p' ≫ B ⟶ A ≫ r') (n : q' ≫ C ⟶ B ≫ s') (z : r' ⟶ r) (w : s' ⟶ s) :
    (x ▷ q ≫ p' ◁ y) ▷ C ≫ (α_ _ _ _).hom ≫ p' ◁ n ≫ (α_ _ _ _).inv ≫ m ▷ s' ≫
        (α_ _ _ _).hom ≫ A ◁ (z ▷ s' ≫ r ◁ w) =
      (α_ _ _ _).hom ≫ p ◁ (y ▷ C ≫ n ≫ B ◁ w) ≫ (α_ _ _ _).inv ≫
        (x ▷ B ≫ m ≫ A ◁ z) ▷ s ≫ (α_ _ _ _).hom := by
  have h := whisker_exchange (x ▷ B ≫ m ≫ A ◁ z) w
  calc _ = (α_ _ _ _).hom ≫ p ◁ (y ▷ C) ≫ (x ▷ (q' ≫ C) ≫ p' ◁ n) ≫ (α_ _ _ _).inv ≫
        m ▷ s' ≫ (α_ _ _ _).hom ≫ A ◁ (z ▷ s' ≫ r ◁ w) := by
          rw [← whisker_exchange]; simp
    _ = (α_ _ _ _).hom ≫ p ◁ (y ▷ C ≫ n) ≫ (α_ _ _ _).inv ≫
          ((x ▷ B ≫ m ≫ A ◁ z) ▷ s' ≫ (A ≫ r) ◁ w) ≫ (α_ _ _ _).hom := by
          rw [← whisker_exchange]; simp
    _ = _ := by
          rw [← h]; simp

/-- Two strong transformations are equal when their components and their constraints are. -/
theorem strongTrans_ext {F F' : Pseudofunctor B D} {θ θ' : Pseudofunctor.StrongTrans F F'}
    (h : θ.app = θ'.app) (h' : ∀ {a b : B} (f : a ⟶ b), (θ.naturality f).hom =
      F.map f ◁ eqToHom (congrFun h b) ≫ (θ'.naturality f).hom ≫
        eqToHom (congrFun h a).symm ▷ F'.map f) : θ = θ' := by
  obtain ⟨app, naturality, _, _, _⟩ := θ
  obtain ⟨app', naturality', _, _, _⟩ := θ'
  obtain rfl : app = app' := h
  congr
  ext a b f
  simpa using h' f

section Uniqueness

variable {G G' : Pseudofunctor (LocalIdempotentCompletion B) D}

/-- The restriction of a strong transformation between pseudofunctors on the idempotent completion
to the given bicategory. -/
def restrict (θ : G ⟶ G') : (inclusion B).comp G ⟶ (inclusion B).comp G' where
  app a := θ.app ((inclusion B).obj a)
  naturality f := θ.naturality ((inclusion B).map f)
  naturality_naturality η := θ.naturality_naturality ((inclusion B).map₂ η)
  naturality_id a := by
    have h := θ.naturality_id ((inclusion B).obj a)
    have h' := θ.naturality_naturality ((inclusion B).mapId a).hom
    simp only [Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    erw [← reassoc_of% h', h]
  naturality_comp f g := by
    have h := θ.naturality_comp ((inclusion B).map f) ((inclusion B).map g)
    have h' := θ.naturality_naturality ((inclusion B).mapComp f g).hom
    simp only [Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    erw [← reassoc_of% h', h]
    rfl

/-- The inclusion of a 1-morphism of the idempotent completion in the underlying 1-morphism. -/
def incl {a b : LocalIdempotentCompletion B} (P : a ⟶ b) : P ⟶ (inclusion B).map P.X :=
  Karoubi.decompId_i P

/-- The projection of the underlying 1-morphism to a 1-morphism of the idempotent completion. -/
def proj {a b : LocalIdempotentCompletion B} (P : a ⟶ b) : (inclusion B).map P.X ⟶ P :=
  Karoubi.decompId_p P

/-- A 1-morphism of the idempotent completion is a retract of the underlying 1-morphism. -/
@[reassoc (attr := simp)]
theorem incl_proj {a b : LocalIdempotentCompletion B} (P : a ⟶ b) : incl P ≫ proj P = 𝟙 P :=
  (Karoubi.decompId P).symm

/-- The inclusions are natural. -/
theorem incl_naturality {a b : LocalIdempotentCompletion B} {P Q : a ⟶ b} (φ : P ⟶ Q) :
    φ ≫ incl Q = incl P ≫ (inclusion B).map₂ φ.f :=
  Karoubi.Hom.ext (by
    change φ.f ≫ Q.p = P.p ≫ φ.f
    rw [Karoubi.comp_p, Karoubi.p_comp])

/-- The projections are natural. -/
theorem proj_naturality {a b : LocalIdempotentCompletion B} {P Q : a ⟶ b} (φ : P ⟶ Q) :
    proj P ≫ φ = (inclusion B).map₂ φ.f ≫ proj Q :=
  Karoubi.Hom.ext (by
    change P.p ≫ φ.f = φ.f ≫ Q.p
    rw [Karoubi.comp_p, Karoubi.p_comp])

/-- The projection followed by the inclusion is the idempotent. -/
theorem proj_incl {a b : LocalIdempotentCompletion B} (P : a ⟶ b) :
    proj P ≫ incl P = (inclusion B).map₂ P.p :=
  Karoubi.Hom.ext P.idem

/-- The idempotent fixes the inclusion. -/
theorem incl_map₂ {a b : LocalIdempotentCompletion B} (P : a ⟶ b) :
    incl P ≫ (inclusion B).map₂ P.p = incl P :=
  Karoubi.Hom.ext P.idem

/-- The inclusion of a composite is the composite of the inclusions. -/
theorem incl_comp {a b c : LocalIdempotentCompletion B} (P : a ⟶ b) (Q : b ⟶ c) :
    incl (P ≫ Q) ≫ ((inclusion B).mapComp P.X Q.X).hom =
      incl P ▷ Q ≫ (inclusion B).map P.X ◁ incl Q :=
  Karoubi.Hom.ext (by
    change hcomp₂ P.p Q.p ≫ 𝟙 (P.X ≫ Q.X) = hcomp₂ P.p Q.p ≫ hcomp₂ (𝟙 P.X) Q.p
    simp [hcomp₂_comp_hcomp₂])

/-- The projection to a composite is the composite of the projections. -/
theorem proj_comp {a b c : LocalIdempotentCompletion B} (P : a ⟶ b) (Q : b ⟶ c) :
    proj (P ≫ Q) = ((inclusion B).mapComp P.X Q.X).hom ≫
      proj P ▷ (inclusion B).map Q.X ≫ P ◁ proj Q :=
  Karoubi.Hom.ext (by
    change hcomp₂ P.p Q.p = 𝟙 (P.X ≫ Q.X) ≫ hcomp₂ P.p (𝟙 Q.X) ≫ hcomp₂ P.p Q.p
    simp [hcomp₂_comp_hcomp₂, P.idem])

variable (η : (inclusion B).comp G ⟶ (inclusion B).comp G')

/-- The constraint of the extended transformation at a 1-morphism of the idempotent completion. -/
def extendNaturality {a b : LocalIdempotentCompletion B} (P : a ⟶ b) :
    G.map P ≫ η.app b.as ≅ η.app a.as ≫ G'.map P where
  hom := G.map₂ (incl P) ▷ η.app b.as ≫ (η.naturality P.X).hom ≫ η.app a.as ◁ G'.map₂ (proj P)
  inv := η.app a.as ◁ G'.map₂ (incl P) ≫ (η.naturality P.X).inv ≫ G.map₂ (proj P) ▷ η.app b.as
  hom_inv_id := by
    have h : G.map₂ ((inclusion B).map₂ P.p) ▷ η.app b.as ≫ (η.naturality P.X).hom =
      (η.naturality P.X).hom ≫ η.app a.as ◁ G'.map₂ ((inclusion B).map₂ P.p) :=
      η.naturality_naturality P.p
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, proj_incl]
    rw [← reassoc_of% h, Iso.hom_inv_id_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, reassoc_of% incl_map₂ P, incl_proj]
    simp
  inv_hom_id := by
    have h : G.map₂ ((inclusion B).map₂ P.p) ▷ η.app b.as ≫ (η.naturality P.X).hom =
      (η.naturality P.X).hom ≫ η.app a.as ◁ G'.map₂ ((inclusion B).map₂ P.p) :=
      η.naturality_naturality P.p
    simp only [Category.assoc, ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, proj_incl]
    rw [reassoc_of% h, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, reassoc_of% incl_map₂ P, incl_proj]
    simp

/-- The extension of a strong transformation to the idempotent completion. -/
def extend : G ⟶ G' where
  app a := η.app a.as
  naturality P := extendNaturality η P
  naturality_naturality {a b P Q} φ := by
    have h : G.map₂ ((inclusion B).map₂ φ.f) ▷ η.app b.as ≫ (η.naturality Q.X).hom =
      (η.naturality P.X).hom ≫ η.app a.as ◁ G'.map₂ ((inclusion B).map₂ φ.f) :=
      η.naturality_naturality φ.f
    simp only [extendNaturality, Category.assoc]
    rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp, incl_naturality,
      PrelaxFunctor.map₂_comp, comp_whiskerRight_assoc, reassoc_of% h, ← whiskerLeft_comp,
      ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, proj_naturality]
  naturality_id a := by
    have h : (η.naturality (𝟙 a.as)).hom ≫
        η.app a.as ◁ (G'.map₂ (proj (𝟙 a)) ≫ (G'.mapId a).hom) =
      (G.map₂ (proj (𝟙 a)) ≫ (G.mapId a).hom) ▷ η.app a.as ≫ (λ_ (η.app a.as)).hom ≫
        (ρ_ (η.app a.as)).inv := η.naturality_id a.as
    simp only [extendNaturality, Category.assoc]
    rw [← whiskerLeft_comp]
    erw [h]
    rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp_assoc, incl_proj]
    simp
  naturality_comp {a b c} P Q := by
    have h : (η.naturality (P.X ≫ Q.X)).hom ≫
        η.app a.as ◁ (G'.map₂ ((inclusion B).mapComp P.X Q.X).hom ≫
          (G'.mapComp ((inclusion B).map P.X) ((inclusion B).map Q.X)).hom) =
      (G.map₂ ((inclusion B).mapComp P.X Q.X).hom ≫
          (G.mapComp ((inclusion B).map P.X) ((inclusion B).map Q.X)).hom) ▷ η.app c.as ≫
        (α_ _ _ _).hom ≫ G.map ((inclusion B).map P.X) ◁ (η.naturality Q.X).hom ≫
        (α_ _ _ _).inv ≫ (η.naturality P.X).hom ▷ G'.map ((inclusion B).map Q.X) ≫
        (α_ _ _ _).hom := η.naturality_comp P.X Q.X
    have hG' : G'.map₂ (proj (P ≫ Q)) ≫ (G'.mapComp P Q).hom =
        (G'.map₂ ((inclusion B).mapComp P.X Q.X).hom ≫
          (G'.mapComp ((inclusion B).map P.X) ((inclusion B).map Q.X)).hom) ≫
          G'.map₂ (proj P) ▷ G'.map ((inclusion B).map Q.X) ≫ G'.map P ◁ G'.map₂ (proj Q) := by
      rw [proj_comp]
      simp
    have hG : G.map₂ (incl (P ≫ Q)) ≫ G.map₂ ((inclusion B).mapComp P.X Q.X).hom ≫
          (G.mapComp ((inclusion B).map P.X) ((inclusion B).map Q.X)).hom =
        (G.mapComp P Q).hom ≫ G.map₂ (incl P) ▷ G.map Q ≫
          G.map ((inclusion B).map P.X) ◁ G.map₂ (incl Q) := by
      rw [← PrelaxFunctor.map₂_comp_assoc, incl_comp]
      simp
    simp only [extendNaturality, Category.assoc]
    rw [← whiskerLeft_comp, hG', whiskerLeft_comp]
    erw [reassoc_of% h]
    rw [← comp_whiskerRight_assoc, hG, comp_whiskerRight_assoc]
    exact congrArg ((G.mapComp P Q).hom ▷ η.app c.as ≫ ·)
      (whisker_interchange (G.map₂ (incl P)) (G.map₂ (incl Q)) (η.naturality P.X).hom
        (η.naturality Q.X).hom (G'.map₂ (proj P)) (G'.map₂ (proj Q)))

/-- The constraint of a strong transformation at a 1-morphism of the idempotent completion comes
from that at the underlying 1-morphism. -/
theorem naturality_eq (θ : G ⟶ G') {a b : LocalIdempotentCompletion B} (P : a ⟶ b) :
    (θ.naturality P).hom = G.map₂ (incl P) ▷ θ.app b ≫
      (θ.naturality ((inclusion B).map P.X)).hom ≫ θ.app a ◁ G'.map₂ (proj P) := by
  have h := θ.naturality_naturality (incl P)
  rw [reassoc_of% h, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, incl_proj]
  simp

/-- Every strong transformation between the restrictions of two pseudofunctors on the idempotent
completion extends to the completion in exactly one way. -/
theorem existsUnique_restrict_eq : ∃! θ : G ⟶ G', restrict θ = η := by
  refine ⟨extend η, strongTrans_ext rfl fun {a b} f => ?_, ?_⟩
  · change G.map₂ (𝟙 ((inclusion B).map f)) ▷ η.app b ≫ (η.naturality f).hom ≫
      η.app a ◁ G'.map₂ (𝟙 ((inclusion B).map f)) = _
    simp only [PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp, eqToHom_refl]
    simp
    exact (congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans (Category.comp_id _)
  · rintro θ rfl
    refine strongTrans_ext rfl fun {a b} P => ?_
    rw [naturality_eq]
    simp
    rfl

/-- Every modification between the restrictions of two strong transformations extends to the
idempotent completion in exactly one way. -/
theorem existsUnique_modification {θ θ' : G ⟶ G'}
    (Γ : Pseudofunctor.StrongTrans.Modification (restrict θ) (restrict θ')) :
    ∃! Δ : Pseudofunctor.StrongTrans.Modification θ θ',
      ∀ a, Δ.app ((inclusion B).obj a) = Γ.app a := by
  refine ⟨⟨fun a => Γ.app a.as, fun {a b} P => ?_⟩, fun _ => rfl, fun Δ h =>
    Pseudofunctor.StrongTrans.Modification.ext (funext fun a => h a.as)⟩
  let x : θ.app a ⟶ θ'.app a := Γ.app a.as
  let y : θ.app b ⟶ θ'.app b := Γ.app b.as
  have h : G.map ((inclusion B).map P.X) ◁ y ≫ (θ'.naturality ((inclusion B).map P.X)).hom =
    (θ.naturality ((inclusion B).map P.X)).hom ≫ x ▷ G'.map ((inclusion B).map P.X) :=
    Γ.naturality P.X
  change G.map P ◁ y ≫ (θ'.naturality P).hom = (θ.naturality P).hom ≫ x ▷ G'.map P
  rw [naturality_eq θ, naturality_eq θ', whisker_exchange_assoc, reassoc_of% h,
    ← whisker_exchange]
  simp only [Category.assoc]

end Uniqueness

section Existence

variable (F : Pseudofunctor B D)

/-- An image of the identity of a 1-morphism is isomorphic to the image of the 1-morphism. -/
@[simps]
def inclIso {a b : B} {f : a ⟶ b} (S : IdempotentImage F (𝟙 f)) : S.obj ≅ F.map f where
  hom := S.incl
  inv := S.proj
  hom_inv_id := S.incl_proj
  inv_hom_id := S.proj_incl.trans (F.map₂_id f)

/-- Under the inclusions the map between two images of identities is the image of the 2-morphism. -/
theorem mapHom_incl {a b : B} {f g : a ⟶ b} (S : IdempotentImage F (𝟙 f))
    (T : IdempotentImage F (𝟙 g)) (φ : f ⟶ g) : S.mapHom T φ ≫ T.incl = S.incl ≫ F.map₂ φ := by
  simp [IdempotentImage.mapHom, T.proj_incl]

/-- Compatibility with composition of a transformation with identity components. -/
theorem icon_comp {a b c : D} {p p' : a ⟶ b} {q q' : b ⟶ c} {r r' : a ⟶ c}
    (x : p ⟶ p') (y : q ⟶ q') (w : r ⟶ r') (u : r ⟶ p ≫ q) (v : r' ⟶ p' ≫ q')
    (h : w ≫ v = u ≫ p ◁ y ≫ x ▷ q') :
    ((ρ_ r).hom ≫ w ≫ (λ_ r').inv) ≫ 𝟙 a ◁ v =
      u ▷ 𝟙 c ≫ (α_ p q (𝟙 c)).hom ≫ p ◁ ((ρ_ q).hom ≫ y ≫ (λ_ q').inv) ≫
        (α_ p (𝟙 b) q').inv ≫ ((ρ_ p).hom ≫ x ≫ (λ_ p').inv) ▷ q' ≫ (α_ (𝟙 a) p' q').hom := by
  simp [reassoc_of% h]

/-- The inclusion of the image of a composition is compatible with the inclusions of the images of
the two factors. -/
theorem mapHom_compIso {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (S : IdempotentImage F (𝟙 f))
    (T : IdempotentImage F (𝟙 g)) (U : IdempotentImage F (hcomp₂ (𝟙 f) (𝟙 g)))
    (R : IdempotentImage F (𝟙 (f ≫ g))) :
    R.incl ≫ (F.mapComp f g).hom = (R.mapHom U (𝟙 (f ≫ g)) ≫ (S.compIso T U).hom) ≫
      S.obj ◁ T.incl ≫ S.incl ▷ F.map g := by
  have h : hcomp₂ S.proj T.proj ≫ S.obj ◁ T.incl ≫ S.incl ▷ F.map g = 𝟙 _ := by
    rw [whisker_exchange]
    exact (hcomp₂_comp_hcomp₂ ..).trans (by simp [S.proj_incl, T.proj_incl])
  have hU : U.proj ≫ U.incl = 𝟙 _ := U.proj_incl.trans (by simp)
  simp [IdempotentImage.mapHom, IdempotentImage.compIso, reassoc_of% hU, h]

variable [∀ a b : D, IsIdempotentComplete (a ⟶ b)]

/-- The image under the extension of a 1-morphism of the given bicategory. -/
noncomputable def image {a b : B} (f : a ⟶ b) : IdempotentImage F (𝟙 f) :=
  IdempotentImage.ofKaroubi F ((inclusion B).map f)

/-- The extension of a pseudofunctor to the idempotent completion restricts to it. -/
noncomputable def restrictLift :
    Pseudofunctor.StrongTrans ((inclusion B).comp (idempotentLift F)) F where
  app a := 𝟙 (F.obj a)
  naturality {a b} f := ρ_ (image F f).obj ≪≫ inclIso F (image F f) ≪≫ (λ_ (F.map f)).symm
  naturality_naturality {a b f g} φ := by
    change (image F f).mapHom (image F g) φ ▷ 𝟙 (F.obj b) ≫ _ = _
    have h := mapHom_incl F (image F f) (image F g) φ
    simp [reassoc_of% h, ← leftUnitor_inv_naturality]
  naturality_id a := by
    change _ = ((image F (𝟙 a)).mapHom (image F (𝟙 a)) (𝟙 (𝟙 a)) ≫
      (image F (𝟙 a)).unitIso.hom) ▷ 𝟙 (F.obj a) ≫ (λ_ (𝟙 (F.obj a))).hom ≫ _
    rw [unitors_equal]
    simp [IdempotentImage.mapHom, IdempotentImage.unitIso, ← leftUnitor_inv_naturality,
      unitors_inv_equal]
  naturality_comp f g := icon_comp _ _ _ _ _ (mapHom_compIso F (image F f) (image F g)
    (IdempotentImage.ofKaroubi F ((inclusion B).map f ≫ (inclusion B).map g)) (image F (f ≫ g)))

/-- The universal property of the idempotent completion: a pseudofunctor to a bicategory in which
idempotent 2-morphisms split extends to the idempotent completion; and two extensions are
equivalent, because a strong transformation between their restrictions extends in one way. -/
theorem exists_extension : ∃ (G : Pseudofunctor (LocalIdempotentCompletion B) D)
    (θ : (inclusion B).comp G ⟶ F), ∀ a, ∃ e : G.obj ((inclusion B).obj a) ≌ F.obj a,
      e.hom = θ.app a :=
  ⟨idempotentLift F, restrictLift F, fun a => ⟨Equivalence.id (F.obj a), rfl⟩⟩

end Existence

end Checks.LocalIdempotentCompletion
