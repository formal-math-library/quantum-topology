import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelTwoRestrict
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TwoHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitEquivalence

/-!
# Products of morphisms of collages as morphisms of level diagrams on two points

A product of morphisms of collages is a morphism of the level diagrams on two points of the
products, and compatible icons are an icon of it. On each of the colours it is the morphism of
the collages of that colour, and it restricts strictly along maps of points.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe wk

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q]
  {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C} {Ψ : CollageProduct A' B' C'}
  {F : CollageHom A A'} {G : CollageHom B B'} {H : CollageHom C C'}
  (e : CollageProductHom Φ Ψ F G H)

open UnitVect LevelData

/-- Restriction of a product of morphisms along a map of points. -/
def CollageProductHom.restrict (f : Q →o P) :
    CollageProductHom (Φ.restrict f) (Ψ.restrict f) (F.restrict f) (G.restrict f)
      (H.restrict f) where
  iso h X Y := e.iso (f.monotone h) X Y
  iso_naturality h := e.iso_naturality (f.monotone h)
  iso_comp h h' := e.iso_comp (f.monotone h) (f.monotone h')
  iso_unit i := e.iso_unit (f i)

namespace UnitVect

variable (F G H) in
/-- The morphism of a colour restricts to that of the restricted morphisms. -/
theorem twoHom_restrict (f : Q →o P) (c : Option TwoPart) :
    HEq ((twoHom F G H c).restrict f)
      (twoHom (F.restrict f) (G.restrict f) (H.restrict f) c) := by
  obtain _ | _ | _ | _ := c <;> rfl

/-- The comparisons of products restrict to those of the restricted product of morphisms. -/
theorem twoν_restrict (f : Q →o P) {t u w' : Option TwoPart} (p : TwoSplit t u w') {i j : Q}
    (h : i ≤ j) : HEq (twoν e p (f.monotone h)) (twoν (e.restrict f) p h) := by
  cases p with
  | left => obtain _ | _ | _ | _ := u <;> rfl
  | right p => cases p <;> rfl
  | pair => rfl
  | swap => rfl

/-- On one colour the comparisons of products are those of its morphism. -/
theorem twoν_colourAt (p : TwoPart) {t u w' : Option TwoPart} {b₁ b₂ b : Bool}
    (q : TwoSplit t u w') (q' : ColourSplit b₁ b₂ b) (ht : t = colourAt (some p) b₁)
    (hu : u = colourAt (some p) b₂) (hw : w' = colourAt (some p) b) {i j : P} (h : i ≤ j) :
    HEq (twoν e q h) (colourν (partHom F G H p) q' h) := by
  subst ht hu hw
  cases q' with
  | left =>
    obtain rfl : q = .left _ := Subsingleton.elim _ _
    cases b₂ <;> rfl
  | right =>
    obtain rfl : q = .right p := Subsingleton.elim _ _
    rfl

end UnitVect

namespace LevelHom

/-- A product of morphisms as a morphism of the diagrams on two points. -/
def ofProductHom : LevelHom (ofProduct Φ) (ofProduct Ψ) where
  hom S := twoHom F G H (twoColour S)
  ν s _ _ h X Y := twoν e (.ofSum s) h X Y
  oneIso hS _ _ h := twoOneIso F G H (twoColour_eq_none hS) h
  ν_naturality _ _ _ h _ _ f _ _ g := twoν_naturality e _ h f g
  ν_comp _ _ _ _ h h' := twoν_comp e _ h h'
  ν_unit _ i := twoν_unit e _ i
  oneIso_comp _ _ _ _ h h' := twoOneIso_comp _ h h'
  oneIso_unit _ i := twoOneIso_unit _ i
  ν_α _ _ _ _ _ _ h := twoν_α e _ _ _ _ h
  ν_σ _ _ _ _ h := twoν_σ e _ _ h
  ν_υ _ _ _ _ h := twoν_υ e _ _ h

section Icon

variable {F' : CollageHom A A'} {G' : CollageHom B B'} {H' : CollageHom C C'}
  {η : F ⟶ F'} {η' : G ⟶ G'} {ζ : H ⟶ H'} (e' : CollageProductHom Φ Ψ F' G' H')

/-- Compatible icons as an icon of the products of morphisms. -/
def ofProductIcon
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (e.iso h X Y).hom ≫ (ζ.app i j h).app (Φ.obj h X Y) =
        Ψ.map h ((η.app i j h).app X) ((η'.app i j h).app Y) ≫ (e'.iso h X Y).hom) :
    ofProductHom e ⟶ ofProductHom e' where
  app S := twoIcon η η' ζ (twoColour S)
  ν_comm s _ _ h X Y := twoIcon_ν e e' he (.ofSum s) h X Y
  oneIso_comm hS _ _ h := twoIcon_one (twoColour_eq_none hS) h

end Icon

/-- A product of morphisms restricts to that of the restricted morphisms. -/
theorem pullback_id_ofProductHom (f : Q →o P) :
    HEq ((ofProductHom e).pullback (ColourMap.id 2) f) (ofProductHom (e.restrict f)) :=
  heq_of_data (pullback_id_ofProduct Φ f) (pullback_id_ofProduct Ψ f)
    (fun S ↦ twoHom_restrict F G H f (twoColour S)) (fun _ _ _ h ↦ twoν_restrict e f _ h)
    fun {S} hS i j h ↦ by
      change HEq (twoOneIso F G H (twoColour_eq_none hS) (f.monotone h))
        (twoOneIso (F.restrict f) (G.restrict f) (H.restrict f) (twoColour_eq_none hS) h)
      generalize twoColour_eq_none hS = hc
      revert hc
      generalize twoColour S = c
      rintro rfl
      rfl

/-- A product of identities, compared by identities, is the identity. -/
theorem ofProductHom_eq_id {e : CollageProductHom Φ Φ (CollageHom.id A) (CollageHom.id B)
      (CollageHom.id C)}
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      e.iso h X Y = Iso.refl (Φ.obj h X Y)) :
    ofProductHom e = LevelHom.id (ofProduct Φ) := by
  refine eq_of_heq (heq_of_data rfl rfl (fun S ↦ ?_) (fun {T U W} s {i j} h ↦ ?_)
    fun {S} hS i j h ↦ ?_)
  · change HEq (twoHom (CollageHom.id A) (CollageHom.id B) (CollageHom.id C) (twoColour S))
      (CollageHom.id (twoCollage A B C (twoColour S)))
    generalize twoColour S = c
    obtain _ | _ | _ | _ := c <;> rfl
  · change HEq (twoν e (.ofSum s) h)
      fun (X : (twoCollage A B C (twoColour T)).Cell i j h)
        (Y : (twoCollage A B C (twoColour U)).Cell i j h) ↦
          Iso.refl ((twoProd Φ (.ofSum s)).obj h X Y)
    generalize TwoSplit.ofSum s = p
    revert p
    generalize twoColour T = t, twoColour U = u, twoColour W = w'
    intro p
    cases p with
    | left =>
      obtain _ | _ | _ | _ := u
      · exact colourν_id (B := trivialCollage k P) (.left false) h
      · exact colourν_id (B := A) (.left true) h
      · exact colourν_id (B := B) (.left true) h
      · exact colourν_id (B := C) (.left true) h
    | right p =>
      cases p
      · exact colourν_id (B := A) .right h
      · exact colourν_id (B := B) .right h
      · exact colourν_id (B := C) .right h
    | pair => exact heq_of_eq (funext fun X ↦ funext fun Y ↦ he h X Y)
    | swap => exact heq_of_eq (funext fun Y ↦ funext fun X ↦ he h X Y)
  · change HEq (twoOneIso (CollageHom.id A) (CollageHom.id B) (CollageHom.id C)
        (twoColour_eq_none hS) h) (Iso.refl ((twoOne A B C (twoColour_eq_none hS)).cell i j h))
    generalize twoColour_eq_none hS = hc
    revert hc
    generalize twoColour S = c
    rintro rfl
    rfl

/-- Products of equal morphisms between equal products are equal. -/
theorem heq_ofProductHom {A₁ B₁ C₁ A₁' B₁' C₁' : Collage k P} {Φ₁ : CollageProduct A₁ B₁ C₁}
    {Ψ₁ : CollageProduct A₁' B₁' C₁'} {F₁ : CollageHom A₁ A₁'} {G₁ : CollageHom B₁ B₁'}
    {H₁ : CollageHom C₁ C₁'} {e₁ : CollageProductHom Φ₁ Ψ₁ F₁ G₁ H₁} (hA : A = A₁) (hB : B = B₁)
    (hC : C = C₁) (hA' : A' = A₁') (hB' : B' = B₁') (hC' : C' = C₁') (hΦ : HEq Φ Φ₁)
    (hΨ : HEq Ψ Ψ₁) (hF : HEq F F₁) (hG : HEq G G₁) (hH : HEq H H₁)
    (hiso : ∀ {i j : P} (h : i ≤ j), HEq (e.iso h) (e₁.iso h)) :
    HEq (ofProductHom e) (ofProductHom e₁) := by
  subst hA hB hC hA' hB' hC'
  cases eq_of_heq hΦ
  cases eq_of_heq hΨ
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  obtain rfl : e = e₁ := by
    cases e
    cases e₁
    congr
    funext i j h
    exact eq_of_heq (hiso h)
  rfl

/-- A product of morphisms that are identities, compared by identities, is an identity. -/
theorem heq_ofProductHom_id {A₀ B₀ C₀ : Collage k P} {Φ₀ : CollageProduct A₀ B₀ C₀}
    (hA : A = A₀) (hB : B = B₀) (hC : C = C₀) (hA' : A' = A₀) (hB' : B' = B₀) (hC' : C' = C₀)
    (hΦ : HEq Φ Φ₀) (hΨ : HEq Ψ Φ₀) (hF : HEq F (CollageHom.id A₀))
    (hG : HEq G (CollageHom.id B₀)) (hH : HEq H (CollageHom.id C₀))
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      HEq (e.iso h X Y) (Iso.refl (Φ.obj h X Y))) :
    HEq (ofProductHom e) (LevelHom.id (ofProduct Φ₀)) := by
  subst hA hB hC hA' hB' hC'
  cases eq_of_heq hΦ
  cases eq_of_heq hΨ
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  exact heq_of_eq (ofProductHom_eq_id fun h X Y ↦ eq_of_heq (he h X Y))

/-- Icons between equal morphisms with equal components are equal. -/
theorem Icon.heq_of_app {m : ℕ} {L L' M M' : LevelData k m P} (hL : L = M) (hL' : L' = M')
    {F₁ G₁ : LevelHom L L'} {F₂ G₂ : LevelHom M M'} (hF : HEq F₁ F₂) (hG : HEq G₁ G₂)
    {η₁ : F₁ ⟶ G₁} {η₂ : F₂ ⟶ G₂} (hη : ∀ S, HEq (η₁.app S) (η₂.app S)) : HEq η₁ η₂ := by
  subst hL hL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (LevelHom.hom_ext fun S ↦ eq_of_heq (hη S))

section Colour

variable {k : Type wk} [Field k] {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
  {Ψ : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
  {H : CollageHom C C'} (e : CollageProductHom Φ Ψ F G H) (φ : ColourMap 1 2) (p : TwoPart)

/-- On one colour the diagram of a product is that of the collage of the colour. -/
theorem pullback_ofProduct (hc : twoColour (φ.toFun (fullColour 1)) = some p) :
    (ofProduct Φ).pullback φ OrderHom.id = ofCollage (partCollage A B C p) :=
  (hasCanonicalUnits_ofProduct Φ φ).trans
    (congrArg (fun c ↦ ofCollage (twoCollage A B C c)) hc)

/-- On one colour a product of morphisms is the morphism of that colour. -/
theorem pullback_ofProductHom (hc : twoColour (φ.toFun (fullColour 1)) = some p) :
    HEq ((ofProductHom e).pullback φ OrderHom.id) (ofCollageHom (partHom F G H p)) := by
  have hs : ∀ S : Fin 1 → Bool, twoColour (φ.toFun S) = colourAt (some p) (S 0) := fun S ↦ by
    rw [twoColour_toFun φ S, hc]
  refine heq_of_data (pullback_ofProduct φ p hc) (pullback_ofProduct φ p hc) (fun S ↦ ?_)
    (fun {T U W} s i j h ↦ twoν_colourAt e p _ (.ofSum (s 0)) (hs T) (hs U) (hs W) h)
    fun {S} hS i j h ↦ ?_
  · change HEq (twoHom F G H (twoColour (φ.toFun S))) (colourHom (partHom F G H p) (S 0))
    rw [hs S]
    cases S 0 <;> rfl
  · change HEq (twoOneIso F G H (twoColour_eq_none (φ.map_empty hS)) h)
      (colourOneIso (partHom F G H p) (hS 0) h)
    generalize twoColour_eq_none (φ.map_empty hS) = h₁, hS 0 = h₂
    revert h₁ h₂
    generalize twoColour (φ.toFun S) = a, S 0 = b
    rintro rfl rfl
    rfl

/-- On one colour a product of icons is the icon of that colour. -/
theorem pullback_ofProductIcon {F' : CollageHom A A'} {G' : CollageHom B B'}
    {H' : CollageHom C C'} {η : F ⟶ F'} {η' : G ⟶ G'} {ζ : H ⟶ H'}
    (e' : CollageProductHom Φ Ψ F' G' H')
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (e.iso h X Y).hom ≫ (ζ.app i j h).app (Φ.obj h X Y) =
        Ψ.map h ((η.app i j h).app X) ((η'.app i j h).app Y) ≫ (e'.iso h X Y).hom)
    (hc : twoColour (φ.toFun (fullColour 1)) = some p) :
    HEq ((LevelHom.pullbackFunctor φ OrderHom.id).map (ofProductIcon e e' he))
      (ofCollageHomFunctor.map (partIcon η η' ζ p)) := by
  refine Icon.heq_of_app (pullback_ofProduct φ p hc) (pullback_ofProduct φ p hc)
    (pullback_ofProductHom e φ p hc) (pullback_ofProductHom e' φ p hc) fun S ↦ ?_
  change HEq ((CollageHom.restrictFunctor OrderHom.id).map
      (twoIcon η η' ζ (twoColour (φ.toFun S)))) (colourIcon (partIcon η η' ζ p) (S 0))
  rw [twoColour_toFun φ S, hc]
  cases S 0 <;> rfl

end Colour

end LevelHom

end Canon

end
