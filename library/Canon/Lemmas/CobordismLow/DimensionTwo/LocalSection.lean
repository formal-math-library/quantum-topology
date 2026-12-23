import Canon.Lemmas.Bicategory.Whitehead
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# Sections of a pairing at one object

Two pseudofunctors out of one bicategory which together are an equivalence on the endomorphisms of
an object `m` have, at `m`, a pseudofunctorial section of the first factor: an endomorphism of the
image of `m` goes to the endomorphism of `m` over it and the identity.  For the pairing of two
levels of a symmetric monoidal bicategory this is tensoring with a fixed object.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.pairing`: the pseudofunctor into a product.
* `CategoryTheory.Pseudofunctor.atObject`: a pseudofunctor on the endomorphisms of one object.
* `CategoryTheory.Pseudofunctor.sectionAt`: the section, with `sectionAtIso`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- The pseudofunctor into a product with two given components. -/
def pairing (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) : A ⥤ᵖ B × C where
  obj X := (F.obj X, G.obj X)
  map f := F.map f ×ₘ G.map f
  map₂ η := F.map₂ η ×ₘ G.map₂ η
  map₂_id f := Prod.ext (F.map₂_id f) (G.map₂_id f)
  map₂_comp η θ := Prod.ext (F.map₂_comp η θ) (G.map₂_comp η θ)
  mapId X := Iso.prod (F.mapId X) (G.mapId X)
  mapComp f g := Iso.prod (F.mapComp f g) (G.mapComp f g)
  map₂_whisker_left := by
    intros; exact Prod.ext (F.map₂_whisker_left _ _) (G.map₂_whisker_left _ _)
  map₂_whisker_right := by
    intros; exact Prod.ext (F.map₂_whisker_right _ _) (G.map₂_whisker_right _ _)
  map₂_associator f g h := Prod.ext (F.map₂_associator f g h) (G.map₂_associator f g h)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f) (G.map₂_left_unitor f)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f) (G.map₂_right_unitor f)

/-- The endomorphisms of one object, as a bicategory with one object. -/
abbrev EndBicat (x : B) : Type := InducedBicategory B fun _ : Unit => x

/-- The one object. -/
abbrev EndBicat.pt (x : B) : EndBicat x := ()

/-- A pseudofunctor on the endomorphisms of one object. -/
def atObject (F : A ⥤ᵖ B) (x : A) : EndBicat x ⥤ᵖ EndBicat (F.obj x) where
  obj _ := EndBicat.pt _
  map f := InducedBicategory.mkHom (F.map f.hom)
  map₂ η := InducedBicategory.mkHom₂ (F.map₂ η.hom)
  map₂_id f := InducedBicategory.hom₂_ext (F.map₂_id f.hom)
  map₂_comp η θ := InducedBicategory.hom₂_ext (F.map₂_comp η.hom θ.hom)
  mapId _ := InducedBicategory.isoMk (F.mapId x)
  mapComp f g := InducedBicategory.isoMk (F.mapComp f.hom g.hom)
  map₂_whisker_left f _ _ η := InducedBicategory.hom₂_ext (F.map₂_whisker_left f.hom η.hom)
  map₂_whisker_right η g := InducedBicategory.hom₂_ext (F.map₂_whisker_right η.hom g.hom)
  map₂_associator f g h := InducedBicategory.hom₂_ext (F.map₂_associator f.hom g.hom h.hom)
  map₂_left_unitor f := InducedBicategory.hom₂_ext (F.map₂_left_unitor f.hom)
  map₂_right_unitor f := InducedBicategory.hom₂_ext (F.map₂_right_unitor f.hom)

/-- The pseudofunctor forgetting that the object is fixed. -/
def forgetObject (x : B) : EndBicat x ⥤ᵖ B :=
  InducedBicategory.forget.toPseudofunctor

/-- A pseudofunctor with an equivalence on the endomorphisms of an object is one locally there. -/
theorem isEquivalence_mapFunctor_atObject (F : A ⥤ᵖ B) (x : A)
    (h : (F.mapFunctor x x).IsEquivalence) (a a' : EndBicat x) :
    ((F.atObject x).mapFunctor a a').IsEquivalence where
  faithful := ⟨fun {f f' _ _} e => InducedBicategory.hom₂_ext ((F.mapFunctor x x).map_injective
    (congrArg (fun t : (F.atObject x).map f ⟶ (F.atObject x).map f' => t.hom) e))⟩
  full := ⟨fun η => ⟨InducedBicategory.mkHom₂ ((F.mapFunctor x x).preimage η.hom),
    InducedBicategory.hom₂_ext ((F.mapFunctor x x).map_preimage η.hom)⟩⟩
  essSurj := ⟨fun f => ⟨InducedBicategory.mkHom ((F.mapFunctor x x).objPreimage f.hom),
    ⟨InducedBicategory.isoMk ((F.mapFunctor x x).objObjPreimageIso f.hom)⟩⟩⟩

/-- A square over identities gives a naturality square. -/
theorem square_naturality {x y : B} {p p' q q' : x ⟶ y} {σ : p ⟶ p'} {τ : q ⟶ q'}
    {s : p ≫ 𝟙 y ⟶ 𝟙 x ≫ q} {s' : p' ≫ 𝟙 y ⟶ 𝟙 x ≫ q'} (h : σ ▷ 𝟙 y ≫ s' = s ≫ 𝟙 x ◁ τ) :
    σ ≫ ((ρ_ p').inv ≫ s' ≫ (λ_ q').hom) = ((ρ_ p).inv ≫ s ≫ (λ_ q).hom) ≫ τ := by
  rw [rightUnitor_inv_naturality_assoc, reassoc_of% h, leftUnitor_naturality]
  simp

section Section

variable (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (m : A)
  [h : ((F.pairing G).mapFunctor m m).IsEquivalence]

/-- A quasi-inverse on the endomorphisms of one object of a pairing. -/
def pairingInverse : EndBicat ((F.pairing G).obj m) ⥤ᵖ EndBicat m :=
  haveI := isEquivalence_mapFunctor_atObject (F.pairing G) m h
  Whitehead.inverse ((F.pairing G).atObject m) (fun _ => EndBicat.pt m)
    fun _ => Bicategory.Equivalence.id (EndBicat.pt ((F.pairing G).obj m))

/-- An endomorphism of the image of `m` goes to the endomorphism of `m` over it and the
identity. -/
def sectionAt : EndBicat (F.obj m) ⥤ᵖ A :=
  (((Bicategory.Prod.sectL B (G.obj m)).toPseudofunctor.atObject (F.obj m)).comp
    (F.pairingInverse G m)).comp (forgetObject m)

/-- The two components of the image of an endomorphism under the section. -/
def sectionAtIso (f : EndBicat.pt (F.obj m) ⟶ EndBicat.pt (F.obj m)) :
    ((F.pairing G).map ((F.sectionAt G m).map f) : (F.obj m, G.obj m) ⟶ (F.obj m, G.obj m)) ≅
      (f.hom, 𝟙 (G.obj m)) :=
  haveI := isEquivalence_mapFunctor_atObject (F.pairing G) m h
  let e := fun _ : EndBicat ((F.pairing G).obj m) =>
    Bicategory.Equivalence.id (EndBicat.pt ((F.pairing G).obj m))
  let g := InducedBicategory.mkHom
    (C := B × C) (F := fun _ : Unit => (F.pairing G).obj m) (X := ()) (Y := ()) (f.hom, 𝟙 (G.obj m))
  let o : ((F.pairing G).atObject m).map
      (Whitehead.over ((F.pairing G).atObject m) (fun _ => EndBicat.pt m) e g) ≅ g :=
    (ρ_ _).symm ≪≫ Whitehead.square ((F.pairing G).atObject m) (fun _ => EndBicat.pt m) e g ≪≫
      λ_ g
  { hom := o.hom.hom
    inv := o.inv.hom
    hom_inv_id := congrArg (fun t : _ ⟶ _ => InducedBicategory.Hom₂.hom t) o.hom_inv_id
    inv_hom_id :=
      congrArg (InducedBicategory.Hom₂.hom (f := g) (g := g)) o.inv_hom_id }

/-- The two components of the section, naturally in the endomorphism. -/
def sectionAtNatIso :
    (F.sectionAt G m).mapFunctor (EndBicat.pt (F.obj m)) (EndBicat.pt (F.obj m)) ⋙
        (F.pairing G).mapFunctor m m ≅
      (forgetObject (F.obj m)).mapFunctor (EndBicat.pt (F.obj m)) (EndBicat.pt (F.obj m)) ⋙
        (𝟭 (F.obj m ⟶ F.obj m)).prod' ((Functor.const _).obj (𝟙 (G.obj m))) :=
  haveI := isEquivalence_mapFunctor_atObject (F.pairing G) m h
  NatIso.ofComponents (fun f => F.sectionAtIso G m f) fun {f f'} η => by
    let e := fun _ : EndBicat ((F.pairing G).obj m) =>
      Bicategory.Equivalence.id (EndBicat.pt ((F.pairing G).obj m))
    let g : EndBicat.pt ((F.pairing G).obj m) ⟶ EndBicat.pt ((F.pairing G).obj m) :=
      InducedBicategory.mkHom (C := B × C) (F := fun _ : Unit => (F.pairing G).obj m)
        (X := ()) (Y := ()) (f.hom, 𝟙 (G.obj m))
    let g' : EndBicat.pt ((F.pairing G).obj m) ⟶ EndBicat.pt ((F.pairing G).obj m) :=
      InducedBicategory.mkHom (C := B × C) (F := fun _ : Unit => (F.pairing G).obj m)
        (X := ()) (Y := ()) (f'.hom, 𝟙 (G.obj m))
    let θ : g ⟶ g' := InducedBicategory.mkHom₂ (η.hom ×ₘ 𝟙 (𝟙 (G.obj m)))
    have key := (Whitehead.counitTrans ((F.pairing G).atObject m) (fun _ => EndBicat.pt m) e
      ).naturality_naturality θ
    have key' :
        ((F.pairing G).atObject m).map₂
            ((F.pairingInverse G m).map₂ θ) ≫
          ((ρ_ _).inv ≫ (Whitehead.square ((F.pairing G).atObject m) (fun _ => EndBicat.pt m) e
            g').hom ≫ (λ_ g').hom) =
        ((ρ_ _).inv ≫ (Whitehead.square ((F.pairing G).atObject m) (fun _ => EndBicat.pt m) e
            g).hom ≫ (λ_ g).hom) ≫ θ := by
      exact square_naturality key
    exact congrArg (fun t : _ ⟶ g' => InducedBicategory.Hom₂.hom t) key'

end Section

end CategoryTheory.Pseudofunctor
