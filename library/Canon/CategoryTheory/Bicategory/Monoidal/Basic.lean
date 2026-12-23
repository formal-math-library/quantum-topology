import Mathlib.CategoryTheory.Bicategory.Product
import Canon.CategoryTheory.Bicategory.Transformation

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The product `F × G : A × B ⥤ᵖ C × D` of two homomorphisms: on objects, 1-cells, 2-cells and
constraints it is componentwise. The products `⊗ × 1` and `1 × ⊗`, through which the two threefold
tensors compared by an associator are formed, are instances.
See more: schommer-pries-thesis-2d-extended-tqft p.298 -/
def prod (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) : A × B ⥤ᵖ C × D where
  obj X := (F.obj X.1, G.obj X.2)
  map f := F.map f.1 ×ₘ G.map f.2
  map₂ η := F.map₂ η.1 ×ₘ G.map₂ η.2
  map₂_id f := Prod.ext (F.map₂_id f.1) (G.map₂_id f.2)
  map₂_comp η θ := Prod.ext (F.map₂_comp η.1 θ.1) (G.map₂_comp η.2 θ.2)
  mapId X := Iso.prod (F.mapId X.1) (G.mapId X.2)
  mapComp f g := Iso.prod (F.mapComp f.1 g.1) (G.mapComp f.2 g.2)
  map₂_whisker_left := by
    intros; exact Prod.ext (F.map₂_whisker_left _ _) (G.map₂_whisker_left _ _)
  map₂_whisker_right := by
    intros; exact Prod.ext (F.map₂_whisker_right _ _) (G.map₂_whisker_right _ _)
  map₂_associator f g h :=
    Prod.ext (F.map₂_associator f.1 g.1 h.1) (G.map₂_associator f.2 g.2 h.2)
  map₂_left_unitor f := Prod.ext (F.map₂_left_unitor f.1) (G.map₂_left_unitor f.2)
  map₂_right_unitor f := Prod.ext (F.map₂_right_unitor f.1) (G.map₂_right_unitor f.2)

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

/-- The strict reassociation `(A × B) × C ⥤ A × (B × C)` of products of bicategories, along which
`⊗ ∘ (1 × ⊗)` becomes a homomorphism on `(M × M) × M` in `tensorRightAssoc`. -/
def Prod.reassoc (A : Type u₁) [Bicategory.{w₁, v₁} A] (B : Type u₂) [Bicategory.{w₂, v₂} B]
    (C : Type u₃) [Bicategory.{w₃, v₃} C] : StrictPseudofunctor ((A × B) × C) (A × (B × C)) := .mk'
  { obj X := (X.1.1, (X.1.2, X.2))
    map f := f.1.1 ×ₘ (f.1.2 ×ₘ f.2)
    map₂ η := η.1.1 ×ₘ (η.1.2 ×ₘ η.2) }

variable {M : Type u} [Bicategory.{w, v} M]

/-- Pasting of naturality squares `n₁ : u ≫ x₁' ≅ x₁ ≫ v`, `n₂ : v ≫ x₂' ≅ x₂ ≫ w` into that of
the composite `x₁ ≫ x₂`, as for the composite of strong transformations.
The two composites of associator edges of a pentagon are pseudonatural in the four objects by
such pastings, one for each further edge.

Convention: the two composites that a pentagonator relates are pseudonatural transformations, whose naturality 2-cells are, as for every composite of transformations, the pasted squares of their steps with the coherence isomorphisms of the bicategory inserted; this operation gives them.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (4), and App. A.4. -/
def pasteNat {a b c a' b' c' : M} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) : u ≫ x₁' ≫ x₂' ≅ (x₁ ≫ x₂) ≫ w :=
  (α_ u x₁' x₂').symm ≪≫ whiskerRightIso n₁ x₂' ≪≫ α_ x₁ v x₂' ≪≫ whiskerLeftIso x₁ n₂ ≪≫
    (α_ x₁ x₂ w).symm

/-- The naturality square `f ≫ 𝟙 ≅ 𝟙 ≫ f` of an identity transformation.
It is the square of the untouched factor in the edges `a ⊗ D` and `A ⊗ a` of a pentagon.

Convention: the edges `a ⊗ D` and `A ⊗ a` of the pentagon tensor the associator with an identity transformation, whose naturality 2-cell at a 1-morphism is the right unitor followed by the inverse left unitor of the bicategory; this operation gives it.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (4). -/
def idNat {a b : M} (f : a ⟶ b) : f ≫ 𝟙 b ≅ 𝟙 a ≫ f := ρ_ f ≪≫ (λ_ f).symm

/-- The *tensorator* of a tensor homomorphism `T : M × M ⥤ᵖ M`, the invertible 2-cell
`(f ⊗ g) ≫ (f' ⊗ g') ≅ (f ≫ f') ⊗ (g ≫ g')` (the source's `(f'⊗g')∘(f⊗g) ⇒ (f'∘f)⊗(g'∘g)`):
the inverse of `T.mapComp`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, bullet 2.
Catalogue: qt-def-tensorator. -/
def tensorator (T : M × M ⥤ᵖ M) {a a' a'' b b' b'' : M} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    T.map (f ×ₘ g) ≫ T.map (f' ×ₘ g') ≅ T.map ((f ≫ f') ×ₘ (g ≫ g')) :=
  (T.mapComp (f ×ₘ g) (f' ×ₘ g')).symm

/-- `(A ⊗ B) ⊗ C`, the homomorphism `⊗ ∘ (⊗ × 1) : (M × M) × M ⥤ᵖ M`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (3).
Catalogue: qt-def-associator-of-a-monoidal-bicategory. -/
def tensorLeftAssoc (T : M × M ⥤ᵖ M) : (M × M) × M ⥤ᵖ M := (T.prod (Pseudofunctor.id M)).comp T

/-- `A ⊗ (B ⊗ C)`, the homomorphism `⊗ ∘ (1 × ⊗)` precomposed with the reassociation.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (3).
Catalogue: qt-def-associator-of-a-monoidal-bicategory. -/
def tensorRightAssoc (T : M × M ⥤ᵖ M) : (M × M) × M ⥤ᵖ M :=
  (CategoryTheory.Bicategory.Prod.reassoc M M M).toPseudofunctor.comp
    (((Pseudofunctor.id M).prod T).comp T)

variable (M) in
/-- A tensor homomorphism `⊗ : M × M ⥤ᵖ M` with an *associator*: an adjoint equivalence
`a : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` in the bicategory of homomorphisms `M³ ⥤ᵖ M`, pseudonatural
transformations and modifications.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (3).
Catalogue: qt-def-associator-of-a-monoidal-bicategory. -/
structure TensorAssociator where
  /-- The tensor product homomorphism. -/
  tensor : M × M ⥤ᵖ M
  /-- The associator adjoint equivalence. -/
  associator : Bicategory.Equivalence (tensorLeftAssoc tensor) (tensorRightAssoc tensor)

namespace TensorAssociator

variable (S : TensorAssociator M)

/-- The tensor `X ⊗ Y` of objects.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, bullet 2.
Catalogue: qt-def-tensorator. -/
abbrev tensorObj (X Y : M) : M := S.tensor.obj (X, Y)

/-- The tensor `f ⊗ g` of 1-cells.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, bullet 2.
Catalogue: qt-def-tensorator. -/
abbrev tensorHom {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorObj X Y ⟶ S.tensorObj X' Y' := S.tensor.map (f ×ₘ g)

/-- The value `e₁ ⊗ e₂` of the pseudofunctor `⊗ : M × M ⥤ᵖ M` at a pair of invertible 2-cells,
that is, at an invertible 2-cell of the product bicategory. The naturality of the tensorator in
its four 1-cells is stated with these values.

Convention: the tensorator is `tensorator`, the composition constraint of the pseudofunctor ⊗ : M × M → M; this is the part of the same pseudofunctor on 2-morphisms for which that constraint is natural in its four 1-morphisms: ⊗ at an invertible pair (e₁, e₂), componentwise in M × M.
See more: schommer-pries-thesis-2d-extended-tqft p.298 -/
def tensorHomIso {X X' Y Y' : M} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f') (e₂ : g ≅ g') :
    S.tensorHom f g ≅ S.tensorHom f' g' := S.tensor.map₂Iso (Iso.prod e₁ e₂)

/-- The comparison `𝟙 X ⊗ 𝟙 Y ≅ 𝟙 (X ⊗ Y)`.
It is the unit constraint of `⊗`, the tensorator being the composition constraint.

Convention: the structure of the pseudofunctor `⊗ : M × M → M` is the tensorator, at composable pairs, together with the identity constraint at each object `(X, Y)`; the latter is directed like the tensorator, from the tensor of 1-morphisms to the single 1-morphism.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, bullet 2. -/
def tensorIdIso (X Y : M) : S.tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (S.tensorObj X Y) :=
  S.tensor.mapId (X, Y)

/-- The square `σ ⊗ τ` on the tensors of the sides of two squares `σ`, `τ`: the value of `⊗` at the
pair, between composites of tensors by the tensorator at the source and its inverse at the target.
In particular it is the naturality square of `x ⊗ y` built from those of `x` and `y`.

Convention: the tensorator is `tensorator`; this is the part of the same pseudofunctor ⊗ on squares: ⊗ at a pair (σ, τ), as for the naturality 2-morphisms of a transformation composed with ⊗, with the tensorator at the source pair and its inverse at the target pair.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, bullet 2. -/
def tensorNat {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u')
    (τ : v ≫ y' ≅ y ≫ v') :
    S.tensorHom u v ≫ S.tensorHom x' y' ≅ S.tensorHom x y ≫ S.tensorHom u' v' :=
  tensorator S.tensor u x' v y' ≪≫ S.tensorHomIso σ τ ≪≫ (tensorator S.tensor x u' y v').symm

/-- The tensor `π₁ ⊗ π₂` of two pentagon-shaped 2-isomorphisms, via the tensorator.
Convention: of the axiom (SM1) this is only what makes its two faces Aπ and πE: a pentagonator component tensored with an identity cell, tensorators inserted at both paths, here for any two cells of that shape; the equation of the two pastings is `Pentagonator.Associahedron`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1 (5), (SM1). -/
def tensorIso3 {a b c d b' a' e f g e' : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'}
    {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    S.tensorHom x₁ z₁ ≫ S.tensorHom x₂ z₂ ≫ S.tensorHom x₃ z₃ ≅
      S.tensorHom y₁ w₁ ≫ S.tensorHom y₂ w₂ :=
  whiskerLeftIso _ (tensorator S.tensor x₂ x₃ z₂ z₃) ≪≫ tensorator S.tensor x₁ _ z₁ _ ≪≫
    S.tensorHomIso π₁ π₂ ≪≫ (tensorator S.tensor y₁ y₂ w₁ w₂).symm

/-- The component `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` of the associator.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (3).
Catalogue: qt-def-associator-of-a-monoidal-bicategory. -/
def assocApp (X Y Z : M) : S.tensorObj (S.tensorObj X Y) Z ⟶ S.tensorObj X (S.tensorObj Y Z) :=
  S.associator.hom.app ((X, Y), Z)

/-- The pseudonaturality 2-cell `a_{f,g,h}` of the associator.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (3).
Catalogue: qt-def-associator-of-a-monoidal-bicategory. -/
def assocNat {X Y Z X' Y' Z' : M} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    S.tensorHom (S.tensorHom f g) h ≫ S.assocApp X' Y' Z' ≅
      S.assocApp X Y Z ≫ S.tensorHom f (S.tensorHom g h) :=
  S.associator.hom.naturality ((f ×ₘ g) ×ₘ h)

/-- Naturality 2-cell at `(f,g,h,k)` of the pentagon's long side
`(a ⊗ 1) ≫ a ≫ (1 ⊗ a) : ((AB)C)D ⟶ A(B(CD))`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (4).
Catalogue: qt-def-pentagonator. -/
def pentagonSourceNat {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (k : D ⟶ D') :=
  pasteNat (S.tensorNat (S.assocNat f g h) (idNat k))
    (pasteNat (S.assocNat f (S.tensorHom g h) k) (S.tensorNat (idNat f) (S.assocNat g h k)))

/-- Naturality 2-cell at `(f,g,h,k)` of the pentagon's short side `a ≫ a`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (4).
Catalogue: qt-def-pentagonator. -/
def pentagonTargetNat {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (k : D ⟶ D') :=
  pasteNat (S.assocNat (S.tensorHom f g) h k) (S.assocNat f g (S.tensorHom h k))

end TensorAssociator

open TensorAssociator in
/-- A *pentagonator* for `S`: an invertible modification
`π : (a ⊗ 1) ≫ a ≫ (1 ⊗ a) ⇒ a ≫ a` between the two composites `((AB)C)D ⟶ A(B(CD))`, given by
components `app` and the modification law `naturality`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, item (4).
Catalogue: qt-def-pentagonator. -/
structure Pentagonator (S : TensorAssociator M) where
  /-- The component `π_{A,B,C,D}`. -/
  app (A B C D : M) : S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.assocApp A (S.tensorObj B C) D ≫
      S.tensorHom (𝟙 A) (S.assocApp B C D) ≅
    S.assocApp (S.tensorObj A B) C D ≫ S.assocApp A B (S.tensorObj C D)
  naturality {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    S.tensorHom (S.tensorHom (S.tensorHom f g) h) k ◁ (app A' B' C' D').hom ≫
        (S.pentagonTargetNat f g h k).hom =
      (S.pentagonSourceNat f g h k).hom ≫
        (app A B C D).hom ▷ S.tensorHom f (S.tensorHom g (S.tensorHom h k))

open TensorAssociator in
/-- The *associahedron axiom* (SM1): the two pastings of the faces of the 3-dimensional
associahedron, from the long boundary path `((((AB)C)D)E ⟶ A(B(C(DE)))` (six associator moves)
to the short one (three), agree. One side pastes `π_{ABCD} ⊗ 1`, `π_{A,B,CD,E}`, a
pseudonaturality square of `a` and `π_{AB,C,D,E}`; the other two squares and `1 ⊗ π_{BCDE}`,
`π_{A,BC,D,E}`, `π_{A,B,C,DE}`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1 (5), (SM1).
Catalogue: qt-def-associahedron-coherence-axiom-for-monoidal-bicategories. -/
def Pentagonator.Associahedron {S : TensorAssociator M} (π : Pentagonator S) : Prop :=
  ∀ A B C D E : M,
    (S.tensorIso3 (π.app A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E)))).hom ▷
        (S.assocApp A (S.tensorObj B (S.tensorObj C D)) E ≫
          S.tensorHom (𝟙 A) (S.assocApp B (S.tensorObj C D) E) ≫
          S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E))) ⊗≫
      S.tensorHom (S.assocApp (S.tensorObj A B) C D) (𝟙 E) ◁
        (π.app A B (S.tensorObj C D) E).hom ▷
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E)) ⊗≫
      S.tensorHom (S.assocApp (S.tensorObj A B) C D) (𝟙 E) ◁
        S.assocApp (S.tensorObj A B) (S.tensorObj C D) E ◁
        ((S.assocNat (𝟙 A) (𝟙 B) (S.assocApp C D E)).inv ≫
          (S.tensorHomIso (S.tensorIdIso A B) (Iso.refl (S.assocApp C D E))).hom ▷
            S.assocApp A B (S.tensorObj C (S.tensorObj D E))) ⊗≫
      (π.app (S.tensorObj A B) C D E).hom ▷ S.assocApp A B (S.tensorObj C (S.tensorObj D E)) =
    𝟙 _ ⊗≫
      (S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
          S.tensorHom (S.assocApp A (S.tensorObj B C) D) (𝟙 E)) ◁
        (S.assocNat (𝟙 A) (S.assocApp B C D) (𝟙 E)).hom ▷
        (S.tensorHom (𝟙 A) (S.assocApp B (S.tensorObj C D) E) ≫
          S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E))) ⊗≫
      (S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
          S.tensorHom (S.assocApp A (S.tensorObj B C) D) (𝟙 E) ≫
          S.assocApp A (S.tensorObj (S.tensorObj B C) D) E) ◁
        (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C D E)).hom ⊗≫
      S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ◁
        (π.app A (S.tensorObj B C) D E).hom ▷
        S.tensorHom (𝟙 A) (S.assocApp B C (S.tensorObj D E)) ⊗≫
      ((S.assocNat (S.assocApp A B C) (𝟙 D) (𝟙 E)).hom ≫
          S.assocApp (S.tensorObj (S.tensorObj A B) C) D E ◁
            (S.tensorHomIso (Iso.refl (S.assocApp A B C)) (S.tensorIdIso D E)).hom) ▷
        (S.assocApp A (S.tensorObj B C) (S.tensorObj D E) ≫
          S.tensorHom (𝟙 A) (S.assocApp B C (S.tensorObj D E))) ⊗≫
      S.assocApp (S.tensorObj (S.tensorObj A B) C) D E ◁ (π.app A B C (S.tensorObj D E)).hom ⊗≫
    𝟙 _

end CategoryTheory.Bicategory

namespace CategoryTheory

variable {M : Type u} [Bicategory.{w, v} M]

/-- A *unit object with unitors* for the tensor and associator `S`: an object `I` of `M`, together
with the left and right unitors, adjoint equivalences `l : I ⊗ - ⟶ 1` and `r : - ⊗ I ⟶ 1` in the
bicategory of homomorphisms `M ⥤ᵖ M`, which is to say adjoint equivalences pseudonatural in `A`
with components `l_A : I ⊗ A ⟶ A` and `r_A : A ⊗ I ⟶ A`.

Convention: only the layer of the monoidal unit in dimension ≤ 1: I, l, r. The monoidal unit in full is `Bicategory.TensorUnit`, which extends this layer by the 2-unitors λ, μ, ρ (`TwoUnitors`) and the equations (SM2.i)–(SM2.iv).
See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.299
See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.300 -/
structure TensorUnit (S : TensorAssociator M) where
  /-- The unit object `I`. -/
  unit : M
  /-- The left unitor `l : I ⊗ A → A`.
  Catalogue: qt-def-unitor-left-and-right-of-a-monoidal-bicategory. -/
  leftUnitor : Bicategory.Equivalence
    ((Bicategory.Prod.sectR unit M).toPseudofunctor.comp S.tensor) (Pseudofunctor.id M)
  /-- The right unitor `r : A ⊗ I → A`.
  Catalogue: qt-def-unitor-left-and-right-of-a-monoidal-bicategory. -/
  rightUnitor : Bicategory.Equivalence
    ((Bicategory.Prod.sectL M unit).toPseudofunctor.comp S.tensor) (Pseudofunctor.id M)

namespace TensorUnit

variable {S : TensorAssociator M} (U : TensorUnit S)

/-- The component `l_X : I ⊗ X ⟶ X` of the left unitor.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, unit (2).
Catalogue: qt-def-unitor-left-and-right-of-a-monoidal-bicategory. -/
def lApp (X : M) : S.tensorObj U.unit X ⟶ X := U.leftUnitor.hom.app X

/-- The component `r_X : X ⊗ I ⟶ X` of the right unitor.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, unit (2).
Catalogue: qt-def-unitor-left-and-right-of-a-monoidal-bicategory. -/
def rApp (X : M) : S.tensorObj X U.unit ⟶ X := U.rightUnitor.hom.app X

/-- The pseudonaturality 2-cell `l_x : (1 ⊗ x) ≫ l ≅ l ≫ x`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, unit (2).
Catalogue: qt-def-unitor-left-and-right-of-a-monoidal-bicategory. -/
def lNat {X X' : M} (x : X ⟶ X') : S.tensorHom (𝟙 U.unit) x ≫ U.lApp X' ≅ U.lApp X ≫ x :=
  U.leftUnitor.hom.naturality x

/-- The pseudonaturality 2-cell `r_x : (x ⊗ 1) ≫ r ≅ r ≫ x`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Def. C.1, unit (2).
Catalogue: qt-def-unitor-left-and-right-of-a-monoidal-bicategory. -/
def rNat {X X' : M} (x : X ⟶ X') : S.tensorHom x (𝟙 U.unit) ≫ U.rApp X' ≅ U.rApp X ≫ x :=
  U.rightUnitor.hom.naturality x

end TensorUnit

end CategoryTheory

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

open TensorAssociator TensorUnit in
/-- The *2-unitors* `λ`, `μ`, `ρ` of the unit `U`: three invertible modifications in the objects
`A`, `B`, with components the invertible 2-morphisms

* `λ_{A,B} : l_A ⊗ B ⇒ l_{A ⊗ B} ∘ a_{I,A,B}` between 1-morphisms `(I ⊗ A) ⊗ B ⟶ A ⊗ B`,
* `μ_{A,B} : r_A ⊗ B ⇒ (A ⊗ l_B) ∘ a_{A,I,B}` between 1-morphisms `(A ⊗ I) ⊗ B ⟶ A ⊗ B`,
* `ρ_{A,B} : r_{A ⊗ B} ⇒ (A ⊗ r_B) ∘ a_{A,B,I}` between 1-morphisms `(A ⊗ B) ⊗ I ⟶ A ⊗ B`.

That each family is a modification is the equation, for all `f : A ⟶ A'` and `g : B ⟶ B'`, between
the two pastings of the components with the pseudonaturality 2-morphisms of the two sides.

Convention: composites are written in diagrammatic order, so the target `l_{A ⊗ B} ∘ a_{I,A,B}` of `λ_{A,B}` is `a_{I,A,B} ≫ l_{A ⊗ B}`; an invertible modification is given by its components, which are isomorphisms of 1-morphisms, together with its modification law.
See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.300 -/
structure TwoUnitors {S : TensorAssociator M} (U : TensorUnit S) where
  /-- The component `λ_{A,B} : l_A ⊗ B ⇒ l_{A ⊗ B} ∘ a_{I,A,B}`. -/
  lambda (A B : M) :
    S.tensorHom (U.lApp A) (𝟙 B) ≅ S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B)
  /-- The modification law of `λ`. -/
  lambda_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (lambda A' B').hom ≫
        (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom =
      (S.tensorNat (U.lNat f) (idNat g)).hom ≫ (lambda A B).hom ▷ S.tensorHom f g
  /-- The component `μ_{A,B} : r_A ⊗ B ⇒ (A ⊗ l_B) ∘ a_{A,I,B}`. -/
  mu (A B : M) :
    S.tensorHom (U.rApp A) (𝟙 B) ≅ S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B)
  /-- The modification law of `μ`. -/
  mu_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (mu A' B').hom ≫
        (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom =
      (S.tensorNat (U.rNat f) (idNat g)).hom ≫ (mu A B).hom ▷ S.tensorHom f g
  /-- The component `ρ_{A,B} : r_{A ⊗ B} ⇒ (A ⊗ r_B) ∘ a_{A,B,I}`. -/
  rho (A B : M) :
    U.rApp (S.tensorObj A B) ≅ S.assocApp A B U.unit ≫ S.tensorHom (𝟙 A) (U.rApp B)
  /-- The modification law of `ρ`. -/
  rho_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (rho A' B').hom ≫
        (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).hom =
      (U.rNat (S.tensorHom f g)).hom ≫ (rho A B).hom ▷ S.tensorHom f g

namespace TwoUnitors

variable {S : TensorAssociator M} {U : TensorUnit S}

/-- A modification square read backwards: if the components `e`, `e'` carry the square `p` to `q`,
their inverses carry `q` to `p`. -/
theorem inverse_naturality {a a' b b' : M} {F : a ⟶ a'} {G : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {e : x ≅ y} {e' : x' ≅ y'} {p : F ≫ x' ⟶ x ≫ G} {q : F ≫ y' ⟶ y ≫ G}
    (h : F ◁ e'.hom ≫ q = p ≫ e.hom ▷ G) : F ◁ e'.inv ≫ p = q ≫ e.inv ▷ G := by
  change (whiskerLeftIso F e').inv ≫ p = q ≫ (whiskerRightIso e G).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h.symm

variable (ν : TwoUnitors U)

/-- The inverse component `λ⁻¹_{A,B}`, from the composite through the associator to the single
edge. -/
def leftApp (A B : M) :
    S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B) ≅ S.tensorHom (U.lApp A) (𝟙 B) :=
  (ν.lambda A B).symm

/-- The modification law of `λ⁻¹`. -/
theorem left_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (ν.leftApp A' B').hom ≫
        (S.tensorNat (U.lNat f) (idNat g)).hom =
      (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom ≫
        (ν.leftApp A B).hom ▷ S.tensorHom f g :=
  inverse_naturality (ν.lambda_naturality f g)

/-- The inverse component `μ⁻¹_{A,B}`, from the composite through the associator to the single
edge. -/
def middleApp (A B : M) :
    S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B) ≅ S.tensorHom (U.rApp A) (𝟙 B) :=
  (ν.mu A B).symm

/-- The modification law of `μ⁻¹`. -/
theorem middle_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (ν.middleApp A' B').hom ≫
        (S.tensorNat (U.rNat f) (idNat g)).hom =
      (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
        (ν.middleApp A B).hom ▷ S.tensorHom f g :=
  inverse_naturality (ν.mu_naturality f g)

/-- The inverse component `ρ⁻¹_{A,B}`, from the composite through the associator to the single
edge. -/
def rightApp (A B : M) :
    S.assocApp A B U.unit ≫ S.tensorHom (𝟙 A) (U.rApp B) ≅ U.rApp (S.tensorObj A B) :=
  (ν.rho A B).symm

/-- The modification law of `ρ⁻¹`. -/
theorem right_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (ν.rightApp A' B').hom ≫
        (U.rNat (S.tensorHom f g)).hom =
      (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).hom ≫
        (ν.rightApp A B).hom ▷ S.tensorHom f g :=
  inverse_naturality (ν.rho_naturality f g)

/-- The 2-unitors whose inverse components are three given families of invertible 2-cells that
satisfy the modification laws of `λ⁻¹`, `μ⁻¹` and `ρ⁻¹`. -/
def ofInverse
    (leftApp : ∀ A B : M,
      S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B) ≅ S.tensorHom (U.lApp A) (𝟙 B))
    (left_naturality : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (leftApp A' B').hom ≫
          (S.tensorNat (U.lNat f) (idNat g)).hom =
        (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom ≫
          (leftApp A B).hom ▷ S.tensorHom f g)
    (middleApp : ∀ A B : M,
      S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B) ≅ S.tensorHom (U.rApp A) (𝟙 B))
    (middle_naturality : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (middleApp A' B').hom ≫
          (S.tensorNat (U.rNat f) (idNat g)).hom =
        (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
          (middleApp A B).hom ▷ S.tensorHom f g)
    (rightApp : ∀ A B : M,
      S.assocApp A B U.unit ≫ S.tensorHom (𝟙 A) (U.rApp B) ≅ U.rApp (S.tensorObj A B))
    (right_naturality : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (rightApp A' B').hom ≫
          (U.rNat (S.tensorHom f g)).hom =
        (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).hom ≫
          (rightApp A B).hom ▷ S.tensorHom f g) : TwoUnitors U where
  lambda A B := (leftApp A B).symm
  lambda_naturality f g := inverse_naturality (left_naturality f g)
  mu A B := (middleApp A B).symm
  mu_naturality f g := inverse_naturality (middle_naturality f g)
  rho A B := (rightApp A B).symm
  rho_naturality f g := inverse_naturality (right_naturality f g)

variable
    {leftApp : ∀ A B : M,
      S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B) ≅ S.tensorHom (U.lApp A) (𝟙 B)}
    {middleApp : ∀ A B : M,
      S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B) ≅ S.tensorHom (U.rApp A) (𝟙 B)}
    {rightApp : ∀ A B : M,
      S.assocApp A B U.unit ≫ S.tensorHom (𝟙 A) (U.rApp B) ≅ U.rApp (S.tensorObj A B)}

/-- The inverse components of `ofInverse` are the families that it is built from: for `λ⁻¹`. -/
@[simp] theorem ofInverse_leftApp {hl hm hr} (A B : M) :
    (ofInverse (U := U) leftApp hl middleApp hm rightApp hr).leftApp A B = leftApp A B := rfl

/-- The inverse components of `ofInverse` are the families that it is built from: for `μ⁻¹`. -/
@[simp] theorem ofInverse_middleApp {hl hm hr} (A B : M) :
    (ofInverse (U := U) leftApp hl middleApp hm rightApp hr).middleApp A B = middleApp A B := rfl

/-- The inverse components of `ofInverse` are the families that it is built from: for `ρ⁻¹`. -/
@[simp] theorem ofInverse_rightApp {hl hm hr} (A B : M) :
    (ofInverse (U := U) leftApp hl middleApp hm rightApp hr).rightApp A B = rightApp A B := rfl

end TwoUnitors

end CategoryTheory.Bicategory
