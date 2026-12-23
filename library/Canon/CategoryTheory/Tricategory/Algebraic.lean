/-
Tricategories in the algebraic form of Gordon–Power–Street and Gurski.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Tricategories

A tricategory is the weak form of a 3-category: composition of 1-morphisms is associative and
unital only up to adjoint equivalences, which are themselves coherent only up to invertible
modifications, and these satisfy three axioms.

* `AlgebraicTricategory`: a tricategory, with all of its data and its three axioms.

The declarations before it name the cells out of which its fields are written: the components
of the composition pseudofunctors (`compObj`, `compHom`, `compTensorator`, …), of the
associator (`assocApp`, `assocNat`) and of the unitors (`lApp`, `rApp`, `lNat`, `rNat`), and the
axioms, `Associahedron` and the two `UnitPrisms`, as propositions on these cells.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w v u u₀

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory

namespace AlgebraicTricategory

section Bicategories

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The product `F × G : A × B ⥤ᵖ C × D` of two pseudofunctors, formed componentwise. -/
def prodMap (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) : A × B ⥤ᵖ C × D where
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

variable (A B C) in
/-- The rebracketing `(A × B) × C ⥤ᵖ A × (B × C)` of a product of three bicategories, a strict
pseudofunctor. -/
def prodAssoc : (A × B) × C ⥤ᵖ A × (B × C) :=
  (StrictPseudofunctor.mk' (B := (A × B) × C) (C := A × (B × C))
    { obj X := (X.1.1, (X.1.2, X.2))
      map f := f.1.1 ×ₘ (f.1.2 ×ₘ f.2)
      map₂ η := η.1.1 ×ₘ (η.1.2 ×ₘ η.2) }).toPseudofunctor

/-- Two squares `n₁ : u ≫ x₁' ≅ x₁ ≫ v` and `n₂ : v ≫ x₂' ≅ x₂ ≫ w` filled by invertible
2-cells, pasted side by side: the naturality square of a composite of two strong
transformations, in terms of those of its factors. -/
def pasteNat {a b c a' b' c' : A} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b}
    {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v)
    (n₂ : v ≫ x₂' ≅ x₂ ≫ w) : u ≫ x₁' ≫ x₂' ≅ (x₁ ≫ x₂) ≫ w :=
  (α_ u x₁' x₂').symm ≪≫ whiskerRightIso n₁ x₂' ≪≫ α_ x₁ v x₂' ≪≫ whiskerLeftIso x₁ n₂ ≪≫
    (α_ x₁ x₂ w).symm

/-- The square `f ≫ 𝟙 b ≅ 𝟙 a ≫ f` filled by the unitors: the naturality square of an identity
strong transformation. -/
def idNat {a b : A} (f : a ⟶ b) : f ≫ 𝟙 b ≅ 𝟙 a ≫ f := ρ_ f ≪≫ (λ_ f).symm

end Bicategories

/-- The unique object of the terminal bicategory `LocallyDiscrete (Discrete PUnit)`. -/
abbrev pt : LocallyDiscrete (Discrete PUnit.{1}) := ⟨⟨PUnit.unit⟩⟩

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]

section Composition

variable (comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c) {a b c : Obj}
  {f f' f'' : Hom a b} {g g' g'' : Hom b c}

/-- The composite of two 1-morphisms `f : a ⟶ b` and `g : b ⟶ c` of a tricategory, the value
of the composition pseudofunctor at the object `(f, g)`. -/
abbrev compObj (f : Hom a b) (g : Hom b c) : Hom a c := (comp a b c).obj (f, g)

/-- The composite of two 2-morphisms `x : f ⟶ f'` and `y : g ⟶ g'` of a tricategory, the value
of the composition pseudofunctor at the 1-morphism `(x, y)`. -/
abbrev compHom (x : f ⟶ f') (y : g ⟶ g') : compObj comp f g ⟶ compObj comp f' g' :=
  (comp a b c).map (x ×ₘ y)

/-- The composite of two invertible 3-morphisms of a tricategory. -/
def compHomIso {x x' : f ⟶ f'} {y y' : g ⟶ g'} (e₁ : x ≅ x') (e₂ : y ≅ y') :
    compHom comp x y ≅ compHom comp x' y' :=
  (comp a b c).map₂Iso (Iso.prod e₁ e₂)

/-- The unit constraint of the composition pseudofunctor: composition sends a pair of
identity 2-morphisms to an identity, up to this invertible 3-morphism. -/
def compIdIso (f : Hom a b) (g : Hom b c) :
    compHom comp (𝟙 f) (𝟙 g) ≅ 𝟙 (compObj comp f g) :=
  (comp a b c).mapId (f, g)

/-- The composition constraint of the composition pseudofunctor, the interchange of the two
compositions of 2-morphisms up to an invertible 3-morphism. -/
def compTensorator (x : f ⟶ f') (x' : f' ⟶ f'') (y : g ⟶ g') (y' : g' ⟶ g'') :
    compHom comp x y ≫ compHom comp x' y' ≅ compHom comp (x ≫ x') (y ≫ y') :=
  ((comp a b c).mapComp (x ×ₘ y) (x' ×ₘ y')).symm

/-- The composite of two squares of 2-morphisms filled by invertible 3-morphisms is again such
a square. -/
def compNat {p q p' q' : Hom a b} {r s r' s' : Hom b c} {u : p ⟶ p'} {u' : q ⟶ q'}
    {x : p ⟶ q} {x' : p' ⟶ q'} {v : r ⟶ r'} {v' : s ⟶ s'} {y : r ⟶ s} {y' : r' ⟶ s'}
    (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    compHom comp u v ≫ compHom comp x' y' ≅ compHom comp x y ≫ compHom comp u' v' :=
  compTensorator comp u x' v y' ≪≫ compHomIso comp σ τ ≪≫
    (compTensorator comp x u' y v').symm

/-- The composite of two invertible 3-morphisms each from a composite of three 2-morphisms to
a composite of two. -/
def compIso3 {p₀ p₁ p₂ p₃ p₁' : Hom a b} {q₀ q₁ q₂ q₃ q₁' : Hom b c} {x₁ : p₀ ⟶ p₁}
    {x₂ : p₁ ⟶ p₂} {x₃ : p₂ ⟶ p₃} {y₁ : p₀ ⟶ p₁'} {y₂ : p₁' ⟶ p₃} {z₁ : q₀ ⟶ q₁}
    {z₂ : q₁ ⟶ q₂} {z₃ : q₂ ⟶ q₃} {w₁ : q₀ ⟶ q₁'} {w₂ : q₁' ⟶ q₃}
    (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    compHom comp x₁ z₁ ≫ compHom comp x₂ z₂ ≫ compHom comp x₃ z₃ ≅
      compHom comp y₁ w₁ ≫ compHom comp y₂ w₂ :=
  whiskerLeftIso _ (compTensorator comp x₂ x₃ z₂ z₃) ≪≫ compTensorator comp x₁ _ z₁ _ ≪≫
    compHomIso comp π₁ π₂ ≪≫ (compTensorator comp y₁ y₂ w₁ w₂).symm

/-- The pseudofunctor `((f, g), h) ↦ (f ⊗ g) ⊗ h` on `(Hom a b × Hom b c) × Hom c d`, the
source of the associator of a tricategory. -/
abbrev assocSource (a b c d : Obj) : (Hom a b × Hom b c) × Hom c d ⥤ᵖ Hom a d :=
  (prodMap (comp a b c) (Pseudofunctor.id (Hom c d))).comp (comp a c d)

/-- The pseudofunctor `((f, g), h) ↦ f ⊗ (g ⊗ h)` on `(Hom a b × Hom b c) × Hom c d`, the
target of the associator of a tricategory. -/
abbrev assocTarget (a b c d : Obj) : (Hom a b × Hom b c) × Hom c d ⥤ᵖ Hom a d :=
  (prodAssoc (Hom a b) (Hom b c) (Hom c d)).comp
    ((prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)).comp (comp a b d))

variable (id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a)

/-- The pseudofunctor `f ↦ I_a ⊗ f` on `Hom a b`, the source of the left unitor of a
tricategory: the composite of `f ↦ (pt, f)`, of `I_a × 1` and of the composition. -/
abbrev idComp (a b : Obj) : Hom a b ⥤ᵖ Hom a b :=
  (Bicategory.Prod.sectR pt (Hom a b)).toPseudofunctor.comp
    ((prodMap (id a) (Pseudofunctor.id (Hom a b))).comp (comp a a b))

/-- The pseudofunctor `f ↦ f ⊗ I_b` on `Hom a b`, the source of the right unitor of a
tricategory: the composite of `f ↦ (f, pt)`, of `1 × I_b` and of the composition. -/
abbrev compId (a b : Obj) : Hom a b ⥤ᵖ Hom a b :=
  (Bicategory.Prod.sectL (Hom a b) pt).toPseudofunctor.comp
    ((prodMap (Pseudofunctor.id (Hom a b)) (id b)).comp (comp a b b))

end Composition

section Associator

variable {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  (associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
  {a b c d e : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom c d} {k k' : Hom d e}

/-- The component `(f ⊗ g) ⊗ h ⟶ f ⊗ (g ⊗ h)` of the associator of a tricategory at three
composable 1-morphisms. -/
def assocApp (f : Hom a b) (g : Hom b c) (h : Hom c d) :
    compObj comp (compObj comp f g) h ⟶ compObj comp f (compObj comp g h) :=
  (associator a b c d).hom.app ((f, g), h)

/-- The naturality square of the associator of a tricategory at three 2-morphisms. -/
def assocNat (x : f ⟶ f') (y : g ⟶ g') (z : h ⟶ h') :
    compHom comp (compHom comp x y) z ≫ assocApp associator f' g' h' ≅
      assocApp associator f g h ≫ compHom comp x (compHom comp y z) :=
  (associator a b c d).hom.naturality ((x ×ₘ y) ×ₘ z)

end Associator

section Unitors

variable {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  (id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a) {a b : Obj}
  {f f' : Hom a b}

/-- The identity 1-morphism of an object `a` of a tricategory, the value of the identity
pseudofunctor `I_a` at the object of the terminal bicategory. -/
abbrev idObj (a : Obj) : Hom a a := (id a).obj pt

/-- The value of the identity pseudofunctor `I_a` at the identity 1-morphism of the terminal
bicategory, a 2-morphism `I_a ⟶ I_a` isomorphic to the identity. -/
abbrev idHom (a : Obj) : idObj id a ⟶ idObj id a := (id a).map (𝟙 pt)

variable {id}
  (leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
  (rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))

/-- The component `I_a ⊗ f ⟶ f` of the left unitor of a tricategory at a 1-morphism. -/
def lApp (f : Hom a b) : compObj comp (idObj id a) f ⟶ f := (leftUnitor a b).hom.app f

/-- The component `f ⊗ I_b ⟶ f` of the right unitor of a tricategory at a 1-morphism. -/
def rApp (f : Hom a b) : compObj comp f (idObj id b) ⟶ f := (rightUnitor a b).hom.app f

/-- The naturality square of the left unitor of a tricategory at a 2-morphism. -/
def lNat (x : f ⟶ f') :
    compHom comp (idHom id a) x ≫ lApp leftUnitor f' ≅ lApp leftUnitor f ≫ x :=
  (leftUnitor a b).hom.naturality x

/-- The naturality square of the right unitor of a tricategory at a 2-morphism. -/
def rNat (x : f ⟶ f') :
    compHom comp x (idHom id b) ≫ rApp rightUnitor f' ≅ rApp rightUnitor f ≫ x :=
  (rightUnitor a b).hom.naturality x

end Unitors

section Axioms

variable {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  (π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
      compHom comp (assocApp associator A B C) (𝟙 D) ≫
          assocApp associator A (compObj comp B C) D ≫
          compHom comp (𝟙 A) (assocApp associator B C D) ≅
        assocApp associator (compObj comp A B) C D ≫
          assocApp associator A B (compObj comp C D))
  (μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
        compHom comp (rApp rightUnitor A) (𝟙 B))
  (ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
        compHom comp (lApp leftUnitor A) (𝟙 B))
  (ρ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
        rApp rightUnitor (compObj comp A B))

/-- The axiom of a tricategory on composites of five 1-morphisms `A`, `B`, `C`, `D`, `E`,
for a family `π` of pentagonator cells: the two pastings of three pentagonator cells each,
from the five-step reassociation `(((AB)C)D)E ⟶ A(B(C(DE)))` to the three-step one, are
equal (the non-abelian 4-cocycle condition, or associahedron). -/
def Associahedron : Prop :=
  ∀ {a b c d e o : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e)
    (E : Hom e o),
    (compIso3 comp (π A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E)))).hom ▷
        (assocApp associator A (compObj comp B (compObj comp C D)) E ≫
          compHom comp (𝟙 A) (assocApp associator B (compObj comp C D) E) ≫
          compHom comp (𝟙 A) (compHom comp (𝟙 B) (assocApp associator C D E))) ⊗≫
      compHom comp (assocApp associator (compObj comp A B) C D) (𝟙 E) ◁
        (π A B (compObj comp C D) E).hom ▷
        compHom comp (𝟙 A) (compHom comp (𝟙 B) (assocApp associator C D E)) ⊗≫
      compHom comp (assocApp associator (compObj comp A B) C D) (𝟙 E) ◁
        assocApp associator (compObj comp A B) (compObj comp C D) E ◁
        ((assocNat associator (𝟙 A) (𝟙 B) (assocApp associator C D E)).inv ≫
          (compHomIso comp (compIdIso comp A B) (Iso.refl (assocApp associator C D E))).hom ▷
            assocApp associator A B (compObj comp C (compObj comp D E))) ⊗≫
      (π (compObj comp A B) C D E).hom ▷
        assocApp associator A B (compObj comp C (compObj comp D E)) =
    𝟙 _ ⊗≫
      (compHom comp (compHom comp (assocApp associator A B C) (𝟙 D)) (𝟙 E) ≫
          compHom comp (assocApp associator A (compObj comp B C) D) (𝟙 E)) ◁
        (assocNat associator (𝟙 A) (assocApp associator B C D) (𝟙 E)).hom ▷
        (compHom comp (𝟙 A) (assocApp associator B (compObj comp C D) E) ≫
          compHom comp (𝟙 A) (compHom comp (𝟙 B) (assocApp associator C D E))) ⊗≫
      (compHom comp (compHom comp (assocApp associator A B C) (𝟙 D)) (𝟙 E) ≫
          compHom comp (assocApp associator A (compObj comp B C) D) (𝟙 E) ≫
          assocApp associator A (compObj comp (compObj comp B C) D) E) ◁
        (compIso3 comp (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π B C D E)).hom ⊗≫
      compHom comp (compHom comp (assocApp associator A B C) (𝟙 D)) (𝟙 E) ◁
        (π A (compObj comp B C) D E).hom ▷
        compHom comp (𝟙 A) (assocApp associator B C (compObj comp D E)) ⊗≫
      ((assocNat associator (assocApp associator A B C) (𝟙 D) (𝟙 E)).hom ≫
          assocApp associator (compObj comp (compObj comp A B) C) D E ◁
            (compHomIso comp (Iso.refl (assocApp associator A B C))
              (compIdIso comp D E)).hom) ▷
        (assocApp associator A (compObj comp B C) (compObj comp D E) ≫
          compHom comp (𝟙 A) (assocApp associator B C (compObj comp D E))) ⊗≫
      assocApp associator (compObj comp (compObj comp A B) C) D E ◁
        (π A B C (compObj comp D E)).hom ⊗≫
    𝟙 _

/-- The two unit axioms of a tricategory. The first, on composites `A I C D` of three
1-morphisms and an identity in second place: the pasting of the pentagonator cell `π A I C D`
with the left and middle unit cells `ℓ C D` and `μ A (C D)` equals the pasting of the middle
unit cell `μ A C` with naturality squares of the associator. The second, on composites
`A A' I D` with the identity in third place: the pasting of `π A A' I D` with the middle unit
cell `μ A' D` equals the pasting of the right and middle unit cells `ρ A A'` and `μ (A A') D`
with naturality squares of the associator. -/
def UnitPrisms : Prop :=
  (∀ {a b c d : Obj} (A : Hom a b) (C : Hom b c) (D : Hom c d),
      (compHom comp (assocApp associator A (idObj id _) C) (𝟙 D) ≫
            assocApp associator A (compObj comp (idObj id _) C) D) ◁
          (compTensorator comp (𝟙 A) (𝟙 A) (assocApp associator (idObj id _) C D)
              (lApp leftUnitor (compObj comp C D)) ≪≫
            compHomIso comp (λ_ (𝟙 A)) (ℓ C D)).inv ⊗≫
        (π A (idObj id _) C D).hom ▷ compHom comp (𝟙 A) (lApp leftUnitor (compObj comp C D)) ⊗≫
        assocApp associator (compObj comp A (idObj id _)) C D ◁ (μ A (compObj comp C D)).hom =
      𝟙 _ ⊗≫
        compHom comp (assocApp associator A (idObj id _) C) (𝟙 D) ◁
          (assocNat associator (𝟙 A) (lApp leftUnitor C) (𝟙 D)).inv ⊗≫
        (compTensorator comp (assocApp associator A (idObj id _) C)
              (compHom comp (𝟙 A) (lApp leftUnitor C)) (𝟙 D) (𝟙 D) ≪≫
            compHomIso comp (μ A C) (λ_ (𝟙 D))).hom ▷ assocApp associator A C D ⊗≫
        (assocNat associator (rApp rightUnitor A) (𝟙 C) (𝟙 D)).hom ⊗≫
        assocApp associator (compObj comp A (idObj id _)) C D ◁
          (compHomIso comp (Iso.refl (rApp rightUnitor A)) (compIdIso comp C D)).hom ⊗≫ 𝟙 _) ∧
  ∀ {a b c d : Obj} (A : Hom a b) (A' : Hom b c) (D : Hom c d),
      (compHom comp (assocApp associator A A' (idObj id _)) (𝟙 D) ≫
            assocApp associator A (compObj comp A' (idObj id _)) D) ◁
          (compTensorator comp (𝟙 A) (𝟙 A) (assocApp associator A' (idObj id _) D)
              (compHom comp (𝟙 A') (lApp leftUnitor D)) ≪≫
            compHomIso comp (λ_ (𝟙 A)) (μ A' D)).inv ⊗≫
        (π A A' (idObj id _) D).hom ▷
          compHom comp (𝟙 A) (compHom comp (𝟙 A') (lApp leftUnitor D)) =
      𝟙 _ ⊗≫
        compHom comp (assocApp associator A A' (idObj id _)) (𝟙 D) ◁
          (assocNat associator (𝟙 A) (rApp rightUnitor A') (𝟙 D)).inv ⊗≫
        (compTensorator comp (assocApp associator A A' (idObj id _))
              (compHom comp (𝟙 A) (rApp rightUnitor A')) (𝟙 D) (𝟙 D) ≪≫
            compHomIso comp (ρ A A') (λ_ (𝟙 D))).hom ▷ assocApp associator A A' D ⊗≫
        (μ (compObj comp A A') D).inv ▷ assocApp associator A A' D ⊗≫
        assocApp associator (compObj comp A A') (idObj id _) D ◁
          ((compHomIso comp (compIdIso comp A A').symm (Iso.refl (lApp leftUnitor D))).hom ▷
              assocApp associator A A' D ≫
            (assocNat associator (𝟙 A) (𝟙 A') (lApp leftUnitor D)).hom) ⊗≫ 𝟙 _

end Axioms

end AlgebraicTricategory

set_option linter.checkUnivs false in
open AlgebraicTricategory in
/-- A *tricategory*, in the algebraic form of Gordon–Power–Street and Gurski. It consists of
objects; a bicategory `Hom a b` for each pair of objects, whose objects, 1-morphisms and
2-morphisms are the 1-, 2- and 3-morphisms of the tricategory from `a` to `b`; composition
pseudofunctors `comp a b c` on `Hom a b × Hom b c`; identity pseudofunctors `id a` from the
terminal bicategory `LocallyDiscrete (Discrete PUnit)` to `Hom a a`; adjoint equivalences
`associator`, `leftUnitor` and `rightUnitor` between the resulting composite pseudofunctors;
invertible modifications `pentagonator`, `middleUnit`, `leftUnit` and `rightUnit`, each given
by its components and its modification law; and three axioms, the associahedron on composites
of five and the two unit prisms.

See more: standard textbooks
Convention: diagrammatic order: with the source's T(a,b) read as `Hom b a`, the fields `comp`, `id`, `associator`, `leftUnitor`, `rightUnitor` are its ⊗, I, a, l, r as written; with T(a,b) read as `Hom a b`, the factors of ⊗ are exchanged, l, λ trade places with r, ρ, and a is the inverse of `associator`. -/
structure AlgebraicTricategory where
  /-- The objects. -/
  Obj : Type u₀
  /-- The bicategory of 1-, 2- and 3-morphisms between two objects. -/
  Hom : Obj → Obj → Type u
  [homBicategory : ∀ a b, Bicategory.{w, v} (Hom a b)]
  /-- The composition pseudofunctors. -/
  comp (a b c : Obj) : Hom a b × Hom b c ⥤ᵖ Hom a c
  /-- The identity pseudofunctors, out of the terminal bicategory. -/
  id (a : Obj) : LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a
  /-- The associator, an adjoint equivalence `(f ⊗ g) ⊗ h ⟶ f ⊗ (g ⊗ h)` of pseudofunctors on
  `(Hom a b × Hom b c) × Hom c d`. -/
  associator (a b c d : Obj) :
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)
  /-- The left unitor, an adjoint equivalence `I_a ⊗ f ⟶ f` of pseudofunctors on `Hom a b`. -/
  leftUnitor (a b : Obj) :
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))
  /-- The right unitor, an adjoint equivalence `f ⊗ I_b ⟶ f` of pseudofunctors on `Hom a b`. -/
  rightUnitor (a b : Obj) :
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))
  /-- The pentagonator `π`, between the two reassociations of a composite of four. -/
  pentagonator {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e) :
    compHom comp (assocApp associator A B C) (𝟙 D) ≫
        assocApp associator A (compObj comp B C) D ≫
        compHom comp (𝟙 A) (assocApp associator B C D) ≅
      assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D)
  /-- The pentagonator is a modification. -/
  pentagonator_naturality {a b c d e : Obj} {A A' : Hom a b} {B B' : Hom b c}
      {C C' : Hom c d} {D D' : Hom d e} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    compHom comp (compHom comp (compHom comp f g) h) k ◁ (pentagonator A' B' C' D').hom ≫
        (pasteNat (assocNat associator (compHom comp f g) h k)
          (assocNat associator f g (compHom comp h k))).hom =
      (pasteNat (compNat comp (assocNat associator f g h) (idNat k))
          (pasteNat (assocNat associator f (compHom comp g h) k)
            (compNat comp (idNat f) (assocNat associator g h k)))).hom ≫
        (pentagonator A B C D).hom ▷ compHom comp f (compHom comp g (compHom comp h k))
  /-- The middle unit modification `μ`. -/
  middleUnit {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
      compHom comp (rApp rightUnitor A) (𝟙 B)
  /-- The middle unit cells form a modification. -/
  middleUnit_naturality {a b c : Obj} {A A' : Hom a b} {B B' : Hom b c}
      (f : A ⟶ A') (g : B ⟶ B') :
    compHom comp (compHom comp f (idHom id b)) g ◁ (middleUnit A' B').hom ≫
        (compNat comp (rNat rightUnitor f) (idNat g)).hom =
      (pasteNat (assocNat associator f (idHom id b) g)
          (compNat comp (idNat f) (lNat leftUnitor g))).hom ≫
        (middleUnit A B).hom ▷ compHom comp f g
  /-- The left unit modification `λ`. -/
  leftUnit {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
      compHom comp (lApp leftUnitor A) (𝟙 B)
  /-- The left unit cells form a modification. -/
  leftUnit_naturality {a b c : Obj} {A A' : Hom a b} {B B' : Hom b c}
      (f : A ⟶ A') (g : B ⟶ B') :
    compHom comp (compHom comp (idHom id a) f) g ◁ (leftUnit A' B').hom ≫
        (compNat comp (lNat leftUnitor f) (idNat g)).hom =
      (pasteNat (assocNat associator (idHom id a) f g)
          (lNat leftUnitor (compHom comp f g))).hom ≫
        (leftUnit A B).hom ▷ compHom comp f g
  /-- The right unit modification `ρ`. -/
  rightUnit {a b c : Obj} (A : Hom a b) (B : Hom b c) :
    assocApp associator A B (idObj id c) ≫ compHom comp (𝟙 A) (rApp rightUnitor B) ≅
      rApp rightUnitor (compObj comp A B)
  /-- The right unit cells form a modification. -/
  rightUnit_naturality {a b c : Obj} {A A' : Hom a b} {B B' : Hom b c}
      (f : A ⟶ A') (g : B ⟶ B') :
    compHom comp (compHom comp f g) (idHom id c) ◁ (rightUnit A' B').hom ≫
        (rNat rightUnitor (compHom comp f g)).hom =
      (pasteNat (assocNat associator f g (idHom id c))
          (compNat comp (idNat f) (rNat rightUnitor g))).hom ≫
        (rightUnit A B).hom ▷ compHom comp f g
  /-- The axiom on composites of five. -/
  associahedron : Associahedron @pentagonator
  /-- The two unit axioms. -/
  unitPrisms : UnitPrisms @pentagonator @middleUnit @leftUnit @rightUnit

/-- The bicategory of 1-, 2- and 3-morphisms between two objects of a tricategory. -/
instance AlgebraicTricategory.instBicategoryHom (T : AlgebraicTricategory.{w, v, u, u₀})
    (a b : T.Obj) : Bicategory.{w, v} (T.Hom a b) :=
  T.homBicategory a b

end CategoryTheory
