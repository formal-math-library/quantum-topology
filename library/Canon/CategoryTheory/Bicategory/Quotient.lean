import Canon.CategoryTheory.Bicategory.Monoidal.GeneratingDatum
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.MorphismProperty.Basic

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory

namespace StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- The strict functor `F` sends every 2-morphism `θ : f ⟶ g` in `W` to an identity 2-cell: its
image 1-cells agree, `F f = F g`, and `F θ` is the identity of that 1-cell.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.13, unnumbered
(setup of Lemma 2.92).
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
def SendsToIdentities₂ {C : Type u} [Bicategory.{w, v} C] (W : ∀ a b : B, MorphismProperty (a ⟶ b))
    (F : StrictPseudofunctor B C) : Prop :=
  ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄ (θ : f ⟶ g), W a b θ → ∃ h : F.map f = F.map g, F.map₂ θ = eqToHom h

/-- The strict functor `F` sends every 1-morphism `f : a ⟶ b` in `W` to an identity 1-cell: its
image objects agree, `F a = F b`, and `F f` is the identity of that object.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.13, unnumbered
(setup of Lemma 2.94).
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
def SendsToIdentities₁ {C : Type u} [Bicategory.{w, v} C] (W : MorphismProperty B)
    (F : StrictPseudofunctor B C) : Prop :=
  ∀ ⦃a b : B⦄ (f : a ⟶ b), W f → ∃ h : F.obj a = F.obj b, F.map f = eqToHom h

/-- `q : B → B'` is universal in `Bicat_s` among strict functors with property `P`: `q` has `P`,
and every strict functor `F : B → C` with `P` is `q` followed by a unique strict `G : B' → C`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.13, unnumbered
(setup of Lemma 2.92).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.13, unnumbered
(setup of Lemma 2.94).
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
structure IsUniversal (P : ∀ (C : Type u₂) [Bicategory.{w₂, v₂} C], StrictPseudofunctor B C → Prop)
    (q : StrictPseudofunctor B B') : Prop where
  /-- `q` itself has the property. -/
  prop : P B' q
  /-- Every strict functor with the property factors through `q`. -/
  exists_lift (C : Type u₂) [Bicategory.{w₂, v₂} C] (F : StrictPseudofunctor B C) :
    P C F → ∃ G : StrictPseudofunctor B' C, (q.comp G).toPrelaxFunctor = F.toPrelaxFunctor
  /-- The factorisation is unique. -/
  lift_unique (C : Type u₂) [Bicategory.{w₂, v₂} C] (G G' : StrictPseudofunctor B' C) :
    (q.comp G).toPrelaxFunctor = (q.comp G').toPrelaxFunctor →
      G.toPrelaxFunctor = G'.toPrelaxFunctor

/-- `q : B → B'` is the quotient of the bicategory `B` obtained by declaring each 2-morphism in
`W` to be an identity: the universal strict functor sending `W` to identity 2-cells.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.13, unnumbered
(setup of Lemma 2.92).
Catalogue: qt-def-quotient-bicategory-obtained-by-declaring-a-set-of-2-morphis. -/
def IsQuotientByTwoCells (W : ∀ a b : B, MorphismProperty (a ⟶ b))
    (q : StrictPseudofunctor B B') : Prop :=
  q.IsUniversal fun C (_ : Bicategory C) F => F.SendsToIdentities₂ W

/-- `q : B → B'` is the quotient of the strict 2-category `B` by the set `W` of its 1-morphisms: the
universal strict functor to a strict 2-category sending `W` to identity 1-cells.

The source takes the universal strict functor to any bicategory. For the sets `W` of its Lemma 2.94
the two are the same. For other `W` the target of the source's functor, as we read it, may differ from a strict
2-category: where `W` joins objects of `B`, 1-cells become composable that were not, and a bicategory
may compose them associatively only up to isomorphism.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.13, unnumbered
(setup of Lemma 2.94).
Catalogue: qt-def-quotient-of-a-strict-2-category-obtained-by-declaring-a-set. -/
@[nolint unusedArguments]
def IsQuotientByOneCells [Bicategory.Strict B] (W : MorphismProperty B)
    (q : StrictPseudofunctor B B') : Prop :=
  q.IsUniversal fun C (_ : Bicategory C) F => Bicategory.Strict C ∧ F.SendsToIdentities₁ W

end StrictPseudofunctor

namespace Bicategory

/-- The objects of the homotopy category `Ho(B)` of a bicategory `B`: the objects of `B`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
unnumbered, p. 6.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
@[ext]
structure Ho (B : Type u) where
  /-- The underlying object of `B`. -/
  as : B

namespace Ho

variable {B : Type u} [Bicategory.{w, v} B]

/-- The homotopy category `Ho(B)`: a morphism `a ⟶ b` is a class of 1-cells `a ⟶ b` of `B` up to
invertible 2-cells; composition and identities are those of `B` (associative and unital up to the
associator and unitors, hence on the nose on classes).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
unnumbered, p. 6.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
instance : Category.{v} (Ho B) where
  Hom a b := Quotient (isIsomorphicSetoid (a.as ⟶ b.as))
  id a := Quotient.mk _ (𝟙 a.as)
  comp := Quotient.map₂ (· ≫ ·) fun _ f' ⟨i⟩ g _ ⟨j⟩ =>
    ⟨whiskerRightIso i g ≪≫ whiskerLeftIso f' j⟩
  id_comp f := Quotient.inductionOn f fun f => Quotient.sound ⟨λ_ f⟩
  comp_id f := Quotient.inductionOn f fun f => Quotient.sound ⟨ρ_ f⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h => Quotient.sound ⟨α_ f g h⟩

/-- The class in `Ho(B)` of a 1-morphism `f : a ⟶ b` of `B`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
unnumbered, p. 6.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
def homMk {a b : B} (f : a ⟶ b) : (⟨a⟩ : Ho B) ⟶ ⟨b⟩ :=
  Quotient.mk _ f

/-- The class of a composite is the composite of the classes.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
unnumbered, p. 6.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
@[simp]
lemma homMk_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : homMk (f ≫ g) = homMk f ≫ homMk g :=
  rfl

/-- The class of an identity 1-cell is the identity.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology,
unnumbered, p. 6.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
@[simp]
lemma homMk_id (a : B) : homMk (𝟙 a) = 𝟙 (⟨a⟩ : Ho B) :=
  rfl

end Ho

/-- `BZ`: the bicategory with one object, the integers as 1-morphisms (composition is addition,
the identity is `0`) and only identity 2-morphisms.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, p. 14, prose (proof of Theorem 4.1).
Catalogue: qt-con-the-one-object-bicategory-bz. -/
def BZ : Type :=
  @MonoidalSingleObj (Discrete ℤ) _ (Discrete.addMonoidal ℤ)

/-- The bicategory structure of `BZ` (that of `MonoidalSingleObj` for `Discrete ℤ` under `+`).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, p. 14, prose (proof of Theorem 4.1).
Catalogue: qt-con-the-one-object-bicategory-bz. -/
instance : Bicategory BZ :=
  letI := Discrete.addMonoidal ℤ
  inferInstanceAs (Bicategory (MonoidalSingleObj (Discrete ℤ)))

/-- The unique object of `BZ`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, p. 14, prose (proof of Theorem 4.1).
Catalogue: qt-con-the-one-object-bicategory-bz. -/
def BZ.star : BZ :=
  Unit.unit

/-- The 1-morphism of `BZ` given by the integer `n`.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points of group actions
on bicategories, p. 14, prose (proof of Theorem 4.1).
Catalogue: qt-con-the-one-object-bicategory-bz. -/
def BZ.ofInt (n : ℤ) : BZ.star ⟶ BZ.star :=
  Discrete.mk n

/-- The 0-truncation `G''` of a free generating datum `G`: the generating objects of `G`
(`G''₀ = G₀`), no generating 1-cells (`G''₁ = ∅`) and no generating 2-cells (`G''₂ = ∅`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.3, unnumbered, p. 137.
Catalogue: qt-def-0-truncation-of-a-free-generating-datum. -/
def MonoidalGeneratingDatum.zeroTruncation (G : MonoidalGeneratingDatum.{u}) :
    MonoidalGeneratingDatum.{u} where
  trunc₁ :=
    { gen₀ := G.trunc₁.gen₀
      gen₁ := PEmpty
      src := PEmpty.elim
      tgt := PEmpty.elim }
  gen₂ := PEmpty
  src₂ := PEmpty.elim
  tgt₂ := PEmpty.elim
  src_src₂ ζ := ζ.elim
  tgt_src₂ ζ := ζ.elim

end Bicategory

end CategoryTheory
