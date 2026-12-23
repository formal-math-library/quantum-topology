/-
Tests for the split Grothendieck category of a locally preadditive bicategory.
-/
import Canon.Bicategory.Decategorification
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.Preadditive
import Canon.Lemmas.Bicategory.SplitGrothendieckRing
import Canon.Lemmas.KTheory.SplitK0

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory Idempotents KTheory Limits

section Objects

variable {B : Type u}

/-- An object of the split Grothendieck category is determined by the object of `B` that it
stands for. -/
theorem splitGrothendieck_as_injective :
    Function.Injective (SplitGrothendieck.as : SplitGrothendieck B → B) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg SplitGrothendieck.mk h

/-- The objects of the split Grothendieck category are those of `B`, each once:
`SplitGrothendieck.mk` is a bijection from the objects of `B`. -/
theorem splitGrothendieck_mk_bijective :
    Function.Bijective (SplitGrothendieck.mk : B → SplitGrothendieck B) :=
  ⟨fun _ _ h => congrArg SplitGrothendieck.as h, fun x => ⟨x.as, rfl⟩⟩

/-- The objects of the split Grothendieck category of the 2-category `A` of a Kac-Moody
algebra are the weights, each once: sending an object to the weight it stands for is a
bijection onto the weight lattice. -/
theorem splitGrothendieck_kacMoody_weight_bijective {I : Type u} {X : Type v} [AddCommGroup X]
    (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) :
    Function.Bijective fun x : SplitGrothendieck (KacMoody.A k α h Q) =>
      PresentedBicategory.as x.as :=
  ⟨fun x y e => by
    obtain ⟨a⟩ := x
    obtain ⟨b⟩ := y
    have hab : a = b := (PresentedBicategory.mk_as a).symm.trans
      ((congrArg PresentedBicategory.mk e).trans (PresentedBicategory.mk_as b))
    rw [hab], fun lam => ⟨⟨KacMoody.A.obj k α h Q lam⟩, rfl⟩⟩

/-- The split Grothendieck category of the one-object bicategory of a ring `R` has only one
object, so that it is a ring: the ring of endomorphisms of that object. -/
theorem splitGrothendieck_ringBicat_eq (R : Type u) (x y : SplitGrothendieck (RingBicat R)) :
    x = y := by
  obtain ⟨⟨⟩⟩ := x
  obtain ⟨⟨⟩⟩ := y
  rfl

end Objects

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

omit [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] in
/-- The objects of `SplitGrothendieck B` correspond to the objects of `B`. -/
theorem splitGrothendieck_as_bijective :
    Function.Bijective (SplitGrothendieck.as : SplitGrothendieck B → B) :=
  ⟨fun a b h => by
    cases a
    cases b
    cases h
    rfl, fun b => ⟨⟨b⟩, rfl⟩⟩

/-- The category structure on `SplitGrothendieck B` found by instance search is
`SplitGrothendieck.category`. -/
theorem splitGrothendieck_instCategory_eq :
    (inferInstance : Category (SplitGrothendieck B)) = SplitGrothendieck.category B :=
  rfl

/-- The morphisms from `a` to `b` are the elements of the split Grothendieck group of the
category of 1-morphisms from `a` to `b`, completed by formal direct sums and images of
idempotents. -/
theorem splitGrothendieck_hom_eq (a b : SplitGrothendieck B) :
    (a ⟶ b) = SplitK0 (Karoubi (Mat_ (a.as ⟶ b.as))) :=
  rfl

/-- The composite of the classes of two 1-morphisms is the class of their composite. -/
theorem splitGrothendieck_classOf_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    SplitGrothendieck.classOf f ≫ SplitGrothendieck.classOf g =
      SplitGrothendieck.classOf (f ≫ g) :=
  SplitGrothendieck.classOf_comp f g

/-- The class of the identity 1-morphism is the identity. -/
theorem splitGrothendieck_classOf_id (a : B) :
    SplitGrothendieck.classOf (𝟙 a) = 𝟙 (SplitGrothendieck.mk a) :=
  SplitGrothendieck.classOf_id a

/-- The composite of the classes of two direct summands is the class of the direct summand of
the composite 1-morphism cut out by the horizontal composite of the two idempotents. -/
theorem splitGrothendieck_classOfIdem_comp {a b c : B} (f : a ⟶ b) (e : f ⟶ f)
    (he : e ≫ e = e) (g : b ⟶ c) (e' : g ⟶ g) (he' : e' ≫ e' = e')
    (hee' : (e ▷ g ≫ f ◁ e') ≫ (e ▷ g ≫ f ◁ e') = e ▷ g ≫ f ◁ e') :
    SplitGrothendieck.classOfIdem f e he ≫ SplitGrothendieck.classOfIdem g e' he' =
      SplitGrothendieck.classOfIdem (f ≫ g) (e ▷ g ≫ f ◁ e') hee' :=
  SplitGrothendieck.classOfIdem_comp f e he g e' he'

/-- The class of a 1-morphism is the class of its summand cut out by the identity. -/
theorem splitGrothendieck_classOfIdem_id {a b : B} (f : a ⟶ b) (h : 𝟙 f ≫ 𝟙 f = 𝟙 f) :
    SplitGrothendieck.classOfIdem f (𝟙 f) h = SplitGrothendieck.classOf f :=
  rfl

/-- The summand cut out by the zero idempotent has class zero. -/
theorem splitGrothendieck_classOfIdem_zero {a b : B} (f : a ⟶ b)
    (h : (0 : f ⟶ f) ≫ 0 = 0) : SplitGrothendieck.classOfIdem f 0 h = 0 := by
  have h1 := SplitGrothendieck.classOfIdem_add f 0 0 h h h h
  have h2 : SplitGrothendieck.classOfIdem f (0 + 0) (by simp) =
      SplitGrothendieck.classOfIdem f 0 h :=
    SplitGrothendieck.classOfIdem_congr f (add_zero 0) _ _
  rw [h2] at h1
  exact (add_eq_left.1 h1.symm)

/-- The class of the summand cut out by a sum of two orthogonal idempotents is the sum of the
classes of the two summands. -/
theorem splitGrothendieck_classOfIdem_add {a b : B} (f : a ⟶ b) (e₁ e₂ : f ⟶ f)
    (he₁ : e₁ ≫ e₁ = e₁) (he₂ : e₂ ≫ e₂ = e₂) (h₁₂ : e₁ ≫ e₂ = 0) (h₂₁ : e₂ ≫ e₁ = 0)
    (he : (e₁ + e₂) ≫ (e₁ + e₂) = e₁ + e₂) :
    SplitGrothendieck.classOfIdem f (e₁ + e₂) he =
      SplitGrothendieck.classOfIdem f e₁ he₁ + SplitGrothendieck.classOfIdem f e₂ he₂ :=
  SplitGrothendieck.classOfIdem_add f e₁ e₂ he₁ he₂ h₁₂ h₂₁

/-- An idempotent splits the class of a 1-morphism into the classes of its image and of the
image of the complementary idempotent. -/
theorem splitGrothendieck_classOf_eq_add {a b : B} (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e)
    (he' : (𝟙 f - e) ≫ (𝟙 f - e) = 𝟙 f - e) :
    SplitGrothendieck.classOf f =
      SplitGrothendieck.classOfIdem f e he + SplitGrothendieck.classOfIdem f (𝟙 f - e) he' := by
  rw [← SplitGrothendieck.classOfIdem_add f e (𝟙 f - e) he he'
    (by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self])
    (by rw [Preadditive.sub_comp, Category.id_comp, he, sub_self])]
  exact SplitGrothendieck.classOfIdem_congr f (by abel) _ _

/-- Isomorphic 1-morphisms have the same class. -/
theorem splitGrothendieck_classOf_eq_of_iso {a b : B} {f g : a ⟶ b} (i : f ≅ g) :
    SplitGrothendieck.classOf f = SplitGrothendieck.classOf g :=
  SplitGrothendieck.classOf_eq_of_iso i

/-- Two direct summands that are isomorphic, through 2-morphisms `η` and `θ` that compose to
the two idempotents, have the same class. -/
theorem splitGrothendieck_classOfIdem_eq_of_factor {a b : B} {f g : a ⟶ b} {e : f ⟶ f}
    {e' : g ⟶ g} (he : e ≫ e = e) (he' : e' ≫ e' = e') (η : f ⟶ g) (θ : g ⟶ f)
    (h₁ : η ≫ θ = e) (h₂ : θ ≫ η = e') :
    SplitGrothendieck.classOfIdem f e he = SplitGrothendieck.classOfIdem g e' he' :=
  SplitGrothendieck.classOfIdem_eq_of_factor he he' η θ h₁ h₂

/-- Composition in the split Grothendieck category is additive in each variable. -/
theorem splitGrothendieck_comp_biadditive {a b c : SplitGrothendieck B} (x x' : a ⟶ b)
    (y y' : b ⟶ c) :
    (x + x') ≫ y = x ≫ y + x' ≫ y ∧ x ≫ (y + y') = x ≫ y + x ≫ y' :=
  ⟨Preadditive.add_comp _ _ _ x x' y, Preadditive.comp_add _ _ _ x y y'⟩

/-- Every morphism of the split Grothendieck category is a difference of classes of objects of
the completed category of 1-morphisms. -/
theorem splitGrothendieck_exists_of_sub_of {a b : SplitGrothendieck B} (x : a ⟶ b) :
    ∃ P Q : Karoubi (Mat_ (a.as ⟶ b.as)), x = SplitK0.of P - SplitK0.of Q :=
  SplitK0.exists_of_sub_of x

end General

section Ring

variable (R : Type u) [CommRing R]

/-- The trace on the split Grothendieck category of the one-object bicategory of a commutative
ring `R`: an additive map from the endomorphisms of the object to `R` that takes the class of
the summand of the 1-morphism cut out by an idempotent `e` of `R` to `e`. -/
theorem ringBicat_exists_trace :
    ∃ χ : ((SplitGrothendieck.mk (RingBicat.star R) : SplitGrothendieck (RingBicat R)) ⟶
        SplitGrothendieck.mk (RingBicat.star R)) →+ R,
      ∀ (e : R) (he : RingBicat.cell e ≫ RingBicat.cell e = RingBicat.cell e),
        χ (SplitGrothendieck.classOfIdem (RingBicat.one R) (RingBicat.cell e) he) = e := by
  let τ : ∀ X : RingBicat.star R ⟶ RingBicat.star R, (X ⟶ X) →+ R := fun _ => AddMonoidHom.id R
  have hτ : ∀ {X Y : RingBicat.star R ⟶ RingBicat.star R} (f : X ⟶ Y) (g : Y ⟶ X),
      τ X (f ≫ g) = τ Y (g ≫ f) := fun f g => mul_comm (f : R) g
  refine ⟨SplitK0.matTraceHom τ hτ, fun e he => ?_⟩
  rw [SplitGrothendieck.classOfIdem_eq]
  erw [SplitK0.matTraceHom_of]
  show ∑ _i : PUnit, e = e
  exact Fintype.sum_unique _

/-- In the split Grothendieck category of the one-object bicategory of `ℤ`, no nonzero multiple
of the identity vanishes. -/
theorem ringBicat_int_zsmul_id_ne_zero (n : ℤ) (hn : n ≠ 0) :
    n • 𝟙 (SplitGrothendieck.mk (RingBicat.star ℤ) : SplitGrothendieck (RingBicat ℤ)) ≠ 0 := by
  obtain ⟨χ, hχ⟩ := ringBicat_exists_trace ℤ
  intro h
  have h1 := congrArg χ h
  rw [map_zsmul, map_zero, ← SplitGrothendieck.classOf_id] at h1
  have h2 := hχ 1 (mul_one (1 : ℤ))
  have h3 : χ (SplitGrothendieck.classOf (𝟙 (RingBicat.star ℤ))) = 1 := h2
  rw [h3] at h1
  simp at h1
  exact hn h1

/-- In the one-object bicategory of the ring `ℤ × ℤ`, the idempotent `(1, 0)` cuts the
1-morphism into two summands whose classes are neither zero nor the class of the whole
1-morphism. -/
theorem ringBicat_prod_classOfIdem_ne
    (he : RingBicat.cell ((1, 0) : ℤ × ℤ) ≫ RingBicat.cell (1, 0) = RingBicat.cell (1, 0)) :
    SplitGrothendieck.classOfIdem (RingBicat.one (ℤ × ℤ)) (RingBicat.cell (1, 0)) he ≠ 0 ∧
      SplitGrothendieck.classOfIdem (RingBicat.one (ℤ × ℤ)) (RingBicat.cell (1, 0)) he ≠
        SplitGrothendieck.classOf (RingBicat.one (ℤ × ℤ)) := by
  obtain ⟨χ, hχ⟩ := ringBicat_exists_trace (ℤ × ℤ)
  have h1 := hχ (1, 0) he
  have h2 : χ (SplitGrothendieck.classOf (RingBicat.one (ℤ × ℤ))) = (1, 1) :=
    hχ (1, 1) (mul_one ((1, 1) : ℤ × ℤ))
  constructor
  · intro h
    rw [h, map_zero] at h1
    exact absurd h1 (by decide)
  · intro h
    rw [h, h2] at h1
    exact absurd h1 (by decide)

end Ring

section Direction

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- The morphisms of the split Grothendieck category run in the direction of the 1-morphisms:
when `B` has no 1-morphism from `a` to `b`, zero is the only morphism from `a` to `b` of the
split Grothendieck category, whatever 1-morphisms there are from `b` to `a`. -/
theorem splitGrothendieck_subsingleton_hom_of_isEmpty (a b : B) [IsEmpty (a ⟶ b)] :
    Subsingleton ((SplitGrothendieck.mk a : SplitGrothendieck B) ⟶ SplitGrothendieck.mk b) :=
  SplitGrothendieck.subsingleton_hom_of_isEmpty a b

/-- The bicategory `ArrowBicat ℤ` has a 1-morphism from its first object to the second and
none from the second to the first.  In its split Grothendieck category zero is the only
morphism from the second object to the first, and there is a non-zero morphism from the first
object to the second: the class of the 1-morphism. -/
theorem splitGrothendieck_arrowBicat_hom :
    IsEmpty (ArrowBicat.tgt ℤ ⟶ ArrowBicat.src ℤ) ∧
      Nonempty (ArrowBicat.src ℤ ⟶ ArrowBicat.tgt ℤ) ∧
      Subsingleton ((SplitGrothendieck.mk (ArrowBicat.tgt ℤ) :
        SplitGrothendieck (ArrowBicat ℤ)) ⟶ SplitGrothendieck.mk (ArrowBicat.src ℤ)) ∧
      ∃ x : (SplitGrothendieck.mk (ArrowBicat.src ℤ) : SplitGrothendieck (ArrowBicat ℤ)) ⟶
        SplitGrothendieck.mk (ArrowBicat.tgt ℤ), x ≠ 0 := by
  refine ⟨inferInstance, ⟨ArrowBicat.arrow ℤ⟩,
    SplitGrothendieck.subsingleton_hom_of_isEmpty _ _,
    SplitGrothendieck.classOf (ArrowBicat.arrow ℤ), fun h => ?_⟩
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace (a := ArrowBicat.src ℤ)
    (b := ArrowBicat.tgt ℤ) (fun _ => AddMonoidHom.id ℤ) (fun η θ => Int.mul_comm η θ)
  have h1 := hχ (ArrowBicat.arrow ℤ) (𝟙 _) (Category.id_comp _)
  have h2 : χ (SplitGrothendieck.classOf (ArrowBicat.arrow ℤ)) = 0 := by rw [h, map_zero]
  exact one_ne_zero (h1.symm.trans h2)

end Direction

section Complete

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
  [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- When the categories of 1-morphisms of `B` already have finite direct sums and images of
idempotents, completing them changes nothing: the morphisms from `a` to `b` of the split
Grothendieck category are the elements of the split Grothendieck group of the category of
1-morphisms from `a` to `b`, the class of a 1-morphism corresponding to its class. -/
theorem splitGrothendieck_hom_equiv_of_complete (a b : B) :
    ∃ φ : SplitK0 (a ⟶ b) ≃+
        ((SplitGrothendieck.mk a : SplitGrothendieck B) ⟶ SplitGrothendieck.mk b),
      ∀ f : a ⟶ b, φ (SplitK0.of f) = SplitGrothendieck.classOf f :=
  SplitGrothendieck.exists_splitK0_equiv a b

open GradedSplitGrothendieckRing in
/-- **The split Grothendieck ring** of a graded `B` is the direct sum of the groups of morphisms of
the split Grothendieck category: the class of a 1-morphism corresponds to its class, and the product
of two classes in the ring is their composite in the category, the second factor applied first. -/
theorem splitGrothendieck_ring_mul_eq_comp [∀ a b : B, HasShift (a ⟶ b) ℤ]
    [∀ (a b : B) (n : ℤ), (shiftFunctor (a ⟶ b) n).Additive] [Fact (CompCommShift B)] :
    ∃ φ : ∀ a b : B, GradedSplitGrothendieckGroup (a ⟶ b) ≃+
        ((SplitGrothendieck.mk a : SplitGrothendieck B) ⟶ SplitGrothendieck.mk b),
      (∀ (a b : B) (f : a ⟶ b),
        φ a b (GradedSplitGrothendieckGroup.of f) = SplitGrothendieck.classOf f) ∧
      ∀ (a b c : B) (x : GradedSplitGrothendieckGroup (a ⟶ b))
        (y : GradedSplitGrothendieckGroup (b ⟶ c)),
        ι b c y * ι a b x = ι a c ((φ a c).symm (φ a b x ≫ φ b c y)) :=
  SplitGrothendieck.exists_gradedSplitGrothendieckRing_equiv

end Complete

section Named

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- In `SplitGrothendieck.category B` the morphisms from `a` to `b` are the elements of the split
Grothendieck group of the category of 1-morphisms from `a` to `b`, completed by formal direct
sums and images of idempotents. -/
theorem splitGrothendieck_category_hom_eq (a b : SplitGrothendieck B) :
    @Quiver.Hom _ (SplitGrothendieck.category B).toQuiver a b =
      SplitK0 (Karoubi (Mat_ (a.as ⟶ b.as))) :=
  rfl

/-- The identity of `a` in `SplitGrothendieck.category B` is the class of the identity
1-morphism of `a`. -/
theorem splitGrothendieck_category_id_eq (a : B) :
    @CategoryStruct.id _ (SplitGrothendieck.category B).toCategoryStruct
        (SplitGrothendieck.mk a) =
      SplitGrothendieck.classOf (𝟙 a) :=
  (SplitGrothendieck.classOf_id a).symm

/-- Composition in `SplitGrothendieck.category B` is in diagrammatic order: the class of `f`
followed by the class of `g` is the class of the composite 1-morphism `f ≫ g`. -/
theorem splitGrothendieck_category_comp_classOf {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct _ _ _
        (SplitGrothendieck.classOf f) (SplitGrothendieck.classOf g) =
      SplitGrothendieck.classOf (f ≫ g) :=
  SplitGrothendieck.classOf_comp f g

/-- Composition in `SplitGrothendieck.category B` of the classes of two direct summands: the
class of the summand of the composite 1-morphism cut out by the horizontal composite of the two
idempotents. -/
theorem splitGrothendieck_category_comp_classOfIdem {a b c : B} (f : a ⟶ b) (e : f ⟶ f)
    (he : e ≫ e = e) (g : b ⟶ c) (e' : g ⟶ g) (he' : e' ≫ e' = e')
    (hee' : (e ▷ g ≫ f ◁ e') ≫ (e ▷ g ≫ f ◁ e') = e ▷ g ≫ f ◁ e') :
    @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct _ _ _
        (SplitGrothendieck.classOfIdem f e he) (SplitGrothendieck.classOfIdem g e' he') =
      SplitGrothendieck.classOfIdem (f ≫ g) (e ▷ g ≫ f ◁ e') hee' :=
  SplitGrothendieck.classOfIdem_comp f e he g e' he'

/-- Composition in `SplitGrothendieck.category B` is additive in each variable, for the addition
of the split Grothendieck groups. -/
theorem splitGrothendieck_category_comp_biadditive {a b c : SplitGrothendieck B}
    (x x' : SplitK0 (Karoubi (Mat_ (a.as ⟶ b.as))))
    (y y' : SplitK0 (Karoubi (Mat_ (b.as ⟶ c.as)))) :
    @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct a b c (x + x') y =
        @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct a b c x y +
          @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct a b c x' y ∧
      @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct a b c x (y + y') =
        @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct a b c x y +
          @CategoryStruct.comp _ (SplitGrothendieck.category B).toCategoryStruct a b c x y' :=
  splitGrothendieck_comp_biadditive (a := a) (b := b) (c := c) x x' y y'

/-- When `B` has no 1-morphism from `a` to `b`, zero is the only morphism from `a` to `b` of
`SplitGrothendieck.category B`. -/
theorem splitGrothendieck_category_subsingleton_hom_of_isEmpty (a b : B) [IsEmpty (a ⟶ b)] :
    Subsingleton (@Quiver.Hom _ (SplitGrothendieck.category B).toQuiver
      (SplitGrothendieck.mk a) (SplitGrothendieck.mk b)) :=
  SplitGrothendieck.subsingleton_hom_of_isEmpty a b

end Named

section NamedExamples

/-- In `SplitGrothendieck.category (RingBicat ℤ)`, the split Grothendieck category of the
one-object bicategory of `ℤ`, no nonzero multiple of the identity of the object vanishes. -/
theorem splitGrothendieck_category_ringBicat_int_zsmul_id_ne_zero (n : ℤ) (hn : n ≠ 0) :
    n • @CategoryStruct.id _ (SplitGrothendieck.category (RingBicat ℤ)).toCategoryStruct
        (SplitGrothendieck.mk (RingBicat.star ℤ)) ≠ 0 :=
  ringBicat_int_zsmul_id_ne_zero n hn

/-- In `SplitGrothendieck.category (RingBicat (ℤ × ℤ))` the identity of the object is the sum
of the classes of the two summands cut out by the idempotents `(1, 0)` and `(0, 1)`, and it is
not the class of the first summand alone. -/
theorem splitGrothendieck_category_ringBicat_prod_id_eq
    (he : RingBicat.cell ((1, 0) : ℤ × ℤ) ≫ RingBicat.cell (1, 0) = RingBicat.cell (1, 0))
    (he' : RingBicat.cell ((0, 1) : ℤ × ℤ) ≫ RingBicat.cell (0, 1) = RingBicat.cell (0, 1)) :
    @CategoryStruct.id _ (SplitGrothendieck.category (RingBicat (ℤ × ℤ))).toCategoryStruct
          (SplitGrothendieck.mk (RingBicat.star (ℤ × ℤ))) =
        SplitGrothendieck.classOfIdem (RingBicat.one (ℤ × ℤ)) (RingBicat.cell (1, 0)) he +
          SplitGrothendieck.classOfIdem (RingBicat.one (ℤ × ℤ)) (RingBicat.cell (0, 1)) he' ∧
      @CategoryStruct.id _ (SplitGrothendieck.category (RingBicat (ℤ × ℤ))).toCategoryStruct
          (SplitGrothendieck.mk (RingBicat.star (ℤ × ℤ))) ≠
        SplitGrothendieck.classOfIdem (RingBicat.one (ℤ × ℤ)) (RingBicat.cell (1, 0)) he := by
  have h0 : @CategoryStruct.id _
      (SplitGrothendieck.category (RingBicat (ℤ × ℤ))).toCategoryStruct
        (SplitGrothendieck.mk (RingBicat.star (ℤ × ℤ))) =
      SplitGrothendieck.classOf (RingBicat.one (ℤ × ℤ)) :=
    (SplitGrothendieck.classOf_id (RingBicat.star (ℤ × ℤ))).symm
  rw [h0]
  have h12 : RingBicat.cell ((1, 0) : ℤ × ℤ) ≫ RingBicat.cell (0, 1) = 0 :=
    show ((1, 0) : ℤ × ℤ) * (0, 1) = 0 from rfl
  have h21 : RingBicat.cell ((0, 1) : ℤ × ℤ) ≫ RingBicat.cell (1, 0) = 0 :=
    show ((0, 1) : ℤ × ℤ) * (1, 0) = 0 from rfl
  have hsum : 𝟙 (RingBicat.one (ℤ × ℤ)) = RingBicat.cell ((1, 0) : ℤ × ℤ) + RingBicat.cell (0, 1) :=
    show (1 : ℤ × ℤ) = (1, 0) + (0, 1) from rfl
  refine ⟨?_, fun h => (ringBicat_prod_classOfIdem_ne he).2 h.symm⟩
  rw [← SplitGrothendieck.classOfIdem_add _ _ _ he he' h12 h21]
  exact SplitGrothendieck.classOfIdem_congr _ hsum _ _

/-- In `SplitGrothendieck.category (ArrowBicat ℤ)` zero is the only morphism from the second
object to the first, and there is a non-zero morphism from the first object to the second: the
morphisms run in the direction of the 1-morphisms. -/
theorem splitGrothendieck_category_arrowBicat_hom :
    Subsingleton (@Quiver.Hom _ (SplitGrothendieck.category (ArrowBicat ℤ)).toQuiver
        (SplitGrothendieck.mk (ArrowBicat.tgt ℤ)) (SplitGrothendieck.mk (ArrowBicat.src ℤ))) ∧
      ∃ x : @Quiver.Hom _ (SplitGrothendieck.category (ArrowBicat ℤ)).toQuiver
        (SplitGrothendieck.mk (ArrowBicat.src ℤ)) (SplitGrothendieck.mk (ArrowBicat.tgt ℤ)),
        x ≠ 0 :=
  ⟨splitGrothendieck_arrowBicat_hom.2.2.1, splitGrothendieck_arrowBicat_hom.2.2.2⟩

end NamedExamples

section Units

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- The classes `[1_a]` of the identity 1-morphisms are idempotents of the split Grothendieck
category, and they are units for the product: `[1_a] x = x = x [1_b]` for every morphism `x`
from `a` to `b`. -/
theorem splitGrothendieck_classOf_id_comp {a b : B}
    (x : (SplitGrothendieck.mk a : SplitGrothendieck B) ⟶ SplitGrothendieck.mk b) :
    SplitGrothendieck.classOf (𝟙 a) ≫ SplitGrothendieck.classOf (𝟙 a) =
        SplitGrothendieck.classOf (𝟙 a) ∧
      SplitGrothendieck.classOf (𝟙 a) ≫ x = x ∧ x ≫ SplitGrothendieck.classOf (𝟙 b) = x := by
  rw [SplitGrothendieck.classOf_id, SplitGrothendieck.classOf_id]
  exact ⟨Category.id_comp _, Category.id_comp _, Category.comp_id _⟩

end Units

section RingTrace

variable (R : Type u) [CommRing R]

/-- The trace of the one-object bicategory of a commutative ring `R` is multiplicative. -/
theorem ringBicat_trace_comp :
    ∃ χ : ((SplitGrothendieck.mk (RingBicat.star R) : SplitGrothendieck (RingBicat R)) ⟶
        SplitGrothendieck.mk (RingBicat.star R)) →+ R,
      (∀ (e : R) (he : RingBicat.cell e ≫ RingBicat.cell e = RingBicat.cell e),
        χ (SplitGrothendieck.classOfIdem (RingBicat.one R) (RingBicat.cell e) he) = e) ∧
      χ (𝟙 _) = 1 ∧ ∀ x y, χ (x ≫ y) = χ x * χ y := by
  let τ : ∀ X : RingBicat.star R ⟶ RingBicat.star R, (X ⟶ X) →+ R := fun _ => AddMonoidHom.id R
  have hτ : ∀ {X Y : RingBicat.star R ⟶ RingBicat.star R} (f : X ⟶ Y) (g : Y ⟶ X),
      τ X (f ≫ g) = τ Y (g ≫ f) := fun f g => mul_comm (f : R) g
  have hidem : ∀ (e : R) (he : RingBicat.cell e ≫ RingBicat.cell e = RingBicat.cell e),
      SplitK0.matTraceHom τ hτ
        (SplitGrothendieck.classOfIdem (RingBicat.one R) (RingBicat.cell e) he) = e := by
    intro e he
    rw [SplitGrothendieck.classOfIdem_eq]
    erw [SplitK0.matTraceHom_of]
    show ∑ _i : PUnit, e = e
    exact Fintype.sum_unique _
  have hof : ∀ P Q : Karoubi (Mat_ (RingBicat.star R ⟶ RingBicat.star R)),
      SplitK0.matTraceHom τ hτ (SplitK0.of (karComp P Q)) =
        SplitK0.matTraceHom τ hτ (SplitK0.of P) * SplitK0.matTraceHom τ hτ (SplitK0.of Q) := by
    intro P Q
    rw [SplitK0.matTraceHom_of, SplitK0.matTraceHom_of, SplitK0.matTraceHom_of]
    show ∑ p : P.X.ι × Q.X.ι, ((P.p p.1 p.1 : R) * (Q.p p.2 p.2 : R)) =
      (∑ i, (P.p i i : R)) * ∑ j, (Q.p j j : R)
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine ⟨SplitK0.matTraceHom τ hτ, hidem, ?_, ?_⟩
  · rw [← SplitGrothendieck.classOf_id]
    exact hidem 1 (mul_one (1 : R))
  · intro x y
    induction x using SplitK0.induction_on with
    | h0 => rw [Limits.zero_comp, map_zero, zero_mul]
    | hneg x hx => rw [Preadditive.neg_comp, map_neg, map_neg, hx, neg_mul]
    | hadd x x' hx hx' => rw [Preadditive.add_comp, map_add, map_add, hx, hx', add_mul]
    | hof P =>
      induction y using SplitK0.induction_on with
      | h0 => rw [Limits.comp_zero, map_zero, mul_zero]
      | hneg y hy => rw [Preadditive.comp_neg, map_neg, map_neg, hy, mul_neg]
      | hadd y y' hy hy' => rw [Preadditive.comp_add, map_add, map_add, hy, hy', mul_add]
      | hof Q =>
        rw [SplitGrothendieck.of_comp_of]
        exact hof P Q

end RingTrace

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- In the split Grothendieck category of the bicategory of shifted 1-morphisms of a graded
bicategory, the product of the classes of `f{s}` and `g{t}` is the class of `(f ≫ g){s + t}`:
with `q` for the grading shift, `q^s [f] · q^t [g] = q^(s + t) [f ≫ g]`. -/
theorem splitGrothendieck_classOf_shift_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (s t : ℤ) :
    SplitGrothendieck.classOf (Shifted.shift f s) ≫ SplitGrothendieck.classOf (Shifted.shift g t) =
      SplitGrothendieck.classOf (Shifted.shift (f ≫ g) (s + t)) :=
  SplitGrothendieck.classOf_comp _ _

/-- The variable `T` of the Laurent polynomials acts on the split Grothendieck category of the
bicategory of shifted 1-morphisms by the grading shift, `T • [f{t}] = [f{t + 1}]`, and the
composition is bilinear over the Laurent polynomials. -/
theorem splitGrothendieck_laurent_smul_comp {a b c : B} (f : a ⟶ b) (t : ℤ)
    (r : LaurentPolynomial ℤ)
    (x : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b))
    (y : (SplitGrothendieck.mk (Shifted.mk b) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk c)) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • SplitGrothendieck.classOf (Shifted.shift f t) =
        SplitGrothendieck.classOf (Shifted.shift f (t + 1)) ∧
      (r • x) ≫ y = r • (x ≫ y) ∧ x ≫ (r • y) = r • (x ≫ y) :=
  ⟨SplitGrothendieck.T_one_smul_classOf f t, Linear.smul_comp _ _ _ r x y,
    Linear.comp_smul _ _ _ x r y⟩

end Graded

end CategoryTheory.Bicategory
