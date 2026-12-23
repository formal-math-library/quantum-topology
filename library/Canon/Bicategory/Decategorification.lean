/-
The split Grothendieck category of a locally preadditive bicategory.
-/
import Canon.Bicategory.Preadditive
import Canon.KTheory.SplitK0
import Canon.Lemmas.Bicategory.Hcomp

/-!
# Decategorification of an additive 2-category

Let `B` be a locally preadditive bicategory.  Each category of 1-morphisms `a ⟶ b` is completed
by adjoining formal finite direct sums (`Mat_`) and images of idempotents (`Karoubi`).  The
split Grothendieck groups of these completed categories are the morphism groups of a
preadditive category with the objects of `B`: composition is induced by composition of
1-morphisms and the identity of `a` is the class of the identity 1-morphism.

* `CategoryTheory.Bicategory.SplitGrothendieck B`: the objects, a copy of the objects of `B`.
* `CategoryTheory.Bicategory.SplitGrothendieck.category`: the category structure.
* `CategoryTheory.Bicategory.SplitGrothendieck.classOfIdem`, `classOf`: the class of a
  1-morphism with an idempotent 2-endomorphism, and of a 1-morphism.
-/

namespace CategoryTheory.Bicategory

open Bicategory Idempotents KTheory

universe w v u

/-- The objects of the split Grothendieck category of a bicategory `B`: a copy of the type of
objects of `B`.  For a locally preadditive `B` it carries the category structure
`SplitGrothendieck.category`, in which the morphisms from `a` to `b` are the elements of the
split Grothendieck group of the completed category of 1-morphisms from `a` to `b`.

See more: khovanov-lauda-iii p.42
See more: rouquier-2-kac-moody p.46
Convention: only the type of objects, one for each object of the 2-category; the groups of morphisms, the identities and the composition are the category structure SplitGrothendieck.category on this type. -/
structure SplitGrothendieck (B : Type u) where
  /-- The object of `B` that an object of the split Grothendieck category stands for. -/
  as : B

section Composition

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- The biadditive map on split Grothendieck groups induced by composition of 1-morphisms:
it sends `([P], [Q])` to the class of the composite of `P` and `Q`. -/
noncomputable def splitK0Comp (a b c : B) : SplitK0 (Karoubi (Mat_ (a ⟶ b))) →+
    SplitK0 (Karoubi (Mat_ (b ⟶ c))) →+ SplitK0 (Karoubi (Mat_ (a ⟶ c))) :=
  SplitK0.lift (fun P => SplitK0.map (karCompLeft P c)) (by
    rintro P P₁ P₂ ⟨e⟩
    refine SplitK0.hom_ext fun Q => ?_
    have h := congrArg (SplitK0.map (karCompRight a Q)) (SplitK0.of_eq_add_of_iso e)
    rw [map_add, SplitK0.map_of, SplitK0.map_of, SplitK0.map_of] at h
    rw [AddMonoidHom.add_apply, SplitK0.map_of, SplitK0.map_of, SplitK0.map_of]
    exact h)

/-- The composite of two classes is the class of the composite. -/
theorem splitK0Comp_of_of {a b c : B} (P : Karoubi (Mat_ (a ⟶ b)))
    (Q : Karoubi (Mat_ (b ⟶ c))) :
    splitK0Comp a b c (SplitK0.of P) (SplitK0.of Q) = SplitK0.of (karComp P Q) := by
  simp [splitK0Comp, karCompLeft]

/-- The class of the identity 1-morphism is a left unit. -/
theorem splitK0Comp_one_left {a b : B} (y : SplitK0 (Karoubi (Mat_ (a ⟶ b)))) :
    splitK0Comp a a b (SplitK0.of (karOne a)) y = y := by
  have h : splitK0Comp a a b (SplitK0.of (karOne a)) = AddMonoidHom.id _ :=
    SplitK0.hom_ext fun Q => by
      rw [splitK0Comp_of_of]
      exact SplitK0.of_iso (karLeftUnitor Q)
  exact DFunLike.congr_fun h y

/-- The class of the identity 1-morphism is a right unit. -/
theorem splitK0Comp_one_right {a b : B} (x : SplitK0 (Karoubi (Mat_ (a ⟶ b)))) :
    splitK0Comp a b b x (SplitK0.of (karOne b)) = x := by
  have h : (splitK0Comp a b b).flip (SplitK0.of (karOne b)) = AddMonoidHom.id _ :=
    SplitK0.hom_ext fun P => by
      rw [AddMonoidHom.flip_apply, splitK0Comp_of_of]
      exact SplitK0.of_iso (karRightUnitor P)
  exact DFunLike.congr_fun h x

/-- Composition of classes is associative. -/
theorem splitK0Comp_assoc {a b c d : B} (x : SplitK0 (Karoubi (Mat_ (a ⟶ b))))
    (y : SplitK0 (Karoubi (Mat_ (b ⟶ c)))) (z : SplitK0 (Karoubi (Mat_ (c ⟶ d)))) :
    splitK0Comp a c d (splitK0Comp a b c x y) z =
      splitK0Comp a b d x (splitK0Comp b c d y z) := by
  induction x using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx']
  | hof P =>
    induction y using SplitK0.induction_on with
    | h0 => simp
    | hneg y hy => simp [hy]
    | hadd y y' hy hy' => simp [hy, hy']
    | hof Q =>
      induction z using SplitK0.induction_on with
      | h0 => simp
      | hneg z hz => simp [hz]
      | hadd z z' hz hz' => simp [hz, hz']
      | hof R =>
        rw [splitK0Comp_of_of, splitK0Comp_of_of, splitK0Comp_of_of, splitK0Comp_of_of]
        exact SplitK0.of_iso (karAssoc P Q R)

end Composition

namespace SplitGrothendieck

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B]

/-- The split Grothendieck category of a locally preadditive bicategory `B`.  Its objects are
those of `B`.  The morphisms from `a` to `b` form the split Grothendieck group of the additive
category obtained from the category of 1-morphisms `a ⟶ b` by adjoining formal finite direct
sums and then images of idempotents.  The composite `x ≫ y` is induced by composition of
1-morphisms, the class of `P` followed by the class of `Q` being the class of the composite
of `P` and `Q`; the identity of `a` is the class of the identity 1-morphism of `a`.

See more: khovanov-lauda-iii p.42
See more: khovanov-lauda-iii p.43
See more: rouquier-2-kac-moody p.46
Convention: the composite x ≫ y is in diagrammatic order, first x and then y, so the product QP of the sources, with P applied first, is the class of P followed by the class of Q; no grading is assumed, and the action of q by grading shifts is the separate structure SplitGrothendieck.laurentLinear. -/
@[instance_reducible]
noncomputable def category : Category (SplitGrothendieck B) where
  Hom a b := SplitK0 (Karoubi (Mat_ (a.as ⟶ b.as)))
  id a := SplitK0.of (karOne a.as)
  comp x y := splitK0Comp _ _ _ x y
  id_comp y := splitK0Comp_one_left y
  comp_id x := splitK0Comp_one_right x
  assoc x y z := splitK0Comp_assoc x y z

noncomputable instance instCategory : Category (SplitGrothendieck B) :=
  category B

noncomputable instance instAddCommGroupHom (a b : SplitGrothendieck B) : AddCommGroup (a ⟶ b) :=
  SplitK0.instAddCommGroup _

noncomputable instance instPreadditive : Preadditive (SplitGrothendieck B) where
  homGroup a b := instAddCommGroupHom B a b
  add_comp _ _ _ x x' y := by
    show splitK0Comp _ _ _ _ _ = splitK0Comp _ _ _ _ _ + splitK0Comp _ _ _ _ _
    simp
  comp_add _ _ _ x y y' := by
    show splitK0Comp _ _ _ _ _ = splitK0Comp _ _ _ _ _ + splitK0Comp _ _ _ _ _
    simp

variable {B}

/-- The class in the split Grothendieck category of a 1-morphism `f : a ⟶ b` together with an
idempotent 2-endomorphism `e`, that is, of the direct summand of `f` cut out by `e`; it is a
morphism from `a` to `b`.

See more: khovanov-lauda-iii p.42 -/
noncomputable def classOfIdem {a b : B} (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e) :
    (mk a : SplitGrothendieck B) ⟶ mk b :=
  SplitK0.of
    { X := (Mat_.embedding (a ⟶ b)).obj f
      p := (Mat_.embedding (a ⟶ b)).map e
      idem := by rw [← Functor.map_comp, he] }

/-- The class in the split Grothendieck category of a 1-morphism `f : a ⟶ b`: the class of `f`
with the identity idempotent, a morphism from `a` to `b` as every `classOfIdem f e he` is. -/
noncomputable def classOf {a b : B} (f : a ⟶ b) :=
  classOfIdem f (𝟙 f) (Category.id_comp _)

end SplitGrothendieck

end CategoryTheory.Bicategory
