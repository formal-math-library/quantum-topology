/-
Transporting a property of morphisms between chosen objects to all morphisms.
-/
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Transported properties

In a category let `Z` be a family of objects, `P` a property of the morphisms between members of
the family and `D` a property of morphisms, such that every object is identified with a member by
morphisms with `D`.  A morphism has `P` after transport when all its translates by such
morphisms have `P`.  This is how a statement about the bordisms between standard surfaces is
proved by induction over bordisms between arbitrary ones: a bordism is cut at levels which are
only diffeomorphic to standard surfaces.

## Main definitions

* `BordismPresentation.Generation.Transported Z D P x`: all translates of `x` have `P`.

## Main results

* `Transported.comp`, `Transported.of_mem`, `Transported.of_forall`,
  `Transported.of_reverse`: the closure properties used in the induction.
* `Transported.apply`: a transported property holds of a morphism between members of the family.
* `property_of_handles`: the whole induction over translates, elementary morphisms and their
  reverses.
-/

universe w v u

open CategoryTheory

namespace BordismPresentation.Generation

variable {C : Type u} [Category.{v} C] {ι : Type w}

/-- The translates of `x` to morphisms between members of the family `Z`, by morphisms with `D`,
all have the property `P`. -/
def Transported (Z : ι → C) (D : MorphismProperty C) (P : ∀ i j, (Z i ⟶ Z j) → Prop) {L L' : C}
    (x : L ⟶ L') : Prop :=
  ∀ (i j : ι) (a : Z i ⟶ L) (b : L' ⟶ Z j), D a → D b → P i j (a ≫ x ≫ b)

variable {Z : ι → C} {D : MorphismProperty C} {P : ∀ i j, (Z i ⟶ Z j) → Prop} {L L' L'' : C}

namespace Transported

/-- A transported property holds of the morphism itself between members of the family. -/
theorem apply [D.ContainsIdentities] {i j : ι} {x : Z i ⟶ Z j} (h : Transported Z D P x) :
    P i j x := by
  simpa using h i j (𝟙 _) (𝟙 _) (D.id_mem _) (D.id_mem _)

/-- A property closed under composition is closed under composition after transport, when every
object is identified with a member of the family. -/
theorem comp (hcover : ∀ L : C, ∃ (i : ι) (e : L ≅ Z i), D e.hom ∧ D e.inv)
    (hP : ∀ {i j k : ι} {f : Z i ⟶ Z j} {g : Z j ⟶ Z k}, P i j f → P j k g → P i k (f ≫ g))
    {x : L ⟶ L'} {y : L' ⟶ L''} (hx : Transported Z D P x) (hy : Transported Z D P y) :
    Transported Z D P (x ≫ y) := by
  intro i j a b ha hb
  obtain ⟨k, e, he, he'⟩ := hcover L'
  simpa using hP (hx i k a e.hom ha he) (hy k j e.inv b he' hb)

/-- A morphism with `D` has the transported property, when every such morphism between members
of the family has `P`. -/
theorem of_mem [D.IsStableUnderComposition]
    (hD : ∀ {i j : ι} {f : Z i ⟶ Z j}, D f → P i j f) {x : L ⟶ L'} (hx : D x) :
    Transported Z D P x :=
  fun _ _ _ _ ha hb => hD (D.comp_mem _ _ ha (D.comp_mem _ _ hx hb))

/-- A morphism with a property `H` which is stable under translation has the transported
property, when every morphism between members of the family with `H` has `P`. -/
theorem of_forall {H : MorphismProperty C}
    (hstable : ∀ {L L' : C} {x : L ⟶ L'} {i j : ι} (a : Z i ⟶ L) (b : L' ⟶ Z j),
      D a → D b → H x → H (a ≫ x ≫ b))
    (hH : ∀ {i j : ι} {f : Z i ⟶ Z j}, H f → P i j f) {x : L ⟶ L'} (hx : H x) :
    Transported Z D P x :=
  fun _ _ a b ha hb => hH (hstable a b ha hb hx)

/-- If a contravariant involution `R` which fixes the objects keeps `D` and `P`, a morphism has
the transported property as soon as its image has. -/
theorem of_reverse (R : ∀ {L L' : C}, (L ⟶ L') → (L' ⟶ L))
    (hR : ∀ {L L' : C} (x : L ⟶ L'), R (R x) = x)
    (hcomp : ∀ {L L' L'' : C} (x : L ⟶ L') (y : L' ⟶ L''), R (x ≫ y) = R y ≫ R x)
    (hD : ∀ {L L' : C} (x : L ⟶ L'), D x → D (R x))
    (hP : ∀ {i j : ι} {f : Z i ⟶ Z j}, P i j f → P j i (R f)) {x : L ⟶ L'}
    (hx : Transported Z D P (R x)) : Transported Z D P x := by
  intro i j a b ha hb
  have h := hP (hx j i (R b) (R a) (hD b hb) (hD a ha))
  rwa [← hcomp, ← hcomp, hR, Category.assoc] at h

end Transported

/-- A morphism between members of the family has `P` if it is the translate by morphisms with
`D` of one which has, when the morphisms with `D` between members have `P`. -/
theorem property_of_translate
    (hP : ∀ {i j k : ι} {f : Z i ⟶ Z j} {g : Z j ⟶ Z k}, P i j f → P j k g → P i k (f ≫ g))
    (hD : ∀ {i j : ι} {f : Z i ⟶ Z j}, D f → P i j f) {i i' j j' : ι} {f : Z i ⟶ Z j}
    {g : Z i' ⟶ Z j'} (hg : P i' j' g) {p : Z i ⟶ Z i'} {q : Z j' ⟶ Z j} (hp : D p) (hq : D q)
    (h : f = p ≫ g ≫ q) : P i j f :=
  h ▸ hP (hD hp) (hP hg (hD hq))

/-- **The induction.**  Suppose that every object is identified with a member of the family, that
`H` is stable under translation and that a contravariant involution `R` fixing the objects keeps
`D` and `P`.  If every morphism lies in each property which is closed under composition and
contains `D`, `H` and the reverses of `H`, then `P` holds of all morphisms between members as
soon as it holds of those with `D` and of those with `H`. -/
theorem property_of_handles [D.IsMultiplicative]
    (hcover : ∀ L : C, ∃ (i : ι) (e : L ≅ Z i), D e.hom ∧ D e.inv)
    (hP : ∀ {i j k : ι} {f : Z i ⟶ Z j} {g : Z j ⟶ Z k}, P i j f → P j k g → P i k (f ≫ g))
    (R : ∀ {L L' : C}, (L ⟶ L') → (L' ⟶ L))
    (hR : ∀ {L L' : C} (x : L ⟶ L'), R (R x) = x)
    (hRcomp : ∀ {L L' L'' : C} (x : L ⟶ L') (y : L' ⟶ L''), R (x ≫ y) = R y ≫ R x)
    (hRD : ∀ {L L' : C} (x : L ⟶ L'), D x → D (R x))
    (hRP : ∀ {i j : ι} {f : Z i ⟶ Z j}, P i j f → P j i (R f))
    {H : MorphismProperty C}
    (hstable : ∀ {L L' : C} {x : L ⟶ L'} {i j : ι} (a : Z i ⟶ L) (b : L' ⟶ Z j),
      D a → D b → H x → H (a ≫ x ≫ b))
    (hgen : ∀ G : MorphismProperty C, G.IsStableUnderComposition → D ≤ G → H ≤ G →
      (∀ {L L' : C} (x : L ⟶ L'), H (R x) → G x) → ∀ {L L' : C} (x : L ⟶ L'), G x)
    (hD : ∀ {i j : ι} {f : Z i ⟶ Z j}, D f → P i j f)
    (hH : ∀ {i j : ι} {f : Z i ⟶ Z j}, H f → P i j f) {i j : ι} (f : Z i ⟶ Z j) : P i j f :=
  Transported.apply (D := D) <|
    hgen (fun _ _ x => Transported Z D P x) ⟨fun _ _ hx hy => hx.comp hcover hP hy⟩
      (fun _ _ _ hx => Transported.of_mem hD hx)
      (fun _ _ _ hx => Transported.of_forall hstable hH hx)
      (fun _ hx => Transported.of_reverse (P := P) R hR hRcomp hRD hRP
        (Transported.of_forall hstable hH hx)) f

end BordismPresentation.Generation
