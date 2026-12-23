/-
Tests of the idempotent completion of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.LocalIdempotentCompletion
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of the idempotent completion of a bicategory

The first section works in the idempotent completion of an arbitrary bicategory `B`: its
1-morphisms and 2-morphisms, its two compositions, its unitors and associators are those of the
source, the 1-morphisms `(f, 𝟙)` form a copy of `B` in it, and every idempotent 2-morphism `e`
on `(f, 𝟙)` is split by the 1-morphism `(f, e)`.

The second section works in the idempotent completion of the bicategory of categories, at the
category with one object whose endomorphisms are the natural numbers under multiplication. The
endomorphisms of its identity functor are the natural numbers, and `0` is an idempotent among
them. In the bicategory of categories this idempotent does not split; in the completion the
1-morphism `(𝟙, 0)` splits it, it has a single 2-endomorphism, and it is not isomorphic to the
identity 1-morphism.
-/

namespace LocalIdempotentCompletionSanity

open CategoryTheory Bicategory Idempotents

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : LocalIdempotentCompletion B}

/-- The horizontal composite of two 2-morphisms of `B` can be taken in either order. -/
theorem hcomp₂_eq_whiskerLeft_comp_whiskerRight {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') : hcomp₂ η θ = f ◁ θ ≫ η ▷ g' :=
  (whisker_exchange η θ).symm

/-- The horizontal composite of two idempotent 2-morphisms of `B` is idempotent. -/
theorem hcomp₂_idem {a b c : B} {f : a ⟶ b} {g : b ⟶ c} (e : f ⟶ f) (e' : g ⟶ g)
    (he : e ≫ e = e) (he' : e' ≫ e' = e') : hcomp₂ e e' ≫ hcomp₂ e e' = hcomp₂ e e' := by
  rw [hcomp₂_comp_hcomp₂, he, he']

/-- The 1-morphisms from `a` to `b` are the objects of the Karoubi envelope of the category of
1-morphisms of `B` from `a` to `b`: the pairs of a 1-morphism `f` and an idempotent 2-morphism
on `f`. -/
theorem hom_eq (a b : LocalIdempotentCompletion B) : (a ⟶ b) = Karoubi (a.as ⟶ b.as) :=
  rfl

/-- A 2-morphism from `(f, e)` to `(f', e')` is a 2-morphism `φ : f ⟶ f'` of `B` with
`e ≫ φ = φ` and `φ ≫ e' = φ`. -/
theorem exists_hom₂_iff (P Q : a ⟶ b) (φ : P.X ⟶ Q.X) :
    (∃ ψ : P ⟶ Q, ψ.f = φ) ↔ P.p ≫ φ = φ ∧ φ ≫ Q.p = φ := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨Karoubi.p_comp ψ, Karoubi.comp_p ψ⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨φ, by rw [h₂, h₁]⟩, rfl⟩

/-- Two 2-morphisms with the same underlying 2-morphism of `B` are equal. -/
theorem hom₂_ext {P Q : a ⟶ b} (φ ψ : P ⟶ Q) (h : φ.f = ψ.f) : φ = ψ :=
  Karoubi.Hom.ext h

/-- The identity 2-morphism of `(f, e)` is `e`. -/
theorem id₂_f (P : a ⟶ b) : (𝟙 P : P ⟶ P).f = P.p :=
  rfl

/-- Vertical composition is that of `B`. -/
theorem comp₂_f {P Q R : a ⟶ b} (φ : P ⟶ Q) (ψ : Q ⟶ R) : (φ ≫ ψ).f = φ.f ≫ ψ.f :=
  rfl

/-- The identity 1-morphism of `a` is `(𝟙 a, 𝟙)`. -/
theorem id_X_p (a : LocalIdempotentCompletion B) :
    (𝟙 a : a ⟶ a).X = 𝟙 a.as ∧ (𝟙 a : a ⟶ a).p = 𝟙 (𝟙 a.as) :=
  ⟨rfl, rfl⟩

/-- The underlying 1-morphism of a composite is the composite in `B`. -/
theorem comp_X (P : a ⟶ b) (Q : b ⟶ c) : (P ≫ Q).X = P.X ≫ Q.X :=
  rfl

/-- The idempotent of the composite of `(f, e)` and `(g, e')` is the horizontal composite of `e`
and `e'` in `B`, written with the whiskerings of `B`. -/
theorem comp_p (P : a ⟶ b) (Q : b ⟶ c) : (P ≫ Q).p = P.p ▷ Q.X ≫ P.X ◁ Q.p :=
  rfl

/-- The idempotent of a composite is also the horizontal composite taken in the other order. -/
theorem comp_p' (P : a ⟶ b) (Q : b ⟶ c) : (P ≫ Q).p = P.X ◁ Q.p ≫ P.p ▷ Q.X :=
  (whisker_exchange P.p Q.p).symm

/-- Whiskering a 2-morphism `ψ` on the left by `(f, e)` is the horizontal composite of `e` and
`ψ` in `B`. -/
theorem whiskerLeft_f (P : a ⟶ b) {Q Q' : b ⟶ c} (ψ : Q ⟶ Q') :
    (P ◁ ψ).f = P.p ▷ Q.X ≫ P.X ◁ ψ.f :=
  rfl

/-- Whiskering a 2-morphism `φ` on the right by `(g, e')` is the horizontal composite of `φ` and
`e'` in `B`. -/
theorem whiskerRight_f {P P' : a ⟶ b} (φ : P ⟶ P') (Q : b ⟶ c) :
    (φ ▷ Q).f = φ.f ▷ Q.X ≫ P'.X ◁ Q.p :=
  rfl

/-- The horizontal composite of two 2-morphisms is their horizontal composite in `B`. -/
theorem hcomp_f {P P' : a ⟶ b} {Q Q' : b ⟶ c} (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    (φ ▷ Q ≫ P' ◁ ψ).f = φ.f ▷ Q.X ≫ P'.X ◁ ψ.f := by
  change hcomp₂ φ.f Q.p ≫ hcomp₂ P'.p ψ.f = hcomp₂ φ.f ψ.f
  rw [hcomp₂_comp_hcomp₂, Karoubi.comp_p, Karoubi.p_comp]

/-- The left unitor at `(f, e)` is the left unitor of `f` followed by `e`. -/
theorem leftUnitor_hom_f (P : a ⟶ b) : (λ_ P).hom.f = (λ_ P.X).hom ≫ P.p :=
  rfl

/-- The inverse of the left unitor at `(f, e)` is `e` followed by the inverse of the left unitor
of `f`. -/
theorem leftUnitor_inv_f (P : a ⟶ b) : (λ_ P).inv.f = P.p ≫ (λ_ P.X).inv :=
  rfl

/-- The right unitor at `(f, e)` is the right unitor of `f` followed by `e`. -/
theorem rightUnitor_hom_f (P : a ⟶ b) : (ρ_ P).hom.f = (ρ_ P.X).hom ≫ P.p :=
  rfl

/-- The inverse of the right unitor at `(f, e)` is `e` followed by the inverse of the right
unitor of `f`. -/
theorem rightUnitor_inv_f (P : a ⟶ b) : (ρ_ P).inv.f = P.p ≫ (ρ_ P.X).inv :=
  rfl

/-- The associator is the idempotent of its source followed by the associator of `B`. -/
theorem associator_hom_f (P : a ⟶ b) (Q : b ⟶ c) (R : c ⟶ d) :
    (α_ P Q R).hom.f = ((P ≫ Q) ≫ R).p ≫ (α_ P.X Q.X R.X).hom :=
  rfl

/-- The associator is also the associator of `B` followed by the idempotent of its target. -/
theorem associator_hom_f' (P : a ⟶ b) (Q : b ⟶ c) (R : c ⟶ d) :
    (α_ P Q R).hom.f = (α_ P.X Q.X R.X).hom ≫ (P ≫ Q ≫ R).p :=
  (associator_hom_hcomp₂ P.p Q.p R.p).symm

/-- The inverse of the associator is the idempotent of its source followed by the inverse of the
associator of `B`. -/
theorem associator_inv_f (P : a ⟶ b) (Q : b ⟶ c) (R : c ⟶ d) :
    (α_ P Q R).inv.f = (P ≫ Q ≫ R).p ≫ (α_ P.X Q.X R.X).inv :=
  rfl

/-- The 1-morphism `(f, 𝟙)` of the idempotent completion given by a 1-morphism `f` of `B`. -/
abbrev incl (f : a.as ⟶ b.as) : a ⟶ b :=
  (toKaroubi (a.as ⟶ b.as)).obj f

/-- The 2-morphism of the idempotent completion given by a 2-morphism of `B`. -/
abbrev incl₂ {f g : a.as ⟶ b.as} (η : f ⟶ g) : (incl f : a ⟶ b) ⟶ incl g :=
  (toKaroubi (a.as ⟶ b.as)).map η

/-- The identity 1-morphism of `B` gives the identity 1-morphism of the completion. -/
theorem incl_id (a : LocalIdempotentCompletion B) : (incl (𝟙 a.as) : a ⟶ a) = 𝟙 a :=
  rfl

/-- A composite of 1-morphisms of `B` gives the composite in the completion. -/
theorem incl_comp (f : a.as ⟶ b.as) (g : b.as ⟶ c.as) :
    (incl f : a ⟶ b) ≫ (incl g : b ⟶ c) = incl (f ≫ g) :=
  Karoubi.ext rfl (by
    change hcomp₂ (𝟙 f) (𝟙 g) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (f ≫ g)
    rw [hcomp₂_id])

/-- On the 1-morphisms and 2-morphisms of `B`, whiskering on the left is that of `B`. -/
theorem incl_whiskerLeft_f (f : a.as ⟶ b.as) {g g' : b.as ⟶ c.as} (θ : g ⟶ g') :
    ((incl f : a ⟶ b) ◁ (incl₂ θ : (incl g : b ⟶ c) ⟶ incl g')).f = f ◁ θ := by
  change hcomp₂ (𝟙 f) θ = f ◁ θ
  simp [hcomp₂]

/-- On the 1-morphisms and 2-morphisms of `B`, whiskering on the right is that of `B`. -/
theorem incl_whiskerRight_f {f f' : a.as ⟶ b.as} (η : f ⟶ f') (g : b.as ⟶ c.as) :
    ((incl₂ η : (incl f : a ⟶ b) ⟶ incl f') ▷ (incl g : b ⟶ c)).f = η ▷ g := by
  change hcomp₂ η (𝟙 g) = η ▷ g
  simp [hcomp₂]

/-- On the 1-morphisms of `B`, the left unitor is that of `B`. -/
theorem incl_leftUnitor_hom_f (f : a.as ⟶ b.as) : (λ_ (incl f : a ⟶ b)).hom.f = (λ_ f).hom :=
  Category.comp_id _

/-- On the 1-morphisms of `B`, the right unitor is that of `B`. -/
theorem incl_rightUnitor_hom_f (f : a.as ⟶ b.as) : (ρ_ (incl f : a ⟶ b)).hom.f = (ρ_ f).hom :=
  Category.comp_id _

/-- On the 1-morphisms of `B`, the associator is that of `B`. -/
theorem incl_associator_hom_f (f : a.as ⟶ b.as) (g : b.as ⟶ c.as) (h : c.as ⟶ d.as) :
    (α_ (incl f : a ⟶ b) (incl g : b ⟶ c) (incl h : c ⟶ d)).hom.f = (α_ f g h).hom := by
  change hcomp₂ (hcomp₂ (𝟙 f) (𝟙 g)) (𝟙 h) ≫ (α_ f g h).hom = (α_ f g h).hom
  simp [hcomp₂_id]

/-- Every idempotent 2-morphism of the idempotent completion splits. -/
theorem isIdempotentComplete_hom (a b : LocalIdempotentCompletion B) :
    IsIdempotentComplete (a ⟶ b) :=
  inferInstance

/-- An idempotent 2-morphism `e` of `B` on `f` is split in the completion by the 1-morphism
`(f, e)`: it is a retract of `(f, 𝟙)`, and the composite through it is `e`. -/
theorem exists_splitting (f : a.as ⟶ b.as) (e : f ⟶ f) (he : e ≫ e = e) :
    ∃ (P : a ⟶ b) (i : P ⟶ incl f) (r : incl f ⟶ P),
      P.X = f ∧ i ≫ r = 𝟙 P ∧ r ≫ i = incl₂ e :=
  ⟨⟨f, e, he⟩, ⟨e, by simp [he]⟩, ⟨e, by simp [he]⟩, rfl, Karoubi.Hom.ext he, Karoubi.Hom.ext he⟩

end General

section Cat

/-- The category with one object whose endomorphisms are the natural numbers under
multiplication, as an object of the idempotent completion of the bicategory of categories. -/
def natObj : LocalIdempotentCompletion Cat.{0, 0} :=
  Cat.of (SingleObj ℕ)

/-- The component, a natural number, of a natural transformation between two endofunctors of
the category `natObj`. -/
def component {F G : natObj.as ⟶ natObj.as} (θ : F ⟶ G) : ℕ :=
  θ.toNatTrans.app (SingleObj.star ℕ)

/-- The component of an identity natural transformation is `1`. -/
theorem component_id (F : natObj.as ⟶ natObj.as) : component (𝟙 F) = 1 :=
  rfl

/-- The component of a composite is the product of the components. -/
theorem component_comp {F G H : natObj.as ⟶ natObj.as} (θ : F ⟶ G) (κ : G ⟶ H) :
    component (θ ≫ κ) = component κ * component θ :=
  rfl

/-- A natural transformation between two endofunctors of `natObj` is determined by its
component. -/
theorem component_injective {F G : natObj.as ⟶ natObj.as} :
    Function.Injective (component : (F ⟶ G) → ℕ) := fun θ κ h => by
  apply Cat.Hom₂.ext
  ext x
  exact h

/-- The natural transformation from the identity functor of the category `natObj` to itself
whose component is the natural number `n`. -/
def natTrans (n : ℕ) : 𝟙 natObj.as ⟶ 𝟙 natObj.as :=
  NatTrans.toCatHom₂ (F := 𝟭 (SingleObj ℕ)) (G := 𝟭 (SingleObj ℕ))
    { app := fun _ => n
      naturality := fun _ _ f => mul_comm n f }

/-- The component of `natTrans n` is `n`. -/
theorem component_natTrans (n : ℕ) : component (natTrans n) = n :=
  rfl

/-- Every natural transformation from the identity functor of `natObj` to itself is
`natTrans n` for its component `n`. -/
theorem natTrans_component (θ : 𝟙 natObj.as ⟶ 𝟙 natObj.as) : natTrans (component θ) = θ :=
  component_injective rfl

/-- The horizontal composite of the natural transformations `m` and `n` has component the
product `m * n`. -/
theorem component_hcomp₂ (m n : ℕ) : component (hcomp₂ (natTrans m) (natTrans n)) = m * n :=
  mul_comm n m

/-- The 1-endomorphism `(𝟙, 0)` of `natObj` in the idempotent completion of the bicategory of
categories. -/
def zeroIdem : natObj ⟶ natObj :=
  ⟨𝟙 natObj.as, natTrans 0, rfl⟩

/-- The 1-morphism `(𝟙, 0)` has a single 2-endomorphism. -/
theorem subsingleton_end_zeroIdem : Subsingleton (zeroIdem ⟶ zeroIdem) := by
  have h (θ : 𝟙 natObj.as ⟶ 𝟙 natObj.as) : natTrans 0 ≫ θ ≫ natTrans 0 = natTrans 0 :=
    component_injective (by simp only [component_comp, component_natTrans, zero_mul])
  exact ⟨fun φ ψ => Karoubi.Hom.ext
    (φ.comm.symm.trans ((h φ.f).trans ((h ψ.f).symm.trans ψ.comm)))⟩

/-- Every natural number is a 2-endomorphism of the identity 1-morphism of `natObj`. -/
theorem exists_end_id (n : ℕ) : ∃ φ : 𝟙 natObj ⟶ 𝟙 natObj, φ.f = natTrans n :=
  ⟨⟨natTrans n, (Category.id_comp _).trans (Category.comp_id _)⟩, rfl⟩

/-- The identity 1-morphism of `natObj` has infinitely many 2-endomorphisms. -/
theorem infinite_end_id : Infinite (𝟙 natObj ⟶ 𝟙 natObj) :=
  Infinite.of_injective
    (fun n : ℕ => (⟨natTrans n, (Category.id_comp _).trans (Category.comp_id _)⟩ :
      𝟙 natObj ⟶ 𝟙 natObj))
    fun _ _ h => congrArg (fun φ : 𝟙 natObj ⟶ 𝟙 natObj => component φ.f) h

/-- The 1-morphism `(𝟙, 0)` is not isomorphic to the identity 1-morphism `(𝟙, 𝟙)`. -/
theorem not_nonempty_zeroIdem_iso_id : ¬ Nonempty (zeroIdem ≅ 𝟙 natObj) := by
  rintro ⟨u⟩
  have h₁ : u.inv.f ≫ u.hom.f = 𝟙 (𝟙 natObj.as) := congrArg Karoubi.Hom.f u.inv_hom_id
  have h₂ : natTrans 0 ≫ u.hom.f = u.hom.f := Karoubi.p_comp u.hom
  rw [← h₂] at h₁
  have h₃ : component u.hom.f * 0 * component u.inv.f = 1 := congrArg component h₁
  rw [mul_zero, zero_mul] at h₃
  exact zero_ne_one h₃

/-- The composite of `(𝟙, 0)` with itself is `(𝟙, 0)`. -/
theorem zeroIdem_comp_zeroIdem : zeroIdem ≫ zeroIdem = zeroIdem :=
  rfl

/-- Whiskering a 2-endomorphism of the identity 1-morphism of `natObj` on the left by `(𝟙, 0)`
gives the 2-morphism with component `0`. -/
theorem component_zeroIdem_whiskerLeft_f (φ : 𝟙 natObj ⟶ 𝟙 natObj) :
    component (zeroIdem ◁ φ).f = 0 :=
  Nat.mul_zero _

/-- Whiskering a 2-endomorphism of the identity 1-morphism of `natObj` on the right by `(𝟙, 0)`
gives the 2-morphism with component `0`. -/
theorem component_whiskerRight_zeroIdem_f (φ : 𝟙 natObj ⟶ 𝟙 natObj) :
    component (φ ▷ zeroIdem).f = 0 :=
  Nat.zero_mul _

/-- Whiskering by the identity 1-morphism of `natObj` does not change the component. -/
theorem component_id_whiskerLeft_f (φ : 𝟙 natObj ⟶ 𝟙 natObj) :
    component (𝟙 natObj ◁ φ).f = component φ.f :=
  Nat.mul_one _

/-- The left unitor at `(𝟙, 0)` has component `0`, and the left unitor at the identity
1-morphism has component `1`. -/
theorem component_leftUnitor_hom_f :
    component (λ_ zeroIdem).hom.f = 0 ∧ component (λ_ (𝟙 natObj)).hom.f = 1 :=
  ⟨rfl, rfl⟩

/-- The associator at three copies of `(𝟙, 0)` has component `0`, and at three copies of the
identity 1-morphism it has component `1`. -/
theorem component_associator_hom_f :
    component (α_ zeroIdem zeroIdem zeroIdem).hom.f = 0 ∧
      component (α_ (𝟙 natObj) (𝟙 natObj) (𝟙 natObj)).hom.f = 1 :=
  ⟨rfl, rfl⟩

/-- Composing `(𝟙, 0)` with the identity 1-morphism on either side gives `(𝟙, 0)`. -/
theorem zeroIdem_comp_id : zeroIdem ≫ 𝟙 natObj = zeroIdem ∧ 𝟙 natObj ≫ zeroIdem = zeroIdem :=
  ⟨rfl, rfl⟩

/-- The 1-morphism `(𝟙, 0)` is a retract of the identity 1-morphism, and the composite through
it is the idempotent `0`. -/
theorem exists_splitting_zero :
    ∃ (i : zeroIdem ⟶ 𝟙 natObj) (r : 𝟙 natObj ⟶ zeroIdem),
      i ≫ r = 𝟙 zeroIdem ∧ (r ≫ i).f = natTrans 0 :=
  ⟨⟨natTrans 0, rfl⟩, ⟨natTrans 0, rfl⟩, Karoubi.Hom.ext rfl, rfl⟩

/-- In the bicategory of categories the idempotent `0` on the identity functor of `natObj` does
not split: the category of endofunctors of `natObj` is not idempotent complete. -/
theorem not_isIdempotentComplete_cat : ¬ IsIdempotentComplete (natObj.as ⟶ natObj.as) := by
  intro h
  obtain ⟨F, i, r, h₁, h₂⟩ := h.idempotents_split (𝟙 natObj.as) (natTrans 0) rfl
  have h₃ : component r * component i = 1 := congrArg component h₁
  have h₄ : component i * component r = 0 := congrArg component h₂
  rw [mul_comm] at h₄
  exact zero_ne_one (h₄.symm.trans h₃)

/-- In the idempotent completion the category of 1-endomorphisms of `natObj` is idempotent
complete. -/
theorem isIdempotentComplete_natObj : IsIdempotentComplete (natObj ⟶ natObj) :=
  inferInstance

end Cat

end LocalIdempotentCompletionSanity
