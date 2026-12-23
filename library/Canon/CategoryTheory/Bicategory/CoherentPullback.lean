import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat

/-!
# Coherent inverse images

Categories `D(X)` for the objects `X` of a category `C`, with inverse images `f^* : D(Y) ⥤ D(X)` and
isomorphisms `𝟙^* ≅ 𝟭` and `(f ≫ g)^* ≅ f^* ∘ g^*`, form a pseudofunctor if these isomorphisms satisfy
an associativity law and two unit laws.

## Main definitions

* `ComplementaryLemmas.CoherentPullback pull pullId pullComp`: the three laws.
* `ComplementaryLemmas.CoherentPullback.pseudofunctor`: the pseudofunctor `X ↦ D(X)`, `f ↦ f^*`.
-/

universe v' u' v u

open CategoryTheory Opposite

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] {D : C → Type u'} [∀ X, Category.{v'} (D X)]

/-- The inverse images `f^*` are coherent: the isomorphisms `𝟙^* ≅ 𝟭` and `(f ≫ g)^* ≅ f^* ∘ g^*`
satisfy the associativity law and the two unit laws of a pseudofunctor. -/
structure CoherentPullback (pull : ∀ {X Y : C}, (X ⟶ Y) → (D Y ⥤ D X))
    (pullId : ∀ X : C, pull (𝟙 X) ≅ 𝟭 (D X))
    (pullComp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f) : Prop where
  /-- The two ways from `(f ≫ g ≫ h)^* M` to `f^* g^* h^* M` agree. -/
  pullComp_assoc {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : D W) :
    (pullComp (f ≫ g) h).hom.app M ≫ (pullComp f g).hom.app ((pull h).obj M) =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp f (g ≫ h)).hom.app M ≫
        (pull f).map ((pullComp g h).hom.app M)
  /-- `(𝟙 ≫ f)^* M ≅ 𝟙^* f^* M ≅ f^* M` is the identity. -/
  pullComp_id_left {X Y : C} (f : X ⟶ Y) (M : D Y) :
    (pullComp (𝟙 X) f).hom.app M ≫ (pullId X).hom.app ((pull f).obj M) =
      eqToHom (by rw [Category.id_comp]; rfl)
  /-- `(f ≫ 𝟙)^* M ≅ f^* 𝟙^* M ≅ f^* M` is the identity. -/
  pullComp_id_right {X Y : C} (f : X ⟶ Y) (M : D Y) :
    (pullComp f (𝟙 Y)).hom.app M ≫ (pull f).map ((pullId Y).hom.app M) =
      eqToHom (by rw [Category.comp_id]; rfl)

namespace CoherentPullback

variable {pull : ∀ {X Y : C}, (X ⟶ Y) → (D Y ⥤ D X)} {pullId : ∀ X : C, pull (𝟙 X) ≅ 𝟭 (D X)}
  {pullComp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f}

/-- The associativity law in the form asked of a pseudofunctor. -/
lemma pullComp_associator (c : CoherentPullback pull pullId pullComp) {X Y Z W : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : Z ⟶ W) (M : D W) :
    (pullComp f (g ≫ h)).hom.app M ≫ (pull f).map ((pullComp g h).hom.app M) ≫
      (pullComp f g).inv.app ((pull h).obj M) ≫ (pullComp (f ≫ g) h).inv.app M =
    eqToHom (by rw [Category.assoc]) := by
  have := c.pullComp_assoc f g h M
  rw [← cancel_mono ((pullComp (f ≫ g) h).hom.app M), ← cancel_mono ((pullComp f g).hom.app _)]
  simp [this]

variable (pull) in
/-- The identification of the inverse images along equal maps, on an object. -/
lemma eqToHom_toCatHom_app {X Y : C} {f g : X ⟶ Y} (h : f = g)
    (h' : (pull f).toCatHom = (pull g).toCatHom) (M : D Y) :
    (eqToHom h').toNatTrans.app M = eqToHom (by rw [h]) := by
  subst h
  rfl

/-- The pseudofunctor `X ↦ D(X)`, `f ↦ f^*` of coherent inverse images. -/
def pseudofunctor (c : CoherentPullback pull pullId pullComp) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'} :=
  LocallyDiscrete.mkPseudofunctor (fun X => Cat.of (D X.unop)) (fun f => (pull f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (pullId X.unop)) (fun f g => Cat.Hom.isoMk (pullComp g.unop f.unop))
    (fun f g h => by
      ext M
      refine Eq.trans ?_ ((c.pullComp_associator h.unop g.unop f.unop M).trans
        (eqToHom_toCatHom_app pull (by simp) _ _).symm)
      exact congrArg (_ ≫ _ ≫ ·) (Category.id_comp _))
    (fun f => by
      ext M
      refine Eq.trans ?_ ((c.pullComp_id_right f.unop M).trans
        (eqToHom_toCatHom_app pull (by simp) _ _).symm)
      exact congrArg (_ ≫ ·) (Category.comp_id _))
    (fun f => by
      ext M
      refine Eq.trans ?_ ((c.pullComp_id_left f.unop M).trans
        (eqToHom_toCatHom_app pull (by simp) _ _).symm)
      exact congrArg (_ ≫ ·) (Category.comp_id _))

end CoherentPullback

end ComplementaryLemmas
