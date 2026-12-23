/-
The action of a group on the one-object category of a monoid given by automorphisms.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Mathlib.CategoryTheory.SingleObj

/-!
# Actions on one-object categories

A homomorphism `φ : G →* MulAut N` gives an action `CategoryTheory.CategoryAction.singleObj φ`
of `G` on the one-object category of `N`: the element `g` acts by the functor of `φ g`, and all
the isomorphisms of the monoidal structure have the component `1`.
-/

universe w u

namespace CategoryTheory.CategoryAction

open MonoidalCategory

variable {G : Type w} [Group G] {N : Type u} [Monoid N] (φ : G →* MulAut N)

/-- The autoequivalence of the one-object category by which `g` acts. -/
def singleObjAutoequivalence (g : G) : Autoequivalences (SingleObj N) :=
  ⟨⟨MonoidalOpposite.mop (φ g).toSingleObjEquiv.functor,
    (φ g).toSingleObjEquiv.isEquivalence_functor⟩⟩

/-- An isomorphism of autoequivalences of a one-object category with component `1`, from an
equality of the maps on morphisms. -/
def autoequivalenceIsoOne {F F' : Autoequivalences (SingleObj N)}
    (h : ∀ f : N,
      ((MonoidalOpposite.unmop F.of.obj).map (X := SingleObj.star N) (Y := SingleObj.star N) f :
          N) =
        (MonoidalOpposite.unmop F'.of.obj).map (X := SingleObj.star N) (Y := SingleObj.star N) f) :
    F ≅ F' :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso
    (NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star N)) (fun {_ _} f => by
      change (1 : N) * _ = _ * 1
      rw [one_mul, mul_one]
      exact h f))))

/-- Two morphisms of autoequivalences of a one-object category with the same component are
equal. -/
theorem autoequivalenceHomExt {F F' : Autoequivalences (SingleObj N)} {f f' : F ⟶ F'}
    (h : (MonoidalOpposite.unmop f.iso.hom.hom).app (SingleObj.star N) =
      (MonoidalOpposite.unmop f'.iso.hom.hom).app (SingleObj.star N)) : f = f' :=
  Core.hom_ext (ObjectProperty.hom_ext _ (MonoidalOpposite.hom_ext (NatTrans.ext
    (funext fun _ => h))))

/-- The component of the image of a morphism of the discrete category is `1`. -/
theorem singleObjAutoequivalence_map_app {a b : Discrete G} (p : a ⟶ b) :
    (MonoidalOpposite.unmop
      ((Discrete.functor (singleObjAutoequivalence φ)).map p).iso.hom.hom).app
        (SingleObj.star N) = (1 : N) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨⟨p⟩⟩ := p
  cases p
  rfl

/-- The monoidal structure: all components are `1`. -/
def singleObjCoreMonoidal :
    (Discrete.functor (singleObjAutoequivalence φ)).CoreMonoidal where
  εIso := autoequivalenceIsoOne fun f =>
    show f = φ 1 f by rw [map_one]; rfl
  μIso g h := autoequivalenceIsoOne fun f =>
    show φ g.as (φ h.as f) = φ (g.as * h.as) f by rw [map_mul]; rfl
  μIso_hom_natural_left := by
    rintro ⟨g⟩ ⟨h⟩ ⟨⟨p⟩⟩ ⟨k⟩
    cases p
    rw [Discrete.functor_map_id, Discrete.functor_map_id, id_whiskerRight, Category.id_comp,
      Category.comp_id]
  μIso_hom_natural_right := by
    rintro ⟨g⟩ ⟨h⟩ ⟨k⟩ ⟨⟨p⟩⟩
    cases p
    rw [Discrete.functor_map_id, Discrete.functor_map_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  associativity := by
    rintro ⟨g⟩ ⟨h⟩ ⟨k⟩
    apply autoequivalenceHomExt
    have hm := singleObjAutoequivalence_map_app φ (α_ (⟨g⟩ : Discrete G) ⟨h⟩ ⟨k⟩).hom
    change _ * (1 : N) * (1 : N) = (1 : N) * φ g (1 : N) * (1 : N)
    rw [map_one, one_mul, mul_one, mul_one]
    exact hm.trans (mul_one 1).symm
  left_unitality := by
    rintro ⟨g⟩
    apply autoequivalenceHomExt
    have hm := singleObjAutoequivalence_map_app φ (λ_ (⟨g⟩ : Discrete G)).hom
    change (1 : N) = _ * (1 : N) * (1 : N)
    rw [mul_one, mul_one]
    exact hm.symm
  right_unitality := by
    rintro ⟨g⟩
    apply autoequivalenceHomExt
    have hm := singleObjAutoequivalence_map_app φ (ρ_ (⟨g⟩ : Discrete G)).hom
    change (1 : N) = _ * (1 : N) * φ g (1 : N)
    rw [map_one, mul_one, mul_one]
    exact hm.symm

/-- The action of `G` on the one-object category of `N` in which `g` acts by `φ g`. -/
def singleObj : CategoryAction G (SingleObj N) where
  functor := Discrete.functor (singleObjAutoequivalence φ)
  monoidal := (singleObjCoreMonoidal φ).toMonoidal

/-- In this action `g` acts by the functor of the automorphism `φ g`. -/
theorem singleObj_functor_obj (g : Discrete G) :
    (singleObj φ).functor.obj g = singleObjAutoequivalence φ g.as :=
  rfl

end CategoryTheory.CategoryAction
