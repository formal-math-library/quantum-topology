import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Groupoid-valued pseudofunctors on locally discrete bicategories

For a pseudofunctor to `Cat` on a locally discrete bicategory, taking cores termwise gives a
pseudofunctor to groupoids; a presheaf of sets can be multiplied into such a pseudofunctor.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe w v v' u u'

namespace CategoryTheory.Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] [IsLocallyDiscrete B]

lemma map₂_app_eq_eqToHom (Φ : B ⥤ᵖ Cat.{v', u'}) {a b : B} {f g : a ⟶ b} (η : f ⟶ g)
    (M : Φ.obj a) :
    (Φ.map₂ η).toNatTrans.app M =
      eqToHom (by obtain rfl := obj_ext_of_isDiscrete η; rfl) := by
  obtain rfl := obj_ext_of_isDiscrete η
  obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
  simp

lemma eqToHom_core_app {X Y : Cat.{v', u'}} {F G : X ⟶ Y} (h : F = G) (L : Core X) :
    ((eqToHom (show F.toFunctor.core.toCatHom = G.toFunctor.core.toCatHom by
      subst h; rfl)).toNatTrans.app L).iso.hom =
      (eqToHom (by subst h; rfl) : F.toFunctor.obj L.of ⟶ G.toFunctor.obj L.of) := by
  subst h
  rfl

/-- The underlying groupoids of a category-valued pseudofunctor on a locally discrete
bicategory: the same objects, and only the isomorphisms.

See more: standard textbooks
Convention: this is the core of a category, taken in each value of the pseudofunctor. -/
def coreLocallyDiscrete (Φ : B ⥤ᵖ Cat.{v', u'}) : B ⥤ᵖ Cat.{v', u'} :=
  pseudofunctorOfIsLocallyDiscrete
    (fun b => Cat.of (Core (Φ.obj b)))
    (fun f => (Φ.map f).toFunctor.core.toCatHom)
    (fun b => Cat.Hom.isoMk (Cat.Hom.toNatIso (Φ.mapId b)).core)
    (fun f g => Cat.Hom.isoMk (Cat.Hom.toNatIso (Φ.mapComp f g)).core)
    (fun f g h => by
      ext L
      have := (map₂_app_eq_eqToHom Φ (α_ f g h).hom L.of).symm.trans
        (congr_arg (fun t => t.toNatTrans.app L.of) (Φ.map₂_associator f g h))
      apply Core.hom_ext
      exact this.symm.trans (eqToHom_core_app (congrArg Φ.map (obj_ext_of_isDiscrete (α_ f g h).hom)) L).symm)
    (fun f => by
      ext L
      have := (map₂_app_eq_eqToHom Φ (λ_ f).hom L.of).symm.trans
        (congr_arg (fun t => t.toNatTrans.app L.of) (Φ.map₂_left_unitor f))
      apply Core.hom_ext
      exact this.symm.trans (eqToHom_core_app (congrArg Φ.map (obj_ext_of_isDiscrete (λ_ f).hom)) L).symm)
    (fun f => by
      ext L
      have := (map₂_app_eq_eqToHom Φ (ρ_ f).hom L.of).symm.trans
        (congr_arg (fun t => t.toNatTrans.app L.of) (Φ.map₂_right_unitor f))
      apply Core.hom_ext
      exact this.symm.trans (eqToHom_core_app (congrArg Φ.map (obj_ext_of_isDiscrete (ρ_ f).hom)) L).symm)

/-- Two category-valued pseudofunctors are equivalent if a pseudonatural transformation from the
first to the second is an equivalence of categories at every object; for stacks this is equivalence
of stacks.

See more: standard textbooks
Convention: this is the relation of being equivalent objects of the bicategory of pseudofunctors: some pseudonatural equivalence exists. -/
def IsEquivalentTo (Φ Ψ : B ⥤ᵖ Cat.{v', u'}) : Prop :=
  ∃ η : StrongTrans Φ Ψ, ∀ b, (η.app b).toFunctor.IsEquivalence

variable {C : Type u} [Category.{v} C]

lemma eqToHom_prod_app {α α' : Type v'} {X Y : Cat.{v', u'}} {e e' : α → α'} {F F' : X ⟶ Y}
    (he : e = e') (hF : F = F') (p : Discrete α × X) :
    ((eqToHom (show ((Discrete.functor fun a => Discrete.mk (e a)).prod F.toFunctor).toCatHom =
      ((Discrete.functor fun a => Discrete.mk (e' a)).prod F'.toFunctor).toCatHom by
        subst he hF; rfl)).toNatTrans.app p).2 =
      (eqToHom (by subst hF; rfl) : F.toFunctor.obj p.2 ⟶ F'.toFunctor.obj p.2) := by
  subst he hF
  rfl

/-- The product of a presheaf of sets `G`, each set regarded as a discrete category, with a
category-valued pseudofunctor `Φ`: over `c` the category `G c × Φ c`, a map acting factorwise.

See more: standard textbooks -/
def discreteProd (G : C ⥤ Type v') (Φ : LocallyDiscrete C ⥤ᵖ Cat.{v', u'}) :
    LocallyDiscrete C ⥤ᵖ Cat.{v', max v' u'} :=
  LocallyDiscrete.mkPseudofunctor
    (fun c => Cat.of (Discrete (G.obj c) × Φ.obj ⟨c⟩))
    (fun f => ((Discrete.functor fun a => Discrete.mk (G.map f a)).prod
      (Φ.map f.toLoc).toFunctor).toCatHom)
    (fun c => Cat.Hom.isoMk (NatIso.ofComponents
      (fun p => Iso.prod (Discrete.eqToIso (by simp)) ((Cat.Hom.toNatIso (Φ.mapId ⟨c⟩)).app p.2))
      fun q => Prod.ext (Subsingleton.elim _ _) ((Φ.mapId ⟨c⟩).hom.toNatTrans.naturality q.2)))
    (fun f g => Cat.Hom.isoMk (NatIso.ofComponents
      (fun p => Iso.prod (Discrete.eqToIso (by simp))
        ((Cat.Hom.toNatIso (Φ.mapComp f.toLoc g.toLoc)).app p.2))
      fun q => Prod.ext (Subsingleton.elim _ _)
        ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.naturality q.2)))
    (fun f g h => by
      apply Cat.Hom₂.ext
      ext ⟨a, M⟩
      refine Prod.ext (Subsingleton.elim _ _) ?_
      exact ((map₂_app_eq_eqToHom Φ (α_ f.toLoc g.toLoc h.toLoc).hom M).symm.trans
        (congr_arg (fun t => t.toNatTrans.app M)
          (Φ.map₂_associator f.toLoc g.toLoc h.toLoc))).symm.trans
        (eqToHom_prod_app (funext fun x => by simp)
          (congrArg Φ.map (obj_ext_of_isDiscrete (α_ f.toLoc g.toLoc h.toLoc).hom)) (a, M)).symm)
    (fun f => by
      apply Cat.Hom₂.ext
      ext ⟨a, M⟩
      refine Prod.ext (Subsingleton.elim _ _) ?_
      exact ((map₂_app_eq_eqToHom Φ (λ_ f.toLoc).hom M).symm.trans
        (congr_arg (fun t => t.toNatTrans.app M) (Φ.map₂_left_unitor f.toLoc))).symm.trans
        (eqToHom_prod_app (funext fun x => by simp)
          (congrArg Φ.map (obj_ext_of_isDiscrete (λ_ f.toLoc).hom)) (a, M)).symm)
    (fun f => by
      apply Cat.Hom₂.ext
      ext ⟨a, M⟩
      refine Prod.ext (Subsingleton.elim _ _) ?_
      exact ((map₂_app_eq_eqToHom Φ (ρ_ f.toLoc).hom M).symm.trans
        (congr_arg (fun t => t.toNatTrans.app M) (Φ.map₂_right_unitor f.toLoc))).symm.trans
        (eqToHom_prod_app (funext fun x => by simp)
          (congrArg Φ.map (obj_ext_of_isDiscrete (ρ_ f.toLoc).hom)) (a, M)).symm)

end CategoryTheory.Pseudofunctor
