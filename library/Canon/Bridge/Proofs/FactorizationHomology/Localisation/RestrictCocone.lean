/-
Isomorphisms of cocones restricted along functors and identifications of the values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs

/-!
# Isomorphisms of restricted cocones

* `DiskFunctor.PathCocone.comapIso`: isomorphic cocones at the image of an object give isomorphic
  cocones on the restricted functor.
* `DiskFunctor.PathCocone.conjIso`: the same along identifications of the values.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe w vC uC vC' uC' vE uE

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' : C' → Prop}

section Comap

variable {F : DiskFunctor.{w, w + 1} hC' P'} (Φ : C ⥤ C')
  (hΦ : ∀ X Y : C, Continuous fun f : X ⟶ Y => Φ.map f) (hP : ∀ X, P X → P' (Φ.obj X)) {M : C}
  {E : Type uE} [Category.{vE} E]

/-- Isomorphic cocones at an image give isomorphic cocones on the restricted functor. -/
def comapIso {G G' : F.PathCocone (Φ.obj M) E} (j : G ≅ G') :
    G.comap (hC := hC) Φ hΦ hP ≅ G'.comap Φ hΦ hP :=
  isoMk (fun K f => appIso j (comapObj Φ hP K) (Φ.map f))
    (fun {K K'} _ _ _ _ => j.hom.hom.comm (D := comapObj Φ hP K) (D' := comapObj Φ hP K') _ _ _ _)
    fun K _ _ _ => j.hom.move_comm (comapObj Φ hP K) _

end Comap

section Conj

variable {F : DiskFunctor.{w, w + 1} hC P} (V : {X : C // P X} → Cat.{w, w + 1})
  (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X) (hie : ∀ X, i X ⋙ e X = 𝟭 (V X))
  (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X)) {M : C} {E : Type (w + 1)} [Category.{w} E]

/-- Isomorphic cocones give isomorphic cocones through identifications of the values. -/
def conjIso {G G' : F.PathCocone M E} (j : G ≅ G') :
    G.conj V i e hie hei ≅ G'.conj V i e hie hei :=
  isoMk (fun X f => Functor.isoWhiskerLeft (i X) (appIso j X f))
    (fun {X Y} a f' f w => NatTrans.ext (funext fun x => by
      refine (congrArg ((j.hom.hom.app X f).app ((i X).obj x) ≫ ·)
        (conjCell_hom_app V i e hei G'.cocone a f' f w x)).trans (Eq.trans ?_
          (congrArg₂ (· ≫ ·) (conjCell_hom_app V i e hei G.cocone a f' f w x).symm rfl))
      exact natural_paste (y := ((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))
        (η := j.hom.hom.app Y f') (NatTrans.congr_app (j.hom.hom.comm a f' f w) ((i X).obj x))
        (obj_of_comp_eq_id (hei Y) (((F.map X Y).obj ⟨a⟩).obj ((i X).obj x))).symm))
    fun X {f g} γ => NatTrans.ext (funext fun x =>
      NatTrans.congr_app (j.hom.move_comm X γ) ((i X).obj x))
where
  natural_paste {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] {G G' : A ⥤ B} {η : G ⟶ G'}
      {y y' : A} {o o' : B} {u : o ⟶ o'} {c' : o' ⟶ G'.obj y} {c : o ⟶ G.obj y}
      (key : u ≫ c' = c ≫ η.app y) (h : y = y') :
      u ≫ c' ≫ eqToHom (congrArg G'.obj h) = (c ≫ eqToHom (congrArg G.obj h)) ≫ η.app y' := by
    subst h
    simp [key]

end Conj

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
