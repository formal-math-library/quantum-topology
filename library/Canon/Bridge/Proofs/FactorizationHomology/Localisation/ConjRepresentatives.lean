/-
Cocones on representatives of functors on disks with identified values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Representatives

/-!
# Cocones on representatives along identifications of values

* `DiskFunctor.Representatives.Cocone.ofConj`: a cocone on representatives for a functor with
  identified values as one for the functor itself.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.Representatives.Cocone

universe w vC uC uJ

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  (V : {X : C // P X} → Cat.{w, w + 1}) (i : ∀ X, V X ⥤ F.obj X) (e : ∀ X, F.obj X ⥤ V X)
  (hie : ∀ X, i X ⋙ e X = 𝟭 (V X)) (hei : ∀ X, e X ⋙ i X = 𝟭 (F.obj X)) {M : C} {J : Type uJ}
  {R : Representatives P M J} {E : Type (w + 1)} [Category.{w} E]

/-- The functor at an index, read on the values of the functor itself. -/
abbrev ofConjApp (ψ : R.Cocone (F.conj V i e hie hei) E) (j : J) : F.obj (R.obj j) ⥤ E :=
  e (R.obj j) ⋙ ψ.app j

/-- The comparison at a map, read on the values of the functor itself. -/
def ofConjIso (ψ : R.Cocone (F.conj V i e hie hei) E) {m j : J}
    (a : (R.obj m).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl m) :
    ofConjApp V i e hie hei ψ m ≅
      (F.map (R.obj m) (R.obj j)).obj ⟨a⟩ ⋙ ofConjApp V i e hie hei ψ j :=
  Functor.isoWhiskerLeft (e (R.obj m)) (ψ.iso a w) ≪≫
    eqToIso (congrArg (fun Φ => Φ ⋙ (F.map (R.obj m) (R.obj j)).obj ⟨a⟩ ⋙
      ofConjApp V i e hie hei ψ j) (hei (R.obj m)))

theorem ofConjIso_app (ψ : R.Cocone (F.conj V i e hie hei) E) {m j : J}
    (a : (R.obj m).1 ⟶ (R.obj j).1) (w : a ≫ R.incl j = R.incl m) (x : F.obj (R.obj m)) :
    (ofConjIso V i e hie hei ψ a w).hom.app x =
      (ψ.iso a w).hom.app ((e (R.obj m)).obj x) ≫
        eqToHom (congrArg (fun z => (ofConjApp V i e hie hei ψ j).obj
          (((F.map (R.obj m) (R.obj j)).obj ⟨a⟩).obj z)) (obj_of_comp_eq_id (hei (R.obj m)) x)) :=
  congrArg (_ ≫ ·) (PathCocone.app_eqToIso _ _)

/-- A cocone for the identified values as a cocone for the values of the functor itself. -/
def ofConj (ψ : R.Cocone (F.conj V i e hie hei) E) : R.Cocone F E where
  app := ofConjApp V i e hie hei ψ
  iso a w := ofConjIso V i e hie hei ψ a w
  iso_comp {m j l} a b c hc ha hb hc' x := by
    have key := ψ.iso_comp a b c hc ha hb hc' ((e (R.obj m)).obj x)
    have hm : ((F.conj V i e hie hei).mapComp a b c hc).hom.app ((e (R.obj m)).obj x) =
        (e (R.obj l)).map ((F.mapComp a b c hc).hom.app ((i (R.obj m)).obj ((e (R.obj m)).obj x))) ≫
          eqToHom (congrArg (fun z => (e (R.obj l)).obj (((F.map _ _).obj ⟨b⟩).obj z))
            (obj_of_comp_eq_id (hei (R.obj j)) _).symm) :=
      congrArg (_ ≫ ·) (PathCocone.app_eqToIso _ _)
    rw [ofConjIso_app, ofConjIso_app, ofConjIso_app,
      app_of_eq (F.mapComp a b c hc).hom (obj_of_comp_eq_id (hei (R.obj m)) x).symm]
    change _ ≫ (ψ.iso b hb).hom.app ((e (R.obj j)).obj (((F.map (R.obj m) (R.obj j)).obj ⟨a⟩).obj
      ((i (R.obj m)).obj ((e (R.obj m)).obj x)))) = _ at key
    rw [hm, app_of_eq (ψ.iso b hb).hom (congrArg
      (fun z => (e (R.obj j)).obj (((F.map (R.obj m) (R.obj j)).obj ⟨a⟩).obj z))
        (obj_of_comp_eq_id (hei (R.obj m)) x))] at key
    simp [eqToHom_map] at key ⊢
    erw [Functor.map_comp, eqToHom_map] at key
    exact reorient key
where
  reorient {A : Type (w + 1)} [Category.{w} A] {s p p' r r' r'' n o n' : A} {P : s ⟶ p}
      {h₁ : p = p'} {B : p' ⟶ r} {h₂ : r = r'} {h₃ : r = r''} {Q : s ⟶ n} {N : n ⟶ n'}
      {h₄ : n' = r'} {h₅ : n = o} {h₆ : o = n} {h₇ : n' = r''}
      (h : P ≫ eqToHom h₁ ≫ B ≫ eqToHom h₂ = Q ≫ N ≫ eqToHom h₄) :
      P ≫ eqToHom h₁ ≫ B ≫ eqToHom h₃ = Q ≫ eqToHom h₅ ≫ eqToHom h₆ ≫ N ≫ eqToHom h₇ := by
    subst h₃ h₂ h₅ h₇ h₁
    simpa using h

end FactorizationHomology.Bridge.DiskFunctor.Representatives.Cocone

end
