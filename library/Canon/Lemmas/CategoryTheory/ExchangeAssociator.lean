import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.NatIso

/-!
# Associators from exchanges

A functor of two variables with a natural exchange of its arguments, and one of the last two of
three factors, is associative.
-/

open CategoryTheory

namespace CategoryTheory.Functor

variable {A : Type*} [Category* A] (F : A ⥤ A ⥤ A)

/-- The exchange of the two arguments, and of the last two of three factors. -/
structure Exchange where
  /-- The exchange of the arguments. -/
  swap (M N : A) : (F.obj M).obj N ≅ (F.obj N).obj M
  /-- The exchange of the last two factors. -/
  middle (M N P : A) : (F.obj ((F.obj M).obj N)).obj P ≅ (F.obj ((F.obj M).obj P)).obj N
  swap_left {M M' : A} (f : M ⟶ M') (N : A) :
    (F.map f).app N ≫ (swap M' N).hom = (swap M N).hom ≫ (F.obj N).map f
  swap_right (N : A) {M M' : A} (f : M ⟶ M') :
    (F.obj N).map f ≫ (swap N M').hom = (swap N M).hom ≫ (F.map f).app N
  middle_naturality {M M' N N' P P' : A} (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    ((F.map ((F.map f).app N ≫ (F.obj M').map g)).app P ≫ (F.obj ((F.obj M').obj N')).map h) ≫
        (middle M' N' P').hom =
      (middle M N P).hom ≫ ((F.map ((F.map f).app P ≫ (F.obj M').map h)).app N ≫
        (F.obj ((F.obj M').obj P')).map g)

variable {F} (e : F.Exchange)

namespace Exchange

/-- `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`. -/
def assoc (M N P : A) :
    (F.obj ((F.obj M).obj N)).obj P ≅ (F.obj M).obj ((F.obj N).obj P) :=
  (F.mapIso (e.swap M N)).app P ≪≫ e.middle N M P ≪≫ e.swap ((F.obj N).obj P) M

theorem middle_first {M M' : A} (f : M ⟶ M') (N P : A) :
    (F.map ((F.map f).app N)).app P ≫ (e.middle M' N P).hom =
      (e.middle M N P).hom ≫ (F.map ((F.map f).app P)).app N := by
  have h := e.middle_naturality f (𝟙 N) (𝟙 P)
  simpa using h

theorem middle_second (M : A) {N N' : A} (g : N ⟶ N') (P : A) :
    (F.map ((F.obj M).map g)).app P ≫ (e.middle M N' P).hom =
      (e.middle M N P).hom ≫ (F.obj ((F.obj M).obj P)).map g := by
  have h := e.middle_naturality (𝟙 M) g (𝟙 P)
  simpa using h

theorem middle_third (M N : A) {P P' : A} (h : P ⟶ P') :
    (F.obj ((F.obj M).obj N)).map h ≫ (e.middle M N P').hom =
      (e.middle M N P).hom ≫ (F.map ((F.obj M).map h)).app N := by
  have h := e.middle_naturality (𝟙 M) (𝟙 N) h
  simpa using h

theorem assoc_third (M N : A) {P P' : A} (f : P ⟶ P') :
    (F.obj ((F.obj M).obj N)).map f ≫ (e.assoc M N P').hom =
      (e.assoc M N P).hom ≫ (F.obj M).map ((F.obj N).map f) := by
  simp only [assoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← e.swap_left, NatTrans.naturality_assoc, ← Category.assoc (e.middle N M P).hom,
    ← e.middle_third, Category.assoc]

theorem assoc_second (M : A) {N N' : A} (f : N ⟶ N') (P : A) :
    (F.map ((F.obj M).map f)).app P ≫ (e.assoc M N' P).hom =
      (e.assoc M N P).hom ≫ (F.obj M).map ((F.map f).app P) := by
  have h : (F.map ((F.obj M).map f)).app P ≫ (F.map (e.swap M N').hom).app P =
      (F.map (e.swap M N).hom).app P ≫ (F.map ((F.map f).app M)).app P := by
    rw [← NatTrans.comp_app, ← F.map_comp, e.swap_right, F.map_comp, NatTrans.comp_app]
  simp only [assoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← e.swap_left, ← Category.assoc (e.middle N M P).hom, ← e.middle_first, Category.assoc,
    reassoc_of% h]

theorem assoc_first {M M' : A} (f : M ⟶ M') (N P : A) :
    (F.map ((F.map f).app N)).app P ≫ (e.assoc M' N P).hom =
      (e.assoc M N P).hom ≫ (F.map f).app ((F.obj N).obj P) := by
  have h : (F.map ((F.map f).app N)).app P ≫ (F.map (e.swap M' N).hom).app P =
      (F.map (e.swap M N).hom).app P ≫ (F.map ((F.obj N).map f)).app P := by
    rw [← NatTrans.comp_app, ← F.map_comp, e.swap_left, F.map_comp, NatTrans.comp_app]
  simp only [assoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← e.swap_right, ← Category.assoc (e.middle N M P).hom, ← e.middle_second, Category.assoc,
    reassoc_of% h]

/-- **Exchanges give an associator.** -/
def associator : bifunctorComp₁₂ F F ≅ bifunctorComp₂₃ F F :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun N => NatIso.ofComponents
    (fun P => e.assoc M N P) fun f => e.assoc_third M N f)
    fun f => NatTrans.ext (funext fun P => e.assoc_second M f P))
    fun f => NatTrans.ext (funext fun N => NatTrans.ext (funext fun P => e.assoc_first f N P))

end Exchange

end CategoryTheory.Functor
