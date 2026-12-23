/-
Composite bifunctors of the shape pullbacks, product, pullback, pushforward.
-/
import Mathlib.CategoryTheory.Localization.Bifunctor
import Mathlib.CategoryTheory.Whiskering

/-!
# Composite bifunctors of the shape pullbacks, product, pullback, pushforward

Convolutions are made by pulling two objects back, multiplying them, pulling the product back and
pushing forward.  With one variable fixed this is a composite of functors, and if every step is
induced by functors on other categories, naturally, then so is the whole.

## Main definitions

* `CategoryTheory.Functor.pullPush`
* `CategoryTheory.Functor.pullPushObjIso`, `pullPushFlipObjIso`
* `CategoryTheory.Functor.pullPushFactors`
-/

namespace CategoryTheory.Functor

open Category

variable {A B W V V' C : Type*} [Category* A] [Category* B] [Category* W] [Category* V]
  [Category* V'] [Category* C] (p : A ⥤ W) (q : B ⥤ W) (E : W ⥤ W ⥤ V) (Δ : V ⥤ V')
  (π : V' ⥤ C)

/-- The bifunctor `(a, b) ↦ π (Δ (E (q b) (p a)))`. -/
abbrev pullPush : A ⥤ B ⥤ C :=
  p ⋙ (E ⋙ (whiskeringRight _ _ _).obj Δ).flip ⋙ (whiskeringLeft _ _ _).obj q ⋙
    (whiskeringRight _ _ _).obj π

/-- With the first variable fixed it is a composite. -/
def pullPushObjIso (a : A) :
    q ⋙ E.flip.obj (p.obj a) ⋙ Δ ⋙ π ≅ (pullPush p q E Δ π).obj a :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- With the second variable fixed it is a composite. -/
def pullPushFlipObjIso (b : B) :
    p ⋙ E.obj (q.obj b) ⋙ Δ ⋙ π ≅ (pullPush p q E Δ π).flip.obj b :=
  NatIso.ofComponents fun _ => Iso.refl _

variable {A' B' W' Y Y' Z : Type*} [Category* A'] [Category* B'] [Category* W'] [Category* Y]
  [Category* Y'] [Category* Z] {p} {q} {E} {Δ} {π} {p' : A' ⥤ W'} {q' : B' ⥤ W'}
  {E' : W' ⥤ W' ⥤ Y} {Δ' : Y ⥤ Y'} {π' : Y' ⥤ Z} {LA : A ⥤ A'} {LB : B ⥤ B'} {LW : W ⥤ W'}
  {LV : V ⥤ Y} {LV' : V' ⥤ Y'} {LC : C ⥤ Z}
  (ep : LA ⋙ p' ≅ p ⋙ LW) (eq : LB ⋙ q' ≅ q ⋙ LW)
  (eE : (((whiskeringLeft₂ Y).obj LW).obj LW).obj E' ≅ E ⋙ (whiskeringRight _ _ _).obj LV)
  (eΔ : LV ⋙ Δ' ≅ Δ ⋙ LV') (eπ : LV' ⋙ π' ≅ π ⋙ LC)

/-- If each step is induced, so is the whole. -/
def pullPushFactors (a : A) (b : B) :
    ((pullPush p' q' E' Δ' π').obj (LA.obj a)).obj (LB.obj b) ≅
      LC.obj (((pullPush p q E Δ π).obj a).obj b) :=
  π'.mapIso (Δ'.mapIso ((E'.mapIso (eq.app b)).app _ ≪≫ (E'.obj _).mapIso (ep.app a) ≪≫
    (eE.app _).app _) ≪≫ eΔ.app _) ≪≫ eπ.app _

/-- The comparison is natural in the first variable. -/
theorem pullPushFactors_naturality_left {a a' : A} (f : a ⟶ a') (b : B) :
    ((pullPush p' q' E' Δ' π').map (LA.map f)).app (LB.obj b) ≫
        (pullPushFactors ep eq eE eΔ eπ a' b).hom =
      (pullPushFactors ep eq eE eΔ eπ a b).hom ≫
        LC.map (((pullPush p q E Δ π).map f).app b) := by
  have h₁ := ep.hom.naturality f
  have h₂ := (eE.hom.app (q.obj b)).naturality (p.map f)
  have h₃ := eΔ.hom.naturality ((E.obj (q.obj b)).map (p.map f))
  have h₄ := eπ.hom.naturality (Δ.map ((E.obj (q.obj b)).map (p.map f)))
  dsimp at h₁ h₂ h₃ h₄
  dsimp [pullPushFactors]
  simp only [assoc, ← h₄, ← π'.map_comp_assoc]
  congr 2
  simp only [assoc, ← h₃, ← Δ'.map_comp_assoc]
  congr 2
  simp only [assoc, ← h₂, NatTrans.naturality_assoc, ← (E'.obj _).map_comp_assoc, h₁]

/-- The comparison is natural in the second variable. -/
theorem pullPushFactors_naturality_right (a : A) {b b' : B} (g : b ⟶ b') :
    ((pullPush p' q' E' Δ' π').obj (LA.obj a)).map (LB.map g) ≫
        (pullPushFactors ep eq eE eΔ eπ a b').hom =
      (pullPushFactors ep eq eE eΔ eπ a b).hom ≫
        LC.map (((pullPush p q E Δ π).obj a).map g) := by
  have h₁ := eq.hom.naturality g
  have h₂ := congr_app (eE.hom.naturality (q.map g)) (p.obj a)
  have h₃ := eΔ.hom.naturality ((E.map (q.map g)).app (p.obj a))
  have h₄ := eπ.hom.naturality (Δ.map ((E.map (q.map g)).app (p.obj a)))
  dsimp at h₁ h₂ h₃ h₄
  dsimp [pullPushFactors]
  simp only [assoc, ← h₄, ← π'.map_comp_assoc]
  congr 2
  simp only [assoc, ← h₃, ← Δ'.map_comp_assoc]
  congr 2
  simp only [assoc, ← h₂, ← NatTrans.comp_app_assoc, ← E'.map_comp, h₁]
  simp only [E'.map_comp, NatTrans.comp_app, assoc, NatTrans.naturality_assoc]

end CategoryTheory.Functor
