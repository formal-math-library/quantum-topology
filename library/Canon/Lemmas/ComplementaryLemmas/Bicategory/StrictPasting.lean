import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Pasting of equalities in a strict bicategory

In a strict bicategory a functor is a pseudofunctor, with equalities for its coherence, and squares
that commute on the nose satisfy the laws for pasting.
-/

open CategoryTheory Bicategory Opposite

namespace ComplementaryLemmas.StrictPasting

variable {B : Type*} [Bicategory B] [Strict B]

theorem eqToHom_assoc {a b c d : B} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {pq : a ⟶ c} {qr : b ⟶ d}
    {s t : a ⟶ d} (h₁ : s = pq ≫ r) (h₂ : pq = p ≫ q) (h₃ : s = t) (h₄ : t = p ≫ qr)
    (h₅ : qr = q ≫ r) : eqToHom h₁ ≫ eqToHom h₂ ▷ r ≫ (α_ _ _ _).hom =
      eqToHom h₃ ≫ eqToHom h₄ ≫ p ◁ eqToHom h₅ := by
  simp [Strict.associator_eqToIso]

theorem eqToHom_leftUnitor {a b : B} {e : a ⟶ a} {p s : a ⟶ b} (h₁ : s = e ≫ p) (h₂ : e = 𝟙 a)
    (h₃ : s = p) : eqToHom h₁ ≫ eqToHom h₂ ▷ p ≫ (λ_ p).hom = eqToHom h₃ := by
  simp [Strict.leftUnitor_eqToIso]

theorem eqToHom_rightUnitor {a b : B} {e : b ⟶ b} {p s : a ⟶ b} (h₁ : s = p ≫ e) (h₂ : e = 𝟙 b)
    (h₃ : s = p) : eqToHom h₁ ≫ p ◁ eqToHom h₂ ≫ (ρ_ p).hom = eqToHom h₃ := by
  simp [Strict.rightUnitor_eqToIso]

variable {a b c a' b' c' : B}

theorem eqToHom_paste_vert {gX : a ⟶ a'} {gY : b ⟶ b'} {gZ : c ⟶ c'} {p : a ⟶ b} {q : b ⟶ c}
    {p' : a' ⟶ b'} {q' : b' ⟶ c'} {pq : a ⟶ c} {pq' : a' ⟶ c'} (h : pq ≫ gZ = gX ≫ pq')
    (h₁ : pq' = p' ≫ q') (h₂ : pq = p ≫ q) (h₃ : q ≫ gZ = gY ≫ q') (h₄ : p ≫ gY = gX ≫ p') :
    eqToHom h ≫ gX ◁ eqToHom h₁ =
      eqToHom h₂ ▷ gZ ≫ (α_ _ _ _).hom ≫ p ◁ eqToHom h₃ ≫ (α_ _ _ _).inv ≫ eqToHom h₄ ▷ q' ≫
        (α_ _ _ _).hom := by
  simp [Strict.associator_eqToIso]

theorem eqToHom_paste_horiz {gX : a ⟶ b} {hX : b ⟶ c} {kX : a ⟶ c} {gY : a' ⟶ b'} {hY : b' ⟶ c'}
    {kY : a' ⟶ c'} {p : a ⟶ a'} {p' : b ⟶ b'} {p'' : c ⟶ c'} (h : p ≫ kY = kX ≫ p'')
    (hkX : kX = gX ≫ hX) (hkY : kY = gY ≫ hY) (h₁ : p ≫ gY = gX ≫ p') (h₂ : p' ≫ hY = hX ≫ p'') :
    eqToHom h ≫ eqToHom hkX ▷ p'' =
      p ◁ eqToHom hkY ≫ (α_ _ _ _).inv ≫ eqToHom h₁ ▷ hY ≫ (α_ _ _ _).hom ≫ gX ◁ eqToHom h₂ ≫
        (α_ _ _ _).inv := by
  simp [Strict.associator_eqToIso]

variable {C : Type*} [Category C] (F : Cᵒᵖ ⥤ B)

theorem mapComp'_hom {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (F.toPseudofunctor'.mapComp' g.op.toLoc f.op.toLoc (f ≫ g).op.toLoc).hom =
      eqToHom (F.map_comp g.op f.op) :=
  congrArg Iso.hom (F.toPseudofunctor'.mapComp'_eq_mapComp g.op.toLoc f.op.toLoc)

theorem mapComp'_paste_horiz {X'' X' X Y'' Y' Y : C} {hX : X'' ⟶ X'} {gX : X' ⟶ X} {hY : Y'' ⟶ Y'}
    {gY : Y' ⟶ Y} {p : F.obj (op X) ⟶ F.obj (op Y)} {p' : F.obj (op X') ⟶ F.obj (op Y')}
    {p'' : F.obj (op X'') ⟶ F.obj (op Y'')}
    (h : p ≫ F.map (hY ≫ gY).op = F.map (hX ≫ gX).op ≫ p'')
    (h₁ : p ≫ F.map gY.op = F.map gX.op ≫ p') (h₂ : p' ≫ F.map hY.op = F.map hX.op ≫ p'') :
    eqToHom h ≫
        (F.toPseudofunctor'.mapComp' gX.op.toLoc hX.op.toLoc (hX ≫ gX).op.toLoc).hom ▷ p'' =
      p ◁ (F.toPseudofunctor'.mapComp' gY.op.toLoc hY.op.toLoc (hY ≫ gY).op.toLoc).hom ≫
        (α_ _ _ _).inv ≫ eqToHom h₁ ▷ F.map hY.op ≫ (α_ _ _ _).hom ≫ F.map gX.op ◁ eqToHom h₂ ≫
        (α_ _ _ _).inv := by
  rw [mapComp'_hom, mapComp'_hom]
  exact eqToHom_paste_horiz h _ _ h₁ h₂

end ComplementaryLemmas.StrictPasting
