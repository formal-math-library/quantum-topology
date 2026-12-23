import Canon.AlgebraicGeometry.Perverse.SixFunctor

/-!
# The formalism of four functors pulled back along a functor of spaces

A formalism of four functors on a category of spaces `C` gives one on every category `E` with a
functor `G : E ⥤ C`: the sheaves on `X` are those on `G X`.
-/

open CategoryTheory Limits Pretriangulated Triangulated

noncomputable section

namespace ComplementaryLemmas.FourFunctors

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D)

namespace Comap

variable {X Y Z W : C}

/-- `e^* ≅ 𝟭` for `e = 𝟙`. -/
def pullbackId {e : X ⟶ X} (h : e = 𝟙 X) : F.pullback e ≅ 𝟭 (D X) :=
  eqToIso (by rw [h]) ≪≫ F.pullbackId X

/-- `p^* ≅ f^* g^*` for `p = g ∘ f`. -/
def pullbackComp {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z} (h : p = f ≫ g) :
    F.pullback p ≅ F.pullback g ⋙ F.pullback f :=
  eqToIso (by rw [h]) ≪≫ F.pullbackComp f g

/-- `e^! ≅ 𝟭` for `e = 𝟙`. -/
def pullbackShriekId {e : X ⟶ X} (h : e = 𝟙 X) : F.pullbackShriek e ≅ 𝟭 (D X) :=
  eqToIso (by rw [h]) ≪≫ F.pullbackShriekId X

/-- `p^! ≅ f^! g^!` for `p = g ∘ f`. -/
def pullbackShriekComp {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z} (h : p = f ≫ g) :
    F.pullbackShriek p ≅ F.pullbackShriek g ⋙ F.pullbackShriek f :=
  eqToIso (by rw [h]) ≪≫ F.pullbackShriekComp f g

theorem pullback_assoc {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {fg : X ⟶ Z} {gh : Y ⟶ W} {p q : X ⟶ W}
    (hfg : fg = f ≫ g) (hgh : gh = g ≫ h) (hp : p = fg ≫ h) (hq : q = f ≫ gh) :
    (pullbackComp F hp).hom ≫ Functor.whiskerLeft (F.pullback h) (pullbackComp F hfg).hom ≫
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (pullbackComp F hgh).inv (F.pullback f) ≫
          (pullbackComp F hq).inv = eqToHom (by rw [hp, hq, hfg, hgh, Category.assoc]) := by
  subst hfg hgh hp hq
  simpa [pullbackComp] using F.pullback_assoc f g h

theorem pullback_id_comp {e : X ⟶ X} {f p : X ⟶ Y} (he : e = 𝟙 X) (hp : p = e ≫ f) :
    (pullbackComp F hp).hom ≫ Functor.whiskerLeft (F.pullback f) (pullbackId F he).hom ≫
      (Functor.rightUnitor _).hom = eqToHom (by rw [hp, he, Category.id_comp]) := by
  subst he hp
  simpa [pullbackComp, pullbackId] using F.pullback_id_comp f

theorem pullback_comp_id {e : Y ⟶ Y} {f p : X ⟶ Y} (he : e = 𝟙 Y) (hp : p = f ≫ e) :
    (pullbackComp F hp).hom ≫ Functor.whiskerRight (pullbackId F he).hom (F.pullback f) ≫
      (Functor.leftUnitor _).hom = eqToHom (by rw [hp, he, Category.comp_id]) := by
  subst he hp
  simpa [pullbackComp, pullbackId] using F.pullback_comp_id f

theorem pullbackShriek_assoc {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {fg : X ⟶ Z} {gh : Y ⟶ W}
    {p q : X ⟶ W} (hfg : fg = f ≫ g) (hgh : gh = g ≫ h) (hp : p = fg ≫ h) (hq : q = f ≫ gh) :
    (pullbackShriekComp F hp).hom ≫
      Functor.whiskerLeft (F.pullbackShriek h) (pullbackShriekComp F hfg).hom ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (pullbackShriekComp F hgh).inv (F.pullbackShriek f) ≫
            (pullbackShriekComp F hq).inv =
              eqToHom (by rw [hp, hq, hfg, hgh, Category.assoc]) := by
  subst hfg hgh hp hq
  simpa [pullbackShriekComp] using F.pullbackShriek_assoc f g h

theorem pullbackShriek_id_comp {e : X ⟶ X} {f p : X ⟶ Y} (he : e = 𝟙 X) (hp : p = e ≫ f) :
    (pullbackShriekComp F hp).hom ≫
      Functor.whiskerLeft (F.pullbackShriek f) (pullbackShriekId F he).hom ≫
        (Functor.rightUnitor _).hom = eqToHom (by rw [hp, he, Category.id_comp]) := by
  subst he hp
  simpa [pullbackShriekComp, pullbackShriekId] using F.pullbackShriek_id_comp f

theorem pullbackShriek_comp_id {e : Y ⟶ Y} {f p : X ⟶ Y} (he : e = 𝟙 Y) (hp : p = f ≫ e) :
    (pullbackShriekComp F hp).hom ≫
      Functor.whiskerRight (pullbackShriekId F he).hom (F.pullbackShriek f) ≫
        (Functor.leftUnitor _).hom = eqToHom (by rw [hp, he, Category.comp_id]) := by
  subst he hp
  simpa [pullbackShriekComp, pullbackShriekId] using F.pullbackShriek_comp_id f

theorem forgetSupports_id {e : X ⟶ X} (he : e = 𝟙 X) : F.forgetSupports e =
    ((conjugateIsoEquiv Adjunction.id (F.adjShriek e)).symm (pullbackShriekId F he).symm).hom ≫
      (conjugateIsoEquiv (F.adjPullback e) Adjunction.id (pullbackId F he).symm).inv := by
  subst he
  simpa [pullbackShriekId, pullbackId] using F.forgetSupports_id X

theorem forgetSupports_comp {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z} (hp : p = f ≫ g) :
    F.forgetSupports p =
      ((conjugateIsoEquiv ((F.adjShriek f).comp (F.adjShriek g)) (F.adjShriek p)).symm
          (pullbackShriekComp F hp).symm).hom ≫ (F.forgetSupports f ◫ F.forgetSupports g) ≫
        (conjugateIsoEquiv (F.adjPullback p) ((F.adjPullback g).comp (F.adjPullback f))
          (pullbackComp F hp).symm).inv := by
  subst hp
  simpa [pullbackShriekComp, pullbackComp] using F.forgetSupports_comp f g

end Comap

variable {E : Type u₃} [Category.{v₃} E] (G : E ⥤ C)

/-- The formalism on `E` whose sheaves on `X` are the sheaves on `G X`. -/
def comap : FourFunctorFormalism E (fun X => D (G.obj X)) where
  pushforward f := F.pushforward (G.map f)
  pushforwardProper f := F.pushforwardProper (G.map f)
  pullback f := F.pullback (G.map f)
  pullbackShriek f := F.pullbackShriek (G.map f)
  adjPullback f := F.adjPullback (G.map f)
  adjShriek f := F.adjShriek (G.map f)
  pullbackId X := Comap.pullbackId F (G.map_id X)
  pullbackComp f g := Comap.pullbackComp F (G.map_comp f g)
  pullback_assoc f g h := Comap.pullback_assoc F (G.map_comp f g) (G.map_comp g h)
    (G.map_comp (f ≫ g) h) (G.map_comp f (g ≫ h))
  pullback_id_comp {X _} f := Comap.pullback_id_comp F (G.map_id X) (G.map_comp (𝟙 X) f)
  pullback_comp_id {_ Y} f := Comap.pullback_comp_id F (G.map_id Y) (G.map_comp f (𝟙 Y))
  pullbackShriekId X := Comap.pullbackShriekId F (G.map_id X)
  pullbackShriekComp f g := Comap.pullbackShriekComp F (G.map_comp f g)
  pullbackShriek_assoc f g h := Comap.pullbackShriek_assoc F (G.map_comp f g) (G.map_comp g h)
    (G.map_comp (f ≫ g) h) (G.map_comp f (g ≫ h))
  pullbackShriek_id_comp {X _} f :=
    Comap.pullbackShriek_id_comp F (G.map_id X) (G.map_comp (𝟙 X) f)
  pullbackShriek_comp_id {_ Y} f :=
    Comap.pullbackShriek_comp_id F (G.map_id Y) (G.map_comp f (𝟙 Y))
  forgetSupports f := F.forgetSupports (G.map f)
  forgetSupports_id X := Comap.forgetSupports_id F (G.map_id X)
  forgetSupports_comp f g := Comap.forgetSupports_comp F (G.map_comp f g)

end ComplementaryLemmas.FourFunctors
