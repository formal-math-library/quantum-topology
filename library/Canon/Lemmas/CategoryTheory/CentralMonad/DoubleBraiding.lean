/-
The double braiding of the free half-braidings on conjugation coends.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso

/-!
# Twisting the comultiplication of conjugation coends by the double braiding

The coends `T V` have lax half-braidings `β`. A comultiplication `Z₂` followed by the double
braiding `β_V(T W) ≫ β_W(T V)` is again natural, coassociative and counital, with the same counit:
the laws of an opmonoidal functor do not determine `Z₂`.

* `CentralMonad.β_comul`, `CentralMonad.β_counit`: `Z₂` and `Z₀` commute with the half-braidings.
* `CentralMonad.doubleBraiding_naturality_left`, `CentralMonad.doubleBraiding_naturality_right`,
  `CentralMonad.doubleBraiding_coassoc`, `CentralMonad.doubleBraiding_counit_left`,
  `CentralMonad.doubleBraiding_counit_right`: the laws after twisting.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braidings of three conjugation coends satisfy the braid relation. -/
theorem β_braid {U V W : C} (P : ConjCoend U) (Q : ConjCoend V) (R : ConjCoend W) :
    P.β Q.T ▷ R.T ⊗≫ Q.T ◁ P.β R.T ⊗≫ Q.β R.T ▷ P.T =
      𝟙 _ ⊗≫ P.T ◁ Q.β R.T ⊗≫ P.β R.T ▷ Q.T ⊗≫ R.T ◁ P.β Q.T ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ (P.β (Q.T ⊗ R.T) ≫ Q.β R.T ▷ P.T) ⊗≫ 𝟙 _ := by
      rw [P.β_monoidal]; monoidal
    _ = 𝟙 _ ⊗≫ (P.T ◁ Q.β R.T ≫ P.β (R.T ⊗ Q.T)) ⊗≫ 𝟙 _ := by
      rw [P.β_natural]
    _ = _ := by
      rw [P.β_monoidal]; monoidal

/-- The two ways of braiding three conjugation coends twice around one another agree. -/
theorem β_fullTwist {U V W : C} (P : ConjCoend U) (Q : ConjCoend V) (R : ConjCoend W) :
    𝟙 _ ⊗≫ P.T ◁ Q.β R.T ⊗≫ P.β R.T ▷ Q.T ⊗≫ R.β P.T ▷ Q.T ⊗≫ P.T ◁ R.β Q.T ⊗≫
        P.β Q.T ▷ R.T ⊗≫ Q.β P.T ▷ R.T ⊗≫ 𝟙 ((P.T ⊗ Q.T) ⊗ R.T) =
      𝟙 ((P.T ⊗ Q.T) ⊗ R.T) ⊗≫ P.β Q.T ▷ R.T ⊗≫ Q.T ◁ P.β R.T ⊗≫ Q.T ◁ R.β P.T ⊗≫
        Q.β P.T ▷ R.T ⊗≫ P.T ◁ Q.β R.T ⊗≫ P.T ◁ R.β Q.T ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ P.T ◁ Q.β R.T ⊗≫ P.β R.T ▷ Q.T ⊗≫
          (R.β P.T ▷ Q.T ⊗≫ P.T ◁ R.β Q.T ⊗≫ P.β Q.T ▷ R.T) ⊗≫ Q.β P.T ▷ R.T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 ((P.T ⊗ Q.T) ⊗ R.T) ⊗≫ P.T ◁ Q.β R.T ⊗≫ P.β R.T ▷ Q.T ⊗≫
          R.T ◁ P.β Q.T ⊗≫ 𝟙 ((R.T ⊗ Q.T) ⊗ P.T)) ⊗≫
            R.β Q.T ▷ P.T ⊗≫ Q.T ◁ R.β P.T ⊗≫ Q.β P.T ▷ R.T ⊗≫ 𝟙 _ := by
      rw [β_braid R P Q]; monoidal
    _ = 𝟙 _ ⊗≫ P.β Q.T ▷ R.T ⊗≫ Q.T ◁ P.β R.T ⊗≫ Q.β R.T ▷ P.T ⊗≫
          (R.β Q.T ▷ P.T ⊗≫ Q.T ◁ R.β P.T ⊗≫ Q.β P.T ▷ R.T) ⊗≫ 𝟙 _ := by
      rw [← β_braid P Q R]; monoidal
    _ = 𝟙 _ ⊗≫ P.β Q.T ▷ R.T ⊗≫ Q.T ◁ P.β R.T ⊗≫
          (Q.β R.T ▷ P.T ⊗≫ R.T ◁ Q.β P.T ⊗≫ R.β P.T ▷ Q.T) ⊗≫ P.T ◁ R.β Q.T ⊗≫ 𝟙 _ := by
      rw [β_braid R Q P]; monoidal
    _ = _ := by
      rw [β_braid Q R P]; monoidal

variable (K : ∀ V : C, ConjCoend V)

/-- The comultiplication commutes with the half-braidings. -/
theorem β_comul (U V : C) (d : (K (U ⊗ V)).T ⟶ (K U).T ⊗ (K V).T)
    (hd : ∀ Z, (K (U ⊗ V)).u Z ≫ Z ◁ d = comulFamily K U V Z) (X : C) :
    d ▷ X ⊗≫ (K U).T ◁ (K V).β X ⊗≫ (K U).β X ▷ (K V).T =
      (K (U ⊗ V)).β X ≫ X ◁ d ≫ (α_ X (K U).T (K V).T).inv := by
  apply (K (U ⊗ V)).hom_ext
  intro Z
  symm
  calc
    _ = ((K (U ⊗ V)).u Z ▷ X ≫ (α_ Z (K (U ⊗ V)).T X).hom ≫ Z ◁ (K (U ⊗ V)).β X) ⊗≫
          Z ◁ X ◁ d ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((K (U ⊗ V)).u (Z ⊗ X) ≫ (Z ⊗ X) ◁ d) ⊗≫ 𝟙 _ := by
      rw [(K (U ⊗ V)).u_β]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ ((α_ V Z X).hom ≫ (K V).u (Z ⊗ X) ≫ (α_ Z X (K V).T).hom) ⊗≫
          ((α_ U Z X).hom ≫ (K U).u (Z ⊗ X) ≫ (α_ Z X (K U).T).hom) ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [hd]; dsimp only [comulFamily]; monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (K V).u Z ▷ X ⊗≫
          ((U ⊗ Z) ◁ (K V).β X ≫ (K U).u Z ▷ (X ⊗ (K V).T)) ⊗≫
            Z ◁ (K U).β X ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [← (K V).u_β, ← (K U).u_β]; monoidal
    _ = 𝟙 _ ⊗≫ (comulFamily K U V Z) ▷ X ⊗≫ Z ◁ (K U).T ◁ (K V).β X ⊗≫
            Z ◁ (K U).β X ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [comulFamily]; monoidal
    _ = _ := by
      rw [← hd]; monoidal

/-- The counit commutes with the half-braidings. -/
theorem β_counit (e : (K (𝟙_ C)).T ⟶ 𝟙_ C)
    (he : ∀ Z, (K (𝟙_ C)).u Z ≫ Z ◁ e = (λ_ Z).hom ≫ (ρ_ Z).inv) (X : C) :
    (K (𝟙_ C)).β X ≫ X ◁ e = e ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  apply (K (𝟙_ C)).hom_ext
  intro Z
  calc
    _ = ((K (𝟙_ C)).u Z ▷ X ≫ (α_ Z (K (𝟙_ C)).T X).hom ≫ Z ◁ (K (𝟙_ C)).β X) ≫
          Z ◁ X ◁ e := by monoidal
    _ = 𝟙 _ ⊗≫ ((K (𝟙_ C)).u (Z ⊗ X) ≫ (Z ⊗ X) ◁ e) ⊗≫ 𝟙 _ := by
      rw [(K (𝟙_ C)).u_β]; monoidal
    _ = 𝟙 _ ⊗≫ ((K (𝟙_ C)).u Z ≫ Z ◁ e) ▷ X ⊗≫ 𝟙 _ := by
      rw [he, he]; monoidal
    _ = _ := by monoidal

/-- The twisted comultiplication is natural on the left. -/
theorem doubleBraiding_naturality_left {V V' W : C} (f : V ⟶ V')
    {d : (K (V ⊗ W)).T ⟶ (K V).T ⊗ (K W).T} {d' : (K (V' ⊗ W)).T ⟶ (K V').T ⊗ (K W).T}
    {m : (K (V ⊗ W)).T ⟶ (K (V' ⊗ W)).T}
    (h : d ≫ map K f ▷ (K W).T = m ≫ d') :
    (d ≫ (K V).β (K W).T ≫ (K W).β (K V).T) ≫ map K f ▷ (K W).T =
      m ≫ d' ≫ (K V').β (K W).T ≫ (K W).β (K V').T := by
  rw [← reassoc_of% h, reassoc_of% (map_β K f (K W).T), (K W).β_natural]
  simp

/-- The twisted comultiplication is natural on the right. -/
theorem doubleBraiding_naturality_right {V W W' : C} (g : W ⟶ W')
    {d : (K (V ⊗ W)).T ⟶ (K V).T ⊗ (K W).T} {d' : (K (V ⊗ W')).T ⟶ (K V).T ⊗ (K W').T}
    {m : (K (V ⊗ W)).T ⟶ (K (V ⊗ W')).T}
    (h : d ≫ (K V).T ◁ map K g = m ≫ d') :
    (d ≫ (K V).β (K W).T ≫ (K W).β (K V).T) ≫ (K V).T ◁ map K g =
      m ≫ d' ≫ (K V).β (K W').T ≫ (K W').β (K V).T := by
  rw [← reassoc_of% h, reassoc_of% ((K V).β_natural (map K g)), map_β]
  simp

/-- The twisted comultiplication is coassociative. -/
theorem doubleBraiding_coassoc (U V W : C)
    {d₁ : (K ((U ⊗ V) ⊗ W)).T ⟶ (K (U ⊗ V)).T ⊗ (K W).T}
    {d₂ : (K (U ⊗ V)).T ⟶ (K U).T ⊗ (K V).T}
    {d₃ : (K (U ⊗ V ⊗ W)).T ⟶ (K U).T ⊗ (K (V ⊗ W)).T}
    {d₄ : (K (V ⊗ W)).T ⟶ (K V).T ⊗ (K W).T}
    {a : (K ((U ⊗ V) ⊗ W)).T ⟶ (K (U ⊗ V ⊗ W)).T}
    (h₂ : ∀ Z, (K (U ⊗ V)).u Z ≫ Z ◁ d₂ = comulFamily K U V Z)
    (h₄ : ∀ Z, (K (V ⊗ W)).u Z ≫ Z ◁ d₄ = comulFamily K V W Z)
    (h : d₁ ≫ d₂ ▷ (K W).T ≫ (α_ _ _ _).hom = a ≫ d₃ ≫ (K U).T ◁ d₄) :
    (d₁ ≫ (K (U ⊗ V)).β (K W).T ≫ (K W).β (K (U ⊗ V)).T) ≫
        (d₂ ≫ (K U).β (K V).T ≫ (K V).β (K U).T) ▷ (K W).T ≫ (α_ _ _ _).hom =
      a ≫ (d₃ ≫ (K U).β (K (V ⊗ W)).T ≫ (K (V ⊗ W)).β (K U).T) ≫
        (K U).T ◁ (d₄ ≫ (K V).β (K W).T ≫ (K W).β (K V).T) := by
  have hl : (K (U ⊗ V)).β (K W).T ≫ (K W).β (K (U ⊗ V)).T ≫ d₂ ▷ (K W).T =
      d₂ ▷ (K W).T ⊗≫ (K U).T ◁ (K V).β (K W).T ⊗≫ (K U).β (K W).T ▷ (K V).T ⊗≫
        (K W).β (K U).T ▷ (K V).T ⊗≫ (K U).T ◁ (K W).β (K V).T ⊗≫ 𝟙 (((K U).T ⊗ (K V).T) ⊗ (K W).T) := by
    rw [← (K W).β_natural d₂, (K W).β_monoidal]
    calc
      _ = ((K (U ⊗ V)).β (K W).T ≫ (K W).T ◁ d₂ ≫ (α_ _ _ _).inv) ⊗≫
          (K W).β (K U).T ▷ (K V).T ⊗≫ (K U).T ◁ (K W).β (K V).T ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← β_comul K U V d₂ h₂]; monoidal
  have hr : (K U).β (K (V ⊗ W)).T ≫ (K (V ⊗ W)).β (K U).T ≫ (K U).T ◁ d₄ =
      (K U).T ◁ d₄ ⊗≫ (K U).β (K V).T ▷ (K W).T ⊗≫ (K V).T ◁ (K U).β (K W).T ⊗≫
        (K V).T ◁ (K W).β (K U).T ⊗≫ (K V).β (K U).T ▷ (K W).T ⊗≫
          𝟙 ((K U).T ⊗ (K V).T ⊗ (K W).T) := by
    calc
      _ = (K U).β (K (V ⊗ W)).T ≫
          ((K (V ⊗ W)).β (K U).T ≫ (K U).T ◁ d₄ ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = ((K U).β (K (V ⊗ W)).T ≫ d₄ ▷ (K U).T) ⊗≫
          (K V).T ◁ (K W).β (K U).T ⊗≫ (K V).β (K U).T ▷ (K W).T ⊗≫ 𝟙 _ := by
        rw [← β_comul K V W d₄ h₄]; monoidal
      _ = _ := by rw [← (K U).β_natural d₄, (K U).β_monoidal]; monoidal
  calc
    _ = d₁ ≫ ((K (U ⊗ V)).β (K W).T ≫ (K W).β (K (U ⊗ V)).T ≫ d₂ ▷ (K W).T) ⊗≫
          (K U).β (K V).T ▷ (K W).T ⊗≫ (K V).β (K U).T ▷ (K W).T ⊗≫ 𝟙 _ := by monoidal
    _ = d₁ ≫ d₂ ▷ (K W).T ≫ (𝟙 _ ⊗≫ (K U).T ◁ (K V).β (K W).T ⊗≫
          (K U).β (K W).T ▷ (K V).T ⊗≫ (K W).β (K U).T ▷ (K V).T ⊗≫
          (K U).T ◁ (K W).β (K V).T ⊗≫ (K U).β (K V).T ▷ (K W).T ⊗≫
          (K V).β (K U).T ▷ (K W).T ⊗≫ 𝟙 (((K U).T ⊗ (K V).T) ⊗ (K W).T)) ⊗≫ 𝟙 _ := by
      rw [hl]; monoidal
    _ = (d₁ ≫ d₂ ▷ (K W).T ≫ (α_ _ _ _).hom) ⊗≫ (K U).β (K V).T ▷ (K W).T ⊗≫
          (K V).T ◁ (K U).β (K W).T ⊗≫ (K V).T ◁ (K W).β (K U).T ⊗≫
          (K V).β (K U).T ▷ (K W).T ⊗≫ (K U).T ◁ (K V).β (K W).T ⊗≫
          (K U).T ◁ (K W).β (K V).T ⊗≫ 𝟙 _ := by
      rw [β_fullTwist]; monoidal
    _ = a ≫ d₃ ≫ ((K U).T ◁ d₄ ⊗≫ (K U).β (K V).T ▷ (K W).T ⊗≫
          (K V).T ◁ (K U).β (K W).T ⊗≫ (K V).T ◁ (K W).β (K U).T ⊗≫
          (K V).β (K U).T ▷ (K W).T ⊗≫ 𝟙 ((K U).T ⊗ (K V).T ⊗ (K W).T)) ⊗≫
          (K U).T ◁ (K V).β (K W).T ⊗≫
          (K U).T ◁ (K W).β (K V).T ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← hr]; monoidal

/-- The counit is a left counit of the twisted comultiplication. -/
theorem doubleBraiding_counit_left (V : C) {e : (K (𝟙_ C)).T ⟶ 𝟙_ C}
    (he : ∀ Z, (K (𝟙_ C)).u Z ≫ Z ◁ e = (λ_ Z).hom ≫ (ρ_ Z).inv)
    {d : (K (𝟙_ C ⊗ V)).T ⟶ (K (𝟙_ C)).T ⊗ (K V).T} :
    (d ≫ (K (𝟙_ C)).β (K V).T ≫ (K V).β (K (𝟙_ C)).T) ≫ e ▷ (K V).T = d ≫ e ▷ (K V).T := by
  simp only [Category.assoc]
  rw [← (K V).β_natural e, (K V).β_unit, reassoc_of% (β_counit K e he (K V).T)]
  simp

/-- The counit is a right counit of the twisted comultiplication. -/
theorem doubleBraiding_counit_right (V : C) {e : (K (𝟙_ C)).T ⟶ 𝟙_ C}
    (he : ∀ Z, (K (𝟙_ C)).u Z ≫ Z ◁ e = (λ_ Z).hom ≫ (ρ_ Z).inv)
    {d : (K (V ⊗ 𝟙_ C)).T ⟶ (K V).T ⊗ (K (𝟙_ C)).T} :
    (d ≫ (K V).β (K (𝟙_ C)).T ≫ (K (𝟙_ C)).β (K V).T) ≫ (K V).T ◁ e = d ≫ (K V).T ◁ e := by
  simp only [Category.assoc]
  rw [β_counit K e he (K V).T, ← reassoc_of% ((K V).β_natural e), (K V).β_unit]
  simp

end CategoryTheory.CentralMonad
