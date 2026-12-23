import Canon.Lemmas.CategoryTheory.KaroubiMonoidal

/-!
# Half-braidings of retracts in the Karoubi envelope

Let `(X, e)` be an object of the Karoubi envelope of a monoidal category `C`, and `σ W : X ⊗ W ≅
W ⊗ X` a family of isomorphisms of `C` that commutes with the idempotent `e`, is compatible
with tensor products, and is natural in `W` after composition with `e`.  Then the morphisms
`σ W` cut down by `e` and by the idempotents of the objects of the envelope form a half-braiding
of `(X, e)`: `CategoryTheory.Idempotents.Karoubi.halfBraidingOfIdem`.

For `e = 𝟙` this is the half-braiding of `CategoryTheory.Idempotents.Karoubi.centerObj`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] monoidalCategory

/-- The hexagon of two morphisms `B : X ⊗ W ⟶ W ⊗ X` and `B' : X ⊗ W' ⟶ W' ⊗ X` that absorb
idempotents `e`, `p`, `p'` of `X`, `W`, `W'` is not changed by these idempotents. -/
theorem hexagon_of_absorb {X W W' : C} {e : X ⟶ X} {p : W ⟶ W} {p' : W' ⟶ W'}
    (hp : p ≫ p = p) (hp' : p' ≫ p' = p') (he : e ≫ e = e)
    (B : X ⊗ W ⟶ W ⊗ X) (B' : X ⊗ W' ⟶ W' ⊗ X)
    (h1 : (e ⊗ₘ p) ≫ B ≫ (p ⊗ₘ e) = B) (h2 : B ≫ p ▷ X = B)
    (h3 : (e ⊗ₘ p') ≫ B' ≫ (p' ⊗ₘ e) = B') (h4 : X ◁ p' ≫ B' = B') :
    ((e ⊗ₘ (p ⊗ₘ p')) ≫ (α_ X W W').inv) ≫ (B ⊗ₘ p') ≫ (((p ⊗ₘ e) ⊗ₘ p') ≫ (α_ W X W').hom) ≫
        (p ⊗ₘ B') ≫ ((p ⊗ₘ (p' ⊗ₘ e)) ≫ (α_ W W' X).inv) =
      (α_ X W W').inv ≫ B ▷ W' ≫ (α_ W X W').hom ≫ W ◁ B' ≫ (α_ W W' X).inv := by
  have h3' : B' ≫ (p' ⊗ₘ e) = B' := by
    rw [← h3, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hp', he]
  have hA : ((e ⊗ₘ p) ⊗ₘ p') ≫ (B ⊗ₘ p') ≫ ((p ⊗ₘ e) ⊗ₘ p') = B ⊗ₘ p' := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h1, hp', hp']
  have hC : (p ⊗ₘ B') ≫ (p ⊗ₘ (p' ⊗ₘ e)) = p ▷ (X ⊗ W') ≫ W ◁ B' := by
    rw [tensorHom_comp_tensorHom, hp, h3', tensorHom_def]
  have hD : B ▷ W' ≫ (W ⊗ X) ◁ p' ≫ (α_ W X W').hom ≫ p ▷ (X ⊗ W') ≫ W ◁ B' =
      B ▷ W' ≫ (α_ W X W').hom ≫ W ◁ B' := by
    rw [← associator_naturality_left_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      h2, associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, h4]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, reassoc_of% hA, reassoc_of% hC, tensorHom_def B p']
  simp only [Category.assoc]
  rw [reassoc_of% hD]

section Cut

variable (P : Karoubi C) (σ : ∀ W : C, P.X ⊗ W ≅ W ⊗ P.X)
  (hp : ∀ W : C, P.p ▷ W ≫ (σ W).hom = (σ W).hom ≫ W ◁ P.p)
  (hnat : ∀ {W W' : C} (f : W ⟶ W'),
    P.X ◁ f ≫ (σ W').hom ≫ W' ◁ P.p = (σ W).hom ≫ f ▷ P.X ≫ W' ◁ P.p)

include hp in
/-- The family `σ` cut down by the idempotent is not changed by the idempotent on the right. -/
@[reassoc]
theorem cut_comp_whiskerLeft_p (W : C) :
    P.p ▷ W ≫ (σ W).hom ≫ W ◁ P.p = P.p ▷ W ≫ (σ W).hom := by
  rw [← hp, ← comp_whiskerRight_assoc, P.idem]

include hp hnat in
/-- The family `σ` cut down by the idempotent is natural. -/
@[reassoc]
theorem whiskerLeft_comp_cut {W W' : C} (f : W ⟶ W') :
    P.X ◁ f ≫ P.p ▷ W' ≫ (σ W').hom = P.p ▷ W ≫ (σ W).hom ≫ f ▷ P.X := by
  rw [hp, hnat f, reassoc_of% (hp W), whisker_exchange]

include hp in
/-- The inverses of the family `σ` commute with the idempotent. -/
@[reassoc]
theorem whiskerLeft_p_comp_inv (W : C) :
    W ◁ P.p ≫ (σ W).inv = (σ W).inv ≫ P.p ▷ W := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

include hp in
/-- The family `σ` cut down by the idempotent, followed by its inverse cut down by the
idempotent, is the idempotent. -/
@[reassoc]
theorem cut_comp_cut_inv (W : C) :
    P.p ▷ W ≫ (σ W).hom ≫ W ◁ P.p ≫ (σ W).inv = P.p ▷ W := by
  rw [cut_comp_whiskerLeft_p_assoc P σ hp, Iso.hom_inv_id, Category.comp_id]

include hp in
/-- The inverse of the family `σ` cut down by the idempotent, followed by the family cut down
by the idempotent, is the idempotent. -/
@[reassoc]
theorem cut_inv_comp_cut (W : C) :
    W ◁ P.p ≫ (σ W).inv ≫ P.p ▷ W ≫ (σ W).hom = W ◁ P.p := by
  rw [hp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, P.idem]

include hp hnat in
/-- The inverses of the family `σ` cut down by the idempotent are natural. -/
@[reassoc]
theorem whiskerRight_comp_cut_inv {W W' : C} (f : W ⟶ W') :
    f ▷ P.X ≫ W' ◁ P.p ≫ (σ W').inv = W ◁ P.p ≫ (σ W).inv ≫ P.X ◁ f := by
  rw [← cancel_epi (σ W).hom, ← reassoc_of% (hp W), Iso.hom_inv_id_assoc,
    ← whisker_exchange_assoc, ← reassoc_of% (hp W),
    ← whiskerLeft_comp_cut_assoc P σ hp hnat f, Iso.hom_inv_id, Category.comp_id,
    whisker_exchange]

include hp hnat in
/-- The family `σ` cut down by the idempotent of `P` and by that of an object `U` of the
envelope is a morphism of the envelope. -/
theorem cut_comm (U : Karoubi C) :
    (P.p ⊗ₘ U.p) ≫ (P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom) ≫ (U.p ⊗ₘ P.p) =
      P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom := by
  rw [tensorHom_def P.p U.p, tensorHom_def U.p P.p]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, U.idem,
    ← whiskerLeft_comp_cut_assoc P σ hp hnat U.p, cut_comp_whiskerLeft_p P σ hp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, P.idem]

include hp hnat in
/-- The inverses of the family `σ` cut down by the idempotent of `P` and by that of an object
`U` of the envelope are morphisms of the envelope. -/
theorem cut_inv_comm (U : Karoubi C) :
    (U.p ⊗ₘ P.p) ≫ (U.p ▷ P.X ≫ U.X ◁ P.p ≫ (σ U.X).inv) ≫ (P.p ⊗ₘ U.p) =
      U.p ▷ P.X ≫ U.X ◁ P.p ≫ (σ U.X).inv := by
  rw [tensorHom_def P.p U.p, tensorHom_def U.p P.p]
  simp only [Category.assoc]
  rw [← whiskerLeft_p_comp_inv_assoc P σ hp, ← MonoidalCategory.whiskerLeft_comp_assoc, P.idem,
    ← whiskerRight_comp_cut_inv P σ hp hnat U.p, ← comp_whiskerRight_assoc, U.idem,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, U.idem,
    ← MonoidalCategory.whiskerLeft_comp_assoc, P.idem]

include hp hnat in
/-- The family `σ` cut down by the idempotents, followed by its inverse cut down by the
idempotents, is the idempotent of the tensor product. -/
theorem cut_comp_cut_inv' (U : Karoubi C) :
    (P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom) ≫ U.p ▷ P.X ≫ U.X ◁ P.p ≫ (σ U.X).inv =
      P.p ⊗ₘ U.p := by
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_cut_assoc P σ hp hnat U.p, cut_comp_cut_inv P σ hp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem, whisker_exchange, tensorHom_def]

include hp hnat in
/-- The inverse of the family `σ` cut down by the idempotents, followed by the family cut down
by the idempotents, is the idempotent of the tensor product. -/
theorem cut_inv_comp_cut' (U : Karoubi C) :
    (U.p ▷ P.X ≫ U.X ◁ P.p ≫ (σ U.X).inv) ≫ P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom =
      U.p ⊗ₘ P.p := by
  simp only [Category.assoc]
  rw [← whiskerRight_comp_cut_inv_assoc P σ hp hnat U.p, cut_inv_comp_cut P σ hp,
    ← comp_whiskerRight_assoc, U.idem, tensorHom_def]

include hp hnat in
/-- The family `σ` cut down by the idempotents is natural for the morphisms of the envelope. -/
theorem cut_naturality {U U' : Karoubi C} (f : U ⟶ U') :
    (P.p ⊗ₘ f.f) ≫ P.X ◁ U'.p ≫ P.p ▷ U'.X ≫ (σ U'.X).hom =
      (P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom) ≫ (f.f ⊗ₘ P.p) := by
  rw [tensorHom_def P.p f.f, tensorHom_def f.f P.p]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, comp_p,
    whiskerLeft_comp_cut P σ hp hnat f.f, ← comp_whiskerRight_assoc, P.idem,
    ← whiskerLeft_comp_cut_assoc P σ hp hnat f.f, cut_comp_whiskerLeft_p P σ hp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, p_comp, whiskerLeft_comp_cut P σ hp hnat f.f]

variable (hmon : ∀ W W' : C, (σ (W ⊗ W')).hom =
    (α_ P.X W W').inv ≫ (σ W).hom ▷ W' ≫ (α_ W P.X W').hom ≫ W ◁ (σ W').hom ≫
      (α_ W W' P.X).inv)

include hp hmon in
/-- The family `σ` cut down by the idempotent is compatible with tensor products. -/
theorem cut_tensor (W W' : C) :
    P.p ▷ (W ⊗ W') ≫ (σ (W ⊗ W')).hom =
      (α_ P.X W W').inv ≫ (P.p ▷ W ≫ (σ W).hom) ▷ W' ≫ (α_ W P.X W').hom ≫
        W ◁ (P.p ▷ W' ≫ (σ W').hom) ≫ (α_ W W' P.X).inv := by
  have h1 : (P.p ▷ W ≫ (σ W).hom) ▷ W' ≫ (α_ W P.X W').hom ≫ W ◁ (σ W').hom =
      (P.p ▷ W ≫ (σ W).hom) ▷ W' ≫ (α_ W P.X W').hom ≫ W ◁ (P.p ▷ W' ≫ (σ W').hom) := by
    conv_lhs => rw [← cut_comp_whiskerLeft_p P σ hp W]
    rw [← Category.assoc (P.p ▷ W), comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [hmon, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    reassoc_of% h1]

include hp hnat hmon in
/-- The family `σ` cut down by the idempotents satisfies the hexagon identity in the
envelope. -/
theorem cut_monoidal (U U' : Karoubi C) :
    P.X ◁ (U.p ⊗ₘ U'.p) ≫ P.p ▷ (U.X ⊗ U'.X) ≫ (σ (U.X ⊗ U'.X)).hom =
      ((P.p ⊗ₘ (U.p ⊗ₘ U'.p)) ≫ (α_ P.X U.X U'.X).inv) ≫
        ((P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom) ⊗ₘ U'.p) ≫
          (((U.p ⊗ₘ P.p) ⊗ₘ U'.p) ≫ (α_ U.X P.X U'.X).hom) ≫
            (U.p ⊗ₘ (P.X ◁ U'.p ≫ P.p ▷ U'.X ≫ (σ U'.X).hom)) ≫
              ((U.p ⊗ₘ (U'.p ⊗ₘ P.p)) ≫ (α_ U.X U'.X P.X).inv) := by
  have h2 : (P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom) ≫ U.p ▷ P.X =
      P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom := by
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp_cut P σ hp hnat U.p,
      ← MonoidalCategory.whiskerLeft_comp_assoc, U.idem]
  have h4 : P.X ◁ U'.p ≫ P.X ◁ U'.p ≫ P.p ▷ U'.X ≫ (σ U'.X).hom =
      P.X ◁ U'.p ≫ P.p ▷ U'.X ≫ (σ U'.X).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, U'.idem]
  rw [hexagon_of_absorb U.idem U'.idem P.idem _ _ (cut_comm P σ hp hnat U) h2
    (cut_comm P σ hp hnat U') h4, cut_tensor P σ hp hmon, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc]

/-- **A half-braiding of a retract.**  Let `P = (X, e)` be an object of the Karoubi envelope of
a monoidal category and `σ W : X ⊗ W ≅ W ⊗ X` a family of isomorphisms that commutes with `e`,
is natural in `W` after composition with `e`, and is compatible with tensor products.  Then
`P` has a half-braiding, which at an object `(W, p)` of the envelope is `σ W` cut down by `e`
and `p`. -/
def halfBraidingOfIdem : HalfBraiding P where
  β U :=
    { hom := ⟨P.X ◁ U.p ≫ P.p ▷ U.X ≫ (σ U.X).hom, cut_comm P σ hp hnat U⟩
      inv := ⟨U.p ▷ P.X ≫ U.X ◁ P.p ≫ (σ U.X).inv, cut_inv_comm P σ hp hnat U⟩
      hom_inv_id := Hom.ext (cut_comp_cut_inv' P σ hp hnat U)
      inv_hom_id := Hom.ext (cut_inv_comp_cut' P σ hp hnat U) }
  monoidal U U' := Hom.ext (cut_monoidal P σ hp hnat hmon U U')
  naturality f := Hom.ext (cut_naturality P σ hp hnat f)

end Cut

end CategoryTheory.Idempotents.Karoubi
