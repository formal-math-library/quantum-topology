import Canon.Lemmas.Bicategory.ArrowGray

/-!
# The strict 2-functor on the Gray square induced by a cubical homomorphism

Let `F` be a homomorphism from the product of the arrow with itself to a strict 2-category
that is strictly unital and whose composition cells at `(f, g₁)` then `(𝟙, g₂)` and at
`(f₁, 𝟙)` then `(f₂, g)` are identities. This file builds the strict 2-functor
`CategoryTheory.Bicategory.ArrowGray.lift` on the Gray square that sends a path that goes
right first to `F` of the pair of 1-cells under it (`liftMap_of_up_false`), the path that goes
up first to the composite of `F` of its two edges (`liftMap_of_up_true`), and the 2-cell
between two parallel paths to the composite of the comparison cells `liftIso`, which are
identities or composition cells of `F`.
-/

universe w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ArrowGray

variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The pair of vertices of the arrow that an object of the Gray square stands for. -/
abbrev toProd (x : ArrowGray) : ArrowTwoCat × ArrowTwoCat :=
  (⟨x.fst⟩, ⟨x.snd⟩)

/-- The 1-cell of the product of the arrow with itself between two comparable pairs. -/
abbrev prodHom {x y : ArrowGray} (h₁ : x.fst ≤ y.fst) (h₂ : x.snd ≤ y.snd) :
    x.toProd ⟶ y.toProd :=
  (homOfLE h₁).toLoc ×ₘ (homOfLE h₂).toLoc

variable (F : ArrowTwoCat × ArrowTwoCat ⥤ᵖ D)

/-- The image of a 1-cell of the Gray square with the given flag: `F` of the pair of 1-cells, or,
for a path that goes up first, the composite of `F` of the vertical and of the horizontal
edge. -/
def liftMapAux {x y : ArrowGray} (h₁ : x.fst ≤ y.fst) (h₂ : x.snd ≤ y.snd) :
    Bool → (F.obj x.toProd ⟶ F.obj y.toProd)
  | true => F.map (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl h₂) ≫
      F.map (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) h₁ le_rfl)
  | false => F.map (prodHom h₁ h₂)

/-- The comparison of the image of a 1-cell with `F` of the pair of 1-cells: the identity, or
the composition cell of `F` at the vertical and the horizontal edge. -/
def liftIsoAux {x y : ArrowGray} (h₁ : x.fst ≤ y.fst) (h₂ : x.snd ≤ y.snd) :
    (b : Bool) → (liftMapAux F h₁ h₂ b ≅ F.map (prodHom h₁ h₂))
  | true => (F.mapComp (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl h₂)
      (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) h₁ le_rfl)).symm
  | false => Iso.refl _

/-- The image of a 1-cell of the Gray square under the 2-functor induced by `F`. -/
def liftMap {x y : ArrowGray} (p : x ⟶ y) : F.obj x.toProd ⟶ F.obj y.toProd :=
  liftMapAux F p.le_fst p.le_snd p.up

/-- The comparison of the image of a 1-cell with `F` of the pair of 1-cells under it. -/
def liftIso {x y : ArrowGray} (p : x ⟶ y) : liftMap F p ≅ F.map (prodHom p.le_fst p.le_snd) :=
  liftIsoAux F p.le_fst p.le_snd p.up

/-- The image of the 2-cell between two parallel 1-cells of the Gray square. -/
def lift₂ {x y : ArrowGray} (p q : x ⟶ y) : liftMap F p ⟶ liftMap F q :=
  (liftIso F p).hom ≫ (liftIso F q).inv

@[simp]
theorem lift₂_self {x y : ArrowGray} (p : x ⟶ y) : lift₂ F p p = 𝟙 _ :=
  (liftIso F p).hom_inv_id

@[simp]
theorem lift₂_comp {x y : ArrowGray} (p q r : x ⟶ y) :
    lift₂ F p q ≫ lift₂ F q r = lift₂ F p r := by
  simp [lift₂]

theorem lift₂_congr {x y : ArrowGray} {p p' q q' : x ⟶ y} (hp : p = p') (hq : q = q') :
    lift₂ F p q = eqToHom (by rw [hp]) ≫ lift₂ F p' q' ≫ eqToHom (by rw [hq]) := by
  subst hp hq
  simp

theorem liftMap_of_up_false {x y : ArrowGray} (p : x ⟶ y) (h : p.up = false) :
    liftMap F p = F.map (prodHom p.le_fst p.le_snd) := by
  unfold liftMap
  rw [h]
  rfl

theorem liftMap_of_up_true {x y : ArrowGray} (p : x ⟶ y) (h : p.up = true) :
    liftMap F p = F.map (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd) ≫
      F.map (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl) := by
  unfold liftMap
  rw [h]
  rfl

/-- An endomorphism of an object of the Gray square does not go up first. -/
theorem up_of_endo {x : ArrowGray} (p : x ⟶ x) : p.up = false := by
  cases h : p.up
  · rfl
  · obtain ⟨⟨h₀, -⟩, h₁, -⟩ := p.up_eq h
    exact absurd (h₀.symm.trans h₁) (by decide)

/-- The only endomorphism of an object of the Gray square is its identity. -/
theorem eq_id {x : ArrowGray} (p : x ⟶ x) : p = 𝟙 x :=
  Hom.ext (up_of_endo p)

theorem eq_of_up_left {x y z : ArrowGray} (p : x ⟶ y) (q : y ⟶ z) (h : p.up = true) : y = z := by
  have key : ∀ y₁ y₂ z₁ z₂ : Fin 2, y₁ = 1 → y₂ = 1 → y₁ ≤ z₁ → y₂ ≤ z₂ →
      (⟨y₁, y₂⟩ : ArrowGray) = ⟨z₁, z₂⟩ := by decide
  exact key _ _ _ _ (p.up_eq h).2.1 (p.up_eq h).2.2 q.le_fst q.le_snd

theorem eq_of_up_right {x y z : ArrowGray} (p : x ⟶ y) (q : y ⟶ z) (h : q.up = true) : x = y := by
  have key : ∀ x₁ x₂ y₁ y₂ : Fin 2, y₁ = 0 → y₂ = 0 → x₁ ≤ y₁ → x₂ ≤ y₂ →
      (⟨x₁, x₂⟩ : ArrowGray) = ⟨y₁, y₂⟩ := by decide
  exact key _ _ _ _ (q.up_eq h).1.1 (q.up_eq h).1.2 p.le_fst p.le_snd

theorem eq_of_turn {x y z : ArrowGray} (p : x ⟶ y) (q : y ⟶ z) (h : turn x y z = true) :
    y = ⟨x.fst, z.snd⟩ := by
  have key : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin 2, x₁ ≤ y₁ → y₂ ≤ z₂ →
      turn ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ = true → (⟨y₁, y₂⟩ : ArrowGray) = ⟨x₁, z₂⟩ := by decide
  exact key _ _ _ _ _ _ p.le_fst q.le_snd h

theorem fst_eq_or_snd_eq_of_turn {x y z : ArrowGray} (a₂ : x.snd ≤ y.snd) (b₁ : y.fst ≤ z.fst)
    (h : turn x y z = false) : y.fst = z.fst ∨ x.snd = y.snd := by
  have key : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin 2, x₂ ≤ y₂ → y₁ ≤ z₁ →
      turn ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ = false → y₁ = z₁ ∨ x₂ = y₂ := by decide
  exact key _ _ _ _ _ _ a₂ b₁ h

section Cubical

variable (h₁ : ∀ x, ∃ e, F.mapId x = eqToIso e)
  (h₂ : ∀ {a a' b b' b'' : ArrowTwoCat} (f : a ⟶ a') (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
    ∃ e, F.mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂) = eqToIso e)
  (h₃ : ∀ {a a' a'' b b' : ArrowTwoCat} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'') (g : b ⟶ b'),
    ∃ e, F.mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g) = eqToIso e)

include h₁ in
theorem liftMap_id (x : ArrowGray) : liftMap F (𝟙 x) = 𝟙 (F.obj x.toProd) :=
  (h₁ x.toProd).choose

include h₂ h₃ in
theorem mapComp_eq_eqToIso_of_turn {x y z : ArrowGray} (a₁ : x.fst ≤ y.fst) (a₂ : x.snd ≤ y.snd)
    (b₁ : y.fst ≤ z.fst) (b₂ : y.snd ≤ z.snd) (ht : turn x y z = false) :
    ∃ e, F.mapComp (prodHom a₁ a₂) (prodHom b₁ b₂) = eqToIso e := by
  have key := fst_eq_or_snd_eq_of_turn a₂ b₁ ht
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  rcases z with ⟨z₁, z₂⟩
  rcases key with h | h
  · simp only at h
    subst h
    exact h₂ _ _ _
  · simp only at h
    subst h
    exact h₃ _ _ _

variable [Bicategory.Strict D]

include h₁ h₂ h₃ in
theorem liftMap_comp {x y z : ArrowGray} (p : x ⟶ y) (q : y ⟶ z) :
    liftMap F (p ≫ q) = liftMap F p ≫ liftMap F q := by
  by_cases hp : p.up = true
  · obtain rfl : y = z := eq_of_up_left p q hp
    obtain rfl : q = 𝟙 y := eq_id q
    rw [ArrowGray.comp_id, liftMap_id F h₁, Strict.comp_id]
  by_cases hq : q.up = true
  · obtain rfl : x = y := eq_of_up_right p q hq
    obtain rfl : p = 𝟙 x := eq_id p
    rw [ArrowGray.id_comp, liftMap_id F h₁, Strict.id_comp]
  rw [Bool.not_eq_true] at hp hq
  cases ht : turn x y z
  · have hu : (p ≫ q).up = false := by simp [hp, hq, ht]
    obtain ⟨e, -⟩ := mapComp_eq_eqToIso_of_turn F h₂ h₃ p.le_fst p.le_snd q.le_fst q.le_snd ht
    rw [liftMap_of_up_false F _ hu, liftMap_of_up_false F p hp, liftMap_of_up_false F q hq]
    exact e
  · have hu : (p ≫ q).up = true := by simp [ht]
    rw [liftMap_of_up_true F _ hu, liftMap_of_up_false F p hp, liftMap_of_up_false F q hq]
    obtain rfl : y = ⟨x.fst, z.snd⟩ := eq_of_turn p q ht
    rfl

omit h₁ h₂ h₃ in
/-- Whiskering on the left by a 1-cell equal to an identity, in a strict bicategory. -/
theorem whiskerLeft_eq_of_eq_id {X Y : D} {f : X ⟶ X} (hf : f = 𝟙 X) {g g' : X ⟶ Y}
    (η : g ⟶ g') :
    f ◁ η = eqToHom (by rw [hf, Strict.id_comp]) ≫ η ≫ eqToHom (by rw [hf, Strict.id_comp]) := by
  subst hf
  simp only [id_whiskerLeft, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

omit h₁ h₂ h₃ in
/-- Whiskering on the right by a 1-cell equal to an identity, in a strict bicategory. -/
theorem whiskerRight_eq_of_eq_id {X Y : D} {g : Y ⟶ Y} (hg : g = 𝟙 Y) {f f' : X ⟶ Y}
    (η : f ⟶ f') :
    η ▷ g = eqToHom (by rw [hg, Strict.comp_id]) ≫ η ≫ eqToHom (by rw [hg, Strict.comp_id]) := by
  subst hg
  simp only [whiskerRight_id, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

omit h₁ h₂ h₃ in
theorem eq_of_up_ne_left {a b c : ArrowGray} (f : a ⟶ b) (g g' : b ⟶ c) (h : g.up ≠ g'.up) :
    a = b := by
  cases hg : g.up
  · exact eq_of_up_right f g' (by simpa [hg] using h)
  · exact eq_of_up_right f g hg

omit h₁ h₂ h₃ in
theorem eq_of_up_ne_right {a b c : ArrowGray} (f f' : a ⟶ b) (g : b ⟶ c) (h : f.up ≠ f'.up) :
    b = c := by
  cases hf : f.up
  · exact eq_of_up_left f' g (by simpa [hf] using h)
  · exact eq_of_up_left f g hf

include h₁ h₂ h₃ in
theorem lift₂_whiskerLeft {a b c : ArrowGray} (f : a ⟶ b) (g g' : b ⟶ c) :
    lift₂ F (f ≫ g) (f ≫ g') = eqToHom (liftMap_comp F h₁ h₂ h₃ f g) ≫
      liftMap F f ◁ lift₂ F g g' ≫ eqToHom (liftMap_comp F h₁ h₂ h₃ f g').symm := by
  by_cases h : g.up = g'.up
  · obtain rfl : g = g' := Hom.ext h
    simp
  · obtain rfl : a = b := eq_of_up_ne_left f g g' h
    obtain rfl : f = 𝟙 a := eq_id f
    rw [lift₂_congr F (ArrowGray.id_comp g) (ArrowGray.id_comp g'),
      whiskerLeft_eq_of_eq_id (liftMap_id F h₁ a)]
    simp

include h₁ h₂ h₃ in
theorem lift₂_whiskerRight {a b c : ArrowGray} (f f' : a ⟶ b) (g : b ⟶ c) :
    lift₂ F (f ≫ g) (f' ≫ g) = eqToHom (liftMap_comp F h₁ h₂ h₃ f g) ≫
      lift₂ F f f' ▷ liftMap F g ≫ eqToHom (liftMap_comp F h₁ h₂ h₃ f' g).symm := by
  by_cases h : f.up = f'.up
  · obtain rfl : f = f' := Hom.ext h
    simp
  · obtain rfl : b = c := eq_of_up_ne_right f f' g h
    obtain rfl : g = 𝟙 b := eq_id g
    rw [lift₂_congr F (ArrowGray.comp_id f) (ArrowGray.comp_id f'),
      whiskerRight_eq_of_eq_id (liftMap_id F h₁ b)]
    simp

/-- The strict 2-functor on the Gray square induced by a cubical homomorphism `F` on the
product of the arrow with itself: a path that goes right first goes to `F` of the pair, a path
that goes up first to the composite of `F` of its two edges, and the 2-cell between them to the
composition cell of `F`. -/
def lift : StrictPseudofunctor ArrowGray D :=
  .mk''
    { obj x := F.obj x.toProd
      map p := liftMap F p
      map₂ {_ _ p q} _ := lift₂ F p q
      map₂_id p := lift₂_self F p
      map₂_comp _ _ := (lift₂_comp F _ _ _).symm
      map_id x := liftMap_id F h₁ x
      map_comp p q := liftMap_comp F h₁ h₂ h₃ p q
      map₂_whisker_left f _ _ _ := lift₂_whiskerLeft F h₁ h₂ h₃ f _ _
      map₂_whisker_right _ g := lift₂_whiskerRight F h₁ h₂ h₃ _ _ g }

end Cubical

end CategoryTheory.Bicategory.ArrowGray
