import Canon.Lemmas.Bicategory.PointProjection
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# The Gray square

The Gray tensor product of the arrow `0 → 1` with itself is the square

```
(0, 1) ⟶ (1, 1)
  ↑    ≅    ↑
(0, 0) ⟶ (1, 0)
```

which commutes up to one invertible 2-cell and not strictly. This file builds it as a strict
2-category and defines the cubical homomorphism from the product of the arrow with itself.

* `CategoryTheory.Bicategory.ArrowGray`: the Gray square. Its objects are the pairs of
  vertices; a 1-cell from `x` to `y` is a proof of `x ≤ y` in both coordinates with a flag
  `up`, which can only be set from `(0, 0)` to `(1, 1)` and marks the path that goes up first;
  there is one 2-cell between any two parallel 1-cells.
* `CategoryTheory.Bicategory.ArrowTwoCat`: the arrow as a locally discrete 2-category, with
  its non-identity 1-cell `ArrowTwoCat.edge`.
* `CategoryTheory.Bicategory.ArrowGray.univ`: the homomorphism from the product of the arrow
  with itself that sends a pair of 1-cells to the path that goes right first. Its composition
  cell at `(𝟙, edge)` then `(edge, 𝟙)` is the 2-cell filling the square; it is strictly unital
  and its composition cells at the pairs named in the definition of a cubical homomorphism are
  identities (`univ_mapId`, `univ_mapComp_snd`, `univ_mapComp_fst`).
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The objects of the Gray square: pairs of vertices of the arrow. -/
structure ArrowGray : Type where
  /-- The first coordinate. -/
  fst : Fin 2
  /-- The second coordinate. -/
  snd : Fin 2
deriving DecidableEq

namespace ArrowGray

/-- Whether a path through `x`, `y`, `z` goes up and then right. -/
def turn (x y z : ArrowGray) : Bool :=
  decide (x.snd = 0 ∧ y.fst = 0 ∧ y.snd = 1 ∧ z.fst = 1)

/-- A 1-cell of the Gray square from `x` to `y`. -/
@[ext]
structure Hom (x y : ArrowGray) : Type where
  le_fst : x.fst ≤ y.fst
  le_snd : x.snd ≤ y.snd
  /-- Whether the path goes up first. -/
  up : Bool
  up_eq : up = true → (x.fst = 0 ∧ x.snd = 0) ∧ y.fst = 1 ∧ y.snd = 1

theorem turn_imp : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin 2, x₁ ≤ y₁ → x₂ ≤ y₂ → y₁ ≤ z₁ → y₂ ≤ z₂ →
    turn ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ = true → (x₁ = 0 ∧ x₂ = 0) ∧ z₁ = 1 ∧ z₂ = 1 := by
  decide

instance : CategoryStruct ArrowGray where
  Hom := Hom
  id x := ⟨Nat.le_refl _, Nat.le_refl _, false, by simp⟩
  comp {x y z} p q :=
    { le_fst := Nat.le_trans p.le_fst q.le_fst
      le_snd := Nat.le_trans p.le_snd q.le_snd
      up := p.up || q.up || turn x y z
      up_eq := by
        intro h
        rcases x with ⟨x₁, x₂⟩
        rcases y with ⟨y₁, y₂⟩
        rcases z with ⟨z₁, z₂⟩
        simp only [Bool.or_eq_true] at h
        rcases h with (h | h) | h
        · obtain ⟨hx, hy₁, hy₂⟩ := p.up_eq h
          have h₁ := q.le_fst
          have h₂ := q.le_snd
          simp only at hy₁ hy₂ h₁ h₂ hx ⊢
          subst hy₁ hy₂
          exact ⟨hx, Fin.eq_last_of_not_lt (not_lt.2 h₁) , Fin.eq_last_of_not_lt (not_lt.2 h₂)⟩
        · obtain ⟨⟨hy₁, hy₂⟩, hz⟩ := q.up_eq h
          have h₁ := p.le_fst
          have h₂ := p.le_snd
          simp only at hy₁ hy₂ h₁ h₂ hz ⊢
          subst hy₁ hy₂
          exact ⟨⟨Fin.le_zero_iff.1 h₁, Fin.le_zero_iff.1 h₂⟩, hz⟩
        · exact turn_imp _ _ _ _ _ _ p.le_fst p.le_snd q.le_fst q.le_snd h }

@[simp]
theorem id_up (x : ArrowGray) : (𝟙 x : x ⟶ x).up = false :=
  rfl

@[simp]
theorem comp_up {x y z : ArrowGray} (p : x ⟶ y) (q : y ⟶ z) :
    (p ≫ q).up = (p.up || q.up || turn x y z) :=
  rfl

theorem turn_of_snd_eq {x y : ArrowGray} (h : x.snd = y.snd) (z : ArrowGray) :
    turn x y z = false := by
  simp only [turn, decide_eq_false_iff_not, not_and]
  intro h₁ _ h₃
  exact absurd (h₁.symm.trans (h.trans h₃)) (by decide)

theorem turn_of_fst_eq (x : ArrowGray) {y z : ArrowGray} (h : y.fst = z.fst) :
    turn x y z = false := by
  simp only [turn, decide_eq_false_iff_not, not_and]
  intro _ h₂ _ h₄
  exact absurd (h₂.symm.trans (h.trans h₄)) (by decide)

theorem turn_assoc : ∀ x₁ x₂ y₁ y₂ z₁ z₂ t₁ t₂ : Fin 2, x₁ ≤ y₁ → x₂ ≤ y₂ → y₁ ≤ z₁ →
    y₂ ≤ z₂ → z₁ ≤ t₁ → z₂ ≤ t₂ →
    (turn ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ || turn ⟨x₁, x₂⟩ ⟨z₁, z₂⟩ ⟨t₁, t₂⟩) =
      (turn ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ ⟨t₁, t₂⟩ || turn ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨t₁, t₂⟩) := by
  decide

protected theorem id_comp {x y : ArrowGray} (p : x ⟶ y) : 𝟙 x ≫ p = p :=
  Hom.ext (by simp [turn_of_snd_eq])

protected theorem comp_id {x y : ArrowGray} (p : x ⟶ y) : p ≫ 𝟙 y = p :=
  Hom.ext (by simp [turn_of_fst_eq])

protected theorem assoc {x y z t : ArrowGray} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ t) :
    (p ≫ q) ≫ r = p ≫ q ≫ r := by
  have h : (turn x y z || turn x z t) = (turn y z t || turn x y t) :=
    turn_assoc _ _ _ _ _ _ _ _ p.le_fst p.le_snd q.le_fst q.le_snd r.le_fst r.le_snd
  have key : ∀ u v w a b c d : Bool, (a || b) = (c || d) →
      (u || v || a || w || b) = (u || (v || w || c) || d) := by decide
  exact Hom.ext (key _ _ _ _ _ _ _ h)

/-- The 2-cells of the Gray square: one between any two parallel 1-cells. -/
instance homCategory (x y : ArrowGray) : Category.{0} (x ⟶ y) where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance (x y : ArrowGray) (p q : x ⟶ y) : Subsingleton (p ⟶ q) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The Gray square: the 2-category with four objects, the edges of a square as generating
1-cells and one invertible 2-cell between the two composites along the boundary. -/
instance : Bicategory ArrowGray where
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator p q r := eqToIso (ArrowGray.assoc p q r)
  leftUnitor p := eqToIso (ArrowGray.id_comp p)
  rightUnitor p := eqToIso (ArrowGray.comp_id p)
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

instance : Bicategory.Strict ArrowGray where
  id_comp := ArrowGray.id_comp
  comp_id := ArrowGray.comp_id
  assoc := ArrowGray.assoc

end ArrowGray

/-- The walking arrow as a strict 2-category: two objects, one 1-cell between them besides the
identities, and identity 2-cells only. -/
abbrev ArrowTwoCat : Type := LocallyDiscrete (Fin 2)

/-- The non-identity 1-cell of the walking arrow. -/
def ArrowTwoCat.edge : (⟨0⟩ : ArrowTwoCat) ⟶ ⟨1⟩ :=
  (homOfLE (Fin.zero_le 1)).toLoc

namespace ArrowGray

/-- The universal cubical homomorphism from the product of the arrow with itself to the Gray
square: a pair of 1-cells goes to the path that goes right first. -/
def univ : ArrowTwoCat × ArrowTwoCat ⥤ᵖ ArrowGray where
  obj x := ⟨x.1.as, x.2.as⟩
  map m := ⟨leOfHom m.1.as, leOfHom m.2.as, false, by simp⟩
  map₂ _ := PUnit.unit
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

@[simp]
theorem univ_map_up {x y : ArrowTwoCat × ArrowTwoCat} (m : x ⟶ y) : (univ.map m).up = false :=
  rfl

/-- The universal homomorphism is strictly unital. -/
theorem univ_mapId (x : ArrowTwoCat × ArrowTwoCat) : ∃ e, univ.mapId x = eqToIso e :=
  ⟨rfl, rfl⟩

/-- The composition cell of the universal homomorphism is an identity when the second 1-cell
is an identity in the first coordinate. -/
theorem univ_mapComp_snd {a a' b b' b'' : ArrowTwoCat} (f : a ⟶ a') (g₁ : b ⟶ b')
    (g₂ : b' ⟶ b'') : ∃ e, univ.mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂) = eqToIso e :=
  ⟨Hom.ext (by simp [turn_of_fst_eq, univ]), Iso.ext (Subsingleton.elim _ _)⟩

/-- The composition cell of the universal homomorphism is an identity when the first 1-cell
is an identity in the second coordinate. -/
theorem univ_mapComp_fst {a a' a'' b b' : ArrowTwoCat} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'')
    (g : b ⟶ b') : ∃ e, univ.mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g) = eqToIso e :=
  ⟨Hom.ext (by simp [turn_of_snd_eq, univ]), Iso.ext (Subsingleton.elim _ _)⟩

end ArrowGray

end CategoryTheory.Bicategory
