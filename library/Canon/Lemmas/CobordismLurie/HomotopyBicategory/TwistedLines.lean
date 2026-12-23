import Canon.Lemmas.CobordismLurie.HomotopyBicategory.BarBicategory

/-!
# A 2-category with a twisted associator

An element `a` of an abelian group `A` with `a + a = 0` gives a 2-category with one object. Its
1-morphisms are the elements of the group with two elements, composed by addition. A 2-morphism
goes from a 1-morphism to itself and is an element of `A`; both compositions are addition. The
unitors are zero, and so are the associators, but for that of three non-trivial 1-morphisms, which
is `a`. There is a pseudofunctor to the twofold bar construction of `A` that sends each 2-morphism
to its element only if `a = 0`.

## Main definitions and results

* `Supplements.TwistedLines`: the 2-category.
* `Supplements.TwistedLines.label_associator`: its associators.
* `Supplements.TwistedLines.exists_pseudofunctor_iff`: pseudofunctors to the bar construction.
-/

universe u

namespace Supplements

open CategoryTheory Bicategory CobordismLurie HigherCat

/-- The 2-category with one object, the elements of the group with two elements for 1-morphisms and
the elements of `A` for 2-morphisms, in which three non-trivial 1-morphisms have the associator
`a`. -/
structure TwistedLines {A : Type u} [AddCommGroup A] {a : A} (ha : a + a = 0) : Type where

namespace TwistedLines

variable {A : Type u} [AddCommGroup A] {a : A} {ha : a + a = 0}

/-- A 1-morphism is an element of the group with two elements. -/
structure Hom (x y : TwistedLines ha) : Type where
  /-- The element of the group. -/
  degree : ZMod 2

/-- A 2-morphism goes from a 1-morphism to itself and is an element of `A`. -/
@[ext]
structure TwoHom {x y : TwistedLines ha} (f g : Hom x y) : Type u where
  /-- The element of `A`. -/
  label : A
  eq : f = g

instance : CategoryStruct (TwistedLines ha) where
  Hom := Hom
  id _ := ⟨0⟩
  comp f g := ⟨f.degree + g.degree⟩

/-- The category of 1-morphisms. -/
abbrev homCategory (x y : TwistedLines ha) : Category.{u} (x ⟶ y) where
  Hom := TwoHom
  id _ := ⟨0, rfl⟩
  comp u v := ⟨u.label + v.label, u.eq.trans v.eq⟩
  id_comp _ := TwoHom.ext (zero_add _)
  comp_id _ := TwoHom.ext (add_zero _)
  assoc _ _ _ := TwoHom.ext (add_assoc _ _ _)

attribute [local instance] homCategory in
/-- The isomorphism between equal 1-morphisms that an element of `A` gives. -/
def iso {x y : TwistedLines ha} {f g : x ⟶ y} (b : A) (h : f = g) : f ≅ g where
  hom := ⟨b, h⟩
  inv := ⟨-b, h.symm⟩
  hom_inv_id := TwoHom.ext (add_neg_cancel _)
  inv_hom_id := TwoHom.ext (neg_add_cancel _)

/-- The map from the group with two elements to `A` that sends `1` to `a`. -/
def twist (ha : a + a = 0) : ZMod 2 →+ A :=
  ZMod.lift 2 ⟨zmultiplesHom A a, (two_zsmul a).trans ha⟩

instance : Bicategory (TwistedLines ha) where
  homCategory := homCategory
  whiskerLeft f _ _ u := ⟨u.label, congrArg (f ≫ ·) u.eq⟩
  whiskerRight u h := ⟨u.label, congrArg (· ≫ h) u.eq⟩
  associator f g h :=
    iso (twist ha (f.degree * g.degree * h.degree)) (congrArg Hom.mk (add_assoc _ _ _))
  leftUnitor f := iso 0 (congrArg Hom.mk (zero_add _))
  rightUnitor f := iso 0 (congrArg Hom.mk (add_zero _))
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := TwoHom.ext (add_neg_cancel_comm_assoc _ _).symm
  comp_whiskerLeft _ _ _ _ u := by
    obtain rfl := u.eq
    exact TwoHom.ext (add_neg_cancel_comm_assoc _ _).symm
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := TwoHom.ext (add_neg_cancel_comm_assoc _ _).symm
  whiskerRight_comp u _ _ := by
    obtain rfl := u.eq
    exact TwoHom.ext (neg_add_cancel_comm_assoc _ _).symm
  whisker_assoc _ _ _ u _ := by
    obtain rfl := u.eq
    exact TwoHom.ext (add_neg_cancel_comm_assoc _ _).symm
  whisker_exchange _ _ := TwoHom.ext (add_comm _ _)
  pentagon f g h k := TwoHom.ext (by
    change twist ha (f.degree * g.degree * h.degree) +
      (twist ha (f.degree * (g.degree + h.degree) * k.degree) +
        twist ha (g.degree * h.degree * k.degree)) =
      twist ha ((f.degree + g.degree) * h.degree * k.degree) +
        twist ha (f.degree * g.degree * (h.degree + k.degree))
    simp only [← map_add]
    exact congrArg _ (by ring))
  triangle f g := TwoHom.ext (by
    change twist ha (f.degree * 0 * g.degree) + 0 = 0
    simp)

/-- The associator of three non-trivial 1-morphisms is `a`, and the others are zero. -/
theorem label_associator {x y z w : TwistedLines ha} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    (α_ f g h).hom.label = if f.degree = 1 ∧ g.degree = 1 ∧ h.degree = 1 then a else 0 := by
  have key : ∀ p q r : ZMod 2, p * q * r = if p = 1 ∧ q = 1 ∧ r = 1 then 1 else 0 := by decide
  have h₁ : twist ha 1 = a := (ZMod.lift_castAddHom 2 _ 1).trans (one_zsmul a)
  change twist ha (f.degree * g.degree * h.degree) = _
  rw [key, apply_ite (twist ha), h₁, map_zero]

/-- **A pseudofunctor to the twofold bar construction** that sends each 2-morphism to its element
exists exactly when `a` is zero. -/
theorem exists_pseudofunctor_iff {hX : IsNFoldSegal (bar (0 + 2) A)} :
    (∃ F : TwistedLines ha ⥤ᵖ HomotopyBicategory (n := 0) (bar (0 + 2) A) hX,
      ∀ {x y : TwistedLines ha} {f g : x ⟶ y} (u : f ⟶ g), barLabel (F.map₂ u) = u.label) ↔
      a = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    let o : TwistedLines ha := ⟨⟩
    refine eq_zero_of_coboundary (m := fun p q =>
      barLabel (F.mapComp (⟨p⟩ : o ⟶ o) (⟨q⟩ : o ⟶ o)).hom) fun f g h => ?_
    exact (label_associator (⟨f⟩ : o ⟶ o) (⟨g⟩ : o ⟶ o) (⟨h⟩ : o ⟶ o)).symm.trans
      ((hF _).symm.trans (barLabel_map₂_associator F _ _ _))
  · rintro rfl
    let o : HomotopyBicategory (n := 0) (bar (0 + 2) A) hX := ⟨barSet.zero A _⟩
    have hinj {f g : o ⟶ o} {u v : f ⟶ g} (h : barLabel u = barLabel v) : u = v :=
      (barLabel_bijective f g).1 h
    choose φ hφ using fun b : A => (barLabel_bijective (𝟙 o) (𝟙 o)).2 b
    have hiso (f g : o ⟶ o) (b : A) : ∃ e : f ≅ g, barLabel e.hom = b := by
      obtain ⟨u, hu⟩ := (barLabel_bijective f g).2 b
      obtain ⟨v, hv⟩ := (barLabel_bijective g f).2 (-b)
      exact ⟨⟨u, v, hinj (by simp [hu, hv]), hinj (by simp [hu, hv])⟩, hu⟩
    obtain ⟨i, hi⟩ := hiso (𝟙 o) (𝟙 o) (-barLabel (λ_ (𝟙 o)).hom)
    obtain ⟨c, hc⟩ := hiso (𝟙 o) (𝟙 o ≫ 𝟙 o) 0
    exact ⟨{
      obj _ := o
      map _ := 𝟙 o
      map₂ {_ _ _ _} u := φ (TwoHom.label u)
      map₂_id _ := hinj ((hφ _).trans (barLabel_id _).symm)
      map₂_comp _ _ := hinj ((hφ _).trans (by simp only [barLabel_comp, hφ]; rfl))
      mapId _ := i
      mapComp _ _ := c
      map₂_whisker_left _ _ _ _ := hinj ((hφ _).trans (by simp [hφ, hc]; rfl))
      map₂_whisker_right _ _ := hinj ((hφ _).trans (by simp [hφ, hc]; rfl))
      map₂_associator _ _ _ := hinj ((hφ _).trans ((label_associator _ _ _).trans (by
        simp only [barLabel_comp, barLabel_whiskerLeft, barLabel_whiskerRight, barLabel_associator,
          barLabel_inv, hc, ite_self, add_zero, neg_zero])))
      map₂_left_unitor _ := hinj ((hφ _).trans (by simp [hc, hi]; rfl))
      map₂_right_unitor _ := hinj ((hφ _).trans (by simp [hc, hi, unitors_equal]; rfl)) },
      fun u => hφ (TwoHom.label u)⟩

end TwistedLines

end Supplements
