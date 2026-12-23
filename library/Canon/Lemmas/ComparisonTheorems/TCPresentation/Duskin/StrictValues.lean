import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueDiagrams

/-!
# Base change for strict functors of two variables

Strict functors of two variables are compatible with base change if their values and the functors
between the categories of 1-cells are.

## Main results

* `ComparisonTheorems.TCPresentation.isBaseChange_of_strict`: the criterion.
-/

universe u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory Bicategory

namespace ComparisonTheorems.TCPresentation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C] {D : Type u₂}
  [Bicategory.{w₂, v₂} D]

/-- Invertible 2-cells between equal 1-cells are equal if the 2-cells are. -/
theorem iso₂_heq {x x' y y' : D} (hx : x = x') (hy : y = y') {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : f ≍ f') (hg : g ≍ g') {θ : f ≅ g} {θ' : f' ≅ g'} (h : θ.hom ≍ θ'.hom) : θ ≍ θ' := by
  subst hx hy hf hg
  exact heq_of_eq (Iso.ext (eq_of_heq h))

/-- Composites of equal 1-cells are equal. -/
theorem comp₁_heq {x x' y y' z z' : D} (hx : x = x') (hy : y = y') (hz : z = z') {f : x ⟶ y}
    {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (hf : f ≍ f') (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hx hy hz hf hg
  rfl

/-- An identification before a morphism does not change its image under a functor. -/
theorem map_inv_comp_heq {E : Type*} [Category* E] {E' : Type*} [Category* E'] (A : E ⥤ E')
    {a b c : E} (e : b = a) {i : b ≅ a} (hi : i = eqToIso e) (t : b ⟶ c) :
    A.map (i.inv ≫ t) ≍ A.map t := by
  subst e hi
  exact heq_of_eq (congrArg A.map (Category.id_comp t))

/-- The 2-cells of a strict functor of two variables are its values. -/
theorem valueComp_hom_heq (Φ : StrictPseudofunctor (B × LocallyDiscrete C) D) {x y z : B}
    {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (c : f ≫ g ≅ h) {p q r : C} {u : p ⟶ q} {v : q ⟶ r}
    {w : p ⟶ r} (e : u ≫ v = w) : (valueComp Φ.toStrictlyUnitaryPseudofunctor c e).hom ≍
      (valueMap Φ.toStrictlyUnitaryPseudofunctor x z w).map c.hom := by
  subst e
  have h₁ : (valueComp Φ.toStrictlyUnitaryPseudofunctor c (rfl : u ≫ v = u ≫ v)).hom =
      (Φ.mapComp (a := (x, ⟨p⟩)) (b := (y, ⟨q⟩)) (c := (z, ⟨r⟩)) (f, ⟨u⟩) (g, ⟨v⟩)).inv ≫
        (valueMap Φ.toStrictlyUnitaryPseudofunctor x z (u ≫ v)).map c.hom :=
    congrArg (fun t => _ ≫ Φ.map₂ t) (Prod.ext rfl (Subsingleton.elim _ _))
  rw [h₁, Φ.mapComp_eq_eqToIso]
  exact eqToHom_comp_heq _ (Φ.map_comp (a := (x, ⟨p⟩)) (b := (y, ⟨q⟩)) (c := (z, ⟨r⟩)) _ _).symm

variable {B' : Type u₃} [Bicategory.{w₃, v₃} B'] {C' : Type u} [Category.{0} C']
  {Φ : StrictPseudofunctor (B × LocallyDiscrete C) D}
  {Φ' : StrictPseudofunctor (B' × LocallyDiscrete C') D} {ρ : StrictPseudofunctor B B'}
  {β : C' ⥤ C}

/-- Strict functors of two variables are compatible with base change if they have the same values
and the same functors between the categories of 1-cells. -/
theorem isBaseChange_of_strict (obj_eq : ∀ (x : B) (p : C'),
      valueAt Φ'.toStrictlyUnitaryPseudofunctor (ρ.obj x) p =
        valueAt Φ.toStrictlyUnitaryPseudofunctor x (β.obj p))
    (map_heq : ∀ (x y : B) {p q : C'} (u : p ⟶ q),
      ρ.mapFunctor x y ⋙ valueMap Φ'.toStrictlyUnitaryPseudofunctor (ρ.obj x) (ρ.obj y) u ≍
        valueMap Φ.toStrictlyUnitaryPseudofunctor x y (β.map u)) :
    IsBaseChange Φ.toStrictlyUnitaryPseudofunctor Φ'.toStrictlyUnitaryPseudofunctor
      ρ.toStrictlyUnitaryPseudofunctor β where
  obj_eq := obj_eq
  map_heq := map_heq
  comp_heq {x y z f g h} c {p q r u v w} e e' := by
    have key₁ {x y : B} {a b a' b' : D} (ha : a = a') (hb : b = b') {A : (x ⟶ y) ⥤ (a ⟶ b)}
        {A' : (x ⟶ y) ⥤ (a' ⟶ b')} (hA : A ≍ A') (f : x ⟶ y) : A.obj f ≍ A'.obj f := by
      subst ha hb hA
      rfl
    have key₂ {x y : B} {a b a' b' : D} (ha : a = a') (hb : b = b') {A : (x ⟶ y) ⥤ (a ⟶ b)}
        {A' : (x ⟶ y) ⥤ (a' ⟶ b')} (hA : A ≍ A') {f g : x ⟶ y} (t : f ⟶ g) :
        A.map t ≍ A'.map t := by
      subst ha hb hA
      rfl
    refine iso₂_heq (obj_eq x p) (obj_eq z r) (comp₁_heq (obj_eq x p) (obj_eq y q) (obj_eq z r)
      (key₁ (obj_eq x p) (obj_eq y q) (map_heq x y u) f)
      (key₁ (obj_eq y q) (obj_eq z r) (map_heq y z v) g))
      (key₁ (obj_eq x p) (obj_eq z r) (map_heq x z w) h) ?_
    refine (valueComp_hom_heq Φ' _ e).trans (HEq.trans ?_ (valueComp_hom_heq Φ c e').symm)
    refine HEq.trans ?_ (key₂ (obj_eq x p) (obj_eq z r) (map_heq x z w) c.hom)
    exact map_inv_comp_heq _ (ρ.map_comp f g) (ρ.mapComp_eq_eqToIso f g) (ρ.map₂ c.hom)

end ComparisonTheorems.TCPresentation
