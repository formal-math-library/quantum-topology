import Canon.CategoryTheory.Presentable.DGCategory.ActionLaws
import Canon.Lemmas.ComplementaryLemmas.ObjectFamily.Basic

/-!
# The laws of an action in the category of families

Let an infinity-category `C` with a product and a unit act on `M`.  The transformations for
associativity and for the unit are natural isomorphisms between functors on the categories of
families of objects of `C` and of `M`.  If they satisfy `ActionLaws`, the pentagon and the triangle
hold there as equations.

## Main definitions and results

* `ComplementaryLemmas.ObjectFamily.actAssoc`, `ComplementaryLemmas.ObjectFamily.actUnit`: the isomorphisms.
* `ComplementaryLemmas.ObjectFamily.map₂_actAssoc`, `ComplementaryLemmas.ObjectFamily.map₂_actUnit`: they are
  natural.
* `ComplementaryLemmas.ObjectFamily.pentagon`, `ComplementaryLemmas.ObjectFamily.triangle`: the laws.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas.ObjectFamily

variable {K C M : SSet.{u}} {tensor : C ⊗ C ⟶ C} {unit : C _⦋0⦌} {act : C ⊗ M ⟶ M}

/-- The value of a functor of two variables on families. -/
abbrev obj₂ {X Y Z : SSet.{u}} (T : X ⊗ Y ⟶ Z) (f : ObjectFamily K X) (g : ObjectFamily K Y) :
    ObjectFamily K Z :=
  ⟨lift f.toMap g.toMap ≫ T⟩

/-- The constant family. -/
abbrev constant {X : SSet.{u}} (x : X _⦋0⦌) : ObjectFamily K X :=
  ⟨SSet.const x⟩

/-- The associativity `(a ⊗ b) · m ⟶ a · (b · m)` of families. -/
noncomputable def actAssoc (H : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act))
    (a b : ObjectFamily K C) (m : ObjectFamily K M) :
    obj₂ act (obj₂ tensor a b) m ⟶ obj₂ act a (obj₂ act b m) :=
  homMk ((lift a.toMap (lift b.toMap m.toMap) ▷ Δ[1]) ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀]; simp) (by rw [ι₁_comp_assoc, H.h₁]; simp)

/-- The unit isomorphism `1 · m ⟶ m` of families. -/
noncomputable def actUnit (H : SSet.Homotopy (lift (SSet.const unit) (𝟙 M) ≫ act) (𝟙 M))
    (m : ObjectFamily K M) : obj₂ act (constant unit) m ⟶ m :=
  homMk ((m.toMap ▷ Δ[1]) ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀]; simp [comp_lift_assoc]) (by rw [ι₁_comp_assoc, H.h₁]; simp)

/-- The unit isomorphism `a ⊗ 1 ⟶ a` of families. -/
noncomputable def rightUnit (H : SSet.Homotopy (lift (𝟙 C) (SSet.const unit) ≫ tensor) (𝟙 C))
    (a : ObjectFamily K C) : obj₂ tensor a (constant unit) ⟶ a :=
  homMk ((a.toMap ▷ Δ[1]) ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀]; simp [comp_lift_assoc]) (by rw [ι₁_comp_assoc, H.h₁]; simp)

variable [Quasicategory C] [Quasicategory M]

/-- The associativity is natural. -/
@[reassoc]
theorem map₂_actAssoc (H : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act))
    {a a' b b' : ObjectFamily K C} {m m' : ObjectFamily K M} (f : a ⟶ a') (g : b ⟶ b')
    (h : m ⟶ m') :
    map₂ act (map₂ tensor f g) h ≫ actAssoc H a' b' m' =
      actAssoc H a b m ≫ map₂ act f (map₂ act g h) := by
  obtain ⟨u, u₀, u₁, rfl⟩ := exists_homMk_eq f
  obtain ⟨v, v₀, v₁, rfl⟩ := exists_homMk_eq g
  obtain ⟨w, w₀, w₁, rfl⟩ := exists_homMk_eq h
  rw [map₂_homMk, map₂_homMk, map₂_homMk, map₂_homMk]
  exact homMk_naturality H.h (a := lift u (lift v w)) (by rw [comp_lift, comp_lift, u₀, v₀, w₀])
    (by rw [comp_lift, comp_lift, u₁, v₁, w₁]) (by rw [H.h₀]; simp) (by rw [H.h₁]; simp)
    _ _ _ _ _ _ _ _

/-- The unit isomorphism of an action is natural. -/
@[reassoc]
theorem map₂_actUnit (H : SSet.Homotopy (lift (SSet.const unit) (𝟙 M) ≫ act) (𝟙 M))
    {m m' : ObjectFamily K M} (h : m ⟶ m') :
    map₂ act (𝟙 (constant unit)) h ≫ actUnit H m' = actUnit H m ≫ h := by
  obtain ⟨w, w₀, w₁, rfl⟩ := exists_homMk_eq h
  rw [← homMk_fst, map₂_homMk]
  exact homMk_naturality H.h w₀ w₁ (by rw [H.h₀]; simp [comp_lift_assoc]) (by rw [H.h₁]; simp)
    _ _ _ _ _ _ _ _

/-- The right unit isomorphism is natural. -/
@[reassoc]
theorem map₂_rightUnit (H : SSet.Homotopy (lift (𝟙 C) (SSet.const unit) ≫ tensor) (𝟙 C))
    {a a' : ObjectFamily K C} (h : a ⟶ a') :
    map₂ tensor h (𝟙 (constant unit)) ≫ rightUnit H a' = rightUnit H a ≫ h := by
  obtain ⟨w, w₀, w₁, rfl⟩ := exists_homMk_eq h
  rw [← homMk_fst, map₂_homMk]
  exact homMk_naturality H.h w₀ w₁ (by rw [H.h₀]; simp [comp_lift_assoc]) (by rw [H.h₁]; simp)
    _ _ _ _ _ _ _ _

variable {associator : SSet.Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor)}
  {rightUnitor : SSet.Homotopy (lift (𝟙 C) (SSet.const unit) ≫ tensor) (𝟙 C)}
  {actAssociator : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act)}
  {actUnitor : SSet.Homotopy (lift (SSet.const unit) (𝟙 M) ≫ act) (𝟙 M)}

/-- **The pentagon**, for families of objects. -/
theorem pentagon (h : ActionLaws associator rightUnitor actAssociator actUnitor)
    (a b c : ObjectFamily K C) (m : ObjectFamily K M) :
    map₂ act (actAssoc associator a b c) (𝟙 m) ≫ actAssoc actAssociator a (obj₂ tensor b c) m ≫
        map₂ act (𝟙 a) (actAssoc actAssociator b c m) =
      actAssoc actAssociator (obj₂ tensor a b) c m ≫
        actAssoc actAssociator a b (obj₂ act c m) := by
  obtain ⟨p, q, r, hp₂, hp₀, hq₂, hq₀, hr₂, hr₀, hr⟩ := h.pentagon a.toMap b.toMap c.toMap m.toMap
  rw [← homMk_fst a, ← homMk_fst m, actAssoc, actAssoc, actAssoc, actAssoc, actAssoc, map₂_homMk,
    map₂_homMk, ← Category.assoc, homMk_comp_homMk _ _ _ _ ⟨p, hp₂, hp₀, rfl⟩,
    homMk_comp_homMk _ _ _ _ ⟨q, hq₂, hq₀, rfl⟩, homMk_comp_homMk _ _ _ _ ⟨r, hr₂, hr₀, hr⟩]

/-- **The triangle**, for families of objects. -/
theorem triangle (h : ActionLaws associator rightUnitor actAssociator actUnitor)
    (a : ObjectFamily K C) (m : ObjectFamily K M) :
    actAssoc actAssociator a (constant unit) m ≫ map₂ act (𝟙 a) (actUnit actUnitor m) =
      map₂ act (rightUnit rightUnitor a) (𝟙 m) := by
  obtain ⟨p, hp₂, hp₀, hp₁⟩ := h.triangle a.toMap m.toMap
  rw [← homMk_fst a, ← homMk_fst m, actUnit, rightUnit, map₂_homMk, map₂_homMk]
  exact (homMk_comp_iff _ _ _ _ _ _).2 ⟨p, hp₂, hp₀, hp₁⟩

end ComplementaryLemmas.ObjectFamily
