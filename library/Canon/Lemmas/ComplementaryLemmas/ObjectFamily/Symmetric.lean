import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.Lemmas.ComplementaryLemmas.ObjectFamily.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of families

If the tensor product of an infinity-category is symmetric, so is that of the families of its
objects.

## Main definitions and results

* `ComplementaryLemmas.ObjectFamily.braid`: the braiding of families.
* `ComplementaryLemmas.ObjectFamily.symmetricCategory`: the symmetric monoidal category of families.
* `ComplementaryLemmas.ObjectFamily.braid_tensor`, `ComplementaryLemmas.ObjectFamily.braid_unit`: how the braiding
  moves a product and the unit.
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas.ObjectFamily

/-- One hexagon and symmetry make a monoidal category symmetric. -/
abbrev symmetricOfHexagon {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (β : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X)
    (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ (β X' Y').hom = (β X Y).hom ≫ (g ⊗ₘ f))
    (hexagon : ∀ X Y Z : C, (α_ X Y Z).hom ≫ (β X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (β X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β X Z).hom)
    (symmetry : ∀ X Y : C, (β X Y).hom ≫ (β Y X).hom = 𝟙 _) : SymmetricCategory C :=
  letI : BraidedCategory C :=
    { braiding := β
      braiding_naturality_right X _ _ f := by simpa using natural (𝟙 X) f
      braiding_naturality_left f Z := by simpa using natural f (𝟙 Z)
      hexagon_forward := hexagon
      hexagon_reverse X Y Z := by
        have e (X Y : C) : (β X Y).inv = (β Y X).hom := Iso.inv_ext (symmetry X Y)
        have h := congrArg Iso.inv (Iso.ext (hexagon Z X Y) :
          α_ Z X Y ≪≫ β Z (X ⊗ Y) ≪≫ α_ X Y Z =
            whiskerRightIso (β Z X) Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (β Z Y))
        simpa [e] using h }
  { symmetry := symmetry }

/-- Two ways to bring `X ⊗ (Y ⊗ Z)` into the order `Z ⊗ (Y ⊗ X)`, in a braided category. -/
theorem associator_braiding {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z : C) : (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom := by
  rw [← BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom]
  simp

variable {K C : SSet.{u}} {tensor : C ⊗ C ⟶ C}

/-- The braiding `a ⊗ b ⟶ b ⊗ a` of families. -/
noncomputable def braid (H : SSet.Homotopy (lift (snd C C) (fst C C) ≫ tensor) tensor)
    (a b : ObjectFamily K C) : obj₂ tensor a b ⟶ obj₂ tensor b a :=
  homMk ((lift b.toMap a.toMap ▷ Δ[1]) ≫ H.h)
    (by rw [ι₀_comp_assoc, H.h₀]; simp [comp_lift_assoc]) (by rw [ι₁_comp_assoc, H.h₁])

variable [Quasicategory C]

/-- The braiding is natural. -/
theorem map₂_braid (H : SSet.Homotopy (lift (snd C C) (fst C C) ≫ tensor) tensor)
    {a a' b b' : ObjectFamily K C} (f : a ⟶ a') (g : b ⟶ b') :
    map₂ tensor f g ≫ braid H a' b' = braid H a b ≫ map₂ tensor g f := by
  obtain ⟨u, u₀, u₁, rfl⟩ := exists_homMk_eq f
  obtain ⟨v, v₀, v₁, rfl⟩ := exists_homMk_eq g
  rw [map₂_homMk, map₂_homMk]
  exact homMk_naturality H.h (a := lift v u) (by rw [comp_lift, u₀, v₀]) (by rw [comp_lift, u₁, v₁])
    (by rw [H.h₀]; simp [comp_lift_assoc]) (by rw [H.h₁]) _ _ _ _ _ _ _ _

/-- **The hexagon**, for families of objects. -/
theorem hexagon {associator : SSet.Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor)
      (C ◁ tensor ≫ tensor)}
    {braiding : SSet.Homotopy (lift (snd C C) (fst C C) ≫ tensor) tensor}
    (h : BraidingLaws associator braiding) (a b c : ObjectFamily K C) :
    actAssoc associator a b c ≫ braid braiding a (obj₂ tensor b c) ≫ actAssoc associator b c a =
      map₂ tensor (braid braiding a b) (𝟙 c) ≫ actAssoc associator b a c ≫
        map₂ tensor (𝟙 b) (braid braiding a c) := by
  obtain ⟨p, q, r, s, hp₂, hp₀, hq₂, hq₀, hr₂, hr₀, hs₂, hs₀, hs₁⟩ :=
    h.hexagon a.toMap b.toMap c.toMap
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [← homMk_fst b, ← homMk_fst c, actAssoc, actAssoc, actAssoc, braid, braid, braid, map₂_homMk,
    map₂_homMk, homMk_comp_homMk _ _ _ _ ⟨p, hp₂, hp₀, rfl⟩,
    homMk_comp_homMk _ _ _ _ ⟨q, hq₂, hq₀, rfl⟩, homMk_comp_homMk _ _ _ _ ⟨r, hr₂, hr₀, rfl⟩,
    homMk_comp_homMk _ _ _ _ ⟨s, hs₂, hs₀, hs₁⟩]

/-- Braiding twice is the identity, for families of objects. -/
theorem symmetry {associator : SSet.Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor)
      (C ◁ tensor ≫ tensor)}
    {braiding : SSet.Homotopy (lift (snd C C) (fst C C) ≫ tensor) tensor}
    (h : BraidingLaws associator braiding) (a b : ObjectFamily K C) :
    braid braiding a b ≫ braid braiding b a = 𝟙 _ := by
  obtain ⟨p, hp₂, hp₀, hp₁⟩ := h.symmetry a.toMap b.toMap
  rw [← homMk_fst, braid, braid, homMk_comp_homMk _ _ _ _ ⟨p, hp₂, hp₀, hp₁⟩]

variable {μ : MonoidalData C} (σ : μ.SymmetricData)

/-- The braiding is an isomorphism. -/
theorem isIso_braid (a b : ObjectFamily K C) : IsIso (braid σ.braiding a b) :=
  ⟨braid σ.braiding b a, symmetry σ.laws a b, symmetry σ.laws b a⟩

variable [ActionLaws μ.associator μ.rightUnitor μ.associator μ.leftUnitor]

/-- The families of objects of a symmetric monoidal infinity-category form a symmetric monoidal
category. -/
noncomputable abbrev symmetricCategory (K : SSet.{u}) :
    letI := monoidalCategory μ K
    SymmetricCategory (ObjectFamily K C) :=
  letI := monoidalCategory μ K
  symmetricOfHexagon (fun a b => ⟨braid σ.braiding a b, braid σ.braiding b a,
      symmetry σ.laws a b, symmetry σ.laws b a⟩) (map₂_braid σ.braiding) (hexagon σ.laws)
    (symmetry σ.laws)

/-- Two ways to bring `v ⊗ (w ⊗ x)` into the order `x ⊗ (w ⊗ v)`. -/
@[reassoc]
theorem braid_tensor (v w x : ObjectFamily K C) :
    actAssoc μ.associator v w x ≫ braid σ.braiding v (obj₂ μ.tensor w x) ≫
        map₂ μ.tensor (braid σ.braiding w x) (𝟙 v) ≫ actAssoc μ.associator x w v =
      braid σ.braiding (obj₂ μ.tensor v w) x ≫ map₂ μ.tensor (𝟙 x) (braid σ.braiding v w) := by
  let := monoidalCategory μ K
  let := symmetricCategory σ K
  exact associator_braiding v w x

/-- The braiding with the unit. -/
@[reassoc]
theorem braid_unit (x : ObjectFamily K C) :
    braid σ.braiding (constant μ.unit) x ≫ rightUnit μ.rightUnitor x = actUnit μ.leftUnitor x := by
  let := monoidalCategory μ K
  let := symmetricCategory σ K
  exact braiding_rightUnitor x

end ComplementaryLemmas.ObjectFamily
