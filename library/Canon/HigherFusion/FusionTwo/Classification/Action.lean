import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The actions on the endomorphisms of a unit are monoidal

Tensoring with an object of a linear Gray category is a strict 2-functor, so it takes the
endomorphisms of a unit to those of the object monoidally, with identities as coherence cells.

## Main definitions

* `HigherFusion.LinearTwoFun.IsEquivalence`: strict 2-functors that are equivalences.
* `HigherFusion.LinearGrayCat.actRightMonoidal`, `HigherFusion.LinearGrayCat.actLeftMonoidal`: the
  monoidal structures.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type w} [Field k]

open LinearTwoCat

namespace LinearTwoFun

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f)

/-- A strict 2-functor is monoidal on the endomorphisms of an object, with identities as
coherence cells. -/
def endCore (b : B) {c : C} (h : f b = c) : (Φ.map b b ⋙ castEnd h).CoreMonoidal where
  εIso := eqToIso ((congrArg (castEnd h).obj (Φ.map_id b)).trans (castEnd_id h)).symm
  μIso p q := eqToIso ((congrArg (castEnd h).obj (Φ.map_comp p q)).trans (castEnd_comp h _ _)).symm
  μIso_hom_natural_left {p q} η r := by
    subst h
    change ((Φ.map b b).map η ▷ (Φ.map b b).obj r) ≫ eqToHom (Φ.map_comp q r).symm =
      eqToHom (Φ.map_comp p r).symm ≫ (Φ.map b b).map (η ▷ r)
    simp [Φ.map_whiskerRight]
  μIso_hom_natural_right {p q} r η := by
    subst h
    change ((Φ.map b b).obj r ◁ (Φ.map b b).map η) ≫ eqToHom (Φ.map_comp r q).symm =
      eqToHom (Φ.map_comp r p).symm ≫ (Φ.map b b).map (r ◁ η)
    simp [Φ.map_whiskerLeft]
  associativity p q r := by
    subst h
    change (eqToHom (Φ.map_comp p q).symm ▷ (Φ.map b b).obj r) ≫
        eqToHom (Φ.map_comp (p ≫ q) r).symm ≫ (Φ.map b b).map (α_ p q r).hom =
      (α_ _ _ _).hom ≫ ((Φ.map b b).obj p ◁ eqToHom (Φ.map_comp q r).symm) ≫
        eqToHom (Φ.map_comp p (q ≫ r)).symm
    simp [Bicategory.Strict.associator_eqToIso, eqToHom_map]
  left_unitality p := by
    subst h
    change (λ_ _).hom = (eqToHom (Φ.map_id b).symm ▷ (Φ.map b b).obj p) ≫
      eqToHom (Φ.map_comp (𝟙 _) p).symm ≫ (Φ.map b b).map (Bicategory.leftUnitor p).hom
    simp [Bicategory.Strict.leftUnitor_eqToIso, eqToHom_map]
  right_unitality p := by
    subst h
    change (ρ_ _).hom = ((Φ.map b b).obj p ◁ eqToHom (Φ.map_id b).symm) ≫
      eqToHom (Φ.map_comp p (𝟙 _)).symm ≫ (Φ.map b b).map (Bicategory.rightUnitor p).hom
    simp [Bicategory.Strict.rightUnitor_eqToIso, eqToHom_map]

/-- A strict 2-functor is an *equivalence* when it is one on the categories of 1-morphisms and
every object of the target is equivalent to a value. -/
def IsEquivalence : Prop :=
  (∀ x y : B, (Φ.map x y).IsEquivalence) ∧
    ∀ c : C, ∃ b : B, Nonempty (Bicategory.Equivalence (f b) c)

end LinearTwoFun

namespace LinearGrayCat

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι)

instance actRightMonoidal {i j : ι} (x : D.hom i j) : (D.actRight x).Monoidal :=
  ((D.right x).endCore (D.unit i) (D.unit_tensor x)).toMonoidal

instance actLeftMonoidal {i j : ι} (x : D.hom i j) : (D.actLeft x).Monoidal :=
  ((D.left x).endCore (D.unit j) (D.tensor_unit x)).toMonoidal

end LinearGrayCat

end HigherFusion
