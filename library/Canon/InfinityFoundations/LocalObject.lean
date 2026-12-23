import Canon.InfinityCat.AltSlice
import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.Localization
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityFoundations.HomotopyEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Local objects and functors inverting a set of morphisms

For a morphism `s : a ⟶ b` and an object `Z` of an infinity-category `C`, the fibre over `Z` of
the slice `C^{s/}` projects to the fibre of `C^{b/}` by a trivial fibration and to the fibre
`Map(a, Z)` of `C^{a/}`; the second projection is composition with `s`.

## Main definitions

* `InfinityCat.precompositionMap s Z`: composition with `s`, on maps into `Z`.
* `InfinityCat.IsLocalObject S Z`: the object `Z` is `S`-local.
* `InfinityCat.localSubcategory S`: the full subcategory on the `S`-local objects.
* `InfinityCat.cocontinuousInvertingFunctors S E`: those among them that invert `S`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace InfinityCat

variable {C : SSet.{u}}

/-- Restriction of slices along a map of diagrams: a cone under `p` gives one under `i ≫ p`. -/
noncomputable def altSlice.restrict {L K : SSet.{u}} (i : L ⟶ K) (p : K ⟶ C) :
    altSlice p ⟶ altSlice (i ≫ p) where
  app n := ↾fun s ↦ ⟨⟨((i ▷ SSet.stdSimplex.obj n.unop) ▷ Δ[1]) ≫ s.1.1, s.1.2⟩, by
    constructor
    · rw [SSet.ι₀_comp_assoc, s.2.1]; simp
    · rw [SSet.ι₁_comp_assoc, s.2.2]; simp⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (Prod.ext ?_ rfl)
    change ((i ▷ _) ▷ Δ[1]) ≫ ((K ◁ SSet.stdSimplex.map φ.unop) ▷ Δ[1]) ≫ s.1.1 =
      ((L ◁ SSet.stdSimplex.map φ.unop) ▷ Δ[1]) ≫ ((i ▷ _) ▷ Δ[1]) ≫ s.1.1
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange]

/-- Restriction of slices does not change the vertex of the cone. -/
theorem altSlice.restrict_forget {L K : SSet.{u}} (i : L ⟶ K) (p : K ⟶ C) :
    altSlice.restrict i p ≫ altSlice.forget (i ≫ p) = altSlice.forget p :=
  rfl

/-- Composition with an edge `s` from `a` to `b`, on maps into the object `Z`: the map from the
fibre over `Z` of `C^{s/}`, a model of `Map(b, Z)`, to the fibre over `Z` of `C^{a/}`, which is
`Map(a, Z)`, that restricts a cone under `s` to the source of `s`.

See more: lurie-htt p.491
Convention: the space of cones under s with vertex Z stands for Map(b, Z), onto which it projects by a trivial fibration; C is any simplicial set. -/
noncomputable def precompositionMap (s : C _⦋1⦌) (Z : C _⦋0⦌) :
    pullback (altSlice.forget (SSet.yonedaEquiv.symm s)) (SSet.const Z : Δ[0] ⟶ C) ⟶
      pullback (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s))
        (SSet.const Z : Δ[0] ⟶ C) :=
  pullback.map _ _ _ _ (altSlice.restrict (SSet.stdSimplex.δ 1) _) (𝟙 _) (𝟙 C)
    ((Category.comp_id _).trans (altSlice.restrict_forget _ _).symm) (by simp)

/-- An object `Z` of `C` is `S`-local if for every morphism `s : a ⟶ b` in `S` composition with
`s` is a homotopy equivalence from the maps `b ⟶ Z` to the maps `a ⟶ Z`.

See more: lurie-htt p.491
Convention: C is any simplicial set, an ∞-category in the source, where homotopy equivalences are the isomorphisms of the homotopy category of spaces. -/
def IsLocalObject (S : Set (C _⦋1⦌)) (Z : C _⦋0⦌) : Prop :=
  ∀ s ∈ S, InfinityFoundations.IsHomotopyEquivalence (precompositionMap s Z)

/-- The full subcategory of `C` spanned by the `S`-local objects.

See more: lurie-htt p.500 -/
noncomputable def localSubcategory (S : Set (C _⦋1⦌)) : C.Subcomplex :=
  fullSubcomplex C {Z | IsLocalObject S Z}

/-- The full subcategory of `Fun(C, E)` spanned by the functors that preserve small colimits and
carry every morphism in `S` to an equivalence.

See more: lurie-htt p.502
Convention: small means w-small; an equivalence in E is an invertible edge. -/
noncomputable def cocontinuousInvertingFunctors (S : Set (C _⦋1⦌)) (E : SSet.{u}) :
    ((ihom C).obj E).Subcomplex :=
  cocontinuousFunctors.{w} C E ⊓ fullSubcomplex _ (invertingFunctors S E)

end InfinityCat
