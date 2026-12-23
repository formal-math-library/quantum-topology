import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityCat.Equivalence

/-!
# Extensions that preserve small filtered colimits

Functors out of an Ind-completion are determined by their restriction to the generators as soon
as they preserve small filtered colimits. This file names the two conditions: preservation of
small filtered colimits, and being such an extension of a given functor along a given map.

## Main definitions

* `InfinityCat.PreservesFilteredColimits F`: `F` carries colimit cocones of small filtered
  diagrams to colimit cocones.
* `InfinityCat.IsFilteredExtension j f F`: `F` preserves small filtered colimits and its
  restriction along `j` is naturally equivalent to `f`.
-/

universe w u

open CategoryTheory Simplicial Cardinal

namespace InfinityCat

/-- A map `F` of simplicial sets preserves small filtered colimits if it carries every colimit
cocone of a diagram indexed by a small filtered infinity-category to a colimit cocone.

See more: lurie-htt p.414
Convention: small means `w`-small, the simplicial sets being of any size; filtered is the case κ = ℵ₀ of the source, and the source's domain is asked to have these colimits, which is not part of the condition. -/
def PreservesFilteredColimits {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
    (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} ℵ₀ K →
      SSet.IsColimitCocone c → SSet.MapsToColimit F c

/-- `F : I ⟶ E` is an extension of `f : C ⟶ E` along `j : C ⟶ I` that preserves small filtered
colimits: it preserves them, and `j` followed by `F` is naturally equivalent to `f`. For the
inclusion `j` of `C` in its Ind-category this is the extension of `f` to the Ind-category.

See more: lurie-htt p.424
Convention: stated for any map `j`; existence and uniqueness up to equivalence are properties of the Ind-category and are not part of the condition. -/
def IsFilteredExtension {C I E : SSet.{u}} (j : C ⟶ I) (f : C ⟶ E) (F : I ⟶ E) : Prop :=
  PreservesFilteredColimits.{w} F ∧ AreNaturallyEquivalent (j ≫ F) f

end InfinityCat
