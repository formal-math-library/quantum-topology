/-
The unit algebra of the sets with products.
-/
import Canon.InfinityCat.Models.TypeProductsMonoidal

/-!
# The unit algebra of the sets with products

In the symmetric monoidal ∞-category of sets with the cartesian product, a target that is not
a poset, the unit object is the one-point set, and it is a commutative algebra in one way.
As a section of the map to the nerve of pointed finite sets, this algebra sends `⟨n⟩` to the
family of `n` one-point sets.

## Main definitions and results

* `InfinityCat.TypeProd.unitSection`, `InfinityCat.TypeProd.unitMap`: the section and its
  nerve.
* `InfinityCat.TypeProd.isCoCartesianEdge_unitMap`: it sends every edge to a coCartesian edge,
  since a product of one-point sets is a one-point set.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeProd

/-- The section of the functor from finite families of types to pointed finite sets given by
the one-point set, the unit of the cartesian product: it sends `{*, 1, …, n}` to the family of
`n` one-point sets, and a pointed map `α` to the morphism over `α` whose maps out of the
products over the fibres are the maps to the one-point set. -/
def unitSection : FinPtd.{1} ⥤ TypeProd where
  obj n := ⟨n.card, fun _ => PUnit⟩
  map α := ⟨α, fun _ _ => PUnit.unit⟩
  map_id _ := hom_ext rfl fun _ _ => rfl
  map_comp _ _ := hom_ext rfl fun _ _ => rfl

/-- The unit algebra of the sets with products, as a map from the nerve of pointed finite
sets: the nerve of the unit section. -/
def unitMap : NFin.{1} ⟶ nerve TypeProd :=
  nerveMap unitSection

/-- The unit algebra is a section of the map to the nerve of pointed finite sets. -/
theorem unitMap_comp_proj : unitMap ≫ proj = 𝟙 NFin.{1} :=
  rfl

/-- The unit section sends `⟨1⟩` to the one-point set. -/
theorem unitSection_obj_one : unitSection.obj (FinPtd.of 1) = single.obj PUnit :=
  rfl

/-- The edge of the unit section over a pointed map is coCartesian: a product of one-point
sets has one point. -/
theorem isCoCartesianEdge_unitSection {m n : FinPtd.{1}} (α : m ⟶ n) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (unitSection.map α)) :=
  isCoCartesianEdge_of_bijective _ fun _ =>
    ⟨fun _ _ _ => funext fun _ => funext fun _ => rfl, fun _ => ⟨fun _ _ => PUnit.unit, rfl⟩⟩

/-- The unit algebra sends every edge of the nerve of pointed finite sets to a coCartesian
edge. -/
theorem isCoCartesianEdge_unitMap (e : NFin.{1} _⦋1⦌) :
    IsCoCartesianEdge proj (unitMap.app _ e) := by
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (nerveMap_app_mk₁ unitSection α).symm ▸ isCoCartesianEdge_unitSection α

/-- The unit algebra sends the vertex `⟨1⟩` to the one-point set. -/
theorem unitMap_app_pt_one :
    unitMap.app _ (NFin.pt 1) = (nerveMap single).app (op ⦋0⦌) (nerveEquiv.symm PUnit) :=
  ComposableArrows.ext₀ rfl

end TypeProd

end InfinityCat
