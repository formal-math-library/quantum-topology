/-
Integral Khovanov homology of plane records, functorial in cobordisms with no sign left over.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackClasses
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lasagna.KhovanovTheory.Proofs.KhPart

/-!
# Integral Khovanov homology as a functor on cobordisms

For drawn links the integral values of cobordisms, taken from the comparison with the disoriented
theory, are maps of Khovanov's groups without a sign left over.  They see a cobordism only up to
isotopy relative to the boundary, send products to identities and stacks to composites, raise the
quantum degree by the Euler characteristic and are a sign times the map of every presenting movie.

## Main definitions

* `Lasagna.DrawnRecord.value`: the map of a cobordism.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace Lasagna.DrawnRecord

variable (so : StateOrders) {X Y Z : DrawnRecord}

/-- The map of Khovanov homology of a cobordism between drawn links, with its sign fixed. -/
def value (X Y : DrawnRecord) (S : Knot.LinkCobordism X.link Y.link) :
    ∀ r, khTotal so X.diagram r →ₗ[ℤ] khTotal so Y.diagram r :=
  (ClarkMorrisonWalker.exists_isIntegralValue (so := so) X.shows' Y.shows' S).choose

/-- The map of a cobordism is its integral value. -/
theorem isIntegralValue_value (S : Knot.LinkCobordism X.link Y.link) :
    ClarkMorrisonWalker.IsIntegralValue so X.frame Y.frame S (value so X Y S) :=
  (ClarkMorrisonWalker.exists_isIntegralValue (so := so) X.shows' Y.shows' S).choose_spec

/-- The map depends only on the class of the cobordism in the category of links. -/
theorem value_eq_of_toHom {S S' : Knot.LinkCobordism X.link Y.link}
    (h : S.toCollared.toHom = S'.toCollared.toHom) : value so X Y S = value so X Y S' :=
  (isIntegralValue_value so S).eq_of_toHom (isIntegralValue_value so S') h

/-- A product has the identity. -/
theorem value_cylinder (r : ℤ) :
    value so X X (Knot.LinkCobordism.cylinder X.link) r = LinearMap.id :=
  congrFun ((isIntegralValue_value so _).eq ClarkMorrisonWalker.IsIntegralValue.cylinder) r

/-- A stack has the composite. -/
theorem value_stack (S : Knot.LinkCobordism X.link Y.link) (T : Knot.LinkCobordism Y.link Z.link)
    (r : ℤ) : value so X Z (S.stack T) r = value so Y Z T r ∘ₗ value so X Y S r :=
  congrFun ((isIntegralValue_value so _).eq
    ((isIntegralValue_value so S).stack (isIntegralValue_value so T))) r

/-- The quantum degree is raised by the Euler characteristic. -/
theorem map_khPart_le (S : Knot.LinkCobordism X.link Y.link) (r j : ℤ) :
    (khPart so X.diagram r j).map (value so X Y S r) ≤
      khPart so Y.diagram r (j + AlgebraicTopology.eulerCharacteristic S.surface) :=
  (isIntegralValue_value so S).map_khovanovHomologyPart_le X.shows' Y.shows' r j

/-- The map is a sign times the map of every movie that presents the cobordism. -/
theorem exists_sign_value {S S' : Knot.LinkCobordism X.link Y.link}
    {m : Movie X.diagram Y.diagram}
    {J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S') (hS : S'.IsotopicB S) :
    ∃ ε : ℤˣ, ∀ r, value so X Y S r = (ε : ℤ) • (m.homologyMap khFunctor so r).hom :=
  (isIntegralValue_value so S).exists_sign hm hS

end Lasagna.DrawnRecord

end
