/-
Functoriality of J♯ on webs and foams: statement.
-/
import Mathlib.RingTheory.Finiteness.Defs
import Canon.InstantonFloer.Webs.Cobordism

/-!
# Functoriality of `J♯`: statement

* `InstantonWeb.exists_functorial_maps`: counting instantons on foam cobordisms makes `J♯` a
  functor on webs and isotopy classes of foams.
-/

namespace InstantonWeb

/-- **Functoriality of `J♯`.**  Auxiliary data exist for every web, and the groups are finite
dimensional; they exist for every foam between any such data whose tetrahedral points are cones on
regular tetrahedra.  There is one linear map for each foam and data at its ends, which is for such a
foam the map on homology of the count of index-zero instantons, for all auxiliary data on the
cobordism.  Isotopic foams have equal maps, a cylinder gives the identity and stacking gives
composition; in particular the cylinders identify the groups formed with different data for one
web, balls included.

The foams of the source are those modelled on the cone on the edges of a regular tetrahedron at each
of their tetrahedral points, so the theorem covers all of them.  The type `Foam` admits tetrahedral
points of other shapes too, say with the four seams on one side of a plane.  A foam with such a
point has a map, and the laws hold for it, but the theorem does not say that this map counts
instantons.

Catalogue: qt-thm-w-functoriality-of-kronheimermrowka-s-instanton-ho
First proved or stated (we believe): Kronheimer, Mrowka (2015), Tait colorings, and an instanton homology for webs and foams. -/
theorem exists_functorial_maps :
    (∀ K : Web, Nonempty (SharpData K) ∧ ∀ a : SharpData K, Module.Finite (ZMod 2) a.homology) ∧
      (∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), F.tetrahedralPoints ⊆ F.regularTetrahedralPoints →
        ∀ (a : SharpData K₀) (b : SharpData K₁), Nonempty (CobordismData F a b)) ∧
      ∃ J : ∀ {K₀ K₁ : Web}, Foam K₀ K₁ → ∀ (a : SharpData K₀) (b : SharpData K₁),
          a.homology →ₗ[ZMod 2] b.homology,
        (∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), F.tetrahedralPoints ⊆ F.regularTetrahedralPoints →
          ∀ (a : SharpData K₀) (b : SharpData K₁) (D : CobordismData F a b),
            D.InducesMap (J F a b)) ∧
        (∀ (K₀ K₁ : Web) (F F' : Foam K₀ K₁), Foam.IsIsotopic F F' →
          ∀ (a : SharpData K₀) (b : SharpData K₁), J F a b = J F' a b) ∧
        (∀ (K : Web) (a : SharpData K), J (Foam.cylinder K) a a = LinearMap.id) ∧
        ∀ (K₀ K₁ K₂ : Web) (G : Foam K₁ K₂) (F : Foam K₀ K₁) (a : SharpData K₀)
          (b : SharpData K₁) (c : SharpData K₂),
          J (Foam.stack G F) a c = J G b c ∘ₗ J F a b := sorry

end InstantonWeb
