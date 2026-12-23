/-
Functoriality of J♯ on webs and foams with dots: statement.
-/
import Canon.FurtherTheorems.DottedFoams.DottedCobordism

/-!
# Functoriality of `J♯` for foams with dots: statement

* `exists_functorial_dotted_maps`: counting cut-down instantons on foam cobordisms makes `J♯` a
  functor on webs and isotopy classes of foams with dots.
-/

namespace FurtherTheorems.DottedFoams

open InstantonWeb

/-- **Functoriality of `J♯` for foams with dots.**  There are auxiliary data for every web, and
between any such data for every foam with dots whose tetrahedral points are cones on regular
tetrahedra.  There is one linear map for each foam with dots and data at its ends, which is for such
a foam the map on homology of the count of instantons cut down at the dots, for all auxiliary data
on the cobordism.  For a foam without dots it is the map already defined, and for the cylinder with
one dot over an edge `e` it is the operator `u_e`.  Isotopic foams with dots have equal maps, a
cylinder without dots gives the identity, and stacking, which keeps the dots of both foams, gives
composition.

Catalogue: qt-thm-w-part-instanton-webs-tait-colourings-1 -/
theorem exists_functorial_dotted_maps :
    (∀ K : Web, Nonempty (SharpData K)) ∧
      (∀ (K₀ K₁ : Web) (F : DottedFoam K₀ K₁),
        F.foam.tetrahedralPoints ⊆ F.foam.regularTetrahedralPoints →
          ∀ (a : SharpData K₀) (b : SharpData K₁), Nonempty (DottedCobordismData F a b)) ∧
      ∃ J : ∀ {K₀ K₁ : Web}, DottedFoam K₀ K₁ → ∀ (a : SharpData K₀) (b : SharpData K₁),
          a.homology →ₗ[ZMod 2] b.homology,
        (∀ (K₀ K₁ : Web) (F : DottedFoam K₀ K₁),
          F.foam.tetrahedralPoints ⊆ F.foam.regularTetrahedralPoints →
            ∀ (a : SharpData K₀) (b : SharpData K₁) (D : DottedCobordismData F a b),
              D.InducesMap (J F a b)) ∧
        (∀ (K₀ K₁ : Web) (F : Foam K₀ K₁), F.tetrahedralPoints ⊆ F.regularTetrahedralPoints →
          ∀ (a : SharpData K₀) (b : SharpData K₁) (D : CobordismData F a b),
            D.InducesMap (J (.ofFoam F) a b)) ∧
        (∀ (K : Web) (e : K.Edge) (F : DottedFoam K K), F.IsEdgeDot e →
          ∀ a : SharpData K, IsEdgeOperator e a (J F a a)) ∧
        (∀ (K₀ K₁ : Web) (F F' : DottedFoam K₀ K₁), F.IsIsotopic F' →
          ∀ (a : SharpData K₀) (b : SharpData K₁), J F a b = J F' a b) ∧
        (∀ (K : Web) (a : SharpData K), J (.ofFoam (Foam.cylinder K)) a a = LinearMap.id) ∧
        ∀ (K₀ K₁ K₂ : Web) (G : DottedFoam K₁ K₂) (F : DottedFoam K₀ K₁) (a : SharpData K₀)
          (b : SharpData K₁) (c : SharpData K₂),
          J (G.stack F) a c = J G b c ∘ₗ J F a b := sorry

end FurtherTheorems.DottedFoams
