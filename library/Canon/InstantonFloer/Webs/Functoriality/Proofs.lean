/-
Functoriality of `J♯` on webs and foams: proof.
-/
import Canon.InstantonFloer.Webs.Functoriality.Statements
import Canon.Lemmas.InstantonFloer.Webs.AllFoams

/-!
# Functoriality of `J♯`: the proof

## Main result

* `InstantonWeb.exists_functorial_maps_proved`: **functoriality of `J♯`**.
-/

namespace InstantonWeb

/-- **Functoriality of `J♯`.**

Route: the marking makes connections irreducible
(`FurtherProofs.WebHomology.isIrreducibleOver_markedBall`), and good perturbations for a web exist
(`FurtherProofs.WebHomology.nonempty_sharpData`); for a foam the published proof takes the
auxiliary ones from earlier papers (`FurtherProofs.FoamMaps.exists_isGoodUpTo`). With moduli
spaces of dimension at most one it shows that a foam gives a chain map
(`FurtherProofs.FoamMaps.FoamCobordism.IsGood.chainMap_comp_differential`), that other choices
give a homotopic one (`FurtherProofs.FoamMaps.FoamCobordism.IsGood.exists_homotopy`), that a
cylinder gives the identity (`FurtherProofs.FoamMaps.exists_unit`) and that a composite of foams
gives the composite of the maps
(`FurtherProofs.FoamMaps.FoamCobordism.IsGood.exists_homotopy_comp`), because the markings may be
joined (`FurtherProofs.FoamMaps.Composite.exists_isJoined`,
`FurtherProofs.FoamMaps.Composite.exists_isJoined_of`). At a tetrahedral point, of whatever shape,
the bifold is the quotient of four-space by the even sign changes (`WebFoams.exists_isConeChart`),
and instantons bubble off there in even numbers (`FurtherProofs.Orbifold.TetrahedralEnd.isLink`).
Departures: the tetrahedral points are taken out, so that the bubbles become trajectories over their
links, and an involution pairs these. The bifolds of two choices need not be equal. At tetrahedral
points this does not matter
(`FurtherProofs.Orbifold.ModTwoSlice.IsConical.exists_orbitBoundary_eq_of_isCovered`); elsewhere
cylinders are added at both ends of the foam, and an isomorphism of the bifolds is made the identity
(`FurtherProofs.FoamMaps.inducedMap_eq`). -/
theorem exists_functorial_maps_proved :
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
          J (Foam.stack G F) a c = J G b c ∘ₗ J F a b := by
  obtain ⟨h1, h2, -, J, h3, h4⟩ := Foam.exists_functorial_maps
  exact ⟨h1, fun K₀ K₁ F _ => h2 K₀ K₁ F, J, fun K₀ K₁ F _ => h3 K₀ K₁ F, h4⟩

end InstantonWeb
