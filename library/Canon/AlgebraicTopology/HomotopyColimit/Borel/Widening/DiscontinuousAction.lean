import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.Topology.Connected.TotallyDisconnected

namespace BorelWidening.DiscontinuousAction

open CategoryTheory

/-- The `ℝ`-space `ℝ` with the discrete topology and `t` acting by translation, an object of
`Action TopCat (Multiplicative ℝ)`, has an action map `G × X → X` that is not continuous; so has
level `0` of its homogeneous bar construction `B(G, G, X)`, `G × (G × X) → G × X` followed by the
projection to `X`. Yet `homogeneousBar` is defined on it, and so are its `realization`,
`homotopyOrbits` and `barHomotopyFixedPoints`, which take the same `X` with no further condition.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem not_continuous_action_translation_discrete :
    ¬ Continuous (fun p : Multiplicative ℝ × TopCat.discrete.obj ℝ =>
      TopCat.Hom.hom (((TopCat.discrete.mapAction (Multiplicative ℝ)).obj
        (Action.ofMulAction (Multiplicative ℝ) ℝ)).ρ p.1) p.2) ∧
    ¬ Continuous (fun p : Multiplicative ℝ × ((Fin 1 → Multiplicative ℝ) ×
        TopCat.discrete.obj ℝ) =>
      (TopCat.Hom.hom (((Action.homogeneousBar (Multiplicative ℝ)
        ((TopCat.discrete.mapAction (Multiplicative ℝ)).obj
          (Action.ofMulAction (Multiplicative ℝ) ℝ))).obj
            (Opposite.op (SimplexCategory.mk 0))).ρ p.1) p.2).2) := by
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hf : Continuous (fun t : ℝ => (show TopCat.discrete.obj ℝ from
        TopCat.Hom.hom (((TopCat.discrete.mapAction (Multiplicative ℝ)).obj
          (Action.ofMulAction (Multiplicative ℝ) ℝ)).ρ (Multiplicative.ofAdd t)) (0 : ℝ))) :=
      hc.comp (continuous_ofAdd.prodMk continuous_const)
    have h01 := PreconnectedSpace.constant inferInstance hf (x := (0 : ℝ)) (y := 1)
    change (0 : ℝ) + 0 = 1 + 0 at h01
    norm_num at h01
  · have hf : Continuous (fun t : ℝ => (show TopCat.discrete.obj ℝ from
        (TopCat.Hom.hom (((Action.homogeneousBar (Multiplicative ℝ)
          ((TopCat.discrete.mapAction (Multiplicative ℝ)).obj
            (Action.ofMulAction (Multiplicative ℝ) ℝ))).obj
              (Opposite.op (SimplexCategory.mk 0))).ρ (Multiplicative.ofAdd t))
                ((fun _ => 1, (0 : ℝ)) : (Fin 1 → Multiplicative ℝ) × ℝ)).2)) :=
      hc.comp (continuous_ofAdd.prodMk continuous_const)
    have h01 := PreconnectedSpace.constant inferInstance hf (x := (0 : ℝ)) (y := 1)
    change (0 : ℝ) + 0 = 1 + 0 at h01
    norm_num at h01

/-- At the same `X` (the discrete real line, translated by the real line), the realization
`|B(G, G, X)|` of the homogeneous bar construction and the homotopy orbit space `X_{hG}` are
nonempty spaces: the point `(1, 0)` of level `0` gives a point of each realization.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem nonempty_realization_and_homotopyOrbits_translation_discrete :
    Nonempty (Action.realization ((TopCat.discrete.mapAction (Multiplicative ℝ)).obj
          (Action.ofMulAction (Multiplicative ℝ) ℝ))).V ∧
    Nonempty (Action.homotopyOrbits (Multiplicative ℝ)
        ((TopCat.discrete.mapAction (Multiplicative ℝ)).obj
          (Action.ofMulAction (Multiplicative ℝ) ℝ))) := by
  have key : ∀ (Y : SimplicialObject TopCat.{0}) (y : Y.obj (Opposite.op (SimplexCategory.mk 0))),
      Nonempty (SimplicialObject.geometricRealization.obj Y) := fun Y y =>
    ⟨ConcreteCategory.hom (Limits.coend.ι ((SimplexCategory.realizationBifunctor
      (𝟭 SimplexCategory)).obj Y) (SimplexCategory.mk 0))
        (y, @Classical.arbitrary (SimplexCategory.toTop.{0}.obj (SimplexCategory.mk 0))
          inferInstance)⟩
  exact ⟨key _ ((fun _ => 1, (0 : ℝ)) : (Fin 1 → Multiplicative ℝ) × ℝ),
    key _ (Quot.mk _ ((fun _ => 1, (0 : ℝ)) : (Fin 1 → Multiplicative ℝ) × ℝ))⟩

/-- Inside the source's case as to continuity: for a group `G` with the discrete topology, the
action map `G × X → X` of
every `X : Action TopCat.{0} G` is continuous, so there the continuity that Riehl asks of the action
holds; the cell complex and the convenient category of the module's regime sentences are not
touched.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
theorem continuous_action_of_discrete (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (X : Action TopCat.{0} G) :
    Continuous (fun p : G × X.V => TopCat.Hom.hom (X.ρ p.1) p.2) :=
  continuous_prod_of_discrete_left.2 fun g => (TopCat.Hom.hom (X.ρ g)).continuous

end BorelWidening.DiscontinuousAction
