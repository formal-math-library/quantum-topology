/-
The Lagrangians with duals of the plumbing of two tori.
-/
import Canon.Lemmas.Checks.TorusPlumbing.Boundary
import Canon.Lemmas.Checks.TorusPlumbing.Spin
import Canon.Lemmas.Checks.TorusPlumbing.Surfaces
import Canon.Lemmas.Knot.Solvable.DualLagrangians
import Canon.Lemmas.Knot.Solvable.LagrangianSurfaces
import Canon.Lemmas.Knot.Solvable.TorusClasses

/-!
# The Lagrangians of the plumbing of two tori

The plumbing of two trivial disc bundles over the torus is an `H₁`-bordism.  One torus is a
`(0)`-Lagrangian and the other one its `(0)`-dual.  There is no `(1)`-Lagrangian: a class of the
covering of the commutator subgroup dies in both tori, so it is zero in the plumbing.

## Main results

* `Checks.TorusPlumbing.isH1Bordism`: the plumbing is an `H₁`-bordism.
* `Checks.TorusPlumbing.hasLagrangianWithDuals`: the `(0)`-Lagrangian with `(0)`-duals.
* `Checks.TorusPlumbing.not_hasLagrangianWithDuals`: there is no deeper Lagrangian.
-/

open AlgebraicTopology Supplements Set SingularHomology SingularHomology.SphereProduct
open TopManifold Topology

noncomputable section

namespace Checks.TorusPlumbing

/-- The plumbing of two tori is an `H₁`-bordism. -/
theorem isH1Bordism : IsH1Bordism boundaryMap :=
  have := pathConnectedSpace
  ⟨isSpinFourManifold, inferInstance, .subtypeVal, by rw [boundary_eq]; exact Subtype.range_coe,
    bijective_integralH1_boundary⟩

/-- One torus is a Lagrangian and the other one its dual. -/
theorem hasLagrangianWithDuals : HasLagrangianWithDuals 0 0 isH1Bordism := by
  obtain ⟨b, -, hr⟩ := exists_basis
  obtain ⟨o⟩ := nonempty_orientation
  have := isH1Bordism.1.2.1
  have := isH1Bordism.2.1
  have := Module.Free.of_basis b
  refine (hasDualClasses_of_surfaces isTopologicalManifold o le_rfl
    (S := Sum.elim (fun _ => range firstSlice) fun _ => range secondSlice) b
    (fun _ => isFramedDerivedSurface_firstSlice) (fun _ => isFramedDerivedSurface_secondSlice)
    (fun j => ?_) ⟨fun _ => meetOnceTransversely_slices, ?_⟩).hasLagrangianWithDuals le_rfl
      isH1Bordism
  · rw [Subsingleton.elim j 0]
    exact hr
  · rintro (s | s) (t | t) h h' <;> simp [Subsingleton.elim s t] at h h'

/-- **No torus lifts**: there is no `(1)`-Lagrangian. -/
theorem not_hasLagrangianWithDuals {a b : ℕ} (ha : 1 ≤ a) :
    ¬ HasLagrangianWithDuals a b isH1Bordism := by
  intro h
  obtain ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, hld, hk⟩ :=
    hasDualClasses_of_hasLagrangianWithDuals h
  obtain ⟨B, -⟩ := exists_basis
  rcases k with _ | k
  · rw [rank_eq_card_basis B] at hk
    simp at hk
  obtain ⟨hn', -, _, -, hN', -⟩ := hll 0 0
  obtain ⟨hn, hs, _, ⟨oW, ho⟩, -, -⟩ := hld 0 0
  have hE' : IsTopologicalManifold (2 + 2) E' :=
    MixedLemmas.HalfSolvable.isTopologicalManifold_of_isCoveringMap isTopologicalManifold
      hn'.isCoveringMap
  have := hE'.locallyPathConnectedSpace
  have h0 : integralH2Map q (integralH2Map r (l 0)) = 0 := by
    rw [← map_comp_apply]
    exact eq_zero_of_map_proj (FurtherNotions.Wall.integralH2Map_torus_eq_zero ha hN' _ _)
      (FurtherNotions.Wall.integralH2Map_torus_eq_zero ha hN' _ _)
  have h1 := FurtherNotions.Wall.isIntersectionNumber_push_finsum
    (MixedLemmas.HalfSolvable.isTopologicalManifold_of_isCoveringMap isTopologicalManifold
      hn.isCoveringMap) isTopologicalManifold hn hs ho fun τ => (hld 0 0).deck τ
  obtain ⟨β, -, hβ⟩ := exists_intersectionForm isTopologicalManifold oW
  have h2 := (hβ _ _ _).1 h1
  rw [finsum_eq_single _ 1 fun τ hτ => if_neg fun h => hτ h.2, if_pos ⟨rfl, rfl⟩] at h2
  have h3 : ∀ y, β (integralH2Map q (integralH2Map r (l 0))) y = 0 := fun y => by
    rw [h0, map_zero, LinearMap.zero_apply]
  exact zero_ne_one ((h3 _).symm.trans h2.symm)

end Checks.TorusPlumbing
