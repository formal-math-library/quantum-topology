/-
Transitions of orbifold charts near a point, and the elements of the groups that fix it.
-/
import Canon.Geometry.Orbifold.Topological
import Canon.Lemmas.ComplementaryLemmas.Newman.Basic
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Transitions of orbifold charts near a point

Let `s` be a transition from a chart `c` to a chart `d` of a topological orbifold, and `y` a point
of `Ũ_c`.

* The embedding of `s` is an open map, by invariance of domain.
* An element of the group of `c` fixes the points near `y` exactly when its image fixes the points
  near the image of `y`.
* An element of the group of `d` that fixes the image of `y` acts there like the image of an element
  of the group of `c` that fixes `y`, by Newman's theorem.

So the stabilizers of `y` and of its image become isomorphic when the elements that act in the same
way near these points are identified, whether or not the charts are effective.
-/

open TopologicalOrbifold TopologicalSpace Topology Set

universe u

namespace ComplementaryLemmas.OrbifoldIsotropy

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {c d : Chart n X}

/-- The open set of a chart is locally homeomorphic to `ℝⁿ`. -/
theorem exists_openPartialHomeomorph (c : Chart n X) (y : c.cover) :
    ∃ e : OpenPartialHomeomorph c.cover (EuclideanSpace ℝ (Fin n)), y ∈ e.source :=
  ⟨c.cover.openPartialHomeomorphSubtypeCoe ⟨y⟩, by simp⟩

/-- The embedding of a transition is an open map: invariance of domain. -/
theorem isOpenMap_lift (s : c.Transition d) : IsOpenMap s.lift :=
  Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
    (exists_openPartialHomeomorph c) (exists_openPartialHomeomorph d)
    s.isEmbedding_lift.continuous s.isEmbedding_lift.injective

/-- Near a point and its image under the embedding of a transition the same things hold. -/
theorem map_lift_nhds (s : c.Transition d) (y : c.cover) :
    Filter.map s.lift (𝓝 y) = 𝓝 (s.lift y) :=
  (IsOpenEmbedding.mk s.isEmbedding_lift (isOpenMap_lift s).isOpen_range).map_nhds_eq y

/-- An element of the group of the first chart of a transition fixes the points near `y` exactly
when its image fixes the points near the image of `y`. -/
theorem eventually_map_smul_eq_iff (s : c.Transition d) (y : c.cover) (γ : c.Γ) :
    (∀ᶠ w in 𝓝 (s.lift y), s.f γ • w = w) ↔ ∀ᶠ z in 𝓝 y, γ • z = z := by
  rw [← map_lift_nhds, Filter.eventually_map]
  exact Filter.eventually_congr (.of_forall fun z => by
    rw [← s.map_smul, s.isEmbedding_lift.injective.eq_iff])

/-- A finite union of closed sets without interior has no interior. -/
theorem interior_iUnion_frontier {M ι : Type*} [TopologicalSpace M] [Finite ι] (F : ι → Set M)
    (hF : ∀ i, IsClosed (F i)) : interior (⋃ i, frontier (F i)) = ∅ := by
  classical
  have key : ∀ t : Finset ι, interior (⋃ i ∈ t, frontier (F i)) = ∅ := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty isClosed_frontier ih,
        interior_frontier (hF i)]
  have := Fintype.ofFinite ι
  simpa using key Finset.univ

/-- An element of the group of the second chart of a transition that fixes the image of `y` acts
near it like the image of an element of the group of the first chart that fixes `y`. -/
theorem exists_eventually_smul_eq (s : c.Transition d) (y : c.cover) (δ : d.Γ)
    (h : δ • s.lift y = s.lift y) :
    ∃ γ : c.Γ, γ • y = y ∧ ∀ᶠ w in 𝓝 (s.lift y), δ • w = s.f γ • w := by
  -- the closed sets where `δ` acts like the elements of the group of `c`
  let F : c.Γ → Set d.cover := fun γ => MulAction.fixedBy d.cover ((s.f γ)⁻¹ * δ)
  have hF : ∀ γ, IsClosed (F γ) := fun γ => isClosed_eq (continuous_const_smul _) continuous_id
  have hclopen : ∀ γ, IsClopen (interior (F γ)) := fun γ =>
    Newman.isClopen_interior_fixedBy (exists_openPartialHomeomorph d) _
  by_cases hy : ∃ γ, s.lift y ∈ interior (F γ)
  · obtain ⟨γ, hγ⟩ := hy
    have h1 : ∀ᶠ w in 𝓝 (s.lift y), δ • w = s.f γ • w := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hγ] with w hw
      rw [← inv_smul_eq_iff, smul_smul]
      exact hw
    refine ⟨γ, s.isEmbedding_lift.injective ?_, h1⟩
    rw [s.map_smul, ← h1.self_of_nhds, h]
  · exfalso
    push Not at hy
    -- the points near the image of `y` lie in these closed sets, and in none of the interiors
    let V : Set d.cover := range s.lift ∩ (δ • ·) ⁻¹' range s.lift ∩ ⋂ γ, (interior (F γ))ᶜ
    have hV : IsOpen V := ((isOpenMap_lift s).isOpen_range.inter
      ((isOpenMap_lift s).isOpen_range.preimage (continuous_const_smul δ))).inter
        (isOpen_iInter_of_finite fun γ => (hclopen γ).compl.isOpen)
    have hyV : s.lift y ∈ V := ⟨⟨⟨y, rfl⟩, ⟨y, h.symm⟩⟩, mem_iInter.2 hy⟩
    have hsub : V ⊆ ⋃ γ, frontier (F γ) := by
      rintro _ ⟨⟨⟨a, rfl⟩, ⟨b, hb⟩⟩, hw⟩
      replace hb : s.lift b = δ • s.lift a := hb
      have hproj : c.proj a = c.proj b := by
        rw [← s.proj_lift a, ← s.proj_lift b, hb]
        unfold Chart.proj
        rw [show (Quotient.mk _ (δ • s.lift a) : MulAction.orbitRel.Quotient d.Γ d.cover) =
          Quotient.mk _ (s.lift a) from Quotient.sound ⟨δ, rfl⟩]
      obtain ⟨g, hg⟩ := Quotient.exact (c.φ.symm.injective (Subtype.ext hproj))
      refine mem_iUnion.2 ⟨g⁻¹, ?_⟩
      rw [(hF _).frontier_eq]
      refine ⟨?_, mem_iInter.1 hw g⁻¹⟩
      change ((s.f g⁻¹)⁻¹ * δ) • s.lift a = s.lift a
      rw [mul_smul, ← hb, ← map_inv, inv_inv, ← s.map_smul]
      exact congrArg _ hg
    have hmem : s.lift y ∈ interior (⋃ γ, frontier (F γ)) := interior_maximal hsub hV hyV
    rw [interior_iUnion_frontier F hF] at hmem
    exact hmem

end ComplementaryLemmas.OrbifoldIsotropy
