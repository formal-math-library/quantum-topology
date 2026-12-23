/-
The components that remain at a stage in the gluing of two surfaces, and their holes.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Holes

/-!
# The surface of a gluing stage

At a stage in the gluing of two surfaces some discs have been contracted.  The other components form
an open and closed part of the disjoint union.  It keeps its holes, and a disc that has just the two
branches of one node gets a second hole.

## Main results

* `remaining`: the components that have not been contracted.
* `exists_boundaryCoordinates`: their holes.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {G : GluingStage S T}

variable (G) in
/-- The components that have not been contracted. -/
def remaining : TopologicalSpace.Opens (S.carrier ⊕ T.carrier) where
  carrier := {x | ∀ i ∈ G.contracted, x ∉ connectedComponent (centre S T i)}
  is_open' := by
    have : {x | ∀ i ∈ G.contracted, x ∉ connectedComponent (centre S T i)} =
        (⋃ i ∈ G.contracted, connectedComponent (centre S T i))ᶜ := by
      ext
      simp
    rw [this, isOpen_compl_iff]
    exact (toFinite _).isClosed_biUnion fun i _ => isClosed_connectedComponent

/-- The remaining part is a union of components. -/
theorem mem_remaining_of_mem {x y : S.carrier ⊕ T.carrier} (hx : x ∈ remaining G)
    (hy : y ∈ connectedComponent x) : y ∈ remaining G := fun i hi h =>
  hx i hi ((connectedComponent_eq h).trans (connectedComponent_eq hy).symm ▸ mem_connectedComponent)

/-- The remaining part is closed. -/
theorem isClosed_range_remaining : IsClosed (range (Subtype.val : remaining G → _)) :=
  isClosed_of_range_eq (K := G.contracted) (c := centre S T) Subtype.range_coe

/-- The holes that have not been contracted lie in the remaining part. -/
theorem centre_mem_remaining (hd : ∀ i ∈ G.contracted, IsDisc S T i)
    {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ G.contracted) : centre S T i ∈ remaining G :=
  fun j hj h => hi ((hd j hj).2 i h ▸ hj)

/-- A chart of the whole surface whose unit disc lies in an open part. -/
theorem closedBall_subset_subtypeRestr {X : Type*} [TopologicalSpace X]
    {χ : OpenPartialHomeomorph X ℂ} {W : TopologicalSpace.Opens X} (hW : Nonempty W)
    (h : Metric.closedBall 0 1 ⊆ χ.target) (hm : ∀ z ∈ Metric.closedBall 0 1, χ.symm z ∈ W) :
    Metric.closedBall 0 1 ⊆ (χ.subtypeRestr hW).target := fun z hz => by
  refine ⟨h hz, ?_⟩
  rw [W.openPartialHomeomorphSubtypeCoe_target]
  exact hm z hz

/-- **The holes of the remaining part**: those of the two surfaces, and a second one for every disc
that has just the two branches of one node. -/
theorem exists_boundaryCoordinates (hd : ∀ i ∈ G.contracted, IsDisc S T i)
    (hl : ∀ i ∈ G.loops, i ∉ G.contracted) :
    ∃ (n : ℕ) (ε : {i // i ∉ G.contracted} ⊕ {i // i ∈ G.loops} ≃ Fin n)
      (c : BoundaryCoordinates (remaining G) n),
      (∀ i, (c.point (ε (.inl i)) : S.carrier ⊕ T.carrier) = centre S T i ∧ ∀ ζ,
        (c.boundaryParam (ε (.inl i)) ζ : S.carrier ⊕ T.carrier) =
          Sum.map (S.coords.boundaryParam · ζ) (T.coords.boundaryParam · ζ) i.1) ∧
      ∀ i : {i // i ∈ G.loops},
        (c.point (ε (.inr i)) : S.carrier ⊕ T.carrier) ∈ connectedComponent (centre S T i) := by
  choose ψ hψ hψb hψd hψc using fun i : Fin S.holes ⊕ Fin T.holes =>
    exists_second_hole (mdifferentiableOn_holeChart i) (closedBall_subset_target i)
  have hcen : ∀ i : Fin S.holes ⊕ Fin T.holes, (holeChart S T i).symm 0 = centre S T i :=
    fun i => by
      rw [← holeChart_centre i, (holeChart S T i).left_inv (centre_mem_source i)]
  -- the charts on the whole surface
  let χ : {i // i ∉ G.contracted} ⊕ {i // i ∈ G.loops} →
    OpenPartialHomeomorph (S.carrier ⊕ T.carrier) ℂ :=
      Sum.elim (fun i => holeChart S T i) fun i => ψ i
  let a : {i // i ∉ G.contracted} ⊕ {i // i ∈ G.loops} → Fin S.holes ⊕ Fin T.holes :=
    Sum.elim Subtype.val Subtype.val
  have ha : ∀ j, a j ∉ G.contracted := by
    rintro (i | i)
    exacts [i.2, hl i i.2]
  have hχ : ∀ j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (χ j) (χ j).source := by
    rintro (i | i)
    exacts [mdifferentiableOn_holeChart _, hψ _]
  have hχb : ∀ j, Metric.closedBall 0 1 ⊆ (χ j).target := by
    rintro (i | i)
    exacts [closedBall_subset_target _, hψb _]
  have hχc : ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (χ j).symm z ∈ connectedComponent (centre S T (a j)) := by
    rintro (i | i) z hz
    · exact hcen i ▸ symm_mem_connectedComponent (closedBall_subset_target _) hz
        (Metric.mem_closedBall_self zero_le_one)
    · exact hcen i ▸ hψc i z hz
  have hχd : Pairwise fun j k => Disjoint ((χ j).symm '' Metric.closedBall 0 1)
      ((χ k).symm '' Metric.closedBall 0 1) := by
    have key : ∀ j k, a j ≠ a k → IsDisc S T (a k) → Disjoint ((χ j).symm '' Metric.closedBall 0 1)
        ((χ k).symm '' Metric.closedBall 0 1) := fun j k hjk hk => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hjk (hk.2 _ ((connectedComponent_eq (hχc k w hw)).trans
        (h ▸ (connectedComponent_eq (hχc j z hz)).symm) ▸ mem_connectedComponent))
    rintro (i | i) (j | j) hij
    · exact disjoint_holeChart fun h => hij (congrArg _ (Subtype.ext h))
    · by_cases h : i.1 = j.1
      · obtain ⟨i, hi⟩ := i
        obtain rfl : i = j := h
        exact hψd _
      · exact key (.inl i) (.inr j) h j.2.1
    · by_cases h : j.1 = i.1
      · obtain ⟨j, hj⟩ := j
        obtain rfl : j = i := h
        exact (hψd _).symm
      · exact (key (.inl j) (.inr i) h i.2.1).symm
    · exact key (.inr i) (.inr j) (fun h => hij (congrArg _ (Subtype.ext h))) j.2.1
  have hne : ∀ j : {i // i ∉ G.contracted} ⊕ {i // i ∈ G.loops}, Nonempty (remaining G) :=
    fun j => ⟨⟨_, centre_mem_remaining hd (ha j)⟩⟩
  have hm : ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (χ j).symm z ∈ remaining G := fun j z hz =>
    mem_remaining_of_mem (centre_mem_remaining hd (ha j)) (hχc j z hz)
  -- the charts on the remaining part
  let κ := fun j => (χ j).subtypeRestr (hne j)
  have hκ : ∀ j, Metric.closedBall 0 1 ⊆ (κ j).target := fun j =>
    closedBall_subset_subtypeRestr (hne j) (hχb j) (hm j)
  have hsymm : ∀ j, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ((κ j).symm z : S.carrier ⊕ T.carrier) = (χ j).symm z := fun j z hz =>
    (χ j).subtypeRestr_symm_apply (hne j) (hκ j hz)
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have := Finite.of_injective _ Subtype.val_injective (α := {i // i ∉ G.contracted})
  let ε := Finite.equivFin ({i // i ∉ G.contracted} ⊕ {i // i ∈ G.loops})
  refine ⟨_, ε, {
    point := fun k => (κ (ε.symm k)).symm 0
    coord := fun k => κ (ε.symm k)
    coord_mem := fun k => mem_maximalAtlas_of_mdifferentiableOn ?_
    point_mem := fun k => (κ _).map_target (hκ _ h0)
    coord_point := fun k => (κ _).right_inv (hκ _ h0)
    closedBall_subset := fun k => hκ _
    pairwise_disjoint := ?_ }, fun i => ⟨?_, fun ζ => ?_⟩, fun i => ?_⟩
  · exact (hχ _).comp (contMDiff_subtype_val.mdifferentiable one_ne_zero).mdifferentiableOn
      fun x hx => hx.2
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    refine disjoint_left.1 (hχd (ε.symm.injective.ne hkl)) (mem_image_of_mem _ hz) ⟨w, hw, ?_⟩
    rw [← hsymm _ z hz, ← hsymm _ w hw, h]
  · refine (hsymm _ 0 h0).trans ?_
    rw [ε.symm_apply_apply]
    exact hcen i
  · refine (hsymm _ _ ?_).trans ?_
    · rw [mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]
    · rw [ε.symm_apply_apply]
      exact holeChart_symm_inv i.1 ζ
  · change ((κ (ε.symm (ε (.inr i)))).symm 0 : S.carrier ⊕ T.carrier) ∈ _
    rw [ε.symm_apply_apply, hsymm _ 0 h0]
    exact hχc (.inr i) 0 h0

end ComplementaryLemmas.GluingStage
