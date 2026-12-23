import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Rank
import Canon.Lemmas.FloerAnalysis.Stab.SewingType
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Genus

/-!
# The pieces of a Riemann surface with holes

The components of a compact Riemann surface without coordinate discs are surfaces whose genus is
that of the component and whose boundary circles belong to the discs in it.

## Main results

* `ComplementaryLemmas.BorderedDisc.isOfType_piece`: the type of a piece.
* `ComplementaryLemmas.BorderedDisc.le_rank_surface`: the rank of the classes of maps to the circle.
-/

open Set Metric Topology Module Bruschlinsky

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} (c : BoundaryCoordinates X n)

/-- The part of the surface with holes in one component. -/
abbrev Piece (v : ConnectedComponents X) : Type u :=
  {x : c.surface // ConnectedComponents.mk (x : X) = v}

/-- The part of the surface with holes in a component of genus `g` has genus `g`, and its boundary
circles are those of the discs in the component. -/
theorem isOfType_piece (v : ConnectedComponents X) {g : ℕ}
    (hg : Surface.IsOfType {x : X // ConnectedComponents.mk x = v} g 0 0) :
    Surface.IsOfType (Piece c v) g (Nat.card {i // ConnectedComponents.mk (c.point i) = v}) 0 := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hopen : IsOpen {x : X | ConnectedComponents.mk x = v} :=
    (isComponentMap_mk (X := X)).isLocallyConstant {v}
  choose D hD hb hs using FloerAnalysis.Stab.exists_planeChart c
  have hmem (i w) : ConnectedComponents.mk (D i w) = ConnectedComponents.mk (c.point i) := by
    obtain ⟨w₀, -, hw₀⟩ : c.point i ∈ D i '' ball 0 1 := by
      rw [hb]
      exact ⟨0, mem_ball_self one_pos,
        by rw [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)]⟩
    rw [← hw₀]
    exact (isComponentMap_mk.isLocallyConstant.comp_continuous
      (hD i).continuous).apply_eq_of_preconnectedSpace w w₀
  let E (i : {i // ConnectedComponents.mk (c.point i) = v}) (w : EuclideanSpace ℝ (Fin 2)) :
      {x : X // ConnectedComponents.mk x = v} := ⟨D i w, (hmem i w).trans i.2⟩
  have hE (i) : IsOpenEmbedding (E i) := .of_comp _ hopen.isOpenEmbedding_subtypeVal (hD i)
  have h := isOfType_compl_discs hg hE fun i j hij => ?_
  · rw [Nat.card_eq_fintype_card]
    let f (x : Piece c v) : {x : X // ConnectedComponents.mk x = v} := ⟨x.1.1, x.2⟩
    have hval : IsEmbedding fun x : Piece c v => (x.1.1 : X) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hf : IsEmbedding f := .of_comp (by fun_prop) continuous_subtype_val hval
    refine h.of_homeomorph ((Homeomorph.setCongr ?_).trans hf.toHomeomorph.symm)
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_range]
    constructor
    · intro hx
      refine ⟨⟨⟨x, fun i hi => ?_⟩, x.2⟩, rfl⟩
      obtain ⟨w, hw, hwx⟩ := (hb i).symm ▸ hi
      exact hx ⟨i, by rw [← hmem i w, hwx, x.2]⟩ ⟨w, hw, Subtype.ext hwx⟩
    · rintro ⟨y, rfl⟩ i ⟨w, hw, hy⟩
      exact y.1.2 i (hb i ▸ ⟨w, hw, congrArg Subtype.val hy⟩)
  · have hcl (i) : D i '' closedBall 0 1 = (c.coord i).symm '' closedBall 0 1 := by
      rw [← ball_union_sphere, ← ball_union_sphere, image_union, image_union, hb, hs]
    have := c.pairwise_disjoint (Subtype.coe_injective.ne hij)
    simp only [← hcl] at this
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', hww⟩
    exact Set.disjoint_left.1 this ⟨w, hw, rfl⟩ ⟨w', hw', congrArg Subtype.val hww⟩

/-- Functions on the parts where a locally constant map has a given value fit together. -/
theorem continuous_glue {S V Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {κ : S → V}
    (hκ : IsLocallyConstant κ) (f : ∀ v, C({x // κ x = v}, Y)) :
    Continuous fun x => f (κ x) ⟨x, rfl⟩ := by
  refine continuous_iff_continuousAt.2 fun x => ContinuousOn.continuousAt (s := κ ⁻¹' {κ x}) ?_
    ((hκ {κ x}).mem_nhds rfl)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (f (κ x)).continuous.congr ?_
  rintro ⟨y, hy⟩
  have key (v) (hv : κ y = v) : f v ⟨y, hv⟩ = f (κ y) ⟨y, rfl⟩ := by
    subst hv
    rfl
  exact key _ hy

variable [RiemannSurface X] [CompactSpace X]

open StableMappingClass.Moduli in
/-- The rank of the classes of maps to the circle of a surface with holes is at least the sum of
`2 g + h - 1`, or `2 g` without holes, over the components. -/
theorem le_rank_surface [Fintype (ConnectedComponents X)] :
    ((∑ v : ConnectedComponents X, (2 * Surface.genus {x // ConnectedComponents.mk x = v} +
      (Nat.card {i // ConnectedComponents.mk (c.point i) = v} - 1)) : ℕ) : Cardinal) ≤
      Module.rank ℤ (H1 c.surface) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  obtain ⟨g, hg, -⟩ := exists_types_of_components X
  have hκ : IsLocallyConstant fun x : c.surface => ConnectedComponents.mk (x : X) :=
    isComponentMap_mk.isLocallyConstant.comp_continuous continuous_subtype_val
  have hP (v) := (isOfType_piece c v (hg v)).finrank_H1
  have hfin (v) : Module.Finite ℤ (H1 (Piece c v)) := (hP v).1
  have hfree (v) : Module.Free ℤ (H1 (Piece c v)) := by
    have := isTorsionFree_H1 (Piece c v)
    exact Module.free_of_finite_type_torsion_free'
  let Φ : H1 c.surface →ₗ[ℤ] ∀ v, H1 (Piece c v) :=
    LinearMap.pi fun v => pullback ⟨Subtype.val, continuous_subtype_val⟩
  have hΦ : Function.Surjective Φ := fun α => by
    choose u hu using fun v => cls_surjective (α v)
    refine ⟨cls ⟨_, continuous_glue hκ u⟩, funext fun v => ?_⟩
    rw [LinearMap.pi_apply, pullback_cls, ← hu v]
    congr 1
    ext ⟨y, rfl⟩
    rfl
  refine le_trans (le_of_eq ?_) (LinearMap.rank_le_of_surjective Φ hΦ)
  rw [← finrank_eq_rank, finrank_pi_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [PolygonModel.genus_eq_of_isOfType (hg v)]
  rcases Nat.eq_zero_or_pos (Nat.card {i // ConnectedComponents.mk (c.point i) = v}) with h | h
  · have := (hP v).2.2 h
    omega
  · have := (hP v).2.1 h
    omega

/-- A locally constant function on a surface with holes is constant on each component. -/
theorem exists_eq_comp_component {A : Type*} {m : c.surface → A} (hm : IsLocallyConstant m) :
    ∃ f : ConnectedComponents X → A, ∀ x, m x = f (ConnectedComponents.mk x) := by
  obtain ⟨g, hg, -⟩ := StableMappingClass.Moduli.exists_types_of_components X
  have hconn (v) : ConnectedSpace (Piece c v) := (isOfType_piece c v (hg v)).connectedSpace
  refine ⟨fun v => m (Classical.arbitrary (Piece c v)), fun x => ?_⟩
  exact (hm.comp_continuous continuous_subtype_val).apply_eq_of_preconnectedSpace
    (⟨x, rfl⟩ : Piece c _) (Classical.arbitrary _)

end ComplementaryLemmas.BorderedDisc
