/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.GluedVector
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.SphereLine
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.BallPair

/-!
# A connected filling spans the space of two spheres

In a theory of a modular category the space of two spheres without marks is at most a line.  The
three-sphere less two balls is a connected filling of them, and its vector is not zero, since two
balls close it to the three-sphere.

## Main definitions

* `ShortProofs.SurgeryHQFT.twoSpheres`: two spheres without marks.

## Main results

* `ShortProofs.SurgeryHQFT.isGluing_plain_left`, `ShortProofs.SurgeryHQFT.isGluing_plain_right`:
  gluings with a piece without ribbons.
* `ShortProofs.SurgeryHQFT.exists_filling_twoSpheres`: a connected filling spans.
-/

open CategoryTheory DGGPR DefectTQFT Set Metric
open scoped Manifold

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

section Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T U : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅) (hU : U.marks = ∅)
  {V₁ : BordismB S.surface T.surface} {V₂ : BordismB T.surface U.surface}
  {V : BordismB S.surface U.surface} {j₁ : V₁.carrier → V.carrier} {j₂ : V₂.carrier → V.carrier}

/-- A bordism without ribbons has the empty figure, wherever it is carried. -/
theorem map_figure_withoutRibbons (W : BordismB S.surface T.surface) {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : W.carrier → Y) :
    (CobordismGraph.withoutRibbons (C := C) hS hT W).figure.map j = ⊥ := by
  rw [CobordismGraph.figure_withoutRibbons]
  exact Prod.ext (image_empty _) (image_empty _)

include hS hT hU in
/-- Between surfaces without marks, the middle one without first cohomology, a gluing of bordisms
glues the graphs if it carries their figures to that of the whole; the weights add up. -/
theorem isGluing_of_figure
    (hH : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hg : V₁.IsGluing V₂ V j₁ j₂) (G₁ : CobordismGraph (S := S) (S' := T) V₁)
    (G₂ : CobordismGraph (S := T) (S' := U) V₂) (G : CobordismGraph (S := S) (S' := U) V)
    (h : G.figure = G₁.figure.map j₁ ⊔ G₂.figure.map j₂) (n₁ n₂ : ℤ) :
    (⟨V₁, G₁, n₁⟩ : DecoratedCobordism S T).IsGluing ⟨V₂, G₂, n₂⟩ ⟨V, G, n₁ + n₂⟩ := by
  have hsupp : G.support = j₁ '' G₁.support ∪ j₂ '' G₂.support := by
    rw [support_eq_of_figure hS hU, support_eq_of_figure hS hT, support_eq_of_figure hT hU, h]
    show Sigma.fst '' ((G₁.figure.map j₁).1 ∪ (G₂.figure.map j₂).1) ∪
      ⋃ w ∈ (G₁.figure.map j₁).2 ∪ (G₂.figure.map j₂).2, range w.1 = _
    rw [image_union, biUnion_union, union_union_union_comm, image_union, image_union]
    simp only [BordismFigure.map, image_image, image_iUnion₂, biUnion_image, range_comp]
  obtain ⟨β, hβ, -⟩ := T.isLagrangian
  refine ⟨j₁, j₂, hg, hsupp, ?_, congrArg Prod.snd h, β, hβ, ?_⟩
  · refine Eq.trans (sep_eq_self_iff_mem_true.2 fun z hz hs => ?_) (congrArg Prod.fst h)
    obtain ⟨y, ⟨p, hp, -⟩, -⟩ := DecoratedCobordism.fst_mem_of_mem_range_seam
      (M₁ := ⟨V₁, G₁, n₁⟩) (M₂ := ⟨V₂, G₂, n₂⟩) hg G hsupp hz hs
    exact notMem_empty p (hT ▸ hp)
  · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
    exact (sub_zero _).symm

include hU in
/-- A piece without ribbons is glued before a piece with a graph. -/
theorem isGluing_plain_left
    (hH : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hg : V₁.IsGluing V₂ V j₁ j₂) {G₂ : CobordismGraph (S := T) (S' := U) V₂}
    {G : CobordismGraph (S := S) (S' := U) V} (h : G.figure = G₂.figure.map j₂) (n : ℤ) :
    (DecoratedCobordism.plain hS hT V₁ 0).IsGluing ⟨V₂, G₂, n⟩ ⟨V, G, n⟩ := by
  have := isGluing_of_figure hS hT hU hH hg (CobordismGraph.withoutRibbons hS hT V₁) G₂ G
    (by rw [map_figure_withoutRibbons, bot_sup_eq, h]) 0 n
  rwa [zero_add] at this

include hS in
/-- A piece without ribbons is glued after a piece with a graph. -/
theorem isGluing_plain_right
    (hH : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hg : V₁.IsGluing V₂ V j₁ j₂) {G₁ : CobordismGraph (S := S) (S' := T) V₁}
    {G : CobordismGraph (S := S) (S' := U) V} (h : G.figure = G₁.figure.map j₁) (n : ℤ) :
    (⟨V₁, G₁, n⟩ : DecoratedCobordism S T).IsGluing (DecoratedCobordism.plain hT hU V₂ 0)
      ⟨V, G, n⟩ := by
  have := isGluing_of_figure hS hT hU hH hg G₁ (CobordismGraph.withoutRibbons hT hU V₂) G
    (by rw [map_figure_withoutRibbons, sup_bot_eq, h]) n 0
  rwa [add_zero] at this

/-- Two pieces without ribbons are glued. -/
theorem isGluing_plain_plain
    (hH : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hg : V₁.IsGluing V₂ V j₁ j₂) (n : ℤ) :
    (DecoratedCobordism.plain hS hT V₁ n).IsGluing (DecoratedCobordism.plain hT hU V₂ 0)
      (DecoratedCobordism.plain hS hU V n) :=
  isGluing_plain_right hS hT hU hH hg ((CobordismGraph.figure_withoutRibbons hS hU V).trans
    (map_figure_withoutRibbons hS hT V₁ j₁).symm) n

end Gluing

/-- A reversed bordism cut in two cuts the bordism itself, the pieces changing places. -/
theorem isGluing_of_reverse {M L P : BordismB.ClosedOrientedManifold 2} {W₁ : BordismB M L}
    {W₂ : BordismB L P} {X : BordismB P M} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : W₁.IsGluing W₂ X.reverse j₁ j₂) :
    W₂.reverse.IsGluing W₁.reverse X j₂ j₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h'⟩ := isGluing_reverse h
  refine ⟨h1, h2, h3, fun w hw => ⟨(h4 w hw).1, ?_⟩, fun w hw => ⟨(h5 w hw).1, ?_⟩, h'⟩
  · exact Eq.mp (congrArg (fun o => W₂.reverse.orientation.PreservesAt o j₂ w)
      (Manifold.Orientation.neg_neg X.orientation)) (h4 w hw).2
  · exact Eq.mp (congrArg (fun o => W₁.reverse.orientation.PreservesAt o j₁ w)
      (Manifold.Orientation.neg_neg X.orientation)) (h5 w hw).2

/-- The three-sphere less two balls is a connected filling of two spheres. -/
theorem exists_shell : ∃ (P : BordismB (BordismB.ClosedOrientedManifold.empty 2) spherePair)
    (A : BordismB spherePair (BordismB.ClosedOrientedManifold.empty 2))
    (j : P.carrier → (BordismB.sphere 2).carrier) (j' : A.carrier → (BordismB.sphere 2).carrier),
    P.IsGluing A (BordismB.sphere 2) j j' ∧ ConnectedSpace P.carrier := by
  let S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1
  let X := (BordismB.sphere 2).reverse
  have hint : ∀ x : X.carrier, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : x ∈ (𝓡∂ (2 + 1)).boundary X.carrier := h
    rw [X.boundary_eq] at h'
    rcases h' with ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p.2
  have hX : ConnectedSpace X.carrier := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
    (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) zero_le_one)
  obtain ⟨p, q, hpq⟩ : ∃ p q : X.carrier, p ≠ q :=
    let p : S3 := ⟨EuclideanSpace.single 0 1, by simp [S3]⟩
    ⟨p, (-p : S3), ne_neg_of_mem_unit_sphere ℝ p⟩
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  obtain ⟨i₁, h₁, -, hiU⟩ := exists_isBall_subset (hint p) (hU.mem_nhds hpU)
  obtain ⟨i₂, h₂, -, hiV⟩ := exists_isBall_subset (hint q) (hV.mem_nhds hqV)
  have hd : Disjoint (range i₁) (range i₂) := hUV.mono hiU hiV
  obtain ⟨A, P, j, j', hG, -, hr⟩ := exists_isGluing_ballPair X h₁ h₂ hd
  have h1 := isPreconnected_diff_ball h₁.isOpenEmbedding isPreconnected_univ isClosed_univ
    (subset_univ _)
  have h2 := isPreconnected_diff_ball h₂.isOpenEmbedding h1
    (isClosed_univ.sdiff (h₁.isOpenEmbedding.isOpenMap _ isOpen_ball)) fun x hx =>
      ⟨mem_univ _, fun h => disjoint_left.1 hd (image_subset_range _ _ h)
        (image_subset_range _ _ hx)⟩
  have hne : Nonempty P.carrier :=
    ⟨P.inEnd (Sum.inl (Classical.arbitrary (BordismB.ClosedOrientedManifold.sphere 2).carrier))⟩
  have hP : _root_.IsPreconnected (univ : Set P.carrier) := by
    rw [← (hG.continuous_right.isClosedEmbedding hG.injective_right).isInducing
      |>.isPreconnected_image, image_univ, hr, compl_eq_univ_sdiff, ← sdiff_sdiff]
    exact h2
  exact ⟨P.reverse, A.reverse, j', j, isGluing_of_reverse hG,
    { toPreconnectedSpace := ⟨hP⟩, toNonempty := hne }⟩

/-- Two spheres without marks. -/
abbrev twoSpheres (C : Type u) : DecoratedSurface C :=
  (DecoratedSurface.ofExtended CGP.extendedSphere).sum
    (DecoratedSurface.ofExtended CGP.extendedSphere)

/-- The two spheres have no marks. -/
theorem marks_twoSpheres (C : Type u) : (twoSpheres C).marks = ∅ := by
  show MarkedPoint.inl '' ∅ ∪ MarkedPoint.inr '' ∅ = ∅
  simp

/-- The two spheres have no first cohomology. -/
theorem subsingleton_cohomology_twoSpheres (C : Type u) : Subsingleton
    (AlgebraicTopology.singularCohomologyB ℝ (twoSpheres C).surface.carrier ℝ 1) := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (BordismB.ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨fun a b => sub_eq_zero.1
    (AlgebraicTopology.singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 _
      (this.elim _ _) (this.elim _ _))⟩

/-- **A connected filling spans the space of two spheres** in every theory of a modular
category. -/
theorem exists_filling_twoSpheres {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsModular k θ) {D : k} (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ D) :
    ∃ A : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface (twoSpheres C).surface,
      ConnectedSpace A.carrier ∧ ∀ x : Z.obj (twoSpheres C), ∃ c : k,
        x = c • fillingVector Z.map Z.unit (DecoratedCobordism.plain (S := DecoratedSurface.empty)
          (S' := twoSpheres C) rfl (marks_twoSpheres C) A 0) := by
  obtain ⟨P, A, j, j', hG, hP⟩ := exists_shell
  let S : DecoratedSurface C := DecoratedSurface.ofExtended CGP.extendedSphere
  have : ConnectedSpace S.surface.carrier := CGP.connectedSpace_sphere
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have := RT.finite_obj hθ hD Z S
  have := RT.finite_obj hθ hD Z (twoSpheres C)
  have h1 := finrank_obj_le_one hθ hD Z S rfl
  have hle : Module.finrank k (Z.obj (twoSpheres C)) ≤ 1 :=
    (RT.finrank_obj_sum Z S S).trans_le ((Nat.mul_le_mul h1 h1).trans_eq (one_mul 1))
  have hne := fillingVector_ne_zero hθ hD Z (marks_twoSpheres C) hG
  refine ⟨P, hP, fun x => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (le_antisymm hle (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩)) hne x
  exact ⟨c, hc.symm⟩

end ShortProofs.SurgeryHQFT

end
