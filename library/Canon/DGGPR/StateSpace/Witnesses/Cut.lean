import Canon.DGGPR.DecoratedCobordism.Sanity
import Canon.DGGPR.StateSpace.BichromeGraph.Sanity
import Canon.Lemmas.CGP.HalfFilling
import Canon.Lemmas.CGP.SphereFrame
import Canon.Lemmas.DGGPR.BallSpine
import Canon.Lemmas.DGGPR.Bichrome.ClosedValue
import Canon.Lemmas.DGGPR.ColumnMaps
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Twisted
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SmallBall

/-!
# Bichrome graphs on one side of a surface in the 3-sphere

A closed bichrome graph in space can be drawn on one side of a surface in the 3-sphere. This side is
then a filling of the surface, which the other side, without a graph, closes to the 3-sphere with
the graph.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe w v u

namespace DGGPR.StateSpaceTest

open DecoratedCobordismTest

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}

/-- **Cutting off a part without a graph**: a graph drawn in a gluing away from the second piece is
one of the first piece, and the gluing is a composite of this piece with the graph and of the second
one without a graph. -/
theorem exists_isGluing_ofDrawing (hR : R.marks = ∅) (hS : S.marks = ∅) (hT : T.marks = ∅)
    {B₁ : BordismB R.surface S.surface} {B₂ : BordismB S.surface T.surface}
    {X : BordismB R.surface T.surface} {j₁ : B₁.carrier → X.carrier} {j₂ : B₂.carrier → X.carrier}
    (hB : BordismB.IsGluing B₁ B₂ X j₁ j₂) [Nonempty B₁.carrier]
    (P : InManifold.Drawing C X.orientation) (hP : ∀ p ∈ P.nhd, P.chart p ∉ range j₂) (n : ℤ) :
    ∃ (Q : InManifold.Drawing C B₁.orientation) (m : ℤ), Q.diagram = P.diagram ∧
      DecoratedCobordism.IsGluing (S := R) (S' := S) (S'' := T) ⟨B₁, ofDrawing hR hS Q, m⟩
        ⟨B₂, void hS hT B₂, 0⟩ ⟨X, ofDrawing hR hT P, n⟩ := by
  let φ : ℝ × ℝ × ℝ → B₁.carrier := Function.invFun j₁ ∘ P.chart
  have hφ : ∀ p ∈ P.nhd, j₁ (φ p) = P.chart p := fun p hp => Function.invFun_eq
    ((hB.range_union.symm ▸ mem_univ (P.chart p) : P.chart p ∈ range j₁ ∪ range j₂).resolve_right
      (hP p hp))
  have hev : ∀ p ∈ P.nhd, j₁ ∘ φ =ᶠ[𝓝 p] P.chart := fun p hp =>
    eventuallyEq_of_mem (P.isOpen_nhd.mem_nhds hp) hφ
  have hφend : ∀ p ∈ P.nhd, φ p ∉ B₁.outCollar '' {q | q.1.1 0 = 0} := by
    rintro p hp ⟨⟨t, y⟩, ht, he⟩
    have : t = Manifold.halfLineMk 0 :=
      (Manifold.halfLineMk_coord t).symm.trans (congrArg Manifold.halfLineMk ht)
    subst this
    exact hP p hp ⟨_, ((hB.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm.trans
      ((congrArg j₁ he).trans (hφ p hp))⟩
  have hloc := fun p hp => hB.2.2.2.1 _ (hφend p hp)
  have hsm : ∀ p ∈ P.nhd, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ p := fun p hp => by
    have hd := (hloc p hp).1
    have hP' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ P.chart p :=
      P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)
    have hi : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ hd.localInverse (P.chart p) := by
      rw [← hφ p hp]
      exact hd.localInverse_isLocalDiffeomorphAt.contMDiffAt
    refine (hi.comp p hP').congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ q in 𝓝 p, P.chart q ∈ hd.localInverse.source :=
      hP'.continuousAt.preimage_mem_nhds (hd.localInverse.open_source.mem_nhds
        (hφ p hp ▸ hd.localInverse_mem_source))
    filter_upwards [hmem, hev p hp] with q hq hq'
    exact hB.injective_left (hq'.trans (hd.localInverse_right_inv hq).symm)
  have hmd : ∀ p ∈ P.nhd, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p :=
    fun p hp => (hsm p hp).mdifferentiableAt (by simp)
  have hjd : ∀ p ∈ P.nhd, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (φ p) :=
    fun p hp => (hloc p hp).1.contMDiffAt.mdifferentiableAt (by simp)
  let Q : InManifold.Drawing C B₁.orientation := InManifold.Drawing.mk P.diagram P.nhd φ
    P.isOpen_nhd P.support_subset_nhd (fun p hp => (hsm p hp).contMDiffWithinAt)
    (fun p hp q hq he => P.injOn_chart hp hq
      ((hφ p hp).symm.trans ((congrArg j₁ he).trans (hφ q hq))))
    fun p hp => Manifold.Orientation.PreservesAt.of_comp_left (hloc p hp).2
      ((P.preservesAt_chart p hp).congr_of_eventuallyEq (hev p hp).symm) (hjd p hp) (hmd p hp)
  have hsub : ∀ z ∈ P.diagram.figure.1, z.1 ∈ P.nhd := fun z hz =>
    P.support_subset_nhd (P.diagram.support_eq_figure.superset (.inl ⟨z, hz, rfl⟩))
  have hfig : BordismFigure.map j₁ Q.graph.figure = P.graph.figure := by
    refine (Figure.image_comp (I := 𝓡∂ (2 + 1)) (I' := 𝓡∂ (2 + 1)) φ j₁ P.diagram.figure
      (fun z hz => hmd _ (hsub z hz)) fun z hz => hjd _ (hsub z hz)).symm.trans
      (Spanning.figureImage_congr (fun z hz => hev _ (hsub z hz)) fun w hw q => hφ _ ?_)
    exact P.support_subset_nhd (P.diagram.support_eq_figure.superset
      (.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)))
  have hvoid : BordismFigure.map j₂ (void (C := C) hS hT B₂).figure = (∅, ∅) := by
    rw [figure_void]
    exact Prod.ext (image_empty _) (image_empty _)
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  refine ⟨Q, n + β.maslovIndexB (B₁.pushLagrangian R.lagrangian) S.lagrangian
    (B₂.pullLagrangian T.lagrangian), rfl, j₁, j₂, hB, ?_, ?_, ?_, β, hβ, ?_⟩
  · rw [CobordismGraph.support, CobordismGraph.support, CobordismGraph.support]
    simp only [hR, hS, hT, image_empty, union_empty, image_iUnion, image_image]
    refine (union_eq_left.2 (iUnion_subset fun h => (Set.not_nonempty_empty h).elim)).symm ▸
      iUnion_congr fun _ => image_congr fun p hp => (hφ p (P.support_subset_nhd hp.1)).symm
  · rw [figure_ofDrawing, figure_ofDrawing, hvoid, hfig, union_empty]
    refine sep_eq_self_iff_mem_true.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨y, hy⟩
    exact hP _ (hsub z hz) ⟨B₂.inEnd y, ((hB.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm.trans hy⟩
  · rw [figure_ofDrawing, figure_ofDrawing, hvoid, hfig, union_empty]
  · exact (add_sub_cancel_right _ _).symm.trans (congrArg (· - _) (add_zero _).symm)

end Drawing

section Sphere

open Metric Manifold

/-- The 3-sphere of unit vectors. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A compact set of the 3-sphere that misses the antipode of `p` can be pulled close to `p`. -/
theorem exists_pull {K : Set S3} (hK : IsCompact K) {p : S3} (hp : -p ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (sphereOrientation 3).Preserves (sphereOrientation 3) Φ ∧
      ∀ y ∈ K, dist (Φ y) p < ε := by
  have hv : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  obtain ⟨Φ, hΦ⟩ := SkeinStructure.NullType.exists_diffeomorph_spherePull (k := 3) hv
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ y ∈ K,
      -1 + δ ≤ ⟪(p : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ := by
    rcases K.eq_empty_or_nonempty with rfl | h
    · exact ⟨1, one_pos, fun y hy => hy.elim⟩
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn h
      (f := fun y => ⟪(p : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ)
      (continuous_const.inner continuous_subtype_val).continuousOn
    refine ⟨⟪(p : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ + 1, ?_,
      fun z hz => by simpa using hmin hz⟩
    rcases (inner_sphere_mem hv y).1.lt_or_eq with h1 | h1
    · linarith
    · refine absurd (Subtype.ext ?_) (ne_of_mem_of_not_mem hy hp)
      have h2 : ‖(y : EuclideanSpace ℝ (Fin 4)) + p‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, mem_sphere_zero_iff_norm.1 y.2, hv, real_inner_comm, ← h1]
        norm_num
      simpa [eq_neg_iff_add_eq_zero] using h2
  obtain ⟨T, hT⟩ := SkeinStructure.NullType.exists_forall_dist_spherePull_lt hv hδ hε
  refine ⟨Φ T, (sphereOrientation 3).preserves_of_diffeomorph_family Φ ?_ ?_ T, fun y hy => ?_⟩
  · simp only [hΦ]
    exact contMDiff_spherePull hv
  · exact Diffeomorph.ext fun y => (hΦ 0 y).trans (spherePull_zero hv y)
  · rw [hΦ]
    exact hT y (hfar y hy)

/-- **Any compact set but the 3-sphere** can be moved into any non-empty open set. -/
theorem exists_diffeomorph_mem {K W : Set S3} (hK : IsCompact K) {q : S3} (hq : q ∉ K)
    (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, (sphereOrientation 3).Preserves (sphereOrientation 3) Φ ∧
      ∀ y ∈ K, Φ y ∈ W := by
  have hc : ConnectedSpace S3 := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)
  have hn : Nontrivial S3 := ⟨q, -q, ne_neg_of_mem_unit_sphere ℝ q⟩
  obtain ⟨p, hpW, hpq⟩ : ∃ p ∈ W, p ≠ q := by
    obtain ⟨p, hp⟩ := hne
    by_cases h : p = q
    · exact Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (h ▸ hp)))
        (self_mem_nhdsWithin (s := {q}ᶜ)))
    · exact ⟨p, hp, h⟩
  obtain ⟨Φ, hΦ, hΦK⟩ := exists_pull hK (p := -q) (by rwa [neg_neg])
    (dist_pos.2 fun h : -p = -q => hpq (neg_injective h))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW p hpW
  obtain ⟨Ψ, hΨ, hΨK⟩ := exists_pull (hK.image Φ.continuous) (p := p) (by
    rintro ⟨y, hy, h⟩
    exact (hΦK y hy).ne (congrArg (dist · (-q)) h)) hε
  exact ⟨Φ.trans Ψ, hΦ.diffeomorph_trans hΨ, fun y hy => hball (hΨK _ (mem_image_of_mem _ hy))⟩

/-- The 3-sphere as the 3-sphere charted over the half-space. -/
def halfSphere : S3 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ (BordismB.sphere 2).carrier :=
  Manifold.OverHalfSpace.diffeomorph (2 + 1) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞

theorem preserves_halfSphere :
    (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation halfSphere :=
  Manifold.ModelChange.preserves_equiv _ _ _

end Sphere

section Value

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}

/-- **One side of a surface in the 3-sphere**, with a closed bichrome graph of the value `x` in
space, is a filling of the surface. The other side closes it to a 3-sphere of the value
`δ^n D⁻¹ x`. -/
theorem exists_isClosedValue_of_isGluing [Nontrivial C]
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) {S : DecoratedSurface C} (hS : S.marks = ∅)
    [ConnectedSpace S.surface.carrier]
    {B₁ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {B₂ : BordismB S.surface (DecoratedSurface.empty : DecoratedSurface C).surface}
    {j₁ : B₁.carrier → (BordismB.sphere 2).carrier} {j₂ : B₂.carrier → (BordismB.sphere 2).carrier}
    (hB : BordismB.IsGluing B₁ B₂ (BordismB.sphere 2) j₁ j₂) (hj : range j₂ ≠ univ) (n : ℤ) :
    ∃ (W : BichromeCobordism i DecoratedSurface.empty S)
      (N : BichromeCobordism i S DecoratedSurface.empty)
      (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      W.IsAdmissible ∧ N.IsAdmissible ∧ W.toDecorated.IsGluing N.toDecorated X.toDecorated ∧
        IsClosedValue k θ hF Λ t D δ X (δ ^ n * (D⁻¹ * x)) := by
  have hm : S.blue.marks = ∅ := (congrArg _ hS).trans (image_empty _)
  have he : ((DecoratedSurface.empty : DecoratedSurface C).blue).marks = ∅ := image_empty _
  obtain ⟨y₀⟩ : Nonempty S.surface.carrier := inferInstance
  have : Nonempty B₁.carrier := ⟨B₁.outEnd y₀⟩
  have : ConnectedSpace (BordismB.sphere 2).carrier := connectedSpace_sphereThree (C := C)
  let ψ : ℝ × ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]
  have hψ : Continuous ψ := contMDiff_stereoInv_coords.continuous
  have hcl : IsClosed (range j₂) := (isCompact_range hB.continuous_right).isClosed
  obtain ⟨Φ, hΦ, hK⟩ := exists_diffeomorph_mem (K := ψ '' G.support)
    (W := halfSphere ⁻¹' (range j₂)ᶜ) (G.isCompact_support.image hψ) (q := Knot.spherePole)
    (fun ⟨_, _, h⟩ => Knot.stereoInv_ne_spherePole _ h)
    (hcl.isOpen_compl.preimage halfSphere.continuous)
    ((nonempty_compl.2 hj).preimage halfSphere.surjective)
  let P : InManifold.Drawing (BichromeColour C) (BordismB.sphere 2).orientation :=
    (((sphereDrawing G).mapDiffeomorph Φ hΦ).mapDiffeomorph halfSphere
      preserves_halfSphere).restrict
      ((fun p => halfSphere (Φ (ψ p))) ⁻¹' (range j₂)ᶜ)
      (hcl.isOpen_compl.preimage (halfSphere.continuous.comp (Φ.continuous.comp hψ)))
      (fun p hp => hK _ (mem_image_of_mem _ hp)) (subset_univ _)
  have hPg : P.graph = ((sphereGraph G).mapDiffeomorph Φ hΦ).mapDiffeomorph halfSphere
      preserves_halfSphere := by
    refine (InManifold.Drawing.restrict_graph _ _ _ _ _).trans ?_
    rw [InManifold.Drawing.mapDiffeomorph_graph, InManifold.Drawing.mapDiffeomorph_graph,
      sphereGraph]
  obtain ⟨Q, m, hQ, hg⟩ := exists_isGluing_ofDrawing (R := DecoratedSurface.empty.blue)
    (S := S.blue) (T := DecoratedSurface.empty.blue) he hm he hB P (fun p hp => hp) n
  have hv : IsRenormalizedValueAt k θ hF Λ t D δ P.graph V (D⁻¹ * x) := by
    rw [hPg]
    exact ((BichromeTest.isRenormalizedValueAt_sphereGraph hN h).mapDiffeomorph _ _).mapDiffeomorph
      _ _
  obtain ⟨z, hz, hzV⟩ := BichromeTest.exists_eq_blue_of_isRenormalizedValueAt hv
  have hV : Projective V := h.2.2.2.choose_spec.choose_spec.choose
  refine ⟨⟨⟨B₁, ofDrawing he hm Q, m⟩, (hQ.symm ▸ h.2.2.1 : IsBichrome i Q.diagram)⟩,
    ⟨⟨B₂, void hm he B₂, 0⟩, fun r => r.elim0, fun b => b.1.elim0, fun c => c.elim0⟩,
    ⟨⟨BordismB.sphere 2, ofDrawing he he P, n⟩, h.2.2.1⟩, fun w _ => ?_, fun w hw => ?_, hg,
    .connected ⟨⟨BordismB.sphere 2, ofDrawing he he P, n⟩, h.2.2.1⟩ ‹_› P.graph
      (figure_ofDrawing he he _).symm V _ hv⟩
  · obtain ⟨p, hp, rfl⟩ := hz
    have hQp : _ ∈ Q.graph.figure.1 := mem_image_of_mem _ (hQ ▸ hp)
    refine ⟨_, (congrArg Prod.fst (figure_ofDrawing he hm Q)).superset hQp, ?_, V, hV, hzV⟩
    obtain ⟨y, hy⟩ := hB.exists_outEnd_mem_connectedComponent w
    obtain ⟨y', hy'⟩ := hB.exists_outEnd_mem_connectedComponent (Q.chart p.1)
    rw [connectedComponent_eq hy, connectedComponent_eq ((isPreconnected_range
      B₁.outEnd.continuous).subset_connectedComponent (mem_range_self y) (mem_range_self y')),
      ← connectedComponent_eq hy']
    exact mem_connectedComponent
  · obtain ⟨y, hy⟩ := hB.exists_inEnd_mem_connectedComponent w
    exact (disjoint_left.1 hw hy (mem_range_self y)).elim

/-- The other side of a surface in a gluing is not everything. -/
theorem range_ne_univ {R S T : ClosedOrientedManifold 2} [Nonempty S.carrier] {B₁ : BordismB R S}
    {B₂ : BordismB S T} {X : BordismB R T} {j₁ : B₁.carrier → X.carrier}
    {j₂ : B₂.carrier → X.carrier} (hB : BordismB.IsGluing B₁ B₂ X j₁ j₂) : range j₂ ≠ univ := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty S.carrier›
  obtain ⟨w, hw⟩ := h.ge (mem_univ (j₁ (B₁.outCollar (Manifold.halfLineMk 1, y))))
  obtain ⟨y', hy', -⟩ := (hB.eq_iff _ _).1 hw.symm
  have h0 := congrArg (fun q : EuclideanHalfSpace 1 × S.carrier => q.1.1 0)
    (B₁.injective_outCollar hy')
  simp [Manifold.halfLineMk] at h0

/-- The 3-sphere with a closed bichrome graph of the value `x`, cut along a sphere. -/
theorem exists_isClosedValue_sphere [Nontrivial C]
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) (n : ℤ) :
    ∃ (W : BichromeCobordism i DecoratedSurface.empty (sphereSurface C))
      (N : BichromeCobordism i (sphereSurface C) DecoratedSurface.empty)
      (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      W.IsAdmissible ∧ N.IsAdmissible ∧ W.toDecorated.IsGluing N.toDecorated X.toDecorated ∧
        IsClosedValue k θ hF Λ t D δ X (δ ^ n * (D⁻¹ * x)) := by
  obtain ⟨B, j₁, j₂, hB, -⟩ := CGP.UnitBall.exists_isGluing_ball
  have : ConnectedSpace (sphereSurface C).surface.carrier :=
    (inferInstance : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier)
  exact exists_isClosedValue_of_isGluing hN h (S := sphereSurface C) rfl hB (range_ne_univ hB) n

/-- The 3-sphere with a closed bichrome graph of the value `x`, cut along a torus. -/
theorem exists_isClosedValue_torus [Nontrivial C]
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x)
    {u : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (n : ℤ) :
    ∃ (W : BichromeCobordism i DecoratedSurface.empty (DecoratedCobordism.torusLine hu))
      (N : BichromeCobordism i (DecoratedCobordism.torusLine hu) DecoratedSurface.empty)
      (X : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      W.IsAdmissible ∧ N.IsAdmissible ∧ W.toDecorated.IsGluing N.toDecorated X.toDecorated ∧
        IsClosedValue k θ hF Λ t D δ X (δ ^ n * (D⁻¹ * x)) := by
  obtain ⟨H, N, j₁, j₂, hB, -⟩ := FurtherTheory.TwistEigenvalue.exists_solidTorus
    FurtherTheory.TwistEigenvalue.crossedCircles
    FurtherTheory.TwistEigenvalue.preserves_crossedCircles
  have : ConnectedSpace (DecoratedCobordism.torusLine (C := C) hu).surface.carrier :=
    (inferInstance : ConnectedSpace (UnitAddTorus (Fin 2)))
  have : Nonempty flatTorus.carrier := ⟨(0 : Manifold.FlatTorus 2)⟩
  exact exists_isClosedValue_of_isGluing hN h (S := DecoratedCobordism.torusLine hu) rfl hB
    (range_ne_univ hB) n

end Value

end DGGPR.StateSpaceTest

end
