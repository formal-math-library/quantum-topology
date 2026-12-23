/-
A ribbon graph in a 3-manifold with its ends on two faces of the cube.
-/
import Canon.Bridge.Proofs.Bordism.Recollaring
import Canon.Bridge.Proofs.CGP.State.Thickening.Picture
import Canon.Bridge.Proofs.DGGPR.EmbeddedGraph.Faces
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# A ribbon graph with its ends on two faces of the cube

A picture of a ribbon graph in a bordism reads the graph in space, orientation preserving.  If the
graph ends at marked points of the two boundaries, it is read as running through the cube.

## Main definitions

* `DGGPR.IsReadOnFace G f φ top A`: the ends on the part `φ` of the boundary are read on a face.

## Main results

* `DGGPR.isReading_picture`, `DGGPR.preservesAt_picture`: a picture reads the graph in space.
* `DGGPR.isThroughCube_of_isReadOnFace`: the graph runs through the cube.
-/

universe v u

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)
open RibbonGraphB (spaceOrientation openCube unitSquare)

noncomputable section

namespace DGGPR

open Canon (EmbeddedRibbonGraph CouponColour collarModel EndPoints)
open Canon.EmbeddedRibbonGraph (readVec)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡∂ (2 + 1)) X}

section Picture

variable {Y Z : Canon.ClosedOrientedManifold 2} {B : Canon.Bordism Y Z} {P : EndPoints C Y}
  {Q : EndPoints C Z} {θ : X ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ B.carrier}
  (F : CGP.Bridge.FacePicture B (G.mapDiffeomorph θ) P Q)

/-- A picture is smooth. -/
theorem contMDiffAt_picture {x : X} (hx : θ x ∈ F.dom) :
    ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ (F.map ∘ θ) x :=
  (F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hx)).comp x θ.contMDiff.contMDiffAt

/-- Vectors read by a picture. -/
theorem readVec_picture {x : X} (hx : θ x ∈ F.dom) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    readVec (Knot.coords3 ∘ F.map ∘ θ) (𝓡∂ (2 + 1)) x v =
      Knot.coords3 (mfderiv (collarModel 2) (𝓡 3) F.map (θ x)
        (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) θ x v)) := by
  rw [readVec, mfderiv_comp x Knot.coords3.differentiableAt.mdifferentiableAt
    ((contMDiffAt_picture F hx).mdifferentiableAt (by simp)),
    mfderiv_comp x ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hx)).mdifferentiableAt
      (by simp)) (θ.mdifferentiable (by simp) x), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- A picture of a ribbon graph reads it in space. -/
theorem isReading_picture : G.IsReading (Knot.coords3 ∘ F.map ∘ θ) (θ ⁻¹' F.dom) where
  isOpen := F.isOpen_dom.preimage θ.continuous
  image_subset x hx := F.image_subset
    ((EmbeddedRibbonGraph.image_map G θ.contMDiff θ.injective _).symm.subset ⟨x, hx, rfl⟩)
  contMDiffOn x hx := (Knot.coords3.contMDiff.contMDiffAt.comp x
    (contMDiffAt_picture F hx)).contMDiffWithinAt
  injOn := Knot.coords3_injective.comp_injOn
    (F.injOn.comp θ.injective.injOn fun _ hx => hx)
  injective_mfderiv x hx v w h := by
    have h1 := (readVec_picture F hx v).symm.trans (h.trans (readVec_picture F hx w))
    exact (θ.mfderivToContinuousLinearEquiv (by simp) x).injective
      ((F.bijective _ hx).1 (Knot.coords3_injective h1))

/-- A picture preserves the orientation. -/
theorem preservesAt_picture (hθ : o.Preserves (Manifold.Orientation.ofOther B.orientation) θ)
    {x : X} (hx : θ x ∈ F.dom) :
    o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (Knot.coords3 ∘ F.map ∘ θ) x := by
  have hr := isReading_picture F
  have hint : ∀ y, θ y ∈ F.dom → (𝓡∂ (2 + 1)).IsInteriorPoint y →
      o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (Knot.coords3 ∘ F.map ∘ θ) y := fun y hy hyi => by
    have h1 : (Manifold.Orientation.ofOther B.orientation).PreservesAt
        (Manifold.Orientation.euclidean 3) F.map (θ y) := by
      rw [Manifold.Orientation.preservesAt_iff_other]
      have h := F.preserves _ hy (((θ.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).1 hyi)
      rwa [← Manifold.Orientation.toOther_euclidean] at h
    exact (CGP.UnitBall.preserves_coords3 _).comp (h1.comp (hθ y)
      ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hy)).mdifferentiableAt (by simp))
      (θ.mdifferentiable (by simp) y)) Knot.coords3.differentiableAt.mdifferentiableAt
      ((contMDiffAt_picture F hy).mdifferentiableAt (by simp))
  refine Manifold.Orientation.preservesAt_of_mem_closure
    ((hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hx)).of_le (by simp)) ?_ ?_
  · let L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (Knot.coords3 ∘ F.map ∘ θ) x
    have h1 : Injective L := hr.injective_mfderiv x hx
    exact (show Bijective L from ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 h1⟩)
  · refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨y, ⟨hyU, hyO⟩, hy⟩ := mem_closure_iff_nhds.1 ((𝓡∂ (2 + 1)).dense_interior x) _
      (inter_mem hU (hr.isOpen.mem_nhds hx))
    exact ⟨y, hyU, hint y hyO hy⟩

/-- A picture reads the coupons upright. -/
theorem upward_picture (c : Fin G.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (readVec (Knot.coords3 ∘ F.map ∘ θ) (𝓡∂ (2 + 1)) (G.coupon c q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (G.coupon c) q (0, 1))).2.2 := by
  have hx : θ (G.coupon c q) ∈ F.dom := (isReading_picture F).image_subset (G.coupon_mem c hq)
  have h := F.upward c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
  have hd := mfderiv_comp q ((contMDiffAt_picture F hx).mdifferentiableAt (by simp))
    ((G.smooth_coupon c q).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have h2 : 0 < fderiv ℝ ((F.map ∘ θ) ∘ G.coupon c) q (0, 1) 2 := h
  rw [hd, mfderiv_comp _ ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hx)).mdifferentiableAt
      (by simp)) (θ.mdifferentiable (by simp) _)] at h2
  exact lt_of_lt_of_eq h2 (congrArg (·.2.2) (readVec_picture F hx _)).symm

/-- Near an end at a point the graph runs over this point, low in a straight collar. -/
theorem eventually_line {c : Z.Collar → B.carrier}
    (hc : B.HasStraightEnds (G.mapDiffeomorph θ) Q c) {i : Fin G.numEdges} {k : Fin 2}
    {j : Fin Q.num} (h : θ (G.curve (Sum.inr i) ((k : ℕ) : ℝ)) = B.outFace (Q.point j)) {d : ℝ}
    (hd : 0 < d) : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), ∃ u ∈ Ico (0 : ℝ) d,
      G.curve (Sum.inr i) t = θ.symm (c (Q.point j, Canon.Manifold.halfLineMk u)) := by
  have h' : (G.mapDiffeomorph θ).curve (Sum.inr i) ((k : ℕ) : ℝ) = c (Q.point j, 0) :=
    h.trans (hc.face _).symm
  have hcont : ContinuousWithinAt ((G.mapDiffeomorph θ).curve (Sum.inr i)) (Icc 0 1)
      ((k : ℕ) : ℝ) :=
    ((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
      (TangentSpace (collarModel 2) : B.carrier → Type)).continuous.continuousAt
        ).comp_continuousWithinAt
          (((G.mapDiffeomorph θ).smooth_edge i _ (Canon.arcEnd_mem_Icc k)).continuousWithinAt)
  have hlow : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), (G.mapDiffeomorph θ).curve (Sum.inr i) t ∈
      c '' ((range Q.point \ {Q.point j})ᶜ ×ˢ {z | Canon.Manifold.halfLineCoord z < d}) := by
    refine hcont.eventually ((hc.isOpenEmbedding.isOpenMap _
      ((finite_range Q.point).sdiff.isClosed.isOpen_compl.prod
        (isOpen_lt Canon.Manifold.continuous_halfLineCoord continuous_const))).mem_nhds ?_)
    refine ⟨(Q.point j, 0), ⟨fun hj => hj.2 rfl, ?_⟩, h'.symm⟩
    show Canon.Manifold.halfLineCoord (0 : EuclideanHalfSpace 1) < d
    rwa [Canon.Manifold.halfLineCoord_zero]
  filter_upwards [hlow, self_mem_nhdsWithin] with t ht hI
  obtain ⟨⟨y, z⟩, ⟨hy, hz⟩, hyz⟩ := ht
  obtain ⟨j', z', -, hj', -⟩ := hc.strand (Sum.inr i) t hI (hyz ▸ mem_range_self _)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hc.isOpenEmbedding.injective (hyz.trans hj'))
  have hjj : Q.point j' = Q.point j := by_contra fun hne => hy ⟨mem_range_self j', hne⟩
  refine ⟨_, ⟨Canon.Manifold.halfLineCoord_nonneg z, hz⟩, θ.injective (hyz.symm.trans ?_)⟩
  rw [Canon.Manifold.halfLineMk_coord, hjj]
  exact (θ.apply_symm_apply _).symm

end Picture

open Canon.EmbeddedRibbonGraph (IsCubeEnd IsThroughCube)

variable {f : X → ℝ × ℝ × ℝ} {O : Set X}

variable (f G) in
/-- The points of the graph `G` on the part `φ` of the boundary are free ends, and `f` reads these
ends as the ends at the points `A` of a face of the cube. -/
structure IsReadOnFace {F : ClosedOrientedManifold 2} (φ : F.carrier → X) (top : Bool)
    (A : RibbonGraphB.Boundary C) : Prop where
  exists_point : ∀ y, φ y ∈ G.image → ∃ a ∈ A.pts, ∃ i k j, G.endpoint (i, k) = Sum.inr j ∧
    G.curve (Sum.inr i) ((k : ℕ) : ℝ) = φ y ∧ IsCubeEnd f G i k top a
  exists_free_end : ∀ a ∈ A.pts, ∃ i k j, G.endpoint (i, k) = Sum.inr j ∧ IsCubeEnd f G i k top a

/-- The ends of a graph at marked points are read on a face. -/
theorem IsFace.isReadOnFace {F : ClosedOrientedManifold 2} {c : F.carrier → ℝ → X} {top : Bool}
    {s : ℝ} {A : RibbonGraphB.Boundary C} {P : Set (MarkedPoint C F)}
    (h : IsFace c f O top s A P)
    (hf : ∀ x ∈ O, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f x)
    (ho : ∀ x ∈ O,
      o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f x)
    {φ : F.carrier → X} (hφ : MDifferentiable (𝓡 2) (𝓡∂ (2 + 1)) φ) (hc : ∀ y, c y 0 = φ y)
    (hG : EndsAt o G φ top P)
    (hline : ∀ p ∈ P, ∀ i (k : Fin 2), G.curve (Sum.inr i) ((k : ℕ) : ℝ) = φ p.pt → ∀ d > 0,
      ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), ∃ u ∈ Ico (0 : ℝ) d, G.curve (Sum.inr i) t = c p.pt u) :
    IsReadOnFace G f φ top A where
  exists_point y hy := by
    obtain ⟨p, hp, rfl⟩ := hG.exists_mark y hy
    obtain ⟨a, ha, hpa⟩ := h.exists_point p hp
    obtain ⟨i, k, j, hj, hpt, he⟩ := hpa.exists_isCubeEnd hf ho hφ hc hG hp (hline p hp)
    exact ⟨a, ha, i, k, j, hj, hpt, he⟩
  exists_free_end a ha := by
    obtain ⟨p, hp, hpa⟩ := h.exists_mark a ha
    obtain ⟨i, k, j, hj, hpt, he⟩ := hpa.exists_isCubeEnd hf ho hφ hc hG hp (hline p hp)
    exact ⟨i, k, j, hj, he⟩

/-- A graph whose ends are read on the two faces, whose coupons are read upright and whose inner
points are read in the open cube runs through the cube. -/
theorem isThroughCube_of_isReadOnFace (hr : G.IsReading f O)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (readVec f (𝓡∂ (2 + 1)) (G.coupon c q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (G.coupon c) q (0, 1))).2.2)
    (hcube : ∀ x ∈ G.image, (𝓡∂ (2 + 1)).IsInteriorPoint x → f x ∈ openCube)
    (hfree : ∀ i k j, G.endpoint (i, k) = Sum.inr j →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∈ (𝓡∂ (2 + 1)).boundary X)
    {F F' : ClosedOrientedManifold 2} {φ : F.carrier → X} {ψ : F'.carrier → X}
    (hbd : (𝓡∂ (2 + 1)).boundary X ⊆ range φ ∪ range ψ) {A B : RibbonGraphB.Boundary C}
    (hφ : IsReadOnFace G f φ false A) (hψ : IsReadOnFace G f ψ true B) :
    IsThroughCube f G A B := by
  have key : ∀ x ∈ G.image, x ∈ (𝓡∂ (2 + 1)).boundary X →
      ∃ top, ∃ a ∈ (if top then B else A).pts, ∃ i k j, G.endpoint (i, k) = Sum.inr j ∧
        G.curve (Sum.inr i) ((k : ℕ) : ℝ) = x ∧ IsCubeEnd f G i k top a := fun x hx hb => by
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hbd hb
    exacts [⟨false, hφ.exists_point y hx⟩, ⟨true, hψ.exists_point y hx⟩]
  have hint : ∀ x ∈ G.image, (∀ i k j, G.endpoint (i, k) = Sum.inr j →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ≠ x) → f x ∈ openCube := fun x hx h => by
    refine hcube x hx (by_contra fun hb => ?_)
    rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
    obtain ⟨-, -, -, i, k, j, hj, e, -⟩ := key x hx hb
    exact h i k j hj e
  have hend : ∀ {i i' : Fin G.numEdges} {k k' : Fin 2},
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) = G.curve (Sum.inr i') ((k' : ℕ) : ℝ) → i = i' ∧ k = k' :=
    fun {i i' k k'} e => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (@G.injOn_edge (i, _) (Canon.arcEnd_mem_Icc k) (i', _)
        (Canon.arcEnd_mem_Icc k') e)
      exact ⟨h1, Fin.ext (Nat.cast_injective h2)⟩
  refine ⟨fun e t ht h => ?_, fun c q hq => ?_, fun c => ?_, fun i k j hj => ?_,
    fun top a ha => ?_⟩
  · refine hint _ (G.curve_mem e ht) fun i k j hj he => ?_
    rcases e with l | i'
    · exact G.loop_ne_edge l i t _ (Canon.arcEnd_mem_Icc k) he.symm
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (@G.injOn_edge (i, _) (Canon.arcEnd_mem_Icc k) (i', t) ht he)
      exact h i k j hj rfl h2.symm
  · exact hint _ (G.coupon_mem c hq) fun i k j hj he => G.end_notMem_coupon i k j hj c
      ⟨q, RibbonSkein.OtherBridge.unitSquare_eq ▸ hq, he.symm⟩
  · refine ⟨hr.plaque c, hr.contDiff_plaque c, fun q hq => ⟨fun v w h => ?_, ?_⟩, ?_⟩
    · rw [hr.fderiv_plaque c hq, hr.fderiv_plaque c hq] at h
      exact G.immersed_coupon c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
        (hr.injective_mfderiv _ (hr.image_subset (G.coupon_mem c hq)) h)
    · rw [hr.fderiv_plaque c hq]
      exact hup c q hq
    · rw [show unitSquare.domRestrict (hr.plaque c) = fun q : unitSquare => f (G.coupon c q) from
        funext fun q => hr.plaque_eq c q.2]
      exact RibbonGraphB.IsSameCoupon.refl _
  · obtain ⟨top, a, ha, i', k', j', hj', e, he⟩ :=
      key _ (G.curve_mem _ (Canon.arcEnd_mem_Icc k)) (hfree i k j hj)
    obtain ⟨rfl, rfl⟩ := hend e
    exact ⟨top, a, ha, he⟩
  · cases top
    · obtain ⟨i, k, j, hj, he⟩ := hφ.exists_free_end a ha
      exact ⟨i, k, j, hj, he.curve_eq⟩
    · obtain ⟨i, k, j, hj, he⟩ := hψ.exists_free_end a ha
      exact ⟨i, k, j, hj, he.curve_eq⟩

end DGGPR

end
