import Canon.Bridge.Proofs.CGP.State.Johnson.EigenWeight
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelInstance

/-!
# Twist models with eigen-coupons at the points

The two twist models of a bounding pair can be chosen so that the arc through each point of the
surface ends on a coupon that is an eigenvector of the twist at that end, with one eigenvalue for
both models.

## Main definitions

* `Canon.SpaceRibbonGraph.HasEigenPoint`

## Main results

* `Canon.JohnsonModel.exists_eigenHandleSites`
* `Canon.JohnsonModel.exists_eigenTwistModels`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon

/-- An edge of a graph in space runs through `q` and has at one end a place on the top of a coupon
that carries `a`, at which the coupon is an eigenvector of the twist. -/
def SpaceRibbonGraph.HasEigenPoint {r : ℕ} [r.AtLeastTwo] (G : SpaceRibbonGraph r)
    (q : EuclideanSpace ℝ (Fin 3)) (a : TangleEnd (UnrolledWeightModule r)) (ev : ℂ) : Prop :=
  ∃ (c : Fin G.1.numCoupons) (n : Fin (G.1.label c).top.length) (e : Fin G.1.numEdges) (b : Fin 2),
    G.1.endpoint (e, b) = Sum.inl ⟨c, .inr n⟩ ∧ (G.1.label c).top.get n = a ∧
      SlicedTangle.IsEigenAt (F := id) (UnrolledWeightModule.colourTwist r) (fun _ _ f => f)
        (G.1.label c) ev (.inr n) ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, (G.1.edge e t).proj = q

namespace JohnsonModel

open UnrolledWeightModule SlicedTangle
open DecoratedSurface (gradingSlots gradingSphere)
open SphereHandle (IsHandleSite)

variable {r : ℕ} [r.AtLeastTwo]

/-- In the model graph the arc through a point ends on the lower coupon at the place of the point,
so the lower coupon's eigenvector equation gives one at the crossing. -/
theorem hasEigenPoint_graph {l : Layout} (C : Colouring l (UnrolledWeightModule r))
    (B : Boxes C (CouponColour (UnrolledWeightModule r))) (i : Fin l.points) {ev : ℂ}
    (h : (show endsObject id [] ⟶ endsObject id C.lowerEnds from B.lower) ≫
      lineInsert (colourTwist r) C.lowerEnds (2 * l.pair + 2 + i) = ev • B.lower) :
    SpaceRibbonGraph.HasEigenPoint (graph C B) (crossPlace l i) (C.point i) ev := by
  set G := (graph C B).1
  have hn : 2 * l.pair + 2 + i.1 < C.lowerEnds.length := by
    rw [length_lowerEnds]; omega
  set x₀ : Σ c, (G.label c).Port := ⟨(0 : Fin 4), .inr ⟨2 * l.pair + 2 + i, hn⟩⟩
  set e : Fin G.numEdges := Fintype.equivFin (Arc l) (.inr (.inr i))
  set d := (arcEnd C (.inr (.inr i))).2
  set b : Fin 2 := bif d then 0 else 1
  have hedge : ∀ t, (G.edge e t).proj = arcCore C (.inr (.inr i)) t := fun t => by
    show arcCore C ((Fintype.equivFin (Arc l)).symm _) t = _
    rw [Equiv.symm_apply_apply]
  have hport : G.coupon x₀.1 ((G.label x₀.1).portPoint x₀.2) =
      place l false (l.pointPort i) (Layout.lowerTop false) := by
    show Skein.flatCoupon !₂[-2, -1, 0] (5 / 2) (1 / 10)
      ((((2 * l.pair + 2 + i.1 : ℕ) : ℝ) + 1) / ((C.lowerEnds.length : ℕ) + 1), 1) = _
    rw [length_lowerEnds]
    ext k
    rw [Skein.RibbonExamples.flatCoupon_apply]
    fin_cases k <;> simp [place, Layout.pointPort, Layout.lowerTop]
    · ring
    · norm_num
  obtain ⟨⟨c, p⟩, hx⟩ := G.exists_endpoint_eq_inl (graph C B).2 (e, b)
  obtain ⟨-, -, hatt, -⟩ := G.attached e b c p hx
  have hend : (G.edge e ((b : ℕ) : ℝ)).proj = G.coupon x₀.1 ((G.label x₀.1).portPoint x₀.2) := by
    rw [hport, hedge, ← (isPortOf_point C i false).1]
    unfold arcCore
    cases hd : d <;> simp [b, hd, runEnd, d] at hd ⊢
  obtain ⟨hc, hp⟩ := couponSquare_inj (l := l) (c := c) (c' := x₀.1) ((G.label c).portPoint_mem p)
    ((G.label x₀.1).portPoint_mem x₀.2) (hatt.symm.trans hend)
  obtain rfl : c = x₀.1 := hc
  obtain rfl : p = x₀.2 := (G.label x₀.1).portPoint_injective hp
  refine ⟨x₀.1, _, e, b, hx, ?_, h, ?_⟩
  · show C.lowerEnds[2 * l.pair + 2 + i.1] = _
    rcases lowerEnds_cases C _ hn with ⟨i', s, hi', -, hpos⟩ | ⟨k, hk, hk'⟩
    · exfalso
      have h1 : (bit s : ℝ) ≤ 1 := by cases s <;> simp
      have h2 : (0 : ℝ) ≤ (i' : ℕ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      push_cast at hpos
      linarith
    · rw [hk, show k = i from Fin.ext (by omega)]
  · obtain ⟨t, ht, he, -⟩ := exists_crossTime (l := l) i
    refine ⟨bif d then t else 1 - t, ?_, ?_⟩
    · cases d <;> simp [ht.1, ht.2]
    · rw [hedge, ← he]
      unfold arcCore
      cases hd : d <;> simp [d] at hd <;> simp [hd]

namespace ModelPlacement

open HandlebodyProfile (Surface)
open RegularFunction (incl)
open DecoratedSurface (gradingCoordinate)
open SphereHandle (slice slotSet boxKnot boxTube levelParam)
open StandardSurface (Space holeAbscissa)
open Metric Real

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {S : DecoratedSurface r} {l : Layout} {k : ℤ} {a : ℂ} {s : ℤ}
  {ea eb : ℝ × ℝ → S.surface.carrier} {τ : Bool}

/-- As `exists_crossingPoints`; in the twist models an arc through a point with an eigen-coupon
at its end stays one. -/
theorem exists_eigenCrossingPoints (M : ModelPlacement S l k)
    (hbands : ∀ x, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      M.toModel (ea (x, t)) = discBand l.genus l.pair (!τ) (x, t) ∧
        M.toModel (eb (x, t)) = discBand l.genus l.pair τ (x, t))
    (hea : IsAnnularBand (𝓡 2) ea) (heb : IsAnnularBand (𝓡 2) eb) :
    ∃ x₀ x₁ : (S.disjointUnion (gradingSphere r k)).Punctured,
      x₀.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      x₁.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      ∀ {a : ℂ}, (∀ t : ℚ, a ≠ t) → ∀ {s : ℤ} {j : Fin l.genus → ℂ}
        {pts : Fin l.points → TangleEnd (UnrolledWeightModule r)}
        {circle : Fin l.genus → UnrolledWeightModule r}
        {B : Boxes (networkColouring l a s j pts circle) (CouponColour (UnrolledWeightModule r))}
        (_ : M.HandleSplit (graph (networkColouring l a s j pts circle) B))
        (phase : ℂ → ℂ) (weight : ℂ), weight ≠ 0 →
        (∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
          SpaceRibbonGraph.valueWithLoops (graph (networkColouring l a s j pts circle) B)
            M.knot.toFramedLink (fun _ => UnrolledWeightModule.kirbyColour r α) =
              phase α * weight) →
        ∃ N : TwistModel (S.disjointUnion (gradingSphere r k)) (Sum.inl ∘ ea) (Sum.inl ∘ eb)
          x₀ x₁ (twistScalar r a s (!τ)) (twistScalar r a s τ) phase,
          ∀ (i : Fin S.numPoints) (e : TangleEnd (UnrolledWeightModule r)) (ev : ℂ),
            SpaceRibbonGraph.HasEigenPoint (graph (networkColouring l a s j pts circle) B)
              (crossPlace l (M.index i)) e ev →
            ∃ q, N.glue (toSphereThree q) = N.param (Sum.inl (S.point i).proj) ∧
              N.graph.HasEigenPoint q e ev := by
  have hw := M.onTopSheet.width_pos
  have hs : (√2 : ℝ) / 4 ∈ Ioo (1 / 4 : ℝ) (2 / 4) := by
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  set u : E2 := !₂[1 - √2 / 4, 0] with hu
  set v : E2 := !₂[1 + √2 / 4, 0] with hv
  have hun : ‖u‖ = 1 - √2 / 4 := by
    rw [hu, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq (show 0 ≤ 1 - √2 / 4 by linarith [hs.2])]
  have hvn : ‖v‖ = 1 + √2 / 4 := by
    rw [hv, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq (show 0 ≤ 1 + √2 / 4 by linarith [hs.1])]
  obtain ⟨w, -, hwv⟩ :=
    SphereHandle.exists_levelParam_inl (d := M.disc) (x := v)
      (M.toModel.symm.injective.comp (injective_boxDisc M.onTopSheet)) (by
        rw [hvn]; linarith [hs.1])
  have hx₀ : (Sum.inr (SpherePlane.point u) : S.surface.carrier ⊕ UnitSphere 2) ∉
      (S.disjointUnion (gradingSphere r k)).points := fun h => by
    obtain ⟨i, hi⟩ : SpherePlane.point u ∈ (gradingSphere r k).points :=
      (S.mem_range_sumPoint (gradingSphere r k)).1 h
    have h' : gradingCoordinate ((gradingSlots k).get i) = u := by
      have := congrArg (fun q : UnitSphere 2 => SpherePlane.projection
        (q : EuclideanSpace ℝ (Fin 3))) hi
      simp only [gradingSphere, DecoratedSurface.gradingPoint, SpherePlane.point] at this
      exact (SpherePlane.projection_embedding _).symm.trans
        (this.trans (SpherePlane.projection_embedding _))
    have h0 := congrArg (fun q : E2 => q 0) h'
    generalize (gradingSlots k).get i = m at h0
    fin_cases m <;> simp [gradingCoordinate, hu] at h0 <;> linarith [hs.1, hs.2]
  have hx₁ : (Sum.inl (M.disc w) : S.surface.carrier ⊕ UnitSphere 2) ∉
      (S.disjointUnion (gradingSphere r k)).points := fun h =>
    M.disc_notMem_points w ((S.mem_range_sumPoint (gradingSphere r k)).1 h)
  refine ⟨⟨_, hx₀⟩, ⟨_, hx₁⟩, fun ⟨_, _, e⟩ => Sum.inl_ne_inr e, ?_, ?_⟩
  · rintro ⟨y, hy, e⟩
    obtain rfl : y = M.disc w := Sum.inl_injective e
    rcases hy with ⟨q, ⟨-, hq⟩, hqe⟩ | ⟨q, ⟨-, hq⟩, hqe⟩
    · exact M.notMem_range_disc ((hbands q.1 q.2 hq).1 ▸ one_le_incl_discBand l.pair_lt _ _)
        ⟨w, hqe.symm⟩
    · exact M.notMem_range_disc ((hbands q.1 q.2 hq).2 ▸ one_le_incl_discBand l.pair_lt _ _)
        ⟨w, hqe.symm⟩
  intro a ha s j pts circle B X phase weight hweight hvalue
  have haxis : ∀ σ : Bool, SpaceRibbonGraph.IsTwistAxis
      (graph (networkColouring l a s j pts circle) B) (discChart l.genus l.pair σ)
      (twistScalar r a s σ) := fun σ => by
    cases σ
    · exact isTwistAxis_right B ha
    · exact isTwistAxis_left B ha
  refine ⟨{
    triple := X.triple
    connectedSpace := X.connectedSpace
    level := X.height
    param := _
    isSplit := X.isSplit
    link := M.knot
    numComponents_eq := rfl
    tube := boxTube (boxMap (boxMid l k) (boxStep l k))
    glue := X.glue
    core := X.core
    graph := graph (networkColouring l a s j pts circle) B
    hasTubeFramings := SphereHandle.hasTubeFramings_boxKnot _ _
    isSurgeryGluing := X.isSurgeryGluing
    isReadBy := X.isReadBy
    chartA := discChart l.genus l.pair (!τ)
    chartB := discChart l.genus l.pair τ
    radiusA := 1 / 2
    radiusB := 1 / 2
    isTwistAxisA := haxis _
    isTwistAxisB := haxis _
    disjointA := disjoint_knot_discChart _
    disjointB := disjoint_knot_discChart _
    isTwistDiscA := X.isTwistDisc hea fun x t ht => (hbands x t ht).1
    isTwistDiscB := X.isTwistDisc heb fun x t ht => (hbands x t ht).2
    exists_meridian := fun i => ?_
    weight := weight
    weight_ne_zero := hweight
    valueWithLoops_eq := hvalue }, fun i e ev h => ⟨crossPlace l (M.index i), ?_, h⟩⟩
  swap
  · refine Eq.symm ((M.levelParam_of_notMem _ _ fun ⟨w, hw'⟩ =>
      M.disc_notMem_points w ⟨i, hw'.symm⟩).trans (congrArg X.glue ?_))
    exact (congrArg (param l.genus) (M.apply_point i).1).trans (param_crossPoint l _)
  obtain ⟨γ, hγ, hup, hlow, hoff, he₀, he₁⟩ :=
    exists_boxMeridian (networkColouring l a s j pts circle) B (l := l) hw M.onTopSheet.left_le
      M.onTopSheet.le_right (fun i _ => exists_int_boxMid M.points_eq i) i
  have hK : ∀ z, (γ z : Space) ∉ M.knot.toLink.image := fun z h => (γ z).2 (.inl h)
  have hg : ∀ z, X.glue (toSphereThree (γ z)) ∉ X.triple.graph.image := fun z h => by
    obtain ⟨y, hy, e⟩ := (EmbeddedRibbonGraph.IsCarriedBy.image_eq X.isReadBy.carried).symm.subset h
    exact (γ z).2 (.inr (X.isSurgeryGluing.injOn_comp_toSphereThree
      (fun h' => disjoint_left.1 X.isReadBy.disjoint h' hy) (hK z) e ▸ hy))
  refine ⟨γ, ⟨fun z => ⟨_, hg z⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
      (X.isSurgeryGluing.isLocalDiffeomorphAt_comp_toSphereThree
        (hK z)).contMDiffAt.continuousAt.comp
          (f := fun z => (γ z : Space)) (by fun_prop)) _⟩, hγ, fun _ => rfl,
    fun z hz => (X.height_iff (hK z)).2.2 (hup z hz), fun z hz =>
      ⟨(X.height_iff (hK z)).1.2 (hlow z hz), ?_⟩,
    ?_, ?_⟩
  · rintro (⟨p, -, e⟩ | ⟨p, -, e⟩) <;>
      exact hoff z l.genus l.pair _ ⟨p, X.isSurgeryGluing.injOn_comp_toSphereThree
        (fun h => disjoint_left.1 (disjoint_knot_discChart (M := M) _) h ⟨p, rfl⟩) (hK z) e⟩
  · show X.glue (toSphereThree (γ 1)) = _
    rw [he₀, SphereHandle.levelParam_inr_point _ _ _ _ _ (by rw [hun]; linarith [hs.1])]
    simp [SphereHandle.slice_apply, hu]
  · show X.glue (toSphereThree (γ (Circle.exp π))) = _
    rw [he₁, hwv _ _ (toSphereThree ∘ boxMap (boxMid l k) (boxStep l k))
      (param l.genus ∘ M.toModel) M.param_disc]
    simp [SphereHandle.slice_apply, hv]

end ModelPlacement

variable {S : DecoratedSurface r}

/-- **The handle sites, with eigen-coupons.** As `exists_handleSites`; the lower coupons are
eigenvectors of the twist at the points. -/
theorem exists_eigenHandleSites (hr : 3 ≤ r) {g : ℕ} (hg : 3 ≤ g)
    (hS : IsSurfaceOfType g 0 S.surface.carrier)
    (hcolour : ∀ i, ¬ CategoryTheory.Limits.IsZero (S.colour i)) (hω : S.IsIrrational)
    {ea eb : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation S.points 1 ea eb)
    (hea : Disjoint (range ea) (range S.basePoint))
    (heb : Disjoint (range eb) (range S.basePoint)) :
    ∃ (k : ℤ) (phase : ℂ → ℂ) (l : Layout) (M : ModelPlacement S l k) (τ : Bool)
      (ev : Fin S.numPoints → ℂ), (∀ i, ev i ≠ 0) ∧
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → phase α ≠ 0) ∧
      (∀ x, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        M.toModel (ea (x, t)) = discBand l.genus l.pair (!τ) (x, t) ∧
          M.toModel (eb (x, t)) = discBand l.genus l.pair τ (x, t)) ∧
      ∃ a : ℂ, (∀ t : ℚ, a ≠ t) ∧ ∀ s : ℤ, |s| ≤ 1 →
        ∃ (j : Fin l.genus → ℂ) (c : Fin l.genus → UnrolledWeightModule r)
          (B : Boxes (networkColouring l a s j M.ends c) (CouponColour (UnrolledWeightModule r)))
          (θ : singularHomology 1
              ↥(SpaceRibbonGraph.inSphere (graph (networkColouring l a s j M.ends c) B)).imageᶜ →+
            ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (weight : ℂ),
          IsHandleSite S k (graph (networkColouring l a s j M.ends c) B) θ (level l.genus)
              (param l.genus ∘ M.toModel) (boxMap (boxMid l k) (boxStep l k)) M.disc ∧
            weight ≠ 0 ∧
            (∀ i : Fin S.numPoints, SpaceRibbonGraph.HasEigenPoint
              (graph (networkColouring l a s j M.ends c) B) (crossPlace l (M.index i))
              (S.colour i, !S.sign i) (ev i)) ∧
            ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
              SpaceRibbonGraph.valueWithLoops (graph (networkColouring l a s j M.ends c) B)
                M.knot.toFramedLink (fun _ => kirbyColour r α) = phase α * weight := by
  have : ConnectedSpace S.surface.carrier := hS.connectedSpace
  obtain ⟨k, phase, ev, hev, hphase, hweight⟩ := exists_eigenModelWeight hr
    (DecoratedSurface.not_isZero_of_mem_pointEnds hcolour)
    (DecoratedSurface.weightDegree_pointEnds (S := S))
  obtain ⟨p, hp, τ, W, φ, hgen, -, -, hφ, hbands, hpts, hbase⟩ :=
    exists_layout_transfer hS (by omega) (Nat.le_add_right S.numPoints (gradingSlots k).length)
      hab hea heb
  let l : Layout := ⟨g, p, S.numPoints + (gradingSlots k).length, hp⟩
  let M : ModelPlacement S l k :=
    { toModel := φ
      isOrientationPreserving := hφ
      points_eq := rfl
      apply_point := hpts
      apply_basePoint := hbase }
  have hlen : S.pointEnds.length = S.numPoints := by simp [DecoratedSurface.pointEnds]
  refine ⟨k, phase, l, M, τ, fun i => ev (i.cast hlen.symm), fun i => hev _, hphase, hbands, ?_⟩
  obtain ⟨φ₁, h₁, h₂, h₃, h₄⟩ := M.exists_classHom
  obtain ⟨a, j, β, ha, hj, hβ, hda, hdj, hdβ⟩ := M.exists_degreeParameters hω h₃
  refine ⟨a, ha, fun s hs => ?_⟩
  have hp0 : 0 < p ∧ p + 1 < g := by cases τ <;> simp at hgen <;> omega
  obtain ⟨B, he, hB⟩ := hweight hp0.1 hp0.2 ha hj s hs M.ends M.ofFn_ends
  obtain ⟨c, hc, weight, hw0, hvalue⟩ := hB β hβ
  obtain ⟨θ, hθ, hres⟩ := M.exists_site hda hdj hdβ h₁ h₂ hc (B c)
  obtain ⟨houter, hinner⟩ := h₄ (B c) hres
  refine ⟨j, c, B c, θ, weight, M.isHandleSite (B c) M.ends_index M.ends_slotIndex hθ houter hinner,
    hw0, fun i => M.ends_index i ▸ hasEigenPoint_graph _ (B c) (M.index i) (he c (i.cast hlen.symm)),
    hvalue M.knot.toFramedLink rfl (M.knot.toFramedLink_image_eq.symm ▸
      M.disjoint_knot_graph (B c))
      fun u i => ?_⟩
  exact exists_isDrawing_boxKnot (B c) M.onTopSheet.width_pos M.ofFn_ends
    (fun j hj => M.pointTrack_le (hlen ▸ hj))
    (fun j hj => M.abs_pointTrack_sub_le (hlen ▸ hj) j.2)
    M.onTopSheet.left_le M.onTopSheet.le_right _ u i

/-- **Two twist models with eigen-coupons.** As `exists_twistModels`; in both models the arc
through each point ends on a coupon that is an eigenvector of the twist there, with one eigenvalue
for both. -/
theorem exists_eigenTwistModels (hr : 3 ≤ r) {g : ℕ} (hg : 3 ≤ g)
    (hS : IsSurfaceOfType g 0 S.surface.carrier)
    (hcolour : ∀ i, ¬ CategoryTheory.Limits.IsZero (S.colour i)) (hω : S.IsIrrational)
    {ea eb : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation S.points 1 ea eb)
    (hea : Disjoint (range ea) (range S.basePoint))
    (heb : Disjoint (range eb) (range S.basePoint)) :
    ∃ (k : ℤ) (x₀ x₁ : (S.disjointUnion (gradingSphere r k)).Punctured)
      (θ₁ θ₂ θ₁' θ₂' : ℂ) (phase : ℂ → ℂ) (ev : Fin S.numPoints → ℂ),
      x₀.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      x₁.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      (∀ n : ℕ, n ≠ 0 → (θ₁ / θ₂ / (θ₁' / θ₂')) ^ n ≠ 1) ∧
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → phase α ≠ 0) ∧ (∀ i, ev i ≠ 0) ∧
      (∃ N : TwistModel (S.disjointUnion (gradingSphere r k)) (Sum.inl ∘ ea) (Sum.inl ∘ eb)
        x₀ x₁ θ₁ θ₂ phase, ∀ i, ∃ q, N.glue (toSphereThree q) = N.param (Sum.inl (S.point i).proj) ∧
          N.graph.HasEigenPoint q (S.colour i, !S.sign i) (ev i)) ∧
      ∃ N : TwistModel (S.disjointUnion (gradingSphere r k)) (Sum.inl ∘ ea) (Sum.inl ∘ eb)
        x₀ x₁ θ₁' θ₂' phase, ∀ i, ∃ q, N.glue (toSphereThree q) = N.param (Sum.inl (S.point i).proj) ∧
          N.graph.HasEigenPoint q (S.colour i, !S.sign i) (ev i) := by
  obtain ⟨k, phase, l, M, τ, ev, hev, hphase, hbands, a, ha, hs⟩ :=
    exists_eigenHandleSites hr hg hS hcolour hω hab hea heb
  obtain ⟨x₀, x₁, hx₀, hx₁, hmodel⟩ :=
    M.exists_eigenCrossingPoints hbands hab.isBand_left hab.isBand_right
  have hex : ∀ s : ℤ, |s| ≤ 1 → ∃ N : TwistModel (S.disjointUnion (gradingSphere r k))
      (Sum.inl ∘ ea) (Sum.inl ∘ eb) x₀ x₁ (twistScalar r a s (!τ)) (twistScalar r a s τ) phase,
      ∀ i, ∃ q, N.glue (toSphereThree q) = N.param (Sum.inl (S.point i).proj) ∧
        N.graph.HasEigenPoint q (S.colour i, !S.sign i) (ev i) :=
    fun s h => by
    obtain ⟨j, c, B, θ, weight, hsite, hw, heig, hvalue⟩ := hs s h
    obtain ⟨X⟩ := M.nonempty_handleSplit hsite
    obtain ⟨N, hN⟩ := hmodel ha X phase weight hw hvalue
    exact ⟨N, fun i => hN i _ _ (heig i)⟩
  exact ⟨k, x₀, x₁, _, _, _, _, phase, ev, hx₀, hx₁, fun n hn => twistScalar_ratio_pow_ne_one ha τ hn,
    hphase, hev, hex 0 (by norm_num), hex 1 (by norm_num)⟩

end JohnsonModel

end Canon
