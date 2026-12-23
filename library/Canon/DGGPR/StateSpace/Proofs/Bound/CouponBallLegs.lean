import Canon.DGGPR.StateSpace.Proofs.Bound.CouponGraph
import Canon.DGGPR.Proofs.Spanning.Neck.CouponBall
import Canon.Lemmas.StandardForms.SkeinBaseChange.LegColours
import Canon.Lemmas.Manifold.SeamDiffeomorph

/-!
# The coupon of a capped filling in a model of its component

A filling of the sphere with a row is closed by the ball with one coupon.  In a drawing of the
component of that coupon in a closed manifold the coupon has the row at its bottom and nothing at
its top, and a colour that meets no coupon of the filling meets no other coupon of the drawing.

## Main definitions

* `FieldTheoryResults.DGGPR.AvoidsAtCoupons`: no ribbon of a colour from a set ends at a coupon.
* `FieldTheoryResults.DGGPR.rowIso`: the object of a row as the object of a line of ends.

## Main results

* `FieldTheoryResults.DGGPR.exists_coupon_of_capBall`: the coupon of the ball in a drawing.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set RibbonGraphB BordismB
open _root_.DGGPR _root_.DGGPR.Spanning DefectTQFT.RT
open StandardForms.SkeinBaseChange LatticeConjectures.Skein

noncomputable section

namespace FieldTheoryResults.DGGPR

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- No ribbon with a colour of `𝒢` has a point on a coupon. -/
def AvoidsAtCoupons {S S' : DecoratedSurface C} (𝒢 : Set C) (W : DecoratedCobordism S S') :
    Prop :=
  ∀ z ∈ W.graph.figure.1, ∀ w ∈ W.graph.figure.2, z.1 ∈ range w.1 → z.2.2.2 ∉ 𝒢

theorem lineObj_eq_rowObj (row : List (C × Bool)) :
    rowObj row = RibbonSkein.OtherBridge.lineObj row := by
  refine congrArg RibbonGraphB.tensorList (List.map_congr_left fun a _ => ?_)
  obtain ⟨c, _ | _⟩ := a <;> rfl

/-- The object of a row as the object of a line of ends. -/
def rowIso (row : List (C × Bool)) :
    rowObj row ≅ Lyubashenko.Contraction.lineObj (row : List (Canon.TangleEnd C)) :=
  eqToIso (lineObj_eq_rowObj row) ≪≫ RibbonSkein.OtherBridge.lineObjIso row

/-- A colour at an end of a coupon is that of a point of the figure on the coupon. -/
theorem exists_point_of_mem_ends {A B : Boundary C} (D : Diagram A B)
    {c : Fin D.graph.coupons} {top : Bool} {a : Canon.TangleEnd C} (ha : a ∈ D.ends c top) :
    ∃ w ∈ D.figure.1, w.2.2.2 = a.1 ∧ ∃ q : unitSquare, w.1 = D.plaque c q := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨xs, -, hxs, hl⟩ := D.legs_attached c top
  obtain ⟨x, hx, hbx⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hl.flip hb
  exact ⟨(D.strand b.1 (level b.2), _, _, D.colouring.ribbon b.1),
    ⟨b.1, level b.2, Diagram.level_mem _, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl,
    ⟨(x, level top), Diagram.mem_unitSquare_level (hxs x hx) top⟩, hbx.1⟩

theorem map_signedLeg_legDrawing (row : List (C × Bool)) (hrow : row ≠ [])
    (y : rowObj row ⟶ 𝟙_ C) :
    ((legDrawing row hrow false y).shape.graph.legs (0 : Fin 1) false).map
        (signedLeg (legDrawing row hrow false y).shape false) = row ∧
      ((legDrawing row hrow false y).shape.graph.legs (0 : Fin 1) true).map
        (signedLeg (legDrawing row hrow false y).shape true) = [] := by
  refine ⟨?_, rfl⟩
  show (List.ofFn fun j : Fin row.length => (j, true)).map _ = row
  refine (List.map_ofFn ..).trans (Eq.trans ?_ (List.ofFn_get row))
  refine congrArg List.ofFn (funext fun j => ?_)
  refine Prod.ext rfl ?_
  show (legGraph row false).upward (j, true) true = (row.get j).2
  cases h : (row.get j).2 <;> simpa [upward] using h

/-- The part of the closed slab under the cone that misses the apex. -/
def halfOpenSlab : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ico (0 : ℝ) 1}

theorem injOn_ballChart_halfOpenSlab (M : CGP.UnitBall.Model) :
    InjOn (ballChart M false) halfOpenSlab := by
  have hσι : ∀ x, M.σ (M.ι x) = x := by
    cases M
    assumption
  have hισ : ∀ {p : ℝ × ℝ × ℝ}, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 → M.ι (M.σ p) = p := by
    intro p hp
    obtain ⟨-, -, hrange, -⟩ := M.isSpaceModel
    have hp' : p ∈ range M.ι := by
      rw [hrange]
      exact hp
    obtain ⟨x, rfl⟩ := hp'
    exact congrArg M.ι (hσι x)
  intro p hp q hq h
  have hle : ∀ r ∈ halfOpenSlab, (ballCone false r).1 ^ 2 + (ballCone false r).2.1 ^ 2 +
      (ballCone false r).2.2 ^ 2 ≤ 1 := fun r hr => by
    rw [sqSum_ballCone, show coneTime false r.2.2 = 1 - r.2.2 from rfl]
    nlinarith [hr.1, hr.2]
  have h' : ballCone false p = ballCone false q :=
    (hισ (hle p hp)).symm.trans ((congrArg M.ι h).trans (hισ (hle q hq)))
  have ht : 0 < 1 - p.2.2 := sub_pos.2 hp.2
  have hn := sqSum_ballCone false p
  rw [h', sqSum_ballCone, show coneTime false p.2.2 = 1 - p.2.2 from rfl,
    show coneTime false q.2.2 = 1 - q.2.2 from rfl] at hn
  have e : 1 - q.2.2 = 1 - p.2.2 := (pow_left_inj₀ (sub_pos.2 hq.2).le ht.le two_ne_zero).1 hn
  rw [ballCone_eq, ballCone_eq, show coneTime false p.2.2 = 1 - p.2.2 from rfl,
    show coneTime false q.2.2 = 1 - q.2.2 from rfl, e] at h'
  have hpl := planeOfSquare_injective (injective_planePoint (injective_spacePoint
    (smul_right_injective _ ht.ne' h')))
  simp only [Prod.mk.injEq] at hpl
  exact Prod.ext hpl.1 (Prod.ext hpl.2 (by linarith))

theorem shapePoints_legDrawing_subset (row : List (C × Bool)) (hrow : row ≠ [])
    (y : rowObj row ⟶ 𝟙_ C) :
    shapePoints (legDrawing row hrow false y).shape ⊆ halfOpenSlab := by
  rintro p (hp | hp)
  · obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hp
    show legHeight false s ∈ Ico (0 : ℝ) 1
    simp only [legHeight, Bool.false_eq_true, if_false]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨h1, h2⟩ := (couponSquare_mem_openCube row.length false hq).2
    exact ⟨h1.le, h2⟩

/-- A coloured point pushed along a composite. -/
theorem push_comp {X N : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {g : ℝ × ℝ × ℝ → X} {F : X → N} {κ : Type u}
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × κ)
    (hF : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) F (g w.1))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g w.1) :
    (⟨F (pushPoint g w).1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) F (pushPoint g w).1 (pushPoint g w).2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) F (pushPoint g w).1 (pushPoint g w).2.2.1, w.2.2.2⟩ :
      Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × κ) =
    ⟨(F ∘ g) w.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (F ∘ g) w.1 w.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (F ∘ g) w.1 w.2.2.1, w.2.2.2⟩ := by
  rw [mfderiv_comp w.1 hF hg]
  rfl

/-- **The coupon of the ball in a drawing of its component.** -/
theorem exists_coupon_of_capBall (M : CGP.UnitBall.Model) {row : List (C × Bool)}
    (hrow : row ≠ []) (y : rowObj row ⟶ 𝟙_ C)
    {Wm : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (rowSphere row)}
    {𝒢 : Set C} (hW : AvoidsAtCoupons 𝒢 Wm)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j₁ : Wm.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (capBall M row hrow y).toBordismB.carrier → X.toBordismB.carrier}
    (hg : BordismB.IsGluing Wm.toBordismB (capBall M row hrow y).toBordismB X.toBordismB j₁ j₂)
    (h1 : {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ Wm.toBordismB.outEnd)} =
      (Wm.graph.figure.map j₁).1 ∪ ((capBall M row hrow y).graph.figure.map j₂).1)
    (h2 : X.graph.figure.2 =
      (Wm.graph.figure.map j₁).2 ∪ ((capBall M row hrow y).graph.figure.map j₂).2)
    {U : TopologicalSpace.Opens X.toBordismB.carrier} (hj₂ : range j₂ ⊆ U)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N}
    {F : X.toBordismB.carrier → N} (hFi : InjOn F U)
    (hFd : ∀ x ∈ U, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 3) F x)
    (Q : InManifold.Drawing C o)
    (hQs : Q.graph.strands = (fun z => ⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) F z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) F z.1 z.2.2.1, z.2.2.2⟩) '' (X.graph.figure.part U).1)
    (hQc : Q.graph.coupons = (fun w => (F ∘ w.1, w.2)) '' (X.graph.figure.part U).2) :
    ∃ c : Fin Q.diagram.graph.coupons,
      Q.chart '' range (unitSquare.domRestrict (Q.diagram.plaque c)) =
        F '' (j₂ '' couponImage (capBall M row hrow y).graph (0 : Fin 1)) ∧
      Arrow.mk (Q.diagram.colouring.coupon c) =
        Arrow.mk ((legColouring row false y).coupon (0 : Fin 1)) ∧
      Q.diagram.ends c false = row ∧ Q.diagram.ends c true = [] ∧
      ∀ c' ≠ c, ∀ top, ∀ a ∈ Q.diagram.ends c' top, a.1 ∉ 𝒢 := by
  let B := capBall M row hrow y
  let L := legDrawing row hrow false y
  have hne : coneSlab.Nonempty := ⟨(0, 0, 1 / 2), by norm_num [coneSlab]⟩
  let g : ℝ × ℝ × ℝ → X.toBordismB.carrier := j₂ ∘ ballChart M false
  let ψ : ℝ × ℝ × ℝ → N := F ∘ g
  have hgU : ∀ p, g p ∈ (U : Set X.toBordismB.carrier) := fun p => hj₂ (mem_range_self _)
  have hin : ∀ {p}, p ∈ coneSlab → ∀ y', ballChart M false p ≠ B.toBordismB.inEnd y' :=
    fun {p} hp y' => CobordismGraph.chart_ne_inEnd B.graph hne hp y'
  have hgd : ∀ {p}, p ∈ coneSlab →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (ballChart M false p) := fun {p} hp => by
    refine (hg.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)
    rintro ⟨a, ha, he⟩
    exact hin hp a.2 (by rw [← he, Manifold.eq_halfLineMk_zero_prod ha]; rfl)
  have hchart : ∀ {p}, p ∈ coneSlab →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ballChart M false) p := fun {p} hp =>
    CobordismGraph.mdifferentiableAt_chart B.graph hne hp
  have hgd' : ∀ {p}, p ∈ coneSlab → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) g p :=
    fun {p} hp => (hgd hp).comp p (hchart hp)
  have hψd : ∀ {p}, p ∈ coneSlab → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ p :=
    fun {p} hp => (hFd _ (hgU p)).comp p (hgd' hp)
  have hseam : ∀ {p}, p ∈ coneSlab → ∀ w, j₁ w ≠ g p := fun {p} hp w e => by
    obtain ⟨y', -, hy'⟩ := (hg.eq_iff _ _).1 e
    exact hin hp y' hy'
  have hψi : InjOn ψ halfOpenSlab := fun p hp q hq e =>
    injOn_ballChart_halfOpenSlab M hp hq (hg.injective_right (hFi (hgU p) (hgU q) e))
  have hplaque : ∀ q ∈ unitSquare, couponSquare row.length false q ∈ coneSlab := fun q hq =>
    (couponSquare_mem_openCube row.length false hq).2
  -- the coupon
  obtain ⟨z₀, hz₀, hz₀a, hz₀r⟩ := exists_mem_figure_snd B.graph (0 : Fin 1)
  have hwB : ((ballChart M false ∘ unitSquare.domRestrict (couponSquare row.length false),
      Arrow.mk ((legColouring row false y).coupon (0 : Fin 1))) :
        (unitSquare → _) × Arrow C) ∈ B.graph.figure.2 :=
    (CobordismGraph.mem_figure_snd_iff _ _).2
      ⟨hne, _, ⟨(0 : Fin 1), rfl⟩, rfl, IsSameCoupon.refl _⟩
  have hwQ : ((ψ ∘ unitSquare.domRestrict (couponSquare row.length false),
      Arrow.mk ((legColouring row false y).coupon (0 : Fin 1))) :
        (unitSquare → N) × Arrow C) ∈ Q.graph.coupons := by
    rw [hQc]
    exact ⟨(g ∘ unitSquare.domRestrict (couponSquare row.length false), _),
      ⟨h2.superset (Or.inr ⟨_, hwB, rfl⟩), fun q => hgU _⟩, rfl⟩
  obtain ⟨_, ⟨c, rfl⟩, harr, hsame⟩ := hwQ
  have hrange : Q.chart '' range (unitSquare.domRestrict (Q.diagram.plaque c)) =
      F '' (j₂ '' couponImage B.graph (0 : Fin 1)) := by
    rw [← range_comp, ← hsame.range_eq]
    show _ = F '' (j₂ '' (ballChart M false ''
      range (unitSquare.domRestrict (couponSquare row.length false))))
    rw [range_comp, image_image]
    exact (image_image (fun x => F (j₂ x)) (ballChart M false) _).symm
  have hQmem : ∀ q, q ∈ unitSquare → Q.diagram.plaque c q ∈ Q.nhd := fun q hq =>
    Q.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
  have hψ'inj : InjOn Q.chart (shapePoints Q.diagram.shape) :=
    Q.injOn_chart.mono Q.support_subset_nhd
  have hlegs := fun top => map_signedLeg_eq_of_image_on (I := 𝓡 3) (ψ := ψ) (ψ' := Q.chart)
    (hasLegs_shape L) (hasLegs_shape Q.diagram) (c := (0 : Fin 1)) (c' := c) hsame.symm
    (A := shapePoints L.shape)
    (fun q hq => plaque_mem_shapePoints (S := L.shape) (0 : Fin 1) hq)
    (fun _ b _ _ hs => strand_mem_shapePoints (S := L.shape) b.1 hs)
    (hψi.mono (shapePoints_legDrawing_subset row hrow y)) hψ'inj
    (Q.contMDiffOn_chart.continuousOn.mono Q.support_subset_nhd)
    (fun q hq => hψd (hplaque q hq))
    (fun q hq => ⟨(Q.contMDiffOn_chart.contMDiffAt (Q.isOpen_nhd.mem_nhds
      (hQmem q hq))).mdifferentiableAt (by simp), Q.isEmbeddingOn.immersed _ (hQmem q hq)⟩)
    (U := ψ '' coneSlab)
    (fun q hq => eventually_nhdsWithin_of_eventually_nhds
      (Filter.mem_of_superset (isOpen_coneSlab.mem_nhds (hplaque q hq))
        fun p hp => mem_image_of_mem ψ hp))
    (fun z hz hzU => ?_) (fun z hz hzr => ?_) top
  rotate_left
  · obtain ⟨w, ⟨hw, hwA⟩, rfl⟩ := hz
    obtain ⟨p, hp, hpw⟩ := hzU
    have hwS : w.1 ∈ coneSlab :=
      hψi ⟨hp.1.le, hp.2⟩ (shapePoints_legDrawing_subset row hrow y hwA) hpw ▸ hp
    have hcube : w.1 ∈ openCube := by
      obtain ⟨j, s, hs, a, -, b, -, γ, rfl⟩ := hw
      refine L.strand_mem_openCube j s hs fun e he h0 => ?_
      have hef : e = false := (isFree_legGraph_iff _).1 he
      subst hef
      have h3 : (legStrand row false j s).2.2 ∈ Ioo (0 : ℝ) 1 := hwS
      rw [h0] at h3
      simp [legStrand, legHeight, level] at h3
    have hz₀ : pushPoint (ballChart M false) w ∈ B.graph.figure.1 :=
      (CobordismGraph.mem_figure_fst_iff _ _).2 ⟨hne, w, hw, hcube, rfl⟩
    have hz₁ : pushPoint g w ∈ (X.graph.figure.part U).1 := by
      refine ⟨(h1.superset (Or.inr ?_)).1, hgU _⟩
      exact ⟨_, hz₀, map_pushPoint w (hgd hwS) (hchart hwS)⟩
    refine hQs.superset ⟨_, hz₁, ?_⟩
    exact push_comp w (hFd _ (hgU _)) (hgd' hwS)
  · obtain ⟨z₁, ⟨hz₁, hz₁U⟩, rfl⟩ := hQs.subset hz
    obtain ⟨q, hq⟩ := (hsame.range_eq).symm.subset hzr
    have hz₁g : z₁.1 = g (couponSquare row.length false q.1) := (hFi (hgU _) hz₁U hq).symm
    have hS := hplaque q.1 q.2
    have hnot : z₁.1 ∉ range (j₁ ∘ Wm.toBordismB.outEnd) := by
      rintro ⟨y', e⟩
      exact hseam hS _ (e.trans hz₁g)
    rcases h1.subset (show z₁ ∈ {z ∈ X.graph.figure.1 |
      z.1 ∉ range (j₁ ∘ Wm.toBordismB.outEnd)} from ⟨hz₁, hnot⟩) with h | ⟨z₀, hz₀, rfl⟩
    · obtain ⟨z₀, -, rfl⟩ := h
      exact absurd hz₁g (hseam hS _)
    obtain ⟨_, w, hw, hcube, rfl⟩ := (CobordismGraph.mem_figure_fst_iff _ _).1 hz₀
    have hwS : w.1 ∈ coneSlab := hcube.2
    refine ⟨w, ⟨hw, ?_⟩, ?_⟩
    · obtain ⟨j, s, hs, a, -, b, -, γ, rfl⟩ := hw
      exact strand_mem_shapePoints (S := L.shape) j hs
    · refine (Eq.trans ?_ (push_comp w (hFd _ (hgU _)) (hgd' hwS))).symm
      exact (congrArg (fun z => (⟨F z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) F z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡 3) F z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C))
            (map_pushPoint w (hgd hwS) (hchart hwS)))
  obtain ⟨hfalse, htrue⟩ := map_signedLeg_legDrawing row hrow y
  refine ⟨c, hrange, harr.symm, (hlegs false).trans hfalse, (hlegs true).trans htrue,
    fun c' hne' top a ha h𝒢 => ?_⟩
  obtain ⟨w, hw, hwc, q, hwq⟩ := exists_point_of_mem_ends Q.diagram ha
  have hmemT : (⟨Q.chart w.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Q.chart w.1 w.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Q.chart w.1 w.2.2.1, w.2.2.2⟩ :
        Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ Q.graph.strands :=
    mem_image_of_mem _ hw
  obtain ⟨z₁, ⟨hz₁, hz₁U⟩, hz₁e⟩ := hQs.subset hmemT
  have hc' : ((Q.chart ∘ unitSquare.domRestrict (Q.diagram.plaque c'),
      Arrow.mk (Q.diagram.colouring.coupon c')) : (unitSquare → N) × Arrow C) ∈ Q.graph.coupons :=
    ⟨_, ⟨c', rfl⟩, rfl, IsSameCoupon.refl _⟩
  obtain ⟨w₁, ⟨hw₁, hw₁U⟩, hw₁e⟩ := hQc.subset hc'
  have hw₁e' : F ∘ w₁.1 = Q.chart ∘ unitSquare.domRestrict (Q.diagram.plaque c') :=
    congrArg Prod.fst hw₁e
  have hzq : z₁.1 = w₁.1 q := hFi hz₁U (hw₁U q)
    ((congrArg Sigma.fst hz₁e).trans ((congrArg Q.chart hwq).trans (congrFun hw₁e' q).symm))
  rcases h2.subset hw₁ with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩
  · obtain ⟨h, wd, ⟨cd, rfl⟩, -, hs₀⟩ := (CobordismGraph.mem_figure_snd_iff _ _).1 hw₀
    obtain ⟨q₀, hq₀⟩ := (show w₀.1 q ∈ _ from hs₀.range_eq ▸ mem_range_self q)
    have hout : ∀ y', w₀.1 q ≠ Wm.toBordismB.outEnd y' := fun y' => by
      rw [← hq₀]
      exact CobordismGraph.chart_ne_outEnd Wm.graph h (plaque_mem_nhd Wm.graph cd q₀) y'
    have hz₁j : z₁.1 = j₁ (w₀.1 q) := hzq
    have hnot : z₁.1 ∉ range (j₁ ∘ Wm.toBordismB.outEnd) := by
      rintro ⟨y', e⟩
      exact hout y' (hg.injective_left (e.trans hz₁j)).symm
    rcases h1.subset (show z₁ ∈ {z ∈ X.graph.figure.1 |
      z.1 ∉ range (j₁ ∘ Wm.toBordismB.outEnd)} from ⟨hz₁, hnot⟩) with h' | h'
    · obtain ⟨z₀, hz₀, rfl⟩ := h'
      refine hW z₀ hz₀ w₀ hw₀ ⟨q, (hg.injective_left hz₁j).symm⟩ ?_
      rwa [show z₀.2.2.2 = a.1 from (colour_eq_of_eq hz₁e).trans hwc]
    · obtain ⟨z₀, -, rfl⟩ := h'
      obtain ⟨y', hy', -⟩ := (hg.eq_iff _ _).1 hz₁j.symm
      exact hout y' hy'
  · obtain ⟨h, wd, ⟨cd, rfl⟩, -, hs₀⟩ := (CobordismGraph.mem_figure_snd_iff _ _).1 hw₀
    refine hne' (eq_of_range_plaque_eq Q.diagram ?_)
    refine (Q.injOn_chart.image_eq_image_iff ?_ ?_).1 ?_
    · rintro _ ⟨q', rfl⟩
      exact Q.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c', q'.1, q'.2, rfl⟩))
    · rintro _ ⟨q', rfl⟩
      exact hQmem q'.1 q'.2
    · rw [hrange, ← range_comp, ← hw₁e', range_comp, range_comp, hs₀.range_eq, range_comp]
      rfl

end FieldTheoryResults.DGGPR
