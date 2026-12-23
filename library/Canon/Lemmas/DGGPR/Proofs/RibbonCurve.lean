/-
The ribbons of a graph in a bordism as framed curves that are smooth up to the boundary.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Frames
import Canon.Lemmas.Analysis.EndClock
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# The ribbons of a graph in a bordism as smooth framed curves

A ribbon of a graph in a bordism is given by a drawing in the open cube and need not be smooth at
its free ends.  With another speed there it is a framed curve that is smooth up to the boundary and
runs evenly along the collar into its marked point.

## Main definitions

* `DGGPR.CobordismGraph.inside ρ`: the parameters of a ribbon that are not free ends.
* `DGGPR.CobordismGraph.framedRibbon h ρ`: a ribbon with its framing, inside the bordism.
* `DGGPR.CobordismGraph.IsEndSegment ρ e B`: the framed segment of a collar at a free end.
* `DGGPR.CobordismGraph.IsRibbonCurve h ρ θ A`: a framed curve along a ribbon.

## Main results

* `DGGPR.CobordismGraph.exists_isRibbonCurve`: the curve.
-/

open BordismB CategoryTheory Filter Function RibbonGraphB Set
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : CobordismGraph (S := S) (S' := S') W)

/-- The parameters at which a ribbon is inside the bordism: all of `[0, 1]` but the free ends. -/
def inside (ρ : Fin G.diagram.graph.ribbons) : Set ℝ :=
  {u | u ∈ Icc 0 1 ∧ G.diagram.strand ρ u ∈ openCube}

/-- A ribbon with its framing, inside the bordism. -/
def framedRibbon (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) (u : ℝ) :
    TangentBundle (𝓡∂ (2 + 1)) W.carrier :=
  tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
    ⟨G.diagram.strand ρ u, G.diagram.framing ρ u⟩

variable {G}

/-- The distance from an end of the unit interval. -/
theorem abs_sub_level {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : Bool) :
    |s - level e| = outward e * (level e - s) := by
  cases e
  · simp [level, outward, abs_of_nonneg hs.1]
  · rw [abs_of_nonpos (by simpa [level] using hs.2)]
    simp [level, outward]

/-- The point at a distance from an end of the unit interval. -/
theorem level_sub_outward_mul (e : Bool) (s : ℝ) :
    level e - outward e * (outward e * (level e - s)) = s := by
  cases e <;> simp [level, outward]

/-- Near a free end a ribbon runs along the segment of the collar over its marked point. -/
theorem exists_endClock_at (h : G.nhd.Nonempty) {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    {ρ : Fin G.diagram.graph.ribbons} {e top : Bool} (hfree : G.diagram.graph.IsFree (ρ, e))
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then G.top else G.bottom).pts)
    (hcol : G.diagram.colouring.ribbon ρ = a.2.2.1)
    (hdir : a.2.2.2 = G.diagram.graph.upward (ρ, e) top)
    (hend : IsVerticalEnd (G.diagram.strand ρ) (G.diagram.framing ρ) e top a.1 a.2.1)
    {p : MarkedPoint C F} (hP : IsProductEnd c G.nhd (G.chart h) top a p) :
    ∃ ε > 0, ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Ioo 0 ε) ∧ (∀ τ ∈ Ioo 0 ε, 0 < deriv κ τ) ∧
      (∀ τ ∈ Ioo 0 ε, 0 < κ τ) ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧ ∀ τ ∈ Ioo 0 ε,
        G.framedRibbon h ρ (level e - outward e * τ) = CGP.collarFlow c p.pt p.vec (κ τ) := by
  obtain ⟨ε₀, hε₀, hvert, -⟩ := G.diagram.exists_vertical_near hfree ha hcol hdir hend
  set u : ℝ → ℝ := fun τ => level e - outward e * τ with hu
  have hus : ContDiff ℝ ∞ u := by fun_prop
  have hto : Tendsto u (𝓝[>] 0) (𝓝[Icc 0 1] (level e)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [hu] using (hus.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with τ hτ
      cases e <;> simp only [hu, level, outward] <;> constructor <;> simp <;>
        linarith [hτ.1, hτ.2]
  obtain ⟨ε₁, hε₁, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hto.eventually hend.2.2)
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀.1 hε₁
  have hud : ∀ τ, HasDerivAt (fun τ => G.diagram.strand ρ (u τ))
      ((-outward e) • deriv (G.diagram.strand ρ) (u τ)) τ := by
    intro τ
    have h1 : HasDerivAt u (-outward e) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (outward e)).const_sub (level e)
    exact ((((G.diagram.strand_contDiff ρ).differentiable (by simp)) _).hasDerivAt).scomp τ h1
  have hI₀ : ∀ τ ∈ Ioo 0 ε, τ ∈ Ioo 0 ε₀ := fun τ hτ => ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  have hI₁ : ∀ τ ∈ Ioo 0 ε, τ ∈ Ioo 0 ε₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := hP
  obtain ⟨ε', hε', κ, hκ, hκd, hκpos, hκlim, hflow⟩ :=
    CGP.exists_clock_of_product hc hinj G.isOpen_nhd (G.contMDiffOn_chart h)
      (fun z hz => (G.bijective_mfderiv_chart h hz).1) p.vec_ne_zero hU haU hδ hk hk01 hklim hg hdg
      hq hε (γ := fun τ => G.diagram.strand ρ (u τ))
      ((G.diagram.strand_contDiff ρ).comp hus).contDiffOn
      (fun τ hτ => ⟨(hnear (hI₁ τ hτ)).1, (hnear (hI₁ τ hτ)).2.1⟩)
      (fun τ hτ => (hvert τ (hI₀ τ hτ)).1)
      (fun τ hτ h0 => by
        obtain ⟨-, a', -, -, -, -, -, l, hl, hpos⟩ := hvert τ (hI₀ τ hτ)
        rw [(hud τ).deriv] at h0
        have h1 := (smul_eq_zero.1 h0).resolve_left (by cases e <;> simp [outward])
        have h2 : l = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (hl.symm.trans h1)
        simp [h2] at hpos)
      (by
        have h0 : Diagram.depth top (G.diagram.strand ρ (u 0)) = 0 := by
          simp [hu, hend.1, Diagram.depth]
        have := (((Diagram.continuous_depth top).comp
          ((G.diagram.strand_contDiff ρ).continuous.comp hus.continuous)).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simp only [comp_apply, h0] at this
        exact this)
  refine ⟨ε', hε'.1, κ, hκ, hκd, hκpos, hκlim, fun τ hτ => ?_⟩
  obtain ⟨-, hpt, hvec⟩ := hflow τ hτ
  refine Bundle.TotalSpace.ext hpt (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (u τ))
    (G.diagram.framing ρ (u τ)) = _
  rw [(hnear (hI₁ τ ⟨hτ.1, hτ.2.trans_le hε'.2⟩)).2.2.trans hend.2.1]
  exact hvec

/-- `B` is the framed segment of the collar over the marked point into which the ribbon `ρ` runs
at its free end `e`. -/
def IsEndSegment (ρ : Fin G.diagram.graph.ribbons) (e : Bool)
    (B : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) : Prop :=
  (∃ p ∈ S.marks, p.colour = G.diagram.colouring.ribbon ρ ∧
    p.positive = G.diagram.graph.upward (ρ, e) false ∧
      B = CGP.collarFlow W.inCollar p.pt p.vec) ∨
  ∃ p ∈ S'.marks, p.colour = G.diagram.colouring.ribbon ρ ∧
    p.positive = G.diagram.graph.upward (ρ, e) true ∧
      B = CGP.collarFlow W.outCollar p.pt p.vec

variable {ρ ρ' : Fin G.diagram.graph.ribbons} {e e' : Bool}
  {B B' : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}

/-- Near a free end a ribbon runs along such a segment. -/
theorem exists_isEndSegment (h : G.nhd.Nonempty) (hfree : G.diagram.graph.IsFree (ρ, e)) :
    ∃ B, G.IsEndSegment ρ e B ∧ ∃ ε > 0, ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Ioo 0 ε) ∧
      (∀ τ ∈ Ioo 0 ε, 0 < deriv κ τ) ∧ (∀ τ ∈ Ioo 0 ε, 0 < κ τ) ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
        ∀ τ ∈ Ioo 0 ε, G.framedRibbon h ρ (level e - outward e * τ) = B (κ τ) := by
  obtain ⟨top, a, ha, hcol, hdir, hend⟩ := G.diagram.free_end _ hfree
  cases top
  · obtain ⟨p, hp, _, hP⟩ := G.bottom_end a ha
    exact ⟨_, Or.inl ⟨p, hp, hP.1.symm.trans hcol.symm, hP.2.1.symm.trans hdir, rfl⟩,
      exists_endClock_at h W.isLocalDiffeomorph_inCollar W.injective_inCollar hfree ha hcol hdir
        hend hP⟩
  · obtain ⟨p, hp, _, hP⟩ := G.top_end a ha
    exact ⟨_, Or.inr ⟨p, hp, hP.1.symm.trans hcol.symm, hP.2.1.symm.trans hdir, rfl⟩,
      exists_endClock_at h W.isLocalDiffeomorph_outCollar W.injective_outCollar hfree ha hcol hdir
        hend hP⟩

/-- The graph does not reach the ends of these segments inside the bordism. -/
theorem IsEndSegment.chart_ne (hB : G.IsEndSegment ρ e B) (h : G.nhd.Nonempty) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ G.nhd) : G.chart h z ≠ (B 0).proj := by
  rcases hB with ⟨p, -, -, -, rfl⟩ | ⟨p, -, -, -, rfl⟩
  · exact G.chart_ne_inEnd h hz p.pt
  · exact G.chart_ne_outEnd h hz p.pt

/-- Segments with one end have the same points. -/
theorem IsEndSegment.proj_eq (hB : G.IsEndSegment ρ e B) (hB' : G.IsEndSegment ρ' e' B')
    (h0 : (B 0).proj = (B' 0).proj) (u : ℝ) : (B u).proj = (B' u).proj := by
  rcases hB with ⟨p, -, -, -, rfl⟩ | ⟨p, -, -, -, rfl⟩ <;>
    rcases hB' with ⟨q, -, -, -, rfl⟩ | ⟨q, -, -, -, rfl⟩ <;>
    simp only [CGP.collarFlow_proj] at h0 ⊢
  · rw [show p.pt = q.pt from (Prod.ext_iff.1 (W.injective_inCollar h0)).2]
  · exact (Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h0.symm⟩).elim
  · exact (Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h0⟩).elim
  · rw [show p.pt = q.pt from (Prod.ext_iff.1 (W.injective_outCollar h0)).2]

/-- A framed curve that runs evenly along such a segment is smooth at its end, and framed. -/
theorem IsEndSegment.smooth (hB : G.IsEndSegment ρ e B) {k : ℝ} (hk : 0 < k)
    {A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
    (hA : ∀ᶠ s in 𝓝[Icc 0 1] (level e), A s = B (k * |s - level e|)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ A (Icc 0 1) (level e) ∧
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (A u).proj) (Icc 0 1)
          (level e) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (A (level e)).2] := by
  have habs : ∀ s ∈ Icc (0 : ℝ) 1,
      k * |s - level e| = -(k * outward e) * s + k * outward e * level e := by
    intro s hs
    rw [abs_sub_level hs]
    ring
  have hev : A =ᶠ[𝓝[Icc 0 1] (level e)] fun s =>
      B (-(k * outward e) * s + k * outward e * level e) := by
    filter_upwards [hA, self_mem_nhdsWithin] with s h1 h2
    rw [h1, habs s h2]
  have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hko : -(k * outward e) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero hk.ne' (by cases e <;> simp [outward]))
  rcases hB with ⟨p, -, -, -, rfl⟩ | ⟨p, -, -, -, rfl⟩
  · exact DefectTQFT.germ_of_collar W.isLocalDiffeomorph_inCollar p.vec_ne_zero hl
      (fun u hu => by rw [← habs u hu]; positivity) (by ring) hko hev
  · exact DefectTQFT.germ_of_collar W.isLocalDiffeomorph_outCollar p.vec_ne_zero hl
      (fun u hu => by rw [← habs u hu]; positivity) (by ring) hko hev

/-- A parameter is inside the bordism when it is no free end. -/
theorem mem_inside_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u ∈ G.inside ρ ↔ ∀ e, G.diagram.graph.IsFree (ρ, e) → u ≠ level e := by
  refine ⟨fun h e he hue => ?_, fun h => ⟨hu, G.diagram.strand_mem_openCube ρ u hu h⟩⟩
  obtain ⟨top, a, -, -, -, hend⟩ := G.diagram.free_end _ he
  have h1 := h.2.2
  rw [hue, hend.1] at h1
  cases top <;> simp [level] at h1

variable (G) in
/-- The framed curve `A`, smooth up to the boundary and embedded, runs along the ribbon `ρ`, at the
time `u` past the parameter `θ u`, and at free ends evenly along the collar into a marked point. -/
structure IsRibbonCurve (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) (θ : ℝ → ℝ)
    (A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) : Prop where
  /-- The curve is smooth, with its framing. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ A (Icc 0 1)
  /-- The framing is nowhere tangent, and the curve is regular. -/
  independent : ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) u (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))), (A u).2]
  /-- The curve has no double point. -/
  injOn : InjOn (fun u => (A u).1) (Icc 0 1)
  /-- The change of parameter is a bijection inside the bordism. -/
  bijOn : BijOn θ (G.inside ρ) (G.inside ρ)
  /-- The curve runs along the ribbon, with its framing. -/
  eq : ∀ u ∈ G.inside ρ, A u = G.framedRibbon h ρ (θ u)
  /-- It runs in the direction of the parameter of the ribbon. -/
  velocity : ∀ u ∈ G.inside ρ, ∃ k > (0 : ℝ),
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) u (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
        k • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (θ u))
          (deriv (G.diagram.strand ρ) (θ u)) : EuclideanSpace ℝ (Fin (2 + 1)))
  /-- It keeps the ends at coupons. -/
  attached : ∀ e, ¬G.diagram.graph.IsFree (ρ, e) → θ (level e) = level e
  /-- At a free end it is the segment of the collar over a marked point of the colour and sign of
  the ribbon, run evenly, with the vector of the point pushed along. -/
  free : ∀ e, G.diagram.graph.IsFree (ρ, e) → ∃ top : Bool, match top with
    | false => ∃ p ∈ S.marks, p.colour = G.diagram.colouring.ribbon ρ ∧
        p.positive = G.diagram.graph.upward (ρ, e) false ∧ (A (level e)).1 = W.inEnd p.pt ∧
        ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < δ →
          A s = tangentMap (𝓡 2) (𝓡∂ (2 + 1))
            (fun y => W.inCollar (Manifold.halfLineMk (k * |s - level e|), y)) ⟨p.pt, p.vec⟩
    | true => ∃ p ∈ S'.marks, p.colour = G.diagram.colouring.ribbon ρ ∧
        p.positive = G.diagram.graph.upward (ρ, e) true ∧ (A (level e)).1 = W.outEnd p.pt ∧
        ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < δ →
          A s = tangentMap (𝓡 2) (𝓡∂ (2 + 1))
            (fun y => W.outCollar (Manifold.halfLineMk (k * |s - level e|), y)) ⟨p.pt, p.vec⟩

/-- **A ribbon that is no annulus is a framed curve**, smooth up to the boundary. -/
theorem exists_isRibbonCurve (h : G.nhd.Nonempty) {ρ : Fin G.diagram.graph.ribbons}
    (hann : G.diagram.graph.annular ρ = false) : ∃ θ A, G.IsRibbonCurve h ρ θ A := by
  classical
  have key : ∀ e, ∃ (B : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) (ε : ℝ) (κ : ℝ → ℝ),
      G.diagram.graph.IsFree (ρ, e) → G.IsEndSegment ρ e B ∧ 0 < ε ∧
        ContDiffOn ℝ ∞ κ (Ioo 0 ε) ∧ (∀ τ ∈ Ioo 0 ε, 0 < deriv κ τ) ∧ (∀ τ ∈ Ioo 0 ε, 0 < κ τ) ∧
          Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
            ∀ τ ∈ Ioo 0 ε, G.framedRibbon h ρ (level e - outward e * τ) = B (κ τ) := by
    intro e
    by_cases he : G.diagram.graph.IsFree (ρ, e)
    · obtain ⟨B, hB, ε, hε, κ, H⟩ := exists_isEndSegment h he
      exact ⟨B, ε, κ, fun _ => ⟨hB, hε, H⟩⟩
    · exact ⟨G.framedRibbon h ρ, 1, id, fun h' => absurd h' he⟩
  choose B ε κ hB using key
  obtain ⟨k, m, φ, hkm, hφc, hφm, hφ0, hφ1, hφs, hcl0, hcl1⟩ :=
    Real.exists_clock_ends (p := fun e => G.diagram.graph.IsFree (ρ, e)) (κ := κ) (ε := ε)
      (fun e he => (hB e he).2.1) (fun e he => (hB e he).2.2.1) (fun e he => (hB e he).2.2.2.1)
      (fun e he => (hB e he).2.2.2.2.1) fun e he => (hB e he).2.2.2.2.2.1
  have hk : ∀ e, 0 < k e := fun e => (hkm e).1
  have hm : ∀ e, 0 < m e := fun e => (hkm e).2.1
  have hφl : ∀ e, φ (level e) = level e := by
    intro e
    cases e <;> simpa [level]
  -- near the free ends
  have hφe : ∀ e, G.diagram.graph.IsFree (ρ, e) → ∀ τ ∈ Ioo 0 (m e),
      G.framedRibbon h ρ (φ (level e - outward e * τ)) = B e (k e * τ) := by
    intro e he τ hτ
    cases e
    · obtain ⟨h1, h2⟩ := hcl0 he τ hτ
      rw [← h2, ← (hB _ he).2.2.2.2.2.2 _ h1]
      simp [level, outward]
    · obtain ⟨h1, h2⟩ := hcl1 he τ hτ
      rw [← h2, ← (hB _ he).2.2.2.2.2.2 _ h1]
      simp [level, outward]
  have hIoo : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ G.inside ρ := fun u hu =>
    (mem_inside_iff (Ioo_subset_Icc_self hu)).2 fun e _ he => by
      cases e <;> simp [level] at he <;> linarith [hu.1, hu.2]
  have hbij : BijOn φ (G.inside ρ) (G.inside ρ) := by
    refine ⟨fun u hu => ?_, hφm.injective.injOn, fun u hu => ?_⟩
    · refine (mem_inside_iff ⟨hφ0 ▸ hφm.monotone hu.1.1, hφ1 ▸ hφm.monotone hu.1.2⟩).2
        fun e he h1 => (mem_inside_iff hu.1).1 hu e he (hφm.injective (h1.trans (hφl e).symm))
    · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc zero_le_one hφc.continuousOn
        (show u ∈ Icc (φ 0) (φ 1) by rw [hφ0, hφ1]; exact hu.1)
      exact ⟨v, (mem_inside_iff hv).2 fun e he h1 =>
        (mem_inside_iff hu.1).1 hu e he (by rw [h1, hφl]), rfl⟩
  have hnhd : ∀ u ∈ G.inside ρ, G.diagram.strand ρ (φ u) ∈ G.nhd := fun u hu =>
    G.support_subset_nhd ⟨G.diagram.strand_mem_support ρ (hbij.mapsTo hu).1, (hbij.mapsTo hu).2⟩
  -- the curve
  set A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier := fun u =>
    if u ∈ G.inside ρ then G.framedRibbon h ρ (φ u) else B (decide (1 / 2 ≤ u)) 0 with hA
  have hAin : ∀ u ∈ G.inside ρ, A u = G.framedRibbon h ρ (φ u) := fun u hu => if_pos hu
  have hlev : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hAend : ∀ e, G.diagram.graph.IsFree (ρ, e) → ∀ s ∈ Icc (0 : ℝ) 1,
      |s - level e| < m e → A s = B e (k e * |s - level e|) := by
    intro e he s hs hlt
    by_cases h1 : s = level e
    · have h2 : level e ∉ G.inside ρ := fun h3 => (mem_inside_iff (hlev e)).1 h3 e he rfl
      have h3 : decide (1 / 2 ≤ level e) = e := by cases e <;> norm_num [level]
      rw [h1, sub_self, abs_zero, mul_zero]
      simp only [hA, if_neg h2, h3]
    · have h2 : 0 < |s - level e| := abs_pos.2 (sub_ne_zero.2 h1)
      have h3 := hlt.trans (hkm e).2.2
      have h4 : s ∈ Ioo (0 : ℝ) 1 := by
        rw [abs_sub_level hs] at h2 h3
        cases e <;> simp only [level, outward] at h2 h3 <;> simp at h2 h3 <;> constructor <;>
          linarith
      rw [hAin s (hIoo s h4), ← hφe e he _ ⟨h2, hlt⟩, abs_sub_level hs, level_sub_outward_mul]
  have hfree : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ G.inside ρ →
      ∃ e, G.diagram.graph.IsFree (ρ, e) ∧ u = level e := by
    intro u hu hu'
    rw [mem_inside_iff hu] at hu'
    push Not at hu'
    exact hu'
  have hnear : ∀ e, ∀ᶠ s in 𝓝[Icc 0 1] (level e), s ∈ Icc (0 : ℝ) 1 ∧
      |s - level e| < m e := fun e =>
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hm e)))
  -- inside the bordism
  have hgerm : ∀ u ∈ G.inside ρ, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ u = φ u ∧ 0 < deriv ψ u ∧
      A =ᶠ[𝓝[Icc 0 1] u] fun s => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        ⟨G.diagram.strand ρ (ψ s), G.diagram.framing ρ (ψ s)⟩ := by
    intro u hu
    have h1 : ∀ᶠ s in 𝓝 u, ∀ e, G.diagram.graph.IsFree (ρ, e) → s ≠ level e :=
      eventually_all.2 fun e => eventually_imp_distrib_left.2 fun he =>
        isOpen_ne.mem_nhds ((mem_inside_iff hu.1).1 hu e he)
    have h2 : ∀ s, (∀ e, G.diagram.graph.IsFree (ρ, e) → s ≠ level e) →
        ContDiffAt ℝ ∞ φ s ∧ 0 < deriv φ s := fun s hs =>
      hφs s (fun h0 he => hs false he (by simpa [level])) fun h1 he => hs true he (by simpa [level])
    obtain ⟨ψ, hψ, e⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
      (h1.mono fun s hs => (h2 s hs).1)
    refine ⟨ψ, hψ, e.self_of_nhds, e.deriv_eq ▸ (h2 u h1.self_of_nhds).2, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds e]
      with s h1 h2 h3
    rw [hAin s ((mem_inside_iff h1).2 h2), ← h3]
    rfl
  have hder : ∀ {ψ : ℝ → ℝ} (u : ℝ), ContDiff ℝ ∞ ψ →
      HasDerivAt (fun s => G.diagram.strand ρ (ψ s))
        (deriv ψ u • deriv (G.diagram.strand ρ) (ψ u)) u := fun u hψ =>
    HasDerivAt.scomp u ((G.diagram.strand_contDiff ρ).differentiable (by simp) _).hasDerivAt
      (hψ.differentiable (by simp) u).hasDerivAt
  have hloc : ∀ u ∈ Icc (0 : ℝ) 1,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ A (Icc 0 1) u ∧
        LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (A u).proj) (Icc 0 1) u
          (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), (A u).2] := by
    intro u hu
    by_cases h1 : u ∈ G.inside ρ
    · obtain ⟨ψ, hψ, e, hd, hev⟩ := hgerm u h1
      refine DefectTQFT.germ_of_localDiffeomorph hu (φ := fun s => G.diagram.strand ρ (ψ s))
        (ν := fun s => G.diagram.framing ρ (ψ s)) ?_ ((G.diagram.strand_contDiff ρ).comp hψ)
        ((G.diagram.framing_contDiff ρ).comp hψ) ?_ hev
      · have hz : G.diagram.strand ρ (ψ u) ∈ G.nhd := e ▸ hnhd u h1
        exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          (eventually_of_mem (G.isOpen_nhd.mem_nhds hz) fun z hz =>
            (G.contMDiffOn_chart h).contMDiffAt (G.isOpen_nhd.mem_nhds hz))
          (G.bijective_mfderiv_chart h hz)
      · rw [(hder u hψ).deriv]
        have h2 := LinearIndependent.pair_iff.1
          (G.diagram.framing_independent ρ (ψ u) (e ▸ (hbij.mapsTo h1).1))
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        rw [smul_smul] at hab
        obtain ⟨h3, h4⟩ := h2 _ _ hab
        exact ⟨(mul_eq_zero.1 h3).resolve_right hd.ne', h4⟩
    · obtain ⟨e, he, rfl⟩ := hfree u hu h1
      exact (hB e he).1.smooth (hk e) ((hnear e).mono fun s hs => hAend e he s hs.1 hs.2)
  have hinj : ∀ u ∈ G.inside ρ, ∀ v ∈ G.inside ρ, (A u).proj = (A v).proj → u = v := by
    intro u hu v hv he
    rw [hAin u hu, hAin v hv] at he
    obtain ⟨-, h1 | ⟨h1, -⟩⟩ := G.diagram.strand_injective ρ ρ _ _ (hbij.mapsTo hu).1
      (hbij.mapsTo hv).1 (G.injOn_chart h (hnhd u hu) (hnhd v hv) he)
    · exact hbij.injOn hu hv h1
    · simp [hann] at h1
  have hAlev : ∀ e, G.diagram.graph.IsFree (ρ, e) → A (level e) = B e 0 := fun e he => by
    have h1 := hAend e he _ (hlev e) (by simpa using hm e)
    rwa [sub_self, abs_zero, mul_zero] at h1
  -- the two ends are different
  have hends : G.diagram.graph.IsFree (ρ, false) → G.diagram.graph.IsFree (ρ, true) →
      (B false 0).proj ≠ (B true 0).proj := by
    intro h0 h1 he
    have hp := (hB _ h0).1.proj_eq (hB _ h1).1 he
    -- points of the two ends at one height
    obtain ⟨u, hu, hu'⟩ : ∃ u > 0, ∀ e, u / k e < m e := by
      have h2 : ∀ e, ∀ᶠ u in 𝓝[>] (0 : ℝ), u / k e < m e := fun e =>
        nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
          (by simpa using hm e))
      obtain ⟨u, h3, h4⟩ := ((eventually_all.2 h2).and self_mem_nhdsWithin).exists
      exact ⟨u, h4, h3⟩
    have hpt : ∀ e, G.diagram.graph.IsFree (ρ, e) →
        level e - outward e * (u / k e) ∈ Ioo (0 : ℝ) 1 ∧
          A (level e - outward e * (u / k e)) = B e u := by
      intro e he
      have h2 := (hu' e).trans (hkm e).2.2
      have h3 : 0 < u / k e := div_pos hu (hk e)
      have h4 : level e - outward e * (u / k e) ∈ Ioo (0 : ℝ) 1 := by
        cases e <;> simp [level, outward] <;> constructor <;> linarith
      have h5 : |level e - outward e * (u / k e) - level e| = u / k e := by
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos h3]
        cases e <;> simp [outward]
      exact ⟨h4, by rw [hAend e he _ (Ioo_subset_Icc_self h4) (h5.trans_lt (hu' e)), h5,
        mul_div_cancel₀ _ (hk e).ne']⟩
    have h2 := hinj _ (hIoo _ (hpt _ h0).1) _ (hIoo _ (hpt _ h1).1)
      (by rw [(hpt _ h0).2, (hpt _ h1).2, hp])
    have h3 := (hu' false).trans (hkm false).2.2
    have h4 := (hu' true).trans (hkm true).2.2
    simp [level, outward] at h2
    linarith
  refine ⟨φ, A, fun u hu => (hloc u hu).1, fun u hu => (hloc u hu).2, ?_, hbij, hAin, ?_, ?_, ?_⟩
  · intro u hu v hv he
    by_cases h1 : u ∈ G.inside ρ <;> by_cases h2 : v ∈ G.inside ρ
    · exact hinj u h1 v h2 he
    · obtain ⟨e, hf, rfl⟩ := hfree v hv h2
      simp only [hAin u h1, hAlev e hf] at he
      exact ((hB e hf).1.chart_ne h (hnhd u h1) he).elim
    · obtain ⟨e, hf, rfl⟩ := hfree u hu h1
      simp only [hAin v h2, hAlev e hf] at he
      exact ((hB e hf).1.chart_ne h (hnhd v h2) he.symm).elim
    · obtain ⟨e, hf, rfl⟩ := hfree u hu h1
      obtain ⟨e', hf', rfl⟩ := hfree v hv h2
      simp only [hAlev e hf, hAlev e' hf'] at he
      cases e <;> cases e'
      · rfl
      · exact (hends hf hf' he).elim
      · exact (hends hf' hf he.symm).elim
      · rfl
  · intro u hu
    obtain ⟨ψ, hψ, e, hd, hev⟩ := hgerm u hu
    refine ⟨deriv ψ u, hd, ?_⟩
    have hv := DefectTQFT.velocity_eq (γ := fun s => (A s).proj) hu.1 (F := G.chart h) (U := univ)
      (φ := fun s => G.diagram.strand ρ (ψ s))
      (G.mdifferentiableAt_chart h (e ▸ hnhd u hu)).mdifferentiableWithinAt (hder u hψ)
      (mapsTo_univ _ _) (hev.mono fun s hs => congrArg Bundle.TotalSpace.proj hs)
    rw [mfderivWithin_univ, e] at hv
    refine hv.trans ?_
    exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (φ u)) :
      (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) _ _
  · exact fun e _ => hφl e
  · intro e he
    rcases (hB e he).1 with ⟨p, hp, hc, hs, hBp⟩ | ⟨p, hp, hc, hs, hBp⟩
    · refine ⟨false, p, hp, hc, hs, ?_, _, hm e, k e, hk e, fun s h1 h2 => ?_⟩
      · rw [hAlev e he, hBp]
        rfl
      · rw [hAend e he s h1 h2, hBp]
        exact Bundle.TotalSpace.ext rfl (heq_of_eq
          (CGP.collarFlow_snd W.isLocalDiffeomorph_inCollar _ _ _))
    · refine ⟨true, p, hp, hc, hs, ?_, _, hm e, k e, hk e, fun s h1 h2 => ?_⟩
      · rw [hAlev e he, hBp]
        rfl
      · rw [hAend e he s h1 h2, hBp]
        exact Bundle.TotalSpace.ext rfl (heq_of_eq
          (CGP.collarFlow_snd W.isLocalDiffeomorph_outCollar _ _ _))

end DGGPR.CobordismGraph

end
