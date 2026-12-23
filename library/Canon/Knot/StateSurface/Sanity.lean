/-
Tests for all-A state surfaces.
-/
import Canon.Knot.StateSurface
import Canon.Knot.StateSurface.Witnesses.Kink
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# Tests for `Diagram.PlaneDiagram.IsAllAStateSurface`

Examples: the lower hemisphere under the round circle; the two discs and the twisted band of the
figure-eight diagram of the unknot. Non-examples: the empty set, the flat disc of the round
circle, two bowls with one boundary circle. Properties: a state surface is compact, contains the link, and lies in `z ≤ 0` outside
the boxes.
-/

namespace Diagram.StateSurfaceSanity

open scoped Manifold
open Set

open PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The `A`-smoothing joins the right end of the overcrossing branch to the lower end of the
undercrossing one, and the left end to the upper one: the part of the unit square's diamond in
the second and fourth quadrants. -/
theorem cornerSegments_eq : cornerSegments = {p : ℝ × ℝ | |p.1| + |p.2| = 1 ∧ p.1 * p.2 ≤ 0} := by
  ext p
  constructor
  · rintro ⟨s, u, hs, ⟨h0, h1⟩, rfl⟩
    rcases hs with rfl | rfl <;>
    · refine ⟨?_, by simp only; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]⟩
      simp [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1),
        abs_of_nonpos (sub_nonpos.2 h1)]
  · rintro ⟨h, hp⟩
    rcases mul_nonpos_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonpos h2] at h
      exact ⟨1, -p.2, Or.inl rfl, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp; linarith) (by simp)⟩
    · rw [abs_of_nonpos h1, abs_of_nonneg h2] at h
      exact ⟨-1, p.2, Or.inr rfl, ⟨by linarith, by linarith⟩,
        Prod.ext (by simp; linarith) (by simp)⟩

/-- The band has the two arcs of the link for its free edges. -/
theorem arcs_subset_band (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) :
    (fun s => lift (φ (s, 0)) (a s)) '' Icc (-1) 1 ∪
      (fun s => lift (φ (0, s)) (b s)) '' Icc (-1) 1 ⊆ band φ a b := by
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · exact ⟨s, hs, 0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  · exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩

/-- A state surface contains the link. -/
theorem carrier_subset (h : D.IsAllAStateSurface L F) : L.carrier ⊆ F := by
  obtain ⟨hproj, φ, a, b, hbox, -, hout, m, Δ, -, -, -, -, hbd, -, rfl⟩ := h
  intro p hp
  by_cases hx : ∃ x, vertProj p ∈ φ x '' square
  · obtain ⟨x, hx⟩ := hx
    refine Or.inr (mem_iUnion.2 ⟨x, arcs_subset_band _ _ _ ?_⟩)
    rw [← (hbox x).2.2.2.2.2.2.2.2.2.2.2]
    exact ⟨hp, hx⟩
  · rw [not_exists] at hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    have hmem : L i t ∈ ⋃ j, Δ j '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hbd]
      refine ⟨vertProj (L i t), Or.inl ⟨mem_iUnion.2 ⟨i, t, hproj.1 i t⟩, ?_⟩, ?_⟩
      · exact fun hc => (mem_iUnion.1 hc).elim hx
      · have := hout _ hp hx
        ext k; fin_cases k <;> simp [lift, vertProj, this]
    obtain ⟨j, z, -, hz⟩ := mem_iUnion.1 hmem
    exact Or.inl (mem_iUnion.2 ⟨j, z, hz⟩)

/-- A state surface of a link with a component has a point strictly below the plane. -/
theorem exists_neg (h : D.IsAllAStateSurface L F) (hn : 0 < n) (hc : D.crossings = ∅) :
    ∃ p ∈ F, p 2 < 0 := by
  obtain ⟨hproj, φ, a, b, -, -, hout, m, Δ, -, -, -, hpl, hbd, -, rfl⟩ := h
  have : IsEmpty D.crossings := isEmpty_coe_sort.2 hc
  obtain ⟨j, z, -, -⟩ := mem_iUnion.1
    (hbd.ge ⟨D ⟨0, hn⟩ 0, Or.inl ⟨mem_iUnion.2 ⟨_, 0, rfl⟩, by simp⟩, rfl⟩)
  refine ⟨Δ j ⟨0, by simp⟩, Or.inl (mem_iUnion.2 ⟨j, mem_range_self _⟩), lt_of_le_of_ne (hpl _ _).1 ?_⟩
  intro h0
  have := (hpl j _).2.1 h0
  simp at this

/-- The band lies over the box. -/
theorem vertProj_mem_of_mem_band {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ band φ a b) : vertProj p ∈ φ '' square := by
  obtain ⟨s, ⟨s0, s1⟩, u, ⟨u0, u1⟩, rfl⟩ := h
  refine ⟨((1 - u) * s, -(u * s)), ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    by ext k; fin_cases k <;> simp [lift, vertProj]⟩ <;> simp only <;>
    nlinarith [mul_nonneg u0 (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_nonneg u0 (by linarith : (0 : ℝ) ≤ 1 + s),
      mul_nonneg (sub_nonneg.2 u1) (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_nonneg (sub_nonneg.2 u1) (by linarith : (0 : ℝ) ≤ 1 + s)]

/-- Above the plane the surface lies over boxes about the crossings only. -/
theorem exists_boxes_above (h : D.IsAllAStateSurface L F) :
    ∃ φ : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2), (∀ x, φ x (0, 0) = x) ∧
      ∀ p ∈ F, 0 < p 2 → ∃ x, vertProj p ∈ φ x '' square := by
  obtain ⟨-, φ, a, b, hbox, -, -, m, Δ, -, -, -, hpl, -, -, rfl⟩ := h
  refine ⟨φ, fun x => (hbox x).1, ?_⟩
  rintro p (hp | hp) hpos
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
    linarith [(hpl j z).1]
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hp
    exact ⟨x, vertProj_mem_of_mem_band hx⟩

/-- A state surface of a diagram with finitely many crossings is compact. -/
theorem isCompact (h : D.IsAllAStateSurface L F) (hf : D.crossings.Finite) : IsCompact F := by
  obtain ⟨-, φ, a, b, hbox, -, -, m, Δ, hemb, -, -, -, -, -, rfl⟩ := h
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have := hf.to_subtype
  refine (isCompact_iUnion fun j => isCompact_range (hemb j).continuous).union
    (isCompact_iUnion fun x => ?_)
  obtain ⟨-, hφ, -, -, ha, hb, -⟩ := hbox x
  have hφc := hφ.continuous
  have : band (φ x) (a x) (b x) = (fun q : ℝ × ℝ => lift (φ x ((1 - q.2) * q.1, -(q.2 * q.1)))
      ((1 - q.2) * a x q.1 + q.2 * b x (-q.1))) '' (Icc (-1) 1 ×ˢ Icc 0 1) := by
    ext p
    constructor
    · rintro ⟨s, hs, u, hu, rfl⟩
      exact ⟨(s, u), ⟨hs, hu⟩, rfl⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      exact ⟨s, hs, u, hu, rfl⟩
  rw [this]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
  fin_cases k <;> simp <;> fun_prop

/-- The empty set is no state surface of a link with a component. -/
theorem not_isAllAStateSurface_empty (hn : 0 < n) : ¬ D.IsAllAStateSurface L ∅ := fun h =>
  carrier_subset h (mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩)

/-- The band stays below every common bound of the heights of the two arcs. -/
theorem band_le (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) (k : ℝ)
    (ha : ∀ s, a s ≤ k) (hb : ∀ s, b s ≤ k) : ∀ p ∈ band φ a b, p 2 ≤ k := by
  rintro _ ⟨s, -, u, ⟨u0, u1⟩, rfl⟩
  show (1 - u) * a s + u * b (-s) ≤ k
  nlinarith [mul_le_mul_of_nonneg_left (ha s) (sub_nonneg.2 u1),
    mul_le_mul_of_nonneg_left (hb (-s)) u0]

/-! ### A straight crossing -/

/-- Two straight branches, the horizontal one over the vertical one. -/
def straight : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = 1 - p 0 ^ 2 ∨ p 0 = 0 ∧ p 2 = p 1 ^ 2 - 1}

/-- The standard square is a box about a straight crossing. -/
theorem isCrossingBox_straight :
    IsCrossingBox straight !₂[0, 0] (fun p => !₂[p.1, p.2]) (fun s => 1 - s ^ 2)
      (fun s => s ^ 2 - 1) := by
  have hfd : ∀ p v : ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) p v = !₂[v.1, v.2] := by
    intro p v
    let f : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap
      { toFun := fun p => !₂[p.1, p.2]
        map_add' := fun p q => by ext i; fin_cases i <;> simp
        map_smul' := fun c p => by ext i; fin_cases i <;> simp }
    exact congrArg (fun g : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => g v) (f.fderiv (x := p))
  refine ⟨rfl, ?_, fun p _ q _ h => Prod.ext (congrFun (congrArg WithLp.ofLp h) 0)
    (congrFun (congrArg WithLp.ofLp h) 1), fun p _ => by simp [planeDet, hfd], by fun_prop,
    by fun_prop, by norm_num, by norm_num, by norm_num, by norm_num,
    fun s hs => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  · ext p
    constructor
    · rintro ⟨h, q, ⟨hq1, hq2⟩, hq⟩
      have e0 : q.1 = p 0 := congrFun (congrArg WithLp.ofLp hq) 0
      have e1 : q.2 = p 1 := congrFun (congrArg WithLp.ofLp hq) 1
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨q.1, hq1, by ext k; fin_cases k <;> simp [lift, e0, h1, h2]⟩
      · exact Or.inr ⟨q.2, hq2, by ext k; fin_cases k <;> simp [lift, e1, h1, h2]⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨Or.inl ⟨by simp [lift], by simp [lift]⟩, (s, 0), ⟨hs, by norm_num⟩,
          by ext k; fin_cases k <;> simp [lift, vertProj]⟩
      · exact ⟨Or.inr ⟨by simp [lift], by simp [lift]⟩, (0, s), ⟨by norm_num, hs⟩,
          by ext k; fin_cases k <;> simp [lift, vertProj]⟩

/-- Two branches whose overcrossing arc does not come down to the plane at the left end. -/
def openEnd : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = 1 - p 0 ∨ p 0 = 0 ∧ p 2 = p 1 ^ 2 - 1}

/-- In a box both arcs return to the plane at both ends. -/
theorem not_isCrossingBox_openEnd :
    ¬ IsCrossingBox openEnd !₂[0, 0] (fun p => !₂[p.1, p.2]) (fun s => 1 - s)
      (fun s => s ^ 2 - 1) := by
  intro h
  obtain ⟨-, -, -, -, -, -, h0, -⟩ := h
  norm_num at h0

/-! ### The round circle -/

/-- The lower hemisphere of the unit sphere, as a disc. -/
noncomputable def bowl (z : Metric.closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, (z : ℂ).im, ‖(z : ℂ)‖ - 1]

/-- The bowl is tame. -/
theorem exists_thickening_bowl :
    ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3),
      Topology.IsOpenEmbedding e ∧ ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = bowl z := by
  let T : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun w => !₂[w.1.re, w.1.im, ‖w.1‖ - 1 + w.2]
      invFun := fun p => ((p 0 : ℝ) + (p 1 : ℝ) * Complex.I,
        p 2 + 1 - ‖((p 0 : ℝ) : ℂ) + (p 1 : ℝ) * Complex.I‖)
      left_inv := fun w => by
        refine Prod.ext ?_ ?_ <;> simp [Complex.re_add_im]
        ring
      right_inv := fun p => by ext i; fin_cases i <;> simp
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨T, T.isOpenEmbedding, fun z => by
    ext i; fin_cases i <;> simp [T, bowl]⟩

/-- A disc pushed below the plane, under the round circle, is a state surface of the unknot. -/
theorem isAllAStateSurface_bowl :
    Example.roundPlane.IsAllAStateSurface Knot.unknot (range bowl) := by
  have : IsEmpty Example.roundPlane.crossings :=
    isEmpty_coe_sort.2 Example.roundPlane_crossings
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcirc : ∀ t, Knot.unknot 0 t = Knot.unknotCurve t := fun t => rfl
  refine ⟨⟨fun i t => ?_, fun i j s t h hne => ?_⟩, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, 1, fun _ => bowl,
    fun _ => ?_, fun _ => ?_, fun j k h => absurd (Subsingleton.elim j k) h, fun _ z => ?_, ?_,
    fun _ x => isEmptyElim x, ?_⟩
  · ext k
    fin_cases k
    · show Real.cos t = vertProj (Knot.unknotCurve t) 0
      simp [vertProj, Knot.unknotCurve]
    · show Real.sin t = vertProj (Knot.unknotCurve t) 1
      simp [vertProj, Knot.unknotCurve]
  · exact absurd ⟨Subsingleton.elim i j, roundCurve_injective h⟩ hne
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [Subsingleton.elim i 0, hcirc]
    simp [Knot.unknotCurve]
  · refine (Continuous.isClosedEmbedding ?_ fun z w h => Subtype.ext (Complex.ext
      (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1))).isEmbedding
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  · exact exists_thickening_bowl
  · have := mem_closedBall_zero_iff.1 z.2
    exact ⟨show ‖(z : ℂ)‖ - 1 ≤ 0 by linarith, show ‖(z : ℂ)‖ - 1 = 0 ↔ _ from sub_eq_zero⟩
  · simp only [iUnion_of_empty (ι := Example.roundPlane.crossings), iUnion_const, sdiff_empty,
      union_empty]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h0 : (z : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
      refine ⟨!₂[(z : ℂ).re, (z : ℂ).im], mem_iUnion.2 ⟨0, Complex.arg z, ?_⟩, ?_⟩
      · rw [Example.roundPlane_apply]
        ext k
        fin_cases k <;>
          simp [roundCurve, Complex.cos_arg h0, Complex.sin_arg, show ‖(z : ℂ)‖ = 1 from hz]
      · ext k; fin_cases k <;> simp [lift, bowl, show ‖(z : ℂ)‖ = 1 from hz]
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      have hn : ‖(⟨Real.cos t, Real.sin t⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      refine ⟨⟨⟨Real.cos t, Real.sin t⟩, mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      ext k; fin_cases k <;> simp [lift, bowl, hn, Example.roundPlane_apply, roundCurve]
  · rw [iUnion_const, iUnion_of_empty, union_empty]

/-- The flat disc in the plane is no state surface: the discs hang below the plane. -/
theorem not_isAllAStateSurface_flat :
    ¬ Example.roundPlane.IsAllAStateSurface Knot.unknot {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ p 2 = 0} := by
  intro h
  obtain ⟨p, hp, hneg⟩ := exists_neg h one_pos Example.roundPlane_crossings
  linarith [hp.2]

/-- A deeper disc with the same boundary as the bowl. -/
noncomputable def deepBowl (z : Metric.closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, (z : ℂ).im, 2 * (‖(z : ℂ)‖ - 1)]

/-- Two bowls with one boundary circle are no state surface: a state circle bounds one disc. -/
theorem not_isAllAStateSurface_twoBowls :
    ¬ Example.roundPlane.IsAllAStateSurface Knot.unknot (range bowl ∪ range deepBowl) := by
  rintro ⟨-, φ, a, b, -, -, -, m, Δ, hemb, -, hdisj, hpl, -, -, hF⟩
  have : IsEmpty Example.roundPlane.crossings :=
    isEmpty_coe_sort.2 Example.roundPlane_crossings
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  rw [iUnion_of_empty (ι := Example.roundPlane.crossings), union_empty] at hF
  have hc : Continuous bowl ∧ Continuous deepBowl := by
    constructor <;>
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
      fin_cases k <;> simp <;> fun_prop
  let one : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  let bot : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have hU : IsPreconnected (range bowl ∪ range deepBowl) :=
    (isPreconnected_range hc.1).union (bowl one) (mem_range_self _)
      ⟨one, by simp [bowl, deepBowl, one]⟩ (isPreconnected_range hc.2)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hF.le (Or.inl (mem_range_self bot)))
  have hone : ∀ k, k = j := by
    intro k
    by_contra hk
    have hcl : IsClosed (⋃ i ∈ {i | i ≠ j}, range (Δ i)) :=
      (Set.toFinite _).isClosed_biUnion fun i _ => (isCompact_range (hemb i).continuous).isClosed
    obtain ⟨p, -, hpj, hpk⟩ := isPreconnected_closed_iff.1 hU (range (Δ j)) _
      (isCompact_range (hemb j).continuous).isClosed hcl (fun p hp => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hF.le hp)
        by_cases h : i = j
        · exact Or.inl (h ▸ hi)
        · exact Or.inr (mem_biUnion h hi))
      ⟨_, Or.inl (mem_range_self bot), hj⟩
      ⟨Δ k bot, hF.ge (mem_iUnion.2 ⟨k, mem_range_self _⟩), mem_biUnion hk (mem_range_self _)⟩
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 hpk
    exact (hdisj hi).le_bot ⟨hp, hpj⟩
  let S : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ < 1}
  have hS : IsPreconnected S := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert (convex_ball (0 : ℂ) 1).isPreconnected
    ext w
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ mem_ball_zero_iff.2 hz, fun hw =>
      ⟨⟨w, Metric.ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩⟩
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    p 2 - 3 / 2 * (‖((p 0 : ℝ) : ℂ) + (p 1 : ℝ) * Complex.I‖ - 1)
  have hg : ∀ w : Metric.closedBall (0 : ℂ) 1,
      g (bowl w) = -(‖(w : ℂ)‖ - 1) / 2 ∧ g (deepBowl w) = (‖(w : ℂ)‖ - 1) / 2 := fun w => by
    simp [g, bowl, deepBowl, Complex.re_add_im]
    constructor <;> ring
  have hlow : ∀ q ∈ range bowl ∪ range deepBowl, q 2 < 0 → ∃ z ∈ S, Δ j z = q := fun q hq h => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hF.le hq)
    obtain rfl := hone i
    refine ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => ?_, hz⟩
    exact h.ne (hz ▸ (hpl _ z).2.2 h1)
  obtain ⟨z₁, h₁, e₁⟩ := hlow _ (Or.inl (mem_range_self bot)) (by simp [bowl, bot])
  obtain ⟨z₂, h₂, e₂⟩ := hlow _ (Or.inr (mem_range_self bot)) (by simp [deepBowl, bot])
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value h₂ h₁
    (f := fun z => g (Δ j z)) (Continuous.continuousOn (by
      have := (hemb j).continuous
      simp only [g]
      fun_prop))
    (show (0 : ℝ) ∈ Icc (g (Δ j z₂)) (g (Δ j z₁)) by
      rw [e₁, e₂, (hg bot).1, (hg bot).2]
      norm_num [bot])
  replace hz0 : g (Δ j z) = 0 := hz0
  have hneg : Δ j z 2 < 0 :=
    lt_of_le_of_ne (hpl j z).1 fun h => (ne_of_lt hz) ((hpl j z).2.1 h)
  rcases hF.ge (mem_iUnion.2 ⟨j, mem_range_self z⟩) with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hw2 : ‖(w : ℂ)‖ - 1 < 0 := by rw [← hw] at hneg; simpa [bowl] using hneg
    rw [← hw, (hg w).1] at hz0
    linarith
  · have hw2 : 2 * (‖(w : ℂ)‖ - 1) < 0 := by rw [← hw] at hneg; simpa [deepBowl] using hneg
    rw [← hw, (hg w).2] at hz0
    linarith

/-! ### One crossing -/

/-- Two discs and a twisted band form a state surface of the figure-eight diagram. -/
theorem isAllAStateSurface_kink :
    Example.kinkPlane.IsAllAStateSurface StateKink.link StateKink.surface :=
  StateKink.isAllAStateSurface

/-- Its state circles are the two lobes: the two discs are disjoint. -/
theorem disjoint_discs_kink : Disjoint (range (StateKink.disc 0)) (range (StateKink.disc 1)) :=
  StateKink.pairwise_disjoint_disc (by decide)

end Diagram.StateSurfaceSanity
