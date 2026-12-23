/-
The unit ball read backwards: a decorated cobordism from the sphere to the empty surface.
-/
import Canon.Lemmas.CGP.UnitBall.CoBall.Core
import Canon.Lemmas.CGP.UnitBall.Cobordism
import Canon.Lemmas.CGP.Pants.Chart

/-!
# The unit ball read backwards

The manifold of a model of the unit ball with the opposite orientation is a bordism from the
sphere to the empty surface.  Upside down, the cube with the arc draws in it the diameter of the
first axis run from `(-1, 0, 0)` to `(1, 0, 0)`, so that the positive marked point of `Ŝ_0` is its
start.  At an odd level the degree of `V_0` is zero, and with the zero class this is a decorated
cobordism from `Ŝ_0` to the empty surface.

## Main definitions and results

* `CGP.UnitBall.coDiagram r`: the arc in the cube turned upside down, run backwards.
* `CGP.UnitBall.Model.coGraph`, `CGP.UnitBall.Model.coCobordism`: the graph and the decorated
  cobordism from `Ŝ_0` to the empty surface.
* `CGP.UnitBall.Model.cohomologyClass_eq_zero`: at an odd level the class of the unit ball is
  zero.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace AlgebraicTopology

/-- The winding class of the value zero is zero. -/
theorem windingClass_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] [Module R A] (ℓ : C(X, Circle)) (T : Set X) (hT : T.Subsingleton) :
    windingClass R ℓ T hT (0 : A) = 0 := by
  have h : circleCochain A (0 : A) = 0 :=
    funext fun e => (windingHom_apply A 0 _).trans (smul_zero _)
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
  exact (congrArg (singularCochainMap R A 1 ℓ) h).trans (map_zero _)

end AlgebraicTopology

namespace CGP

namespace UnitBall

/-! ### The cube upside down -/

/-- Turning the cube is injective. -/
theorem injective_flipHeight : Function.Injective flipHeight :=
  fun p q h => by rw [← flipHeight_flipHeight p, h, flipHeight_flipHeight]

/-! ### The arc upside down -/

/-- The arc of the unit ball in the cube turned upside down, run backwards. -/
def coArc (s : ℝ) : ℝ × ℝ × ℝ :=
  flipHeight (arc (1 - s))

/-- The arc upside down starts at the point `(3 / 4, 1 / 2, 0)` of the bottom face. -/
theorem coArc_zero : coArc 0 = (3 / 4, 1 / 2, 0) := by
  rw [coArc, sub_zero, arc_one]
  simp [flipHeight]

/-- The arc upside down ends at the point `(1 / 4, 1 / 2, 0)` of the bottom face. -/
theorem coArc_one : coArc 1 = (1 / 4, 1 / 2, 0) := by
  rw [coArc, sub_self, arc_zero]
  simp [flipHeight]

/-- The velocity of the arc upside down. -/
theorem deriv_coArc (s : ℝ) :
    deriv coArc s =
      (-(deriv arc (1 - s)).1, -(deriv arc (1 - s)).2.1, (deriv arc (1 - s)).2.2) := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => arc (1 - t)) ((-1 : ℝ) • deriv arc (1 - s)) s :=
    ((contDiff_arc.differentiable (by simp) (1 - s)).hasDerivAt).scomp s h1
  have h3 : HasDerivAt coArc (fderiv ℝ flipHeight (arc (1 - s)) ((-1 : ℝ) • deriv arc (1 - s))) s :=
    (contDiff_flipHeight.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2
  rw [h3.deriv, fderiv_flipHeight]
  simp

/-- The framing vector `(0, -1, 0)` is nowhere tangent to the arc upside down. -/
theorem linearIndependent_deriv_coArc (s : ℝ) :
    LinearIndependent ℝ ![deriv coArc s, ((0, -1, 0) : ℝ × ℝ × ℝ)] := by
  obtain ⟨h1, h2⟩ := deriv_arc_spec (1 - s)
  rw [deriv_coArc, LinearIndependent.pair_iff]
  intro a b hab
  have e1 : a * (deriv arc (1 - s)).1 = 0 := by simpa using congrArg Prod.fst hab
  have e2 : -(a * (deriv arc (1 - s)).2.1) + -b = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  have e3 : a * (deriv arc (1 - s)).2.2 = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  have ha : a = 0 := by
    rcases h2 with h2 | h2
    · exact (mul_eq_zero.1 e1).resolve_right h2
    · exact (mul_eq_zero.1 e3).resolve_right h2
  refine ⟨ha, ?_⟩
  rw [ha, zero_mul, neg_zero, zero_add] at e2
  linarith

/-- The arc upside down does not meet itself. -/
theorem coArc_injOn : InjOn coArc (Icc 0 1) := by
  intro s hs t ht h
  have := arc_injOn ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩ (injective_flipHeight h)
  linarith

/-- Between its ends, the arc upside down lies in the open cube. -/
theorem coArc_mem_openCube {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : coArc s ∈ openCube :=
  flipHeight_mem_openCube (arc_mem_openCube ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- Between its ends, the arc upside down lies over the tube. -/
theorem flipHeight_coArc_mem_tubeNhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    flipHeight (coArc s) ∈ tubeNhd := by
  rw [coArc, flipHeight_flipHeight]
  exact arc_mem_tubeNhd ⟨by linarith [hs.2], by linarith [hs.1]⟩

variable (r : ℕ) [NeZero r]

/-- The ribbon diagram of the arc upside down: one ribbon coloured by `V_0`, framed by the vector
`(0, -1, 0)`, directed from its end under `(3/4, 1/2)` to its end under `(1/4, 1/2)`.  Its two
points of the bottom face are those of the top face of the unit ball. -/
def coDiagram : Diagram (topBoundary r) (Boundary.empty : Boundary (WeightModuleB r)) where
  graph := strandGraph true
  colouring := ⟨fun _ => typicalModule r 0, fun c => c.elim0⟩
  strand := fun _ => coArc
  framing := fun _ _ => (0, -1, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · rcases ha with rfl | rfl
      · exact ⟨((0 : Fin 1), true), strandGraph_isFree true _, coArc_one⟩
      · exact ⟨((0 : Fin 1), false), strandGraph_isFree true _, coArc_zero⟩
    · simp [Boundary.empty] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ =>
    contDiff_flipHeight.comp (contDiff_arc.comp (contDiff_const.sub contDiff_id))
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro _ s _
    exact linearIndependent_deriv_coArc s
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro ρ ρ' s s' hs hs' h
    exact ⟨Subsingleton.elim (α := Fin 1) ρ ρ', Or.inl (coArc_injOn hs hs' h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro ρ s hs h
    have h0 : s ≠ 0 := h false (strandGraph_isFree true _)
    have h1 : s ≠ 1 := h true (strandGraph_isFree true _)
    exact coArc_mem_openCube ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨ρ, e⟩ -
    cases e
    · refine ⟨false, ((3 / 4, 1 / 2), (0, -1), typicalModule r 0, true), Or.inr rfl, rfl, rfl,
        coArc_zero, rfl, ?_⟩
      have h1 : Iio (1 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [h1] with s hs
      have hs' : s < 1 / 4 := hs
      rw [coArc, arc_of_ge (by linarith)]
      exact ⟨rfl, rfl, rfl⟩
    · refine ⟨false, ((1 / 4, 1 / 2), (0, -1), typicalModule r 0, false), Or.inl rfl, rfl, rfl,
        coArc_one, rfl, ?_⟩
      have h1 : Ioi (3 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [h1] with s hs
      have hs' : 3 / 4 < s := hs
      rw [coArc, arc_of_le (by linarith)]
      exact ⟨rfl, rfl, rfl⟩

variable {r}

/-- The part of the drawing upside down in the open cube is its arc without the two ends. -/
theorem support_coDiagram_inter_openCube :
    (coDiagram r).support ∩ openCube = coArc '' Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    rcases hp with hp | hp
    · obtain ⟨-, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
      change coArc s ∈ openCube at hc
      have h0 : s ≠ 0 := by
        rintro rfl
        rw [coArc_zero] at hc
        exact lt_irrefl _ hc.2.1
      have h1 : s ≠ 1 := by
        rintro rfl
        rw [coArc_one] at hc
        exact lt_irrefl _ hc.2.1
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩, rfl⟩
    · obtain ⟨-, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), s, ⟨hs.1.le, hs.2.le⟩, rfl⟩),
      coArc_mem_openCube hs⟩

/-- The flat disc across the arc upside down at the height `7/32` is a meridian disc. -/
theorem isMeridianDisc_coDiagram :
    (coDiagram r).IsMeridianDisc (0 : Fin 1) (1 / 4, 1 / 2, 7 / 32) (1 / 16, 0, 0)
      (0, -1 / 16, 0) := by
  obtain ⟨-, -, -, h, -⟩ := isMeridianDisc_diagram (r := r)
  refine ⟨7 / 8, by norm_num, ?_, ?_, ?_⟩
  · show ((1 / 4, 1 / 2, 7 / 32) : ℝ × ℝ × ℝ) = flipHeight (arc (1 - 7 / 8))
    rw [arc_of_le (by norm_num)]
    norm_num [flipHeight]
  · intro x y hxy hmem
    refine h x y hxy (Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩))
    rcases hmem with hmem | hmem
    · obtain ⟨_, ⟨ρ, rfl⟩, s, hs, hs'⟩ := hmem
      refine ⟨1 - s, ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩, injective_flipHeight ?_⟩
      refine hs'.trans ?_
      ext <;> simp [flipHeight]
      norm_num
    · obtain ⟨_, ⟨c, rfl⟩, _⟩ := hmem
      exact c.elim0
  · show 0 < det3 (1 / 16, 0, 0) (0, -1 / 16, 0) (outward true • deriv coArc (7 / 8))
    rw [deriv_coArc, deriv_arc_of_le (by norm_num)]
    norm_num [det3, outward]

/-- At an odd level the degree of `V_0` is zero. -/
theorem sphereRightMark_degree_eq_zero (hr : Odd r) : (sphereRightMark r).degree = 0 := by
  obtain ⟨n, rfl⟩ := hr
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨n, by simp [mul_comm]⟩

namespace Model

variable (B : Model)

variable (r) in
/-- The ribbon graph of the unit ball read backwards: the arc upside down, carried into the ball
with the opposite orientation by the embedding of the tube. -/
def coGraph : CobordismGraph (S := sphere r 0) (S' := DecoratedSurface.empty r) B.W.reverse where
  bottom := topBoundary r
  top := Boundary.empty
  diagram := coDiagram r
  nhd := flipHeight ⁻¹' tubeNhd
  chart _ := B.chart ∘ flipHeight
  isOpen_nhd := isOpen_tubeNhd.preimage contDiff_flipHeight.continuous
  support_subset_nhd p hp := by
    rw [support_coDiagram_inter_openCube] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    exact flipHeight_coArc_mem_tubeNhd hs
  contMDiffOn_chart _ :=
    B.contMDiffOn_chart.comp contDiff_flipHeight.contMDiff.contMDiffOn fun _ hq => hq
  injOn_chart _ p hp q hq h := injective_flipHeight (B.injOn_chart hp hq h)
  preservesAt_chart _ p hp :=
    Manifold.Orientation.PreservesAt.comp (B.preservesAt_chart hp).neg
      (preservesAt_neg_flipHeight p)
      ((B.contMDiffOn_chart.contMDiffAt (isOpen_tubeNhd.mem_nhds hp)).mdifferentiableAt (by simp))
      (contDiff_flipHeight.contMDiff.mdifferentiableAt (by simp))
  bottom_end := by
    have hne : (flipHeight ⁻¹' tubeNhd).Nonempty :=
      ⟨_, flipHeight_coArc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
    rintro a (rfl | rfl)
    · exact ⟨sphereRightMark r, Or.inl (Or.inr rfl), hne, B.isProductEnd_right.flipHeight⟩
    · exact ⟨sphereLeftMark r, Or.inl (Or.inl rfl), hne, B.isProductEnd_left.flipHeight⟩
  marks_bottom := by
    have hne : (flipHeight ⁻¹' tubeNhd).Nonempty :=
      ⟨_, flipHeight_coArc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
    rintro p ((rfl | rfl) | ⟨h, -⟩)
    · exact ⟨_, Or.inr rfl, hne, B.isProductEnd_left.flipHeight⟩
    · exact ⟨_, Or.inl rfl, hne, B.isProductEnd_right.flipHeight⟩
    · exact (h rfl).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := (Set.notMem_empty p hp).elim

/-- The points of the graph read backwards are those of the graph of the unit ball. -/
theorem support_coGraph : (B.coGraph r).support = (B.graph r).support := by
  have h : coArc '' Ioo 0 1 = flipHeight '' (arc '' Ioo (0 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [coArc]⟩
  have hne : (flipHeight ⁻¹' tubeNhd).Nonempty :=
    ⟨_, flipHeight_coArc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
  have hne' : tubeNhd.Nonempty := ⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
  have e₁ : (⋃ h, (B.coGraph r).chart h '' ((B.coGraph r).diagram.support ∩ openCube)) =
      B.chart '' (arc '' Ioo 0 1) := by
    have : Nonempty (B.coGraph r).nhd.Nonempty := ⟨hne⟩
    refine (iUnion_const ((B.chart ∘ flipHeight) '' ((coDiagram r).support ∩ openCube))).trans ?_
    rw [support_coDiagram_inter_openCube, h, ← image_comp]
    exact image_congr fun p _ => congrArg B.chart (flipHeight_flipHeight p)
  have e₂ : (⋃ h, (B.graph r).chart h '' ((B.graph r).diagram.support ∩ openCube)) =
      B.chart '' (arc '' Ioo 0 1) := by
    have : Nonempty (B.graph r).nhd.Nonempty := ⟨hne'⟩
    refine (iUnion_const (B.chart '' ((diagram r).support ∩ openCube))).trans ?_
    rw [support_diagram_inter_openCube]
  refine (congrArg (fun t => t ∪ B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) ∪
      B.W.inEnd '' (MarkedPoint.pt '' (DecoratedSurface.empty r).marks)) e₁).trans
    ((union_right_comm _ _ _).trans ?_)
  exact (congrArg (fun t => t ∪ B.W.inEnd '' (MarkedPoint.pt '' (DecoratedSurface.empty r).marks) ∪
      B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks)) e₂).symm

/-- At an odd level the class of the unit ball is zero. -/
theorem cohomologyClass_eq_zero (hr : Odd r) : B.cohomologyClass r = 0 := by
  rw [cohomologyClass, sphereRightMark_degree_eq_zero hr]
  exact windingClass_zero _ _ _ _

/-- At an odd level the class of `Ŝ_0` is zero. -/
theorem sphere_cohomologyClass_eq_zero (hr : Odd r) : (sphere r 0).cohomologyClass = 0 := by
  obtain ⟨B⟩ := nonempty_model
  obtain ⟨j, hT, -, hj⟩ := B.restrict_out (r := r)
  rw [B.cohomologyClass_eq_zero hr, map_zero] at hj
  exact hj.symm

variable (r) in
/-- At an odd level, the **unit ball read backwards**: a decorated cobordism from `Ŝ_0` to the
empty surface with the arc upside down, the zero class and the weight `n`. -/
def coCobordism (hr : Odd r) (n : ℤ) :
    DecoratedCobordism (sphere r 0) (DecoratedSurface.empty r) where
  toBordismB := B.W.reverse
  graph := B.coGraph r
  cohomologyClass := 0
  restrict_in := by
    have h : ∀ x : ↥(MarkedPoint.pt '' sphereMarks r 0)ᶜ,
        B.W.outEnd x.1 ∉ (B.coGraph r).support := fun x =>
      B.support_coGraph (r := r) ▸ B.outEnd_notMem_support x.2
    exact ⟨⟨fun x => ⟨B.W.outEnd x.1, h x⟩,
        (B.W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun x hx => Or.inl ⟨x.1, hx, rfl⟩, fun _ => rfl,
      (map_zero _).trans (sphere_cohomologyClass_eq_zero hr).symm⟩
  restrict_out :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  compatible ρ := by
    have hρ : ρ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ρ 0
    subst hρ
    have hnhd : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → ((1 / 4, 1 / 2, 7 / 32) : ℝ × ℝ × ℝ) +
        a • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ) ∈
          flipHeight ⁻¹' tubeNhd := fun a b h => by
      have e := meridianDisc_mem_tubeNhd h
      show flipHeight _ ∈ tubeNhd
      convert e using 1
      ext <;> simp [flipHeight]
      norm_num
    have hmem : ∀ t : ℝ, B.chart (flipHeight (((1 / 4, 1 / 2, 7 / 32) : ℝ × ℝ × ℝ) +
        Real.cos (2 * Real.pi * t) • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ))) ∈
          ((B.coGraph r).support)ᶜ := fun t => by
      rw [B.support_coGraph]
      have e : flipHeight (((1 / 4, 1 / 2, 7 / 32) : ℝ × ℝ × ℝ) +
          Real.cos (2 * Real.pi * t) • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
          Real.sin (2 * Real.pi * t) • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ)) =
          ((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) +
            Real.cos (2 * Real.pi * t) • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
            Real.sin (2 * Real.pi * t) • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ) := by
        simp [flipHeight]
        norm_num
      rw [e]
      exact B.chart_meridianCircle_notMem (r := r) t
    let γ : C(unitInterval, ↥((B.coGraph r).support)ᶜ) :=
      ⟨fun t => ⟨_, hmem t⟩, Continuous.subtype_mk
        (B.contMDiffOn_chart.continuousOn.comp_continuous
          (contDiff_flipHeight.continuous.comp (by fun_prop))
          fun t => hnhd _ _ (Real.cos_sq_add_sin_sq _).le) _⟩
    refine ⟨⟨_, flipHeight_coArc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩, (1 / 4, 1 / 2, 7 / 32),
      (1 / 16, 0, 0), (0, -1 / 16, 0), ⟨_, hmem 0⟩,
      ⟨γ, rfl, Subtype.ext (by show B.chart _ = B.chart _; simp)⟩,
      isMeridianDisc_coDiagram, hnhd, fun t => rfl, ?_⟩
    rw [map_zero, neg_zero]
    have hd := (sphereRightMark r).hasDegree
    rwa [sphereRightMark_degree_eq_zero hr] at hd
  weight := n
  admissible x hx := by
    have := B.connectedSpace
    obtain ⟨y⟩ : Nonempty (ClosedOrientedManifold.sphere 2).carrier := ⟨rightPole⟩
    refine absurd hx (not_disjoint_iff.2 ⟨B.W.reverse.inEnd y, ?_, mem_range_self y⟩)
    show B.W.reverse.inEnd y ∈ connectedComponent x
    exact (PreconnectedSpace.connectedComponent_eq_univ (X := B.W.carrier) x).symm ▸ mem_univ _

end Model

end UnitBall

end CGP
