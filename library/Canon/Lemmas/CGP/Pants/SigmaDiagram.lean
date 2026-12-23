/-
The drawing of the graph of the pants with non-zero exponents.
-/
import Canon.Lemmas.CGP.Pants.Diagram
import Canon.Lemmas.CGP.Pants.SigmaChart
import Canon.Lemmas.QuantumGroup.UnrolledSigma

/-!
# The drawing of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}`

For non-zero `k`, `l` and `k + l` the graph of the pants is drawn with six ribbons and one
coupon: the three ribbons coloured by `V_0` of the drawing for `k = l = 0`, in the plane of
second coordinate `1/2`, and the tree of the ribbons coloured by `σ^k`, `σ^l`, `σ^{k+l}` and the
coupon, in the plane of second coordinate `1/8`.

## Main definitions and results

* `CGP.Pants.sigmaDiagram`: the diagram.
* `CGP.Pants.mem_support_sigmaDiagram`: its points.
* `CGP.Pants.sigmaStrand_mem_openCube_iff`: the points of the ribbons in the open cube.
* `CGP.Pants.isMeridianDisc_sigma`: small meridian discs of the three ribbons at the
  coupon.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Pants

/-- The six curves of the drawing. -/
def sigmaStrand (ρ : Fin 6) (s : ℝ) : ℝ × ℝ × ℝ :=
  ![strand 0 s, strand 1 s, strand 2 s, sigmaArcL s, sigmaArcR s, sigmaArcT s] ρ

/-- The framing vectors of the six ribbons. -/
def sigmaFraming (ρ : Fin 6) : ℝ × ℝ × ℝ :=
  ![((0, -1, 0) : ℝ × ℝ × ℝ), (0, -1, 0), (0, -1, 0), (0, -1, 0), (0, -1, 0), (0, -4, 0)] ρ

/-- The parameters of the points of the six ribbons in the open cube. -/
def sigmaInterval (ρ : Fin 6) : Set ℝ :=
  ![Ioo (0 : ℝ) 1, Ioo 0 1, Ioo 0 1, Ioc 0 1, Ioc 0 1, Ico 0 1] ρ

/-- The legs of the coupon: the last ends of the two lower ribbons on its bottom base, in this
order, and the first end of the upper ribbon on its top base. -/
def sigmaLegs (top : Bool) : List (Fin 6 × Bool) :=
  if top then [((5 : Fin 6), false)] else [((3 : Fin 6), true), ((4 : Fin 6), true)]

/-- The ribbon graph of the pants with non-zero exponents. -/
def sigmaGraph : RibbonGraphB where
  ribbons := 6
  coupons := 1
  dir := ![true, true, false, true, true, true]
  annular := fun _ => false
  legs := fun _ top => sigmaLegs top
  legs_nodup := fun _ top => by cases top <;> simp [sigmaLegs]
  legs_disjoint := fun c top c' top' h => by
    cases top <;> cases top' <;>
      first
        | exact (h (Prod.ext (Subsingleton.elim (α := Fin 1) c c') rfl)).elim
        | simp [sigmaLegs]
  annular_not_leg := fun _ _ _ _ h => absurd h (by simp)

/-- The free bases of the graph are those which are no leg of the coupon. -/
theorem sigmaGraph_isFree_iff (b : Fin 6 × Bool) :
    sigmaGraph.IsFree b ↔
      b ≠ ((3 : Fin 6), true) ∧ b ≠ ((4 : Fin 6), true) ∧ b ≠ ((5 : Fin 6), false) := by
  constructor
  · intro h
    have h0 : b ∉ sigmaLegs false := h.2 (0 : Fin 1) false
    have h1 : b ∉ sigmaLegs true := h.2 (0 : Fin 1) true
    simp [sigmaLegs] at h0 h1
    exact ⟨h0.1, h0.2, h1⟩
  · rintro ⟨h3, h4, h5⟩
    refine ⟨rfl, fun _ top => ?_⟩
    show b ∉ sigmaLegs top
    cases top <;> simp [sigmaLegs, h3, h4, h5]

variable (r : ℕ) [NeZero r] (k l j : ℤ)

/-- The points of the bottom face where the drawing ends. -/
def sigmaBottom : Boundary (WeightModuleB r) where
  pts := (bottomBoundary r).pts ∪ {((1 / 4, 1 / 8), (0, -1), sigmaModule r k, true),
    ((3 / 4, 1 / 8), (0, -1), sigmaModule r l, true)}
  finite := (bottomBoundary r).finite.union (toFinite _)
  mem_openSquare := by
    rintro a (h | rfl | rfl)
    · exact (bottomBoundary r).mem_openSquare a h
    all_goals simp only [openSquare, mem_prod, mem_Ioo]; norm_num
  framing_ne_zero := by
    rintro a (h | rfl | rfl)
    · exact (bottomBoundary r).framing_ne_zero a h
    all_goals simp
  position_injective := by
    rintro a ((rfl | rfl | rfl | rfl) | rfl | rfl) b ((rfl | rfl | rfl | rfl) | rfl | rfl) h <;>
      first
      | rfl
      | (simp only [Prod.mk.injEq] at h
         norm_num at h)

/-- The points of the top face where the drawing ends. -/
def sigmaTop : Boundary (WeightModuleB r) where
  pts := (topBoundary r).pts ∪ {((1 / 2, 1 / 8), (0, -4), sigmaModule r j, true)}
  finite := (topBoundary r).finite.union (toFinite _)
  mem_openSquare := by
    rintro a (h | rfl)
    · exact (topBoundary r).mem_openSquare a h
    · simp only [openSquare, mem_prod, mem_Ioo]
      norm_num
  framing_ne_zero := by
    rintro a (h | rfl)
    · exact (topBoundary r).framing_ne_zero a h
    · simp
  position_injective := by
    rintro a ((rfl | rfl) | rfl) b ((rfl | rfl) | rfl) h <;>
      first
      | rfl
      | (simp only [Prod.mk.injEq] at h
         norm_num at h)

/-- The six curves are smooth. -/
theorem contDiff_sigmaStrand (ρ : Fin 6) : ContDiff ℝ ∞ (sigmaStrand ρ) := by
  obtain ⟨hL, hR, hT⟩ := contDiff_sigmaArcs
  fin_cases ρ
  exacts [contDiff_strand 0, contDiff_strand 1, contDiff_strand 2, hL, hR, hT]

/-- The velocities of the three arcs at the coupon and the last coordinate of all of them. -/
theorem deriv_sigmaArcs (s : ℝ) :
    deriv sigmaArcL s = (3 / 16 * deriv (smoothStep (1 / 3) (2 / 3)) s, 0, 1 / 3) ∧
      deriv sigmaArcR s = (-(3 / 16 * deriv (smoothStep (1 / 3) (2 / 3)) s), 0, 1 / 3) ∧
      deriv sigmaArcT s = (0, 0, 1 / 3) := by
  have h : HasDerivAt (smoothStep (1 / 3) (2 / 3)) (deriv (smoothStep (1 / 3) (2 / 3)) s) s :=
    ((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt
  have hz : HasDerivAt (fun t : ℝ => t / 3) (1 / 3) s := (hasDerivAt_id s).div_const 3
  exact ⟨(((h.const_mul (3 / 16)).const_add (1 / 4)).prodMk
      ((hasDerivAt_const s (1 / 8 : ℝ)).prodMk hz)).deriv,
    (((h.const_mul (3 / 16)).const_sub (3 / 4)).prodMk
      ((hasDerivAt_const s (1 / 8 : ℝ)).prodMk hz)).deriv,
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const s (1 / 8 : ℝ)).prodMk (hz.const_add (2 / 3)))).deriv⟩

/-- The framing vectors are nowhere tangent to the ribbons. -/
theorem linearIndependent_sigmaStrand (ρ : Fin 6) (s : ℝ) :
    LinearIndependent ℝ ![deriv (sigmaStrand ρ) s, sigmaFraming ρ] := by
  have key : ∀ (v : ℝ × ℝ × ℝ) (f : ℝ), v.2.2 ≠ 0 → f ≠ 0 →
      LinearIndependent ℝ ![v, ((0, f, 0) : ℝ × ℝ × ℝ)] := by
    intro v f hv hf
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e3 : a * v.2.2 = 0 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
    have ha := (mul_eq_zero.1 e3).resolve_right hv
    have e2 : a * v.2.1 + b * f = 0 := by
      simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
    rw [ha, zero_mul, zero_add] at e2
    exact ⟨ha, (mul_eq_zero.1 e2).resolve_right hf⟩
  obtain ⟨hL, hR, hT⟩ := deriv_sigmaArcs s
  fin_cases ρ
  · exact linearIndependent_deriv_strand 0 s
  · exact linearIndependent_deriv_strand 1 s
  · exact linearIndependent_deriv_strand 2 s
  · show LinearIndependent ℝ ![deriv sigmaArcL s, ((0, -1, 0) : ℝ × ℝ × ℝ)]
    exact key _ _ (by rw [hL]; norm_num) (by norm_num)
  · show LinearIndependent ℝ ![deriv sigmaArcR s, ((0, -1, 0) : ℝ × ℝ × ℝ)]
    exact key _ _ (by rw [hR]; norm_num) (by norm_num)
  · show LinearIndependent ℝ ![deriv sigmaArcT s, ((0, -4, 0) : ℝ × ℝ × ℝ)]
    exact key _ _ (by rw [hT]; norm_num) (by norm_num)

/-- The second coordinate is `1/2` on the first three curves and `1/8` on the tree. -/
theorem sigmaStrand_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ ρ : Fin 3, (strand ρ s).2.1 = 1 / 2) ∧
      (sigmaArcL s).2.1 = 1 / 8 ∧ (sigmaArcR s).2.1 = 1 / 8 ∧ (sigmaArcT s).2.1 = 1 / 8 := by
  refine ⟨fun ρ => ?_, rfl, rfl, rfl⟩
  fin_cases ρ
  exacts [rfl, (capArc_mem hs).2.2.1, rfl]

/-- The six curves are pairwise disjoint and none meets itself. -/
theorem sigmaStrand_injOn {ρ ρ' : Fin 6} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : sigmaStrand ρ s = sigmaStrand ρ' s') : ρ = ρ' ∧ s = s' := by
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  obtain ⟨h0, -, -, -⟩ := sigmaStrand_snd hs
  obtain ⟨h0', -, -, -⟩ := sigmaStrand_snd hs'
  have ha := smoothStep_nonneg (1 / 3) (2 / 3) s
  have hb := smoothStep_le_one (1 / 3) (2 / 3) s
  have ha' := smoothStep_nonneg (1 / 3) (2 / 3) s'
  have hb' := smoothStep_le_one (1 / 3) (2 / 3) s'
  obtain ⟨a0, a1⟩ := hs
  obtain ⟨b0, b1⟩ := hs'
  fin_cases ρ <;> fin_cases ρ' <;>
    simp only [sigmaStrand, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h hx hy hz ⊢ <;>
    first
    | (rw [h0] at hy; simp only [sigmaArcL, sigmaArcR, sigmaArcT] at hy; norm_num at hy)
    | (rw [h0'] at hy; simp only [sigmaArcL, sigmaArcR, sigmaArcT] at hy; norm_num at hy)
    | (simp only [sigmaArcL, sigmaArcR, sigmaArcT] at hx hz
       refine ⟨?_, by linarith⟩
       first | trivial | rfl | (exfalso; linarith))
    | (obtain ⟨e1, e2⟩ := strand_injOn ⟨a0, a1⟩ ⟨b0, b1⟩ h
       refine ⟨?_, e2⟩
       trivial)

/-- A curve meets the coupon only at an attached end. -/
theorem sigmaStrand_plaque {ρ : Fin 6} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : sigmaStrand ρ s = sigmaPlaque q) :
    ∃ e top, (ρ, e) ∈ sigmaLegs top ∧ s = level e ∧ q.2 = level top := by
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  obtain ⟨h0, -, -, -⟩ := sigmaStrand_snd hs
  obtain ⟨a0, a1⟩ := hs
  obtain ⟨-, q0, q1⟩ := hq
  fin_cases ρ <;>
    simp only [sigmaStrand, sigmaPlaque, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at hy hz ⊢
  · rw [h0] at hy; norm_num at hy
  · rw [h0] at hy; norm_num at hy
  · rw [h0] at hy; norm_num at hy
  · simp only [sigmaArcL] at hz
    exact ⟨true, false, by simp [sigmaLegs], by simp [level]; linarith, by simp [level]; linarith⟩
  · simp only [sigmaArcR] at hz
    exact ⟨true, false, by simp [sigmaLegs], by simp [level]; linarith, by simp [level]; linarith⟩
  · simp only [sigmaArcT] at hz
    exact ⟨false, true, by simp [sigmaLegs], by simp [level]; linarith, by simp [level]; linarith⟩

/-- A point of a curve lies in the open cube exactly for the parameters of
`CGP.Pants.sigmaInterval`. -/
theorem sigmaStrand_mem_openCube_iff {ρ : Fin 6} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sigmaStrand ρ s ∈ openCube ↔ s ∈ sigmaInterval ρ := by
  have ha := smoothStep_nonneg (1 / 3) (2 / 3) s
  have hb := smoothStep_le_one (1 / 3) (2 / 3) s
  fin_cases ρ
  · exact vertical_mem_openCube_iff (by norm_num) (by norm_num)
  · exact capArc_mem_openCube_iff hs
  · exact vertical_mem_openCube_iff (by norm_num) (by norm_num)
  all_goals
    constructor
    · intro h
      have h1 := h.2.1
      have h2 := h.2.2
      simp only [sigmaStrand, sigmaArcL, sigmaArcR, sigmaArcT, sigmaInterval, Fin.reduceFinMk,
        Matrix.cons_val, mem_Ioc, mem_Ico] at h1 h2 ⊢
      constructor <;> linarith [hs.1, hs.2]
    · intro h
      simp only [sigmaInterval, Fin.reduceFinMk, Matrix.cons_val, mem_Ioc, mem_Ico] at h
      simp only [sigmaStrand, sigmaArcL, sigmaArcR, sigmaArcT, Fin.reduceFinMk, Matrix.cons_val]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [h.1, h.2]

/-- The square of the coupon lies in the open cube. -/
theorem sigmaPlaque_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    sigmaPlaque q ∈ openCube := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [sigmaPlaque] <;> linarith

/-- The derivative of the square of the coupon. -/
theorem fderiv_sigmaPlaque (q u : ℝ × ℝ) :
    fderiv ℝ sigmaPlaque q u = (1 / 4 * u.1, 0, 1 / 3 * u.2) := by
  have h : sigmaPlaque = fun q : ℝ × ℝ => (3 / 8 + 1 / 4 * q.1, (1 / 8 : ℝ), 1 / 3 + 1 / 3 * q.2) := by
    funext q
    simp only [sigmaPlaque, Prod.mk.injEq]
    exact ⟨by ring, trivial, by ring⟩
  have hd : HasFDerivAt sigmaPlaque (((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    rw [h]
    exact ((hasFDerivAt_fst.const_mul (1 / 4 : ℝ)).const_add (3 / 8)).prodMk
      ((hasFDerivAt_const (1 / 8 : ℝ) q).prodMk
        ((hasFDerivAt_snd.const_mul (1 / 3 : ℝ)).const_add (1 / 3)))
  rw [hd.fderiv]
  simp

/-- The colours of the six ribbons. -/
def sigmaColour (ρ : Fin 6) : WeightModuleB r :=
  ![typicalModule r 0, typicalModule r 0, typicalModule r 0, sigmaModule r k, sigmaModule r l,
    sigmaModule r j] ρ

/-- The colour of the coupon as a morphism between the colours of its two bases. -/
def sigmaCouponColour (h : j = k + l) (c : Fin sigmaGraph.coupons) :
    sigmaGraph.baseColour (sigmaColour r k l j) c false ⟶
      sigmaGraph.baseColour (sigmaColour r k l j) c true :=
  (WeightModuleB.sigmaTensorIso k l j h).hom

/-- **The ribbon diagram of the pants** for non-zero `k`, `l` and `j = k + l`. -/
def sigmaDiagram (h : j = k + l) : Diagram (sigmaBottom r k l) (sigmaTop r j) where
  graph := sigmaGraph
  colouring := ⟨sigmaColour r k l j, sigmaCouponColour r k l j h⟩
  strand := sigmaStrand
  framing := fun ρ _ => sigmaFraming ρ
  plaque := fun _ => sigmaPlaque
  boundary_covered := by
    have e0 : ∀ s : ℝ, s ≤ 1 / 3 → smoothStep (1 / 3) (2 / 3) s = 0 := fun s hs =>
      smoothStep_of_le (by norm_num) hs
    intro top a ha
    cases top
    · rcases ha with (rfl | rfl | rfl | rfl) | rfl | rfl
      · exact ⟨((0 : Fin 6), false), (sigmaGraph_isFree_iff ((0 : Fin 6), false)).2 (by simp), rfl⟩
      · exact ⟨((1 : Fin 6), true), (sigmaGraph_isFree_iff ((1 : Fin 6), true)).2 (by simp), capArc_one⟩
      · exact ⟨((1 : Fin 6), false), (sigmaGraph_isFree_iff ((1 : Fin 6), false)).2 (by simp), capArc_zero⟩
      · exact ⟨((2 : Fin 6), false), (sigmaGraph_isFree_iff ((2 : Fin 6), false)).2 (by simp), rfl⟩
      · refine ⟨((3 : Fin 6), false), (sigmaGraph_isFree_iff ((3 : Fin 6), false)).2 (by simp), ?_⟩
        show sigmaArcL 0 = _
        rw [sigmaArcL, e0 0 (by norm_num)]
        norm_num [level]
      · refine ⟨((4 : Fin 6), false), (sigmaGraph_isFree_iff ((4 : Fin 6), false)).2 (by simp), ?_⟩
        show sigmaArcR 0 = _
        rw [sigmaArcR, e0 0 (by norm_num)]
        norm_num [level]
    · rcases ha with (rfl | rfl) | rfl
      · exact ⟨((0 : Fin 6), true), (sigmaGraph_isFree_iff ((0 : Fin 6), true)).2 (by simp), rfl⟩
      · exact ⟨((2 : Fin 6), true), (sigmaGraph_isFree_iff ((2 : Fin 6), true)).2 (by simp), rfl⟩
      · refine ⟨((5 : Fin 6), true), (sigmaGraph_isFree_iff ((5 : Fin 6), true)).2 (by simp), ?_⟩
        show sigmaArcT 1 = _
        norm_num [sigmaArcT, level]
  plaque_upward := fun _ q _ => by
    rw [fderiv_sigmaPlaque]
    norm_num
  strand_contDiff := contDiff_sigmaStrand
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_sigmaPlaque
  framing_independent := fun ρ s _ => linearIndependent_sigmaStrand ρ s
  plaque_immersion := by
    intro _ q _ u u' h
    rw [fderiv_sigmaPlaque, fderiv_sigmaPlaque] at h
    have h1 : 1 / 4 * u.1 = 1 / 4 * u'.1 := congrArg Prod.fst h
    have h2 : 1 / 3 * u.2 = 1 / 3 * u'.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    exact Prod.ext (by linarith) (by linarith)
  annular_periodic := fun ρ hρ => absurd hρ (by simp [sigmaGraph])
  strand_injective := fun ρ ρ' s s' hs hs' h => by
    obtain ⟨h1, h2⟩ := sigmaStrand_injOn hs hs' h
    exact ⟨h1, Or.inl h2⟩
  plaque_injective := fun c c' q q' _ _ h => by
    have h1 : 3 / 8 + q.1 / 4 = 3 / 8 + q'.1 / 4 := congrArg Prod.fst h
    have h2 : 1 / 3 + q.2 / 3 = 1 / 3 + q'.2 / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    exact ⟨Subsingleton.elim (α := Fin 1) c c', Prod.ext (by linarith) (by linarith)⟩
  strand_plaque := fun ρ _ s q hs hq h => sigmaStrand_plaque hs hq h
  legs_attached := by
    have e1 : smoothStep (1 / 3) (2 / 3) 1 = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
    have d1 : deriv (smoothStep (1 / 3) (2 / 3)) 1 = 0 :=
      deriv_smoothStep_of_gt (by norm_num) (by norm_num)
    intro _ top
    cases top
    · refine ⟨[1 / 4, 3 / 4], by norm_num [List.sortedLT_iff_pairwise],
        fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · norm_num
          · rcases List.mem_singleton.1 hx with rfl
            norm_num,
        List.Forall₂.cons ⟨?_, ⟨0, 1, one_pos, ?_⟩, ?_⟩
          (List.Forall₂.cons ⟨?_, ⟨0, 1, one_pos, ?_⟩, ?_⟩ List.Forall₂.nil)⟩
      · show sigmaArcL 1 = _
        rw [sigmaArcL, e1]
        norm_num [sigmaPlaque, level]
      · show -outward true • deriv sigmaArcL 1 = _
        rw [(deriv_sigmaArcs 1).1, d1, fderiv_sigmaPlaque, fderiv_sigmaPlaque]
        norm_num [outward]
      · show 0 < det3 _ _ ((0, -1, 0) : ℝ × ℝ × ℝ)
        rw [fderiv_sigmaPlaque, fderiv_sigmaPlaque]
        norm_num [det3]
      · show sigmaArcR 1 = _
        rw [sigmaArcR, e1]
        norm_num [sigmaPlaque, level]
      · show -outward true • deriv sigmaArcR 1 = _
        rw [(deriv_sigmaArcs 1).2.1, d1, fderiv_sigmaPlaque, fderiv_sigmaPlaque]
        norm_num [outward]
      · show 0 < det3 _ _ ((0, -1, 0) : ℝ × ℝ × ℝ)
        rw [fderiv_sigmaPlaque, fderiv_sigmaPlaque]
        norm_num [det3]
    · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise],
        fun x hx => by
          rcases List.mem_singleton.1 hx with rfl
          norm_num,
        List.Forall₂.cons ⟨?_, ⟨0, 1, one_pos, ?_⟩, ?_⟩ List.Forall₂.nil⟩
      · show sigmaArcT 0 = _
        norm_num [sigmaArcT, sigmaPlaque, level]
      · show -outward false • deriv sigmaArcT 0 = _
        rw [(deriv_sigmaArcs 0).2.2, fderiv_sigmaPlaque, fderiv_sigmaPlaque]
        norm_num [outward]
      · show 0 < det3 _ _ ((0, -4, 0) : ℝ × ℝ × ℝ)
        rw [fderiv_sigmaPlaque, fderiv_sigmaPlaque]
        norm_num [det3]
  strand_mem_openCube := by
    intro ρ s hs hfree
    change Fin 6 at ρ
    rw [sigmaStrand_mem_openCube_iff hs]
    have h0 : sigmaGraph.IsFree (ρ, false) → 0 < s := fun hf =>
      lt_of_le_of_ne hs.1 (Ne.symm (hfree false hf))
    have h1 : sigmaGraph.IsFree (ρ, true) → s < 1 := fun hf =>
      lt_of_le_of_ne hs.2 (hfree true hf)
    have h0 := fun hf => h0 ((sigmaGraph_isFree_iff (ρ, false)).2 hf)
    have h1 := fun hf => h1 ((sigmaGraph_isFree_iff (ρ, true)).2 hf)
    fin_cases ρ <;> simp [sigmaInterval] at h0 h1 ⊢ <;> simp_all [hs.1, hs.2]
  plaque_mem_openCube := fun _ q hq => sigmaPlaque_mem_openCube hq
  free_end := by
    have h0 : Iio (1 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    have h1 : Ioi (3 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    have e0 : ∀ s : ℝ, s ≤ 1 / 3 → smoothStep (1 / 3) (2 / 3) s = 0 := fun s hs =>
      smoothStep_of_le (by norm_num) hs
    rintro ⟨ρ, e⟩ hf
    change Fin 6 at ρ
    have hf := (sigmaGraph_isFree_iff (ρ, e)).1 hf
    fin_cases ρ <;> cases e
    · exact ⟨false, ((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true), Or.inl (Or.inl rfl), rfl,
        rfl, rfl, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨true, ((1 / 8, 1 / 2), (0, -1), typicalModule r 0, true), Or.inl (Or.inl rfl), rfl,
        rfl, rfl, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨false, ((5 / 8, 1 / 2), (0, -1), typicalModule r 0, true),
        Or.inl (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl, capArc_zero, rfl, ?_⟩
      filter_upwards [h0] with s hs
      show (capArc s).1 = 5 / 8 ∧ (capArc s).2.1 = 1 / 2 ∧ _
      rw [capArc_of_le (le_of_lt hs)]
      exact ⟨rfl, rfl, rfl⟩
    · refine ⟨false, ((3 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        Or.inl (Or.inr (Or.inl rfl)), rfl, rfl, capArc_one, rfl, ?_⟩
      filter_upwards [h1] with s hs
      show (capArc s).1 = 3 / 8 ∧ (capArc s).2.1 = 1 / 2 ∧ _
      rw [capArc_of_ge (le_of_lt hs)]
      exact ⟨rfl, rfl, rfl⟩
    · exact ⟨false, ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false),
        Or.inl (Or.inr (Or.inr (Or.inr rfl))), rfl, rfl, rfl, rfl,
        Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨true, ((7 / 8, 1 / 2), (0, -1), typicalModule r 0, false), Or.inl (Or.inr rfl), rfl,
        rfl, rfl, rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨false, ((1 / 4, 1 / 8), (0, -1), sigmaModule r k, true),
        Or.inr (Or.inl rfl), rfl, rfl, ?_, rfl, ?_⟩
      · show sigmaArcL 0 = _
        rw [sigmaArcL, e0 0 (by norm_num)]
        norm_num [level]
      · filter_upwards [h0] with s hs
        show (sigmaArcL s).1 = 1 / 4 ∧ _ ∧ _
        rw [sigmaArcL, e0 s (by linarith [show s < 1 / 4 from hs])]
        exact ⟨by norm_num, rfl, rfl⟩
    · simp at hf
    · refine ⟨false, ((3 / 4, 1 / 8), (0, -1), sigmaModule r l, true),
        Or.inr (Or.inr rfl), rfl, rfl, ?_, rfl, ?_⟩
      · show sigmaArcR 0 = _
        rw [sigmaArcR, e0 0 (by norm_num)]
        norm_num [level]
      · filter_upwards [h0] with s hs
        show (sigmaArcR s).1 = 3 / 4 ∧ _ ∧ _
        rw [sigmaArcR, e0 s (by linarith [show s < 1 / 4 from hs])]
        exact ⟨by norm_num, rfl, rfl⟩
    · simp at hf
    · simp at hf
    · refine ⟨true, ((1 / 2, 1 / 8), (0, -4), sigmaModule r j, true), Or.inr rfl, rfl, rfl, ?_,
        rfl, Filter.Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩⟩
      show sigmaArcT 1 = _
      norm_num [sigmaArcT, level]

variable {r k l j}

/-- A point of the diagram is a point of the drawing for `k = l = 0` of second coordinate `1/2`
or a point of the tree. -/
theorem mem_support_sigmaDiagram {h : j = k + l} {p : ℝ × ℝ × ℝ} :
    p ∈ (sigmaDiagram r k l j h).support ↔
      (∃ (ρ : Fin 3) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ strand ρ s = p) ∨ p ∈ sigmaTree := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨-, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
      change Fin 6 at ρ
      show _ ∨ sigmaStrand ρ s ∈ sigmaTree
      fin_cases ρ
      · exact Or.inl ⟨0, s, hs, rfl⟩
      · exact Or.inl ⟨1, s, hs, rfl⟩
      · exact Or.inl ⟨2, s, hs, rfl⟩
      · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨s, hs, rfl⟩))
    · obtain ⟨-, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
      exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  · rintro (⟨ρ, s, hs, rfl⟩ |
      (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨q, hq, rfl⟩))
    · fin_cases ρ
      · exact Or.inl (mem_iUnion.2 ⟨(0 : Fin 6), s, hs, rfl⟩)
      · exact Or.inl (mem_iUnion.2 ⟨(1 : Fin 6), s, hs, rfl⟩)
      · exact Or.inl (mem_iUnion.2 ⟨(2 : Fin 6), s, hs, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨(3 : Fin 6), s, hs, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨(4 : Fin 6), s, hs, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨(5 : Fin 6), s, hs, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩)

/-- A meridian disc of a ribbon coloured by `V_0` in the drawing for `k = l = 0` which stays at
second coordinates above `1/4` is one in the larger drawing. -/
theorem isMeridianDisc_sigmaDiagram_of_strand {h : j = k + l} {ρ : Fin 3} {ρ' : Fin 6}
    (hρ : sigmaStrand ρ' = strand ρ) (hdir : sigmaGraph.dir ρ' = pantsGraph.dir ρ)
    {p u v : ℝ × ℝ × ℝ} (hd : (diagram r).IsMeridianDisc ρ p u v)
    (hy : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → 1 / 4 < (p + x • u + y • v).2.1) :
    (sigmaDiagram r k l j h).IsMeridianDisc ρ' p u v := by
  obtain ⟨s, hs, hp, hmeet, hdet⟩ := hd
  refine ⟨s, hs, hp.trans (congrFun hρ s).symm, fun x y hxy hmem => ?_, ?_⟩
  · rcases mem_support_sigmaDiagram.1 hmem with ⟨τ, t, ht, he⟩ | hT
    · refine hmeet x y hxy (Or.inl (mem_iUnion.2 ⟨τ, t, ht, he⟩))
    · have h1 := hy x y hxy
      rw [(sigmaTree_cases hT).1] at h1
      norm_num at h1
  · show 0 < det3 u v (outward (sigmaGraph.dir ρ') • deriv (sigmaStrand ρ') s)
    rw [hdir, hρ]
    exact hdet

/-- **Small meridian discs of the three ribbons at the coupon**: at the parameter `1/6` of the
lower ribbons and at `1/2` of the upper one, the horizontal disc of any radius up to `1/32`. -/
theorem isMeridianDisc_sigma {h : j = k + l} {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 32) :
    (sigmaDiagram r k l j h).IsMeridianDisc (3 : Fin 6) (1 / 4, 1 / 8, 1 / 18) (-e, 0, 0)
        (0, -e, 0) ∧
      (sigmaDiagram r k l j h).IsMeridianDisc (4 : Fin 6) (3 / 4, 1 / 8, 1 / 18) (-e, 0, 0)
        (0, -e, 0) ∧
      (sigmaDiagram r k l j h).IsMeridianDisc (5 : Fin 6) (1 / 2, 1 / 8, 5 / 6) (-e, 0, 0)
        (0, -e, 0) := by
  have e6 : smoothStep (1 / 3) (2 / 3) (1 / 6) = 0 :=
    smoothStep_of_le (by norm_num) (by norm_num)
  have hmeet : ∀ x₀ z₀ : ℝ,
      (∀ p ∈ sigmaTree, p.2.2 = z₀ → |p.1 - x₀| ≤ 1 / 32 → p.1 = x₀) →
      ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
        ((x₀, 1 / 8, z₀) : ℝ × ℝ × ℝ) + x • ((-e, 0, 0) : ℝ × ℝ × ℝ) +
            y • ((0, -e, 0) : ℝ × ℝ × ℝ) ∈ (sigmaDiagram r k l j h).support →
          x = 0 ∧ y = 0 := by
    intro x₀ z₀ hT x y hxy hmem
    have hx : |x| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hy : |y| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hpt : ((x₀, 1 / 8, z₀) : ℝ × ℝ × ℝ) + x • ((-e, 0, 0) : ℝ × ℝ × ℝ) +
        y • ((0, -e, 0) : ℝ × ℝ × ℝ) = (x₀ - x * e, 1 / 8 - y * e, z₀) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    rw [hpt] at hmem
    have hye : |y * e| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos he]
      nlinarith [abs_nonneg y]
    rcases mem_support_sigmaDiagram.1 hmem with ⟨τ, t, ht, heq⟩ | hmT
    · have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
      rw [(sigmaStrand_snd ht).1 τ] at h1
      simp only at h1
      linarith [(abs_le.1 hye).1]
    · have h1 : (1 / 8 : ℝ) - y * e = 1 / 8 := (sigmaTree_cases hmT).1
      have h2 : x₀ - x * e = x₀ := hT _ hmT rfl (by
        show |x₀ - x * e - x₀| ≤ 1 / 32
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos he]
        nlinarith [abs_nonneg x])
      exact ⟨(mul_eq_zero.1 (by linarith : x * e = 0)).resolve_right he.ne',
        (mul_eq_zero.1 (by linarith : y * e = 0)).resolve_right he.ne'⟩
  refine ⟨⟨1 / 6, by norm_num, ?_, hmeet _ _ ?_, ?_⟩, ⟨1 / 6, by norm_num, ?_, hmeet _ _ ?_, ?_⟩,
    ⟨1 / 2, by norm_num, ?_, hmeet _ _ ?_, ?_⟩⟩
  · show _ = sigmaArcL (1 / 6)
    rw [sigmaArcL, e6]
    norm_num
  · intro p hp hz hx
    obtain ⟨-, -, -, -, -, h | ⟨-, h | h⟩ | ⟨h, -⟩⟩ := sigmaTree_cases hp
    · rw [hz] at h; norm_num at h
    · exact h
    · rw [h] at hx; norm_num at hx
    · rw [hz] at h; norm_num at h
  · show 0 < det3 _ _ (outward true • deriv sigmaArcL (1 / 6))
    rw [(deriv_sigmaArcs _).1]
    simp only [outward, det3]
    norm_num
    positivity
  · show _ = sigmaArcR (1 / 6)
    rw [sigmaArcR, e6]
    norm_num
  · intro p hp hz hx
    obtain ⟨-, -, -, -, -, h | ⟨-, h | h⟩ | ⟨h, -⟩⟩ := sigmaTree_cases hp
    · rw [hz] at h; norm_num at h
    · rw [h] at hx; norm_num at hx
    · exact h
    · rw [hz] at h; norm_num at h
  · show 0 < det3 _ _ (outward true • deriv sigmaArcR (1 / 6))
    rw [(deriv_sigmaArcs _).2.1]
    simp only [outward, det3]
    norm_num
    positivity
  · show _ = sigmaArcT (1 / 2)
    norm_num [sigmaArcT]
  · intro p hp hz hx
    rcases sigmaTree_high hp with h | ⟨h, -⟩ | h
    · rw [hz] at h; norm_num at h
    · rw [hz] at h; norm_num at h
    · exact h
  · show 0 < det3 _ _ (outward true • deriv sigmaArcT (1 / 2))
    rw [(deriv_sigmaArcs _).2.2]
    simp only [outward, det3]
    norm_num
    positivity

end CGP.Pants
