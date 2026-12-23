/-
Two maps to three-space without zeros whose cochains differ by a coboundary.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.CapClass
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Mathlib.Topology.PartitionOfUnity

/-!
# Maps without zeros with cohomologous cochains

Let `G` and `G'` be maps of a compact three-manifold to `ℝ × ℂ` without zeros whose cochains differ
by the coboundary of `η`.  Over a small ball both lift to spinors, and the turns of the one lift,
less those of the other and the values of `η`, are the differences of a function, as a ball has no
first cohomology.  For two balls the difference of these functions is continuous, so with a
partition of unity they give one function by which the lifts of `G'` can be turned: then the pairs
that carry the spinors of `G` to those of `G'` form a continuous family.

## Main definitions

* `SpinorCocycle.LocalTurn`: lifts over an open set with such a function.

## Main results

* `SpinorCocycle.exists_localTurn`: they exist near every point.
* `SpinorCocycle.exists_relativePair`: the family of pairs.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex PoleDegree EulerVect
  FloerAnalysis.SpinClass
open scoped Real Topology

noncomputable section

namespace SpinorCocycle

variable {N : Type} [TopologicalSpace N]

/-- Unit lifts of `G` and `G'` over an open set, and a function whose differences are the turns of
the two lifts corrected by `η`. -/
structure LocalTurn (G G' : C(N, ℝ × ℂ)) (η : singularCochain N ℤ 1) (U : Set N)
    (s t : N → ℂ × ℂ) (θ : N → ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The first lift. -/
  fst : IsLift G s U
  /-- The second lift. -/
  snd : IsLift G' t U
  /-- The first lift has length one. -/
  normSq_fst : ∀ y ∈ U, Complex.normSq (s y).1 + Complex.normSq (s y).2 = 1
  /-- The second lift has length one. -/
  normSq_snd : ∀ y ∈ U, Complex.normSq (t y).1 + Complex.normSq (t y).2 = 1
  /-- The function is the difference of the arguments up to integers. -/
  exists_int : ∀ y ∈ U, ∃ n : ℤ, θ y = n + argAt G s y - argAt G' t y
  /-- Its differences are the corrected turns. -/
  turn : ∀ {y z : N} (γ : Path y z), (∀ τ, γ τ ∈ U) →
    realTurn G s (ofPath γ) - realTurn G' t (ofPath γ) - η (ofPath γ) = θ z - θ y

/-- The ends of the simplex of a path. -/
theorem toMap_ofPath_vertex_zero {y z : N} (γ : Path y z) :
    toMap (ofPath γ) (stdSimplex.vertex 0) = y := by
  simp [toMap_ofPath, stdSimplex.vertex]

/-- The ends of the simplex of a path. -/
theorem toMap_ofPath_vertex_one {y z : N} (γ : Path y z) :
    toMap (ofPath γ) (stdSimplex.vertex 1) = z := by
  simp [toMap_ofPath, stdSimplex.vertex]

/-- The turns of two lifts along a path on which their factor stays in a half-plane. -/
theorem realTurn_ofPath_sub {G : C(N, ℝ × ℂ)} {s s' : N → ℂ × ℂ} {W : Set N} (hs : IsLift G s W)
    (hs' : IsLift G s' W) {y z : N} (γ : Path y z) (hγ : ∀ t, γ t ∈ W)
    (hW : ∀ w ∈ W, spinorFactor (s' w) (s w) / spinorFactor (s' y) (s y) ∈ Complex.slitPlane) :
    realTurn G s (ofPath γ) - realTurn G s' (ofPath γ) =
      Complex.arg (spinorFactor (s' z) (s z) / spinorFactor (s' y) (s y)) / (2 * π) := by
  have hσ : ∀ t, toMap (ofPath γ) t ∈ W := fun t => toMap_ofPath γ t ▸ hγ _
  obtain ⟨hc, hx⟩ := hs.comp_toMap hσ
  obtain ⟨hc', hx'⟩ := hs'.comp_toMap hσ
  set f : N → ℂ := fun w => spinorFactor (s' w) (s w)
  have hf0 : ∀ w ∈ W, f w ≠ 0 := fun w hw => spinorFactor_ne_zero (hs.lifts w hw).1
    (hs'.lifts w hw).2.1 (hs'.lifts w hw).2.2 (hs.lifts w hw).2.1 (hs.lifts w hw).2.2
  have hy : y ∈ W := γ.source ▸ hγ 0
  have hfc : Continuous (f ∘ toMap (ofPath γ)) := continuousOn_univ.1
    (continuousOn_spinorFactor hc'.continuousOn hc.continuousOn fun t _ => (hx' t).2.2)
  have h := edgeTurn_of_factor (p := G.comp (toMap (ofPath γ))) (fun t => (hx t).1) hc' hc
    (fun t => (hx' t).2) fun t => (hx t).2
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  rw [logTurn_eq (f := fun t => spinorFactor ((s' ∘ toMap (ofPath γ)) t) ((s ∘ toMap (ofPath γ)) t))
    (l := fun t => Complex.log (f (toMap (ofPath γ) t) / f y) + Complex.log (f y))
    (((hfc.div_const _).clog fun t => hW _ (hσ t)).add continuous_const) fun t => by
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hf0 _ (hσ t)) (hf0 y hy)),
        Complex.exp_log (hf0 y hy), div_mul_cancel₀ _ (hf0 y hy)]
      rfl] at h
  rw [realTurn, realTurn, h, toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one,
    div_self (hf0 y hy)]
  simp only [Complex.add_im, Complex.log_im, Complex.arg_one, zero_add, add_sub_cancel_left,
    add_sub_cancel_right]
  rfl

variable {G G' : C(N, ℝ × ℂ)} {η : singularCochain N ℤ 1} {U U' : Set N} {s t s' t' : N → ℂ × ℂ}
  {θ θ' : N → ℝ}

/-- The functions of two local turns have a continuous difference. -/
theorem LocalTurn.continuousOn_sub [LocallyPathConnectedSpace N] (h : LocalTurn G G' η U s t θ)
    (h' : LocalTurn G G' η U' s' t' θ') : ContinuousOn (fun y => θ y - θ' y) (U ∩ U') := by
  intro y hy
  have hO : IsOpen (U ∩ U') := h.isOpen.inter h'.isOpen
  refine ContinuousAt.continuousWithinAt ?_
  -- the quotients of the factors by their values at the point
  have key : ∀ {K : C(N, ℝ × ℂ)} {a b : N → ℂ × ℂ}, IsLift K a U → IsLift K b U' →
      ContinuousAt (fun w => spinorFactor (b w) (a w) / spinorFactor (b y) (a y)) y ∧
        spinorFactor (b y) (a y) / spinorFactor (b y) (a y) = 1 := fun {K a b} ha hb => by
    refine ⟨((continuousOn_spinorFactor (hb.continuousOn.mono inter_subset_right)
      (ha.continuousOn.mono inter_subset_left) fun x hx => (hb.lifts x hx.2).2.2).continuousAt
        (hO.mem_nhds hy)).div_const _, div_self ?_⟩
    exact spinorFactor_ne_zero (ha.lifts y hy.1).1 (hb.lifts y hy.2).2.1 (hb.lifts y hy.2).2.2
      (ha.lifts y hy.1).2.1 (ha.lifts y hy.1).2.2
  obtain ⟨c₁, e₁⟩ := key h.fst h'.fst
  obtain ⟨c₂, e₂⟩ := key h.snd h'.snd
  have m₁ := c₁.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (e₁ ▸ Complex.one_mem_slitPlane))
  have m₂ := c₂.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (e₂ ▸ Complex.one_mem_slitPlane))
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 (m₁.and (m₂.and (hO.eventually_mem hy)))
  have hP : pathComponentIn V y ∈ 𝓝 y :=
    (hVo.pathComponentIn y).mem_nhds (mem_pathComponentIn_self hyV)
  have a₁ := (Complex.continuousAt_arg (e₁ ▸ Complex.one_mem_slitPlane)).comp c₁
  have a₂ := (Complex.continuousAt_arg (e₂ ▸ Complex.one_mem_slitPlane)).comp c₂
  refine (((a₁.div_const (2 * π)).sub (a₂.div_const (2 * π))).add
    (continuousAt_const (y := θ y - θ' y))).congr ?_
  filter_upwards [hP] with z hz
  obtain ⟨γ, hγ⟩ := hz
  have f₁ := realTurn_ofPath_sub (h.fst.mono fun w hw => (hV w hw).2.2.1)
    (h'.fst.mono fun w hw => (hV w hw).2.2.2) γ hγ fun w hw => (hV w hw).1
  have f₂ := realTurn_ofPath_sub (h.snd.mono fun w hw => (hV w hw).2.2.1)
    (h'.snd.mono fun w hw => (hV w hw).2.2.2) γ hγ fun w hw => (hV w hw).2.1
  have t₁ := h.turn γ fun τ => (hV _ (hγ τ)).2.2.1
  have t₂ := h'.turn γ fun τ => (hV _ (hγ τ)).2.2.2
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  linarith

/-- A complex number of length one with a given argument in full turns. -/
def phase (a : ℝ) : ℂ := Complex.exp ((2 * π * a : ℝ) * Complex.I)

/-- Phases add up. -/
theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Full turns have trivial phase. -/
theorem phase_intCast (n : ℤ) : phase n = 1 := by
  rw [phase, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

/-- A phase has length one. -/
theorem normSq_phase (a : ℝ) : Complex.normSq (phase a) = 1 := by
  rw [phase, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The phase depends continuously on the turns. -/
theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

/-- The spinors of length one of a vector are the multiples of one of them by the phases of their
arguments. -/
theorem exists_unit_spinor {v : ℝ × ℂ} (hv : v ≠ 0) : ∃ p : ℂ × ℂ, IsSpinor v p ∧
    Complex.normSq p.1 + Complex.normSq p.2 = 1 ∧
    ∀ s, IsSpinor v s → Complex.normSq s.1 + Complex.normSq s.2 = 1 →
      s = (phase (Complex.arg (spinorFactor (spinorAt v) s) / (2 * π)) * p.1,
        phase (Complex.arg (spinorFactor (spinorAt v) s) / (2 * π)) * p.2) := by
  set q := spinorAt v
  have hq : IsSpinor v q := isSpinor_spinorAt v
  have hq0 : q ≠ 0 := spinorAt_ne_zero v
  set r := Real.sqrt (Complex.normSq q.1 + Complex.normSq q.2)
  have hr : 0 < r := Real.sqrt_pos.2 (normSq_add_pos hq0)
  refine ⟨(((r⁻¹ : ℝ) : ℂ) * q.1, ((r⁻¹ : ℝ) : ℂ) * q.2), hq.mul _, ?_, fun s hs h1 => ?_⟩
  · rw [map_mul, map_mul, ← mul_add, Complex.normSq_ofReal, ← Real.sq_sqrt (normSq_add_pos hq0).le]
    show r⁻¹ * r⁻¹ * r ^ 2 = 1
    field_simp
  have e := eq_spinorFactor hv hq hq0 hs
  set c := spinorFactor q s
  have hc : ‖c‖ = r⁻¹ := by
    rw [e, map_mul, map_mul, ← mul_add, Complex.normSq_eq_norm_sq,
      ← Real.sq_sqrt (normSq_add_pos hq0).le, ← mul_pow] at h1
    exact eq_inv_of_mul_eq_one_left
      ((pow_eq_one_iff_of_nonneg (mul_nonneg (norm_nonneg c) hr.le) two_ne_zero).1 h1)
  have hp : phase (Complex.arg c / (2 * π)) * ((r⁻¹ : ℝ) : ℂ) = c := by
    rw [phase, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hc, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I c
  simp only [← mul_assoc, hp]
  exact e

/-- **Local turns fit together**: there is a continuous family of pairs which carries the spinors
of the one map to those of the other. -/
theorem exists_relativePair [CompactSpace N] [T2Space N] [LocallyPathConnectedSpace N]
    (h : ∀ x, ∃ U s t θ, x ∈ U ∧ LocalTurn G G' η U s t θ) :
    ∃ R : N → ℂ × ℂ, Continuous R ∧ ∀ x, ∃ p q, IsSpinor (G x) p ∧ IsSpinor (G' x) q ∧
      Complex.normSq p.1 + Complex.normSq p.2 = 1 ∧ Complex.normSq q.1 + Complex.normSq q.2 = 1 ∧
        R x = relativePair p q := by
  choose U s t θ hx h using h
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U (fun k => (h k).isOpen)
    fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun k : F => U k)
    (fun k => (h k).isOpen) (by rwa [iUnion_subtype (p := (· ∈ F)) (s := fun k => U k)])
  choose p hp hp1 hpu using fun x => exists_unit_spinor ((h x).fst.lifts x (hx x)).1
  choose q hq hq1 hqu using fun x => exists_unit_spinor ((h x).snd.lifts x (hx x)).1
  let Θ : N → ℝ := fun x => ∑ k, ρ k x * θ k x
  refine ⟨fun x => relativePair (p x) (phase (-Θ x) * (q x).1, phase (-Θ x) * (q x).2),
    continuous_iff_continuousAt.2 fun x => ?_, fun x => ⟨_, _, hp x, (hq x).mul _, hp1 x, ?_, rfl⟩⟩
  swap
  · rw [map_mul, map_mul, normSq_phase, one_mul, one_mul, hq1]
  have hc : ContinuousOn (fun y => θ x y - Θ y) (U x) := by
    have e : ∀ y, θ x y - Θ y = ∑ k, ρ k y * (θ x y - θ k y) := fun y => by
      have h1 := ρ.sum_eq_one (mem_univ y)
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, Θ]
    simp only [e]
    refine continuousOn_finsetSum _ fun k _ y hy => ContinuousAt.continuousWithinAt ?_
    by_cases hk : y ∈ tsupport (ρ k)
    · exact (ρ k).continuous.continuousAt.mul (((h x).continuousOn_sub (h k)).continuousAt
        (((h x).isOpen.inter (h k).isOpen).mem_nhds ⟨hy, hρ k hk⟩))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hk] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
  have hph := continuous_phase.comp_continuousOn hc
  refine ((continuousOn_relativePair (h x).fst.continuousOn
    ((hph.mul (h x).snd.continuousOn.fst).prodMk (hph.mul (h x).snd.continuousOn.snd))
    fun y hy => ((h x).fst.lifts y hy).2.2).continuousAt ((h x).isOpen.mem_nhds (hx x))).congr ?_
  filter_upwards [(h x).isOpen.mem_nhds (hx x)] with y hy
  obtain ⟨n, hn⟩ := (h x).exists_int y hy
  have es := hpu y _ ((h x).fst.lifts y hy).2.1 ((h x).normSq_fst y hy)
  have et := hqu y _ ((h x).snd.lifts y hy).2.1 ((h x).normSq_snd y hy)
  have e : phase (θ x y - Θ y) * phase (argAt G' (t x) y) =
      phase (argAt G (s x) y) * phase (-Θ y) := by
    rw [← phase_add, ← phase_add, hn, show n + argAt G (s x) y - argAt G' (t x) y - Θ y +
      argAt G' (t x) y = n + (argAt G (s x) y + -Θ y) by ring, phase_add n, phase_intCast, one_mul]
  refine Eq.trans (congrArg₂ relativePair es (Prod.ext ?_ ?_))
    (relativePair_mul (Complex.exp_ne_zero _))
  · show phase (θ x y - Θ y) * (t x y).1 = phase (argAt G (s x) y) * (phase (-Θ y) * (q y).1)
    rw [show (t x y).1 = phase (argAt G' (t x) y) * (q y).1 from congrArg Prod.fst et,
      ← mul_assoc, e, mul_assoc]
  · show phase (θ x y - Θ y) * (t x y).2 = phase (argAt G (s x) y) * (phase (-Θ y) * (q y).2)
    rw [show (t x y).2 = phase (argAt G' (t x) y) * (q y).2 from congrArg Prod.snd et,
      ← mul_assoc, e, mul_assoc]

/-- A lift to spinors rescaled to length one. -/
theorem exists_unit_lift {G : C(N, ℝ × ℂ)} (h0 : ∀ x, G x ≠ 0) {H : Set N} {s : N → ℂ × ℂ}
    (hs : ContinuousOn s H) (hl : ∀ x ∈ H, IsSpinor (G x) (s x) ∧ s x ≠ 0) :
    ∃ s' : N → ℂ × ℂ, IsLift G s' H ∧
      ∀ x ∈ H, Complex.normSq (s' x).1 + Complex.normSq (s' x).2 = 1 := by
  let d : N → ℝ := fun x => Complex.normSq (s x).1 + Complex.normSq (s x).2
  have hd : ∀ x ∈ H, 0 < d x := fun x hx => by
    rcases (not_and_or.1 fun h : (s x).1 = 0 ∧ (s x).2 = 0 => (hl x hx).2 (Prod.ext h.1 h.2))
      with h | h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 h) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h)
  let μ : N → ℂ := fun x => (((Real.sqrt (d x))⁻¹ : ℝ) : ℂ)
  have hμ : ContinuousOn μ H := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ ?_ fun x hx =>
      (Real.sqrt_pos.2 (hd x hx)).ne')
    exact Real.continuous_sqrt.comp_continuousOn
      ((Complex.continuous_normSq.comp_continuousOn hs.fst).add
        (Complex.continuous_normSq.comp_continuousOn hs.snd))
  have h1 : ∀ x ∈ H, Complex.normSq (μ x * (s x).1) + Complex.normSq (μ x * (s x).2) = 1 :=
    fun x hx => by
      rw [map_mul, map_mul, ← mul_add, Complex.normSq_ofReal, ← mul_inv,
        Real.mul_self_sqrt (hd x hx).le, inv_mul_cancel₀ (hd x hx).ne']
  refine ⟨fun x => (μ x * (s x).1, μ x * (s x).2), ⟨(hμ.mul hs.fst).prodMk (hμ.mul hs.snd),
    fun x hx => ⟨h0 x, (hl x hx).1.mul _, fun h => ?_⟩⟩, h1⟩
  have h' := h1 x hx
  rw [show μ x * (s x).1 = 0 from congrArg Prod.fst h,
    show μ x * (s x).2 = 0 from congrArg Prod.snd h, map_zero, add_zero] at h'
  exact zero_ne_one h'

/-- A small ball about a point of a manifold of dimension three, as a chart defined on the whole
space. -/
theorem exists_ballChart [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {x : N} {V : Set N}
    (hV : V ∈ 𝓝 x) : ∃ T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N,
      T.source = univ ∧ x ∈ T.target ∧ T.target ⊆ V := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  have hm : φ.target ∩ φ.symm ⁻¹' V ∈ 𝓝 (φ x) :=
    Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
      ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds ((φ.left_inv hx).symm ▸ hV))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hm
  refine ⟨(OpenPartialHomeomorph.univBall (φ x) r).trans φ.symm, eq_univ_of_forall fun v =>
    ⟨by simp, (hsub ((OpenPartialHomeomorph.univBall_target (φ x) hr).subset
      ((OpenPartialHomeomorph.univBall (φ x) r).map_source (by simp)))).1⟩, ⟨hx, ?_⟩,
    fun y hy => ?_⟩
  · show φ x ∈ (OpenPartialHomeomorph.univBall (φ x) r).target
    rw [OpenPartialHomeomorph.univBall_target _ hr]
    exact Metric.mem_ball_self hr
  · have h2 : φ y ∈ Metric.ball (φ x) r := OpenPartialHomeomorph.univBall_target (φ x) hr ▸ hy.2
    have h3 : φ.symm (φ y) ∈ V := (hsub h2).2
    rwa [φ.left_inv hy.1] at h3

/-- A map without zeros lifts to spinors of length one near every point. -/
theorem exists_isLift_nhds (h0 : ∀ x, G x ≠ 0) (x : N) : ∃ V ∈ 𝓝 x, ∃ s, IsLift G s V ∧
    ∀ y ∈ V, Complex.normSq (s y).1 + Complex.normSq (s y).2 = 1 := by
  have hu : Continuous fun y => unit (G y) :=
    ((continuous_len.comp G.continuous).inv₀ fun y => (len_pos (h0 y)).ne').smul G.continuous
  refine ⟨{y | dist (unit (G x)) (unit (G y)) < 1 / 2}, (isOpen_lt (continuous_const.dist hu)
    continuous_const).mem_nhds (by simp), ?_⟩
  exact exists_unit_lift h0 (s := fun y => snap (G y) (spinorAt (G x)))
    (continuousOn_snap G.continuous.continuousOn continuousOn_const fun y _ => h0 y)
    fun y hy => ⟨isSpinor_snap _ _, snap_ne_zero (h0 x) (h0 y) (isSpinor_spinorAt _)
      (spinorAt_ne_zero _) hy⟩

/-- **Local turns exist** if the cochains differ by the coboundary of `η`: a ball has no first
cohomology. -/
theorem exists_localTurn [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (hG : ∀ x, G x ≠ 0)
    (hG' : ∀ x, G' x ≠ 0) (hη : singularCoboundary ℤ N ℤ 1 η = cochain G - cochain G') (x : N) :
    ∃ U s t θ, x ∈ U ∧ LocalTurn G G' η U s t θ := by
  obtain ⟨V, hV, s, hs, ns⟩ := exists_isLift_nhds hG x
  obtain ⟨V', hV', t, ht, nt⟩ := exists_isLift_nhds hG' x
  obtain ⟨T, hT, hxT, hTV⟩ := exists_ballChart (Filter.inter_mem hV hV')
  have hs := hs.mono (hTV.trans inter_subset_left)
  have ht := ht.mono (hTV.trans inter_subset_right)
  let ψ : C(EuclideanSpace ℝ (Fin 3), N) := ⟨T, (T.isOpenEmbedding hT).continuous⟩
  have hmem : ∀ v, ψ v ∈ T.target := fun v => T.map_source (hT ▸ mem_univ v)
  let a : singularCochain N ℤ 1 := liftCochain G s - liftCochain G' t - η
  have ha : singularCochainMap ℤ ℤ 1 ψ a ∈ singularCocyclesB ℤ (EuclideanSpace ℝ (Fin 3)) ℤ 1 := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary]
    funext σ
    rw [singularCochainMap_apply, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply,
      singularCoboundary_liftCochain hs fun z => hmem _,
      singularCoboundary_liftCochain ht fun z => hmem _, hη, Pi.sub_apply, sub_self]
    rfl
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ (EuclideanSpace ℝ (Fin 3)) ℤ
    one_ne_zero
  have h0 : @Eq (singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 3)) ℤ 1)
    (Submodule.Quotient.mk ⟨_, ha⟩) 0 := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ : ∃ b, singularCoboundary ℤ _ ℤ 0 b = singularCochainMap ℤ ℤ 1 ψ a :=
    mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
  refine ⟨T.target, s, t, fun y => b (vertexAt (T.symm y)) + argAt G s y - argAt G' t y, hxT,
    T.open_target, hs, ht, fun y hy => ns y (hTV hy).1, fun y hy => nt y (hTV hy).2,
    fun y _ => ⟨_, rfl⟩, fun {y z} γ hγ => ?_⟩
  let γ' : Path (T.symm y) (T.symm z) :=
    { toFun := fun τ => T.symm (γ τ)
      continuous_toFun := T.continuousOn_symm.comp_continuous γ.continuous hγ
      source' := by rw [γ.source]
      target' := by rw [γ.target] }
  have h1 := congrFun hb (ofPath γ')
  have e : (TopCat.toSSet.map (TopCat.ofHom ψ)).app (op ⦋1⦌) (ofPath γ') = ofPath γ :=
    SingularSimplex.ext_toMap fun τ => by
      show ψ (toMap (ofPath γ') τ) = toMap (ofPath γ) τ
      rw [toMap_ofPath, toMap_ofPath]
      exact T.right_inv (hγ _)
  rw [singularCoboundary_zero_ofPath, singularCochainMap_apply, e] at h1
  have hσ : ∀ τ, toMap (ofPath γ) τ ∈ T.target := fun τ => toMap_ofPath γ τ ▸ hγ _
  have h2 : (b (vertexAt (T.symm z)) - b (vertexAt (T.symm y)) : ℝ) =
      liftCochain G s (ofPath γ) - liftCochain G' t (ofPath γ) - η (ofPath γ) := by
    exact_mod_cast h1
  rw [cast_liftCochain hs hσ, cast_liftCochain ht hσ, toMap_ofPath_vertex_zero,
    toMap_ofPath_vertex_one] at h2
  linarith

end SpinorCocycle
