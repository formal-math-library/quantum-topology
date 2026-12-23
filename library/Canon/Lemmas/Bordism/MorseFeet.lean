/-
The attaching map of a critical point of an elementary Morse datum.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.FlowCollar
import Canon.Lemmas.Bordism.MorseCross
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The attaching map of a critical point

In the coordinates of a Morse chart with signs `ε₁, ε₂`, the flow lines that enter the slab
`BordismB.chartSlab` of the chart from below do so through its bottom edge
`BordismB.bottomEdge ε₁ ε₂ η ζ`: the part of the level `-η` of the quadratic form
`ε₁ x² + ε₂ y²` on which the product of the coordinates is less than `ζ` in absolute value.
Following the flow lines backwards from the bottom edge to the incoming end gives the feet of the
slab, and two bordisms with the same Morse data around a critical point are compared along their
feet by the attaching map.

## Main definitions

* `BordismB.bottomEdge ε₁ ε₂ η ζ`: the bottom edge of the slab, in the coordinates of the chart.
* `BordismB.IsCollarFlow W f X a T Ψ G`: `Ψ` is the flow from the incoming end below the level
  `T`, and `G` is its inverse.
* `BordismB.footSet f χ p Ψ s η ζ`: the feet of the slab of a Morse chart.
* `BordismB.attachingMap χ χ' Ψ G' s`: the attaching map between the incoming ends of two bordisms.

## Main results

* `BordismB.bottomEdge_one_one`: at a minimum the bottom edge is empty.
* `BordismB.isPreconnected_bottomEdge_neg_neg`: at a maximum the bottom edge is a circle.
* `BordismB.isPreconnected_bottomEdge_neg_one`: at a saddle the bottom edge consists of two
  arcs, one in each of the half-planes on the two sides of the imaginary axis.
* `BordismB.isCompact_bottomEdge_le`: the closed bottom edges are compact.
* `BordismB.IsGradientLike.exists_isCollarFlow`: below the lowest critical level the flow from
  the incoming end is a diffeomorphism onto the part of the bordism below that level.
* `BordismB.IsElementary.exists_attachingMap`: for two elementary Morse data with the same
  critical value, chart radius and signs, off a minimum, the feet of the bottom edge of the slab
  form an open subset of the incoming end, on which the attaching map is an injective
  orientation-preserving local diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace BordismB

/-! ### The bottom edge of the slab -/

/-- The bottom edge of the slab of a Morse chart, in the coordinates of the chart: the points of
the plane at which the quadratic form `ε₁ x² + ε₂ y²` is `-η` and the product of the coordinates
is less than `ζ` in absolute value. -/
def bottomEdge (ε₁ ε₂ η ζ : ℝ) : Set ℂ :=
  {q | ε₁ * q.re ^ 2 + ε₂ * q.im ^ 2 = -η ∧ |q.re * q.im| < ζ}

/-- At a minimum the bottom edge is empty. -/
theorem bottomEdge_one_one {η ζ : ℝ} (hη : 0 < η) : bottomEdge 1 1 η ζ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
  have h := hq.1
  nlinarith [sq_nonneg q.re, sq_nonneg q.im]

/-- Off a minimum the bottom edge is not empty: it contains the point `√η` of the real axis. -/
theorem bottomEdge_neg_nonempty {ε₂ η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    (bottomEdge (-1) ε₂ η ζ).Nonempty := by
  refine ⟨(Real.sqrt η : ℂ), ?_, ?_⟩
  · simp [Real.sq_sqrt hη.le]
  · simpa using hζ

/-- At a maximum the bottom edge is a circle, hence connected. -/
theorem isPreconnected_bottomEdge_neg_neg {η ζ : ℝ} (hη : 0 < η) (hζ : η < 2 * ζ) :
    IsPreconnected (bottomEdge (-1) (-1) η ζ) := by
  have h : bottomEdge (-1) (-1) η ζ = Metric.sphere (0 : ℂ) (Real.sqrt η) := by
    ext q
    have hq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨h1, -⟩
      rw [← Real.sqrt_sq (norm_nonneg q), hq]
      congr 1
      linarith
    · intro h1
      have h2 : q.re ^ 2 + q.im ^ 2 = η := by
        rw [← hq, h1, Real.sq_sqrt hη.le]
      refine ⟨by linarith, ?_⟩
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (q.re - q.im), sq_nonneg (q.re + q.im)]
  rw [h]
  exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 _

/-- The heights of the points of the bottom edge at a saddle form an interval. -/
theorem ordConnected_setOf_sq_mul_lt (η ζ : ℝ) (hη : 0 < η) :
    OrdConnected {y : ℝ | y ^ 2 * (η + y ^ 2) < ζ ^ 2} := by
  refine ⟨fun y₁ h₁ y₂ h₂ y hy => ?_⟩
  have key : ∀ u v : ℝ, u ^ 2 ≤ v ^ 2 → v ^ 2 * (η + v ^ 2) < ζ ^ 2 →
      u ^ 2 * (η + u ^ 2) < ζ ^ 2 := by
    intro u v huv hv
    nlinarith [sq_nonneg u, sq_nonneg v]
  rcases le_total 0 y with h0 | h0
  · exact key y y₂ (by nlinarith [hy.2]) h₂
  · exact key y y₁ (by nlinarith [hy.1]) h₁

/-- At a saddle the bottom edge consists of two arcs, one in each half-plane. -/
theorem isPreconnected_bottomEdge_neg_one {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    IsPreconnected (bottomEdge (-1) 1 η ζ ∩ {q | 0 < q.re}) ∧
      IsPreconnected (bottomEdge (-1) 1 η ζ ∩ {q | q.re < 0}) ∧
      ∀ q ∈ bottomEdge (-1) 1 η ζ, q.re ≠ 0 := by
  have hI : IsPreconnected {y : ℝ | y ^ 2 * (η + y ^ 2) < ζ ^ 2} :=
    (ordConnected_setOf_sq_mul_lt η ζ hη).isPreconnected
  have hpos : ∀ y : ℝ, 0 < η + y ^ 2 := fun y => by positivity
  have hmem : ∀ q : ℂ, q ∈ bottomEdge (-1) 1 η ζ ↔
      q.re ^ 2 = η + q.im ^ 2 ∧ q.im ^ 2 * (η + q.im ^ 2) < ζ ^ 2 := by
    intro q
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : q.re ^ 2 = η + q.im ^ 2 := by linarith
      refine ⟨h3, ?_⟩
      rw [← h3]
      have h4 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
      nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      rw [← h1] at h2
      have h3 : (q.re * q.im) ^ 2 < ζ ^ 2 := by nlinarith
      exact abs_lt_of_sq_lt_sq h3 hζ.le
  have hc : ∀ σ : ℝ, Continuous fun y : ℝ => (⟨σ * Real.sqrt (η + y ^ 2), y⟩ : ℂ) := by
    intro σ
    have h1 : Continuous fun y : ℝ =>
        ((σ * Real.sqrt (η + y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    convert h1 using 2 with y
    apply Complex.ext <;> simp
  refine ⟨?_, ?_, ?_⟩
  · have h : bottomEdge (-1) 1 η ζ ∩ {q | 0 < q.re} =
        (fun y : ℝ => (⟨1 * Real.sqrt (η + y ^ 2), y⟩ : ℂ)) ''
          {y : ℝ | y ^ 2 * (η + y ^ 2) < ζ ^ 2} := by
      ext q
      constructor
      · rintro ⟨hq, hre⟩
        obtain ⟨h1, h2⟩ := (hmem q).1 hq
        refine ⟨q.im, h2, ?_⟩
        apply Complex.ext
        · change 1 * Real.sqrt (η + q.im ^ 2) = q.re
          rw [← h1, Real.sqrt_sq (le_of_lt hre), one_mul]
        · rfl
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(hmem _).2 ⟨?_, hy⟩, ?_⟩
        · change (1 * Real.sqrt (η + y ^ 2)) ^ 2 = η + y ^ 2
          rw [one_mul, Real.sq_sqrt (hpos y).le]
        · change 0 < 1 * Real.sqrt (η + y ^ 2)
          rw [one_mul]
          exact Real.sqrt_pos.2 (hpos y)
    rw [h]
    exact hI.image _ (hc 1).continuousOn
  · have h : bottomEdge (-1) 1 η ζ ∩ {q | q.re < 0} =
        (fun y : ℝ => (⟨-1 * Real.sqrt (η + y ^ 2), y⟩ : ℂ)) ''
          {y : ℝ | y ^ 2 * (η + y ^ 2) < ζ ^ 2} := by
      ext q
      constructor
      · rintro ⟨hq, hre⟩
        obtain ⟨h1, h2⟩ := (hmem q).1 hq
        refine ⟨q.im, h2, ?_⟩
        apply Complex.ext
        · change -1 * Real.sqrt (η + q.im ^ 2) = q.re
          have h3 : (-q.re) ^ 2 = η + q.im ^ 2 := by rw [neg_sq, h1]
          rw [← h3, Real.sqrt_sq (by linarith [show q.re < 0 from hre])]
          ring
        · rfl
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(hmem _).2 ⟨?_, hy⟩, ?_⟩
        · change (-1 * Real.sqrt (η + y ^ 2)) ^ 2 = η + y ^ 2
          rw [neg_one_mul, neg_sq, Real.sq_sqrt (hpos y).le]
        · change -1 * Real.sqrt (η + y ^ 2) < 0
          have := Real.sqrt_pos.2 (hpos y)
          linarith
    rw [h]
    exact hI.image _ (hc (-1)).continuousOn
  · intro q hq h0
    have h1 := ((hmem q).1 hq).1
    rw [h0] at h1
    nlinarith [hpos q.im]

/-- The closed bottom edge of a smaller slab is compact. -/
theorem isCompact_bottomEdge_le {ε₁ ε₂ η ζ' : ℝ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    IsCompact {q : ℂ | ε₁ * q.re ^ 2 + ε₂ * q.im ^ 2 = -η ∧ |q.re * q.im| ≤ ζ'} := by
  have hclosed : IsClosed {q : ℂ | ε₁ * q.re ^ 2 + ε₂ * q.im ^ 2 = -η ∧ |q.re * q.im| ≤ ζ'} := by
    have hc1 : Continuous fun q : ℂ => ε₁ * q.re ^ 2 + ε₂ * q.im ^ 2 := by fun_prop
    have hc2 : Continuous fun q : ℂ => |q.re * q.im| := by fun_prop
    exact IsClosed.inter (isClosed_eq hc1 continuous_const) (isClosed_le hc2 continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (η ^ 2 + 4 * ζ' ^ 2 + 1))
    hclosed fun q hq => ?_
  obtain ⟨h1, h2⟩ := hq
  have hq2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : (q.re * q.im) ^ 2 ≤ ζ' ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have h4 : (‖q‖ ^ 2) ^ 2 ≤ η ^ 2 + 4 * ζ' ^ 2 := by
    rw [hq2]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      nlinarith [sq_nonneg (q.re * q.im), sq_nonneg ζ']
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg q, sq_nonneg (‖q‖ ^ 2 - 1), sq_nonneg (‖q‖ - 1), sq_nonneg ‖q‖]

/-! ### The flow from the incoming end and its inverse -/

section Flow

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b T : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}
  {Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {G : W.carrier → EuclideanHalfSpace 1 × M.carrier}

/-- A point reached from the incoming end in time `τ` lies at the level `a + τ`. -/
theorem FlowsTo.apply_eq_of_inCollar (h : IsMorseOn W f a b) (hX : IsGradientLike W f X) {τ : ℝ}
    {y : M.carrier} {x : W.carrier}
    (hf : FlowsTo W f X τ (W.inCollar (halfLineMk 0, y)) x) : f x = a + τ := by
  rw [hf.apply_eq hX, h.apply_inCollar_zero]

/-- Every point below the lowest critical level is reached from the incoming end, in the time
given by its height. -/
theorem IsGradientLike.exists_flowsTo_inCollar_of_lt (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) (hcrit : ∀ x ∈ criticalSet W f, T ≤ f x) {x : W.carrier}
    (hx : f x < T) :
    ∃ y : M.carrier, FlowsTo W f X (f x - a) (W.inCollar (halfLineMk 0, y)) x := by
  have hxc : x ∉ criticalSet W f := fun hc => absurd (hcrit x hc) (not_le.2 hx)
  have hU : IsOpen {x' : W.carrier | f x < f x'} :=
    isOpen_lt continuous_const h.contMDiff.continuous
  rcases hX.exists_flowsTo_of_isOpen h hU (fun x' hx' => lt_of_lt_of_le hx (hcrit x' hx')) hxc
    with hy | ⟨τ, x₀, hx₀, hfl⟩
  · exact hy
  · exfalso
    have h1 := hfl.apply_eq hX
    have h2 : f x < f x₀ := hx₀
    linarith [hfl.1]

/-- The points of the product of the half-line with a space whose half-line coordinate is less
than a given number form an open set. -/
theorem isOpen_setOf_halfLine_coord_lt {Y : Type*} [TopologicalSpace Y] (c : ℝ) :
    IsOpen {q : EuclideanHalfSpace 1 × Y | q.1.1 0 < c} :=
  isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const

/-- The flow from the incoming end below the level `T`, with its inverse.  The map `Ψ` sends a
point `(s, y)` of the product of the half-line with the incoming end, with `s < T - a`, to the
point reached in time `s` from the point `y` of the incoming end; the map `G` sends a point
below the level `T` back to the time and the foot of its flow line.  Both are smooth and
preserve orientation there. -/
structure IsCollarFlow (W : BordismB M N) (f : W.carrier → ℝ)
    (X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x) (a T : ℝ)
    (Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier)
    (G : W.carrier → EuclideanHalfSpace 1 × M.carrier) : Prop where
  /-- The point `Ψ (s, y)` is reached in time `s` from the point `y` of the incoming end. -/
  flowsTo : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < T - a →
    FlowsTo W f X (q.1.1 0) (W.inCollar (halfLineMk 0, q.2)) (Ψ q)
  /-- The flow is smooth below the level. -/
  contMDiffOn : ContMDiffOn ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ {q | q.1.1 0 < T - a}
  /-- The flow preserves orientation below the level. -/
  preservesAt : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < T - a →
    (BordismB.halfLine.prod M.orientation).PreservesAt W.orientation Ψ q
  /-- The inverse undoes the flow. -/
  left_inv : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < T - a → G (Ψ q) = q
  /-- The time of a point below the level is its height above the incoming end. -/
  coord_eq : ∀ x, f x < T → (G x).1.1 0 = f x - a
  /-- The flow undoes the inverse. -/
  right_inv : ∀ x, f x < T → Ψ (G x) = x
  /-- The inverse is smooth below the level. -/
  contMDiffOn_symm : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ G {x | f x < T}
  /-- The inverse preserves orientation below the level. -/
  preservesAt_symm : ∀ x, f x < T →
    W.orientation.PreservesAt (BordismB.halfLine.prod M.orientation) G x

/-- Below the lowest critical level the flow from the incoming end is a diffeomorphism onto the
part of the bordism below that level. -/
theorem IsGradientLike.exists_isCollarFlow [Nonempty M.carrier] (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) (hT : T ≤ b) (hcrit : ∀ x ∈ criticalSet W f, T ≤ f x) :
    ∃ (Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier)
      (G : W.carrier → EuclideanHalfSpace 1 × M.carrier), IsCollarFlow W f X a T Ψ G := by
  obtain ⟨Ψ, hflow, hsm, hloc, hor⟩ := hX.exists_flow_inCollar h hT hcrit
  set D : Set (EuclideanHalfSpace 1 × M.carrier) := {q | q.1.1 0 < T - a} with hD
  have hDo : IsOpen D := isOpen_setOf_halfLine_coord_lt (T - a)
  have hTo : IsOpen {x | f x < T} := isOpen_lt h.contMDiff.continuous continuous_const
  have hlev : ∀ q ∈ D, f (Ψ q) = a + q.1.1 0 := fun q hq =>
    (hflow q hq).apply_eq_of_inCollar h hX
  -- the flow is injective below the level
  have hinj : InjOn Ψ D := by
    intro q hq q' hq' hqq
    have h1 := hlev q hq
    have h2 := hlev q' hq'
    rw [hqq] at h1
    have hc : q.1.1 0 = q'.1.1 0 := by linarith
    have hf1 := hflow q hq
    rw [hqq, hc] at hf1
    have hfoot := FlowsTo.unique_left h hX hf1 (hflow q' hq')
    exact Prod.ext (halfLine_ext hc) (Prod.ext_iff.1 (W.injective_inCollar hfoot)).2
  -- every point below the level is reached
  have hsurj : ∀ x, f x < T → ∃ q ∈ D, Ψ q = x := by
    intro x hx
    obtain ⟨y, hy⟩ := hX.exists_flowsTo_inCollar_of_lt h hcrit hx
    have hq0 : ((halfLineMk (f x - a) : EuclideanHalfSpace 1), y).1.1 0 = f x - a :=
      halfLineCoord_mk_of_nonneg hy.1
    have hqD : ((halfLineMk (f x - a) : EuclideanHalfSpace 1), y) ∈ D := by
      change ((halfLineMk (f x - a) : EuclideanHalfSpace 1), y).1.1 0 < T - a
      rw [hq0]
      linarith
    refine ⟨(halfLineMk (f x - a), y), hqD, ?_⟩
    have hfl := hflow _ hqD
    rw [hq0] at hfl
    exact FlowsTo.unique_right h hX hfl hy
  -- the inverse
  let G : W.carrier → EuclideanHalfSpace 1 × M.carrier := Function.invFunOn Ψ D
  have hGD : ∀ x, f x < T → G x ∈ D := fun x hx => Function.invFunOn_mem (hsurj x hx)
  have hΨG : ∀ x, f x < T → Ψ (G x) = x := fun x hx => Function.invFunOn_eq (hsurj x hx)
  have hlevT : ∀ q ∈ D, f (Ψ q) < T := by
    intro q hq
    rw [hlev q hq]
    have : q.1.1 0 < T - a := hq
    linarith
  have hGΨ : ∀ q ∈ D, G (Ψ q) = q := fun q hq =>
    hinj (hGD _ (hlevT q hq)) hq (hΨG _ (hlevT q hq))
  -- the inverse is smooth: near each point it is the local inverse of the flow
  have hGsm : ∀ x, f x < T → ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ G x := by
    intro x hx
    have hl := hloc (G x) (hGD x hx)
    have hLsm := hl.localInverse_contMDiffAt
    rw [hΨG x hx] at hLsm
    refine hLsm.congr_of_eventuallyEq ?_
    have hLx : hl.localInverse x = G x := by
      have := hl.localInverse_left_inv hl.localInverse_mem_target
      rwa [hΨG x hx] at this
    have hLD : ∀ᶠ x' in 𝓝 x, hl.localInverse x' ∈ D := by
      have hc : ContinuousAt hl.localInverse x := hLsm.continuousAt
      have : D ∈ 𝓝 (hl.localInverse x) := by
        rw [hLx]
        exact hDo.mem_nhds (hGD x hx)
      exact hc.eventually this
    have hLr : ∀ᶠ x' in 𝓝 x, Ψ (hl.localInverse x') = x' := by
      have := hl.localInverse_eventuallyEq_right
      rw [hΨG x hx] at this
      exact this
    filter_upwards [hLD, hLr, hTo.mem_nhds hx] with x' h1 h2 h3
    exact hinj (hGD x' h3) h1 ((hΨG x' h3).trans h2.symm)
  refine ⟨Ψ, G, ⟨hflow, hsm, hor, hGΨ, ?_, hΨG, fun x hx => (hGsm x hx).contMDiffWithinAt, ?_⟩⟩
  · intro x hx
    have := hlev (G x) (hGD x hx)
    rw [hΨG x hx] at this
    linarith
  · intro x hx
    have hw := hGD x hx
    have hid : (BordismB.halfLine.prod M.orientation).PreservesAt
        (BordismB.halfLine.prod M.orientation) (G ∘ Ψ) (G x) := by
      refine (Orientation.preservesAt_id _ (G x)).congr_of_eventuallyEq ?_
      filter_upwards [hDo.mem_nhds hw] with q hq
      exact (hGΨ q hq).symm
    have hΨd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) Ψ (G x) :=
      (hsm.contMDiffAt (hDo.mem_nhds hw)).mdifferentiableAt (by simp)
    have hGd : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) G (Ψ (G x)) := by
      rw [hΨG x hx]
      exact (hGsm x hx).mdifferentiableAt (by simp)
    have := Orientation.PreservesAt.of_comp_right (hor (G x) hw) hid hGd hΨd
    rwa [hΨG x hx] at this

namespace IsCollarFlow

/-- The flow from the incoming end raises the level at unit speed. -/
theorem apply_eq (hΨ : IsCollarFlow W f X a T Ψ G) (h : IsMorseOn W f a b)
    (hX : IsGradientLike W f X) {q : EuclideanHalfSpace 1 × M.carrier} (hq : q.1.1 0 < T - a) :
    f (Ψ q) = a + q.1.1 0 :=
  (hΨ.flowsTo q hq).apply_eq_of_inCollar h hX

/-- The time and the foot of a point below the level. -/
theorem mk_coord_snd (hΨ : IsCollarFlow W f X a T Ψ G) {x : W.carrier} (hx : f x < T) :
    (halfLineMk (f x - a), (G x).2) = G x := by
  refine Prod.ext (halfLine_ext ?_) rfl
  have h1 : halfLineCoord (G x).1 = f x - a := hΨ.coord_eq x hx
  have h2 : 0 ≤ f x - a := h1 ▸ halfLineCoord_nonneg _
  rw [h1]
  exact halfLineCoord_mk_of_nonneg h2

/-- A point below the level is reached from its foot in the time given by its height. -/
theorem flowsTo_snd (hΨ : IsCollarFlow W f X a T Ψ G) {x : W.carrier} (hx : f x < T) :
    FlowsTo W f X (f x - a) (W.inCollar (halfLineMk 0, (G x).2)) x := by
  have h1 := hΨ.flowsTo (G x) (by rw [hΨ.coord_eq x hx]; linarith)
  rwa [hΨ.coord_eq x hx, hΨ.right_inv x hx] at h1

/-- The flow of a point below the level, from its foot and for the time given by its height,
gives the point back. -/
theorem apply_mk_snd (hΨ : IsCollarFlow W f X a T Ψ G) {x : W.carrier} (hx : f x < T) :
    Ψ (halfLineMk (f x - a), (G x).2) = x := by
  rw [hΨ.mk_coord_snd hx, hΨ.right_inv x hx]

/-- The flow for a fixed time is continuous in the foot. -/
theorem continuous_apply_mk (hΨ : IsCollarFlow W f X a T Ψ G) {s : ℝ} (hs : max s 0 < T - a) :
    Continuous fun y : M.carrier => Ψ (halfLineMk s, y) :=
  hΨ.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun y => by
    change halfLineCoord (halfLineMk s) < T - a
    rwa [halfLineCoord_mk]

/-- The flow for the time `s` from a point of the incoming end. -/
theorem flowsTo_mk (hΨ : IsCollarFlow W f X a T Ψ G) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s < T - a)
    (y : M.carrier) : FlowsTo W f X s (W.inCollar (halfLineMk 0, y)) (Ψ (halfLineMk s, y)) := by
  have h0 : ((halfLineMk s, y) : EuclideanHalfSpace 1 × M.carrier).1.1 0 = s :=
    halfLineCoord_mk_of_nonneg hs₀
  have h := hΨ.flowsTo (halfLineMk s, y) (by rw [h0]; exact hs)
  rwa [h0] at h

end IsCollarFlow

end Flow

/-! ### The feet of the slab of a Morse chart -/

section Slab

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b c : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
  {p : W.carrier} {r ε₁ ε₂ t η ζ : ℝ}
  {Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {G : W.carrier → EuclideanHalfSpace 1 × M.carrier}

/-- The bottom edge of the slab lies in the image of the chart. -/
theorem IsMorseChart.bottomEdge_subset_target (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hη : 0 < η) : bottomEdge ε₁ ε₂ η ζ ⊆ χ.target := by
  intro q hq
  rw [hχ.target_eq, mem_ball_zero_iff]
  exact hH q (by rw [hq.1, abs_neg, abs_of_pos hη]) hq.2.le

/-- The chart carries the bottom edge of the slab into the level `f p - η`. -/
theorem IsMorseChart.apply_symm_of_mem_bottomEdge (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hη : 0 < η) {q : ℂ} (hq : q ∈ bottomEdge ε₁ ε₂ η ζ) : f (χ.symm q) = f p - η := by
  rw [hχ.apply_symm q (hχ.bottomEdge_subset_target hH hη hq), add_assoc, hq.1]
  ring

/-- The chart carries the bottom edge of the slab into the slab. -/
theorem IsMorseChart.symm_mem_chartSlab (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hη : 0 < η) {q : ℂ} (hq : q ∈ bottomEdge ε₁ ε₂ η ζ) :
    χ.symm q ∈ chartSlab f χ p η ζ := by
  have hqt := hχ.bottomEdge_subset_target hH hη hq
  refine ⟨χ.map_target hqt, ?_, ?_⟩
  · rw [hχ.apply_symm_of_mem_bottomEdge hH hη hq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
  · rw [χ.right_inv hqt]
    exact hq.2

/-- A point of the slab at the level `f p - η` is carried by the chart to the bottom edge. -/
theorem IsMorseChart.apply_mem_bottomEdge (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {x : W.carrier}
    (hx : x ∈ chartSlab f χ p η ζ) (hfx : f x = f p - η) : χ x ∈ bottomEdge ε₁ ε₂ η ζ := by
  refine ⟨?_, hx.2.2⟩
  have h1 := hχ.apply_symm (χ x) (χ.map_source hx.1)
  rw [χ.left_inv hx.1, hfx] at h1
  linarith

/-- The feet of the slab of a Morse chart: the points of the incoming end whose flow line,
followed for the time `s`, ends in the slab. -/
def footSet (f : W.carrier → ℝ) (χ : OpenPartialHomeomorph W.carrier ℂ) (p : W.carrier)
    (Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier) (s η ζ : ℝ) : Set M.carrier :=
  {y | Ψ (halfLineMk s, y) ∈ chartSlab f χ p η ζ}

variable (hW : IsElementary W f X χ p a b r ε₁ ε₂ t) (hc : f p = c)
  (hΨ : IsCollarFlow W f X a c Ψ G)
  (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
  (hη : 0 < η) (haη : a < c - η)

include hW hΨ hη haη in
/-- The flow line of a point of the incoming end, followed for the time `c - η - a`, ends at
the level `c - η`. -/
theorem IsCollarFlow.apply_mk_eq (y : M.carrier) :
    f (Ψ (halfLineMk (c - η - a), y)) = c - η := by
  have h0 : (halfLineMk (c - η - a) : EuclideanHalfSpace 1).1 0 = c - η - a :=
    halfLineCoord_mk_of_nonneg (by linarith)
  have h1 := hΨ.apply_eq hW.isMorseOn hW.isGradientLike
    (q := (halfLineMk (c - η - a), y)) (by rw [h0]; linarith)
  rw [h1, h0]
  ring

include hW hc hΨ hH hη in
/-- The flow line from the foot of a point of the bottom edge of the slab, followed for the time
`c - η - a`, ends at that point. -/
theorem IsCollarFlow.apply_mk_snd_symm {q : ℂ} (hq : q ∈ bottomEdge ε₁ ε₂ η ζ) :
    Ψ (halfLineMk (c - η - a), (G (χ.symm q)).2) = χ.symm q := by
  subst hc
  have h1 := hW.isMorseChart.apply_symm_of_mem_bottomEdge hH hη hq
  have h2 := hΨ.apply_mk_snd (x := χ.symm q) (by rw [h1]; linarith)
  rwa [h1] at h2

include hW hc hΨ hH hη in
/-- The foot of a point of the bottom edge of the slab is a foot of the slab. -/
theorem IsCollarFlow.snd_mem_footSet {q : ℂ} (hq : q ∈ bottomEdge ε₁ ε₂ η ζ) :
    (G (χ.symm q)).2 ∈ footSet f χ p Ψ (c - η - a) η ζ := by
  change Ψ (halfLineMk (c - η - a), (G (χ.symm q)).2) ∈ chartSlab f χ p η ζ
  rw [hΨ.apply_mk_snd_symm hW hc hH hη hq]
  exact hW.isMorseChart.symm_mem_chartSlab hH hη hq

include hW hc hΨ hη haη in
/-- The flow line of a foot of the slab ends on the bottom edge of the slab. -/
theorem IsCollarFlow.apply_mem_bottomEdge {y : M.carrier}
    (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) :
    χ (Ψ (halfLineMk (c - η - a), y)) ∈ bottomEdge ε₁ ε₂ η ζ :=
  hW.isMorseChart.apply_mem_bottomEdge hy (hc ▸ hΨ.apply_mk_eq hW hη haη y)

include hΨ hη haη in
/-- A foot of the slab is the foot of the end of its flow line. -/
theorem IsCollarFlow.snd_symm_apply {y : M.carrier}
    (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) :
    (G (χ.symm (χ (Ψ (halfLineMk (c - η - a), y))))).2 = y := by
  have h0 : (halfLineMk (c - η - a) : EuclideanHalfSpace 1).1 0 = c - η - a :=
    halfLineCoord_mk_of_nonneg (by linarith)
  have hy' : Ψ (halfLineMk (c - η - a), y) ∈ χ.source := hy.1
  rw [χ.left_inv hy', hΨ.left_inv (halfLineMk (c - η - a), y) (by rw [h0]; linarith)]

include hW hc hΨ hη haη in
/-- The feet of the slab form an open subset of the incoming end. -/
theorem IsCollarFlow.isOpen_footSet : IsOpen (footSet f χ p Ψ (c - η - a) η ζ) := by
  have hcont : Continuous fun y : M.carrier => Ψ (halfLineMk (c - η - a), y) :=
    hΨ.continuous_apply_mk (by rw [max_eq_left (by linarith)]; linarith)
  have hO : IsOpen (χ.source ∩ χ ⁻¹' {z : ℂ | |z.re * z.im| < ζ}) :=
    χ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
  have h : footSet f χ p Ψ (c - η - a) η ζ =
      (fun y : M.carrier => Ψ (halfLineMk (c - η - a), y)) ⁻¹'
        (χ.source ∩ χ ⁻¹' {z : ℂ | |z.re * z.im| < ζ}) := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.1, hy.2.2⟩
    · intro hy
      refine ⟨hy.1, ?_, hy.2⟩
      rw [hΨ.apply_mk_eq hW hη haη y, ← hc, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
  rw [h]
  exact hO.preimage hcont

end Slab

/-! ### The attaching map between two bordisms with the same Morse data -/

section Attach

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
  {p : W.carrier} {Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {G : W.carrier → EuclideanHalfSpace 1 × M.carrier}
  {W' : BordismB M' N'} {f' : W'.carrier → ℝ}
  {X' : (x : W'.carrier) → TangentSpace (𝓡∂ 2) x} {χ' : OpenPartialHomeomorph W'.carrier ℂ}
  {p' : W'.carrier} {Ψ' : EuclideanHalfSpace 1 × M'.carrier → W'.carrier}
  {G' : W'.carrier → EuclideanHalfSpace 1 × M'.carrier}
  {a b b' c r ε₁ ε₂ t t' η ζ : ℝ}

/-- The attaching map between the incoming ends of two bordisms with Morse charts: follow the
flow line of a point of the first incoming end for the time `s`, pass to the point of the second
bordism with the same chart coordinate, and take the foot of its flow line. -/
noncomputable def attachingMap (χ : OpenPartialHomeomorph W.carrier ℂ)
    (χ' : OpenPartialHomeomorph W'.carrier ℂ)
    (Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier)
    (G' : W'.carrier → EuclideanHalfSpace 1 × M'.carrier) (s : ℝ) (y : M.carrier) : M'.carrier :=
  (G' (χ'.symm (χ (Ψ (halfLineMk s, y))))).2

variable (hW : IsElementary W f X χ p a b r ε₁ ε₂ t) (hc : f p = c)
  (hΨ : IsCollarFlow W f X a c Ψ G)
  (hW' : IsElementary W' f' X' χ' p' a b' r ε₁ ε₂ t') (hc' : f' p' = c)
  (hΨ' : IsCollarFlow W' f' X' a c Ψ' G')
  (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
  (hη : 0 < η) (haη : a < c - η)

include hW hc hΨ hW' hc' hΨ' hH hη haη in
/-- The attaching map sends the feet of the first slab to feet of the second. -/
theorem attachingMap_mem_footSet {y : M.carrier} (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) :
    attachingMap χ χ' Ψ G' (c - η - a) y ∈ footSet f' χ' p' Ψ' (c - η - a) η ζ :=
  hΨ'.snd_mem_footSet hW' hc' hH hη (hΨ.apply_mem_bottomEdge hW hc hη haη hy)

include hW hc hΨ hW' hc' hΨ' hH hη haη in
/-- The attaching map in the other direction is a left inverse of the attaching map on the feet
of the slab. -/
theorem attachingMap_attachingMap {y : M.carrier} (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) :
    attachingMap χ' χ Ψ' G (c - η - a) (attachingMap χ χ' Ψ G' (c - η - a) y) = y := by
  have hq := hΨ.apply_mem_bottomEdge hW hc hη haη hy
  have h1 := hΨ'.apply_mk_snd_symm hW' hc' hH hη hq
  unfold attachingMap at h1 ⊢
  rw [h1, χ'.right_inv (hW'.isMorseChart.bottomEdge_subset_target hH hη hq)]
  exact hΨ.snd_symm_apply hη haη hy

include hW hc hΨ hW' hc' hΨ' hH hη haη in
/-- The attaching map is smooth on the feet of the slab. -/
theorem contMDiffOn_attachingMap :
    ContMDiffOn (𝓡 1) (𝓡 1) ∞ (attachingMap χ χ' Ψ G' (c - η - a))
      (footSet f χ p Ψ (c - η - a) η ζ) := by
  have h0 : (halfLineMk (c - η - a) : EuclideanHalfSpace 1).1 0 = c - η - a :=
    halfLineCoord_mk_of_nonneg (by linarith)
  have h1 : ContMDiff (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun y : M.carrier => ((halfLineMk (c - η - a) : EuclideanHalfSpace 1), y)) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 : ContMDiffOn (𝓡 1) (𝓡∂ 2) ∞ (fun y : M.carrier => Ψ (halfLineMk (c - η - a), y))
      (footSet f χ p Ψ (c - η - a) η ζ) :=
    hΨ.contMDiffOn.comp h1.contMDiffOn fun y _ => by
      change (halfLineMk (c - η - a) : EuclideanHalfSpace 1).1 0 < c - a
      rw [h0]
      linarith
  have h3 : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun y : M.carrier => χ (Ψ (halfLineMk (c - η - a), y)))
      (footSet f χ p Ψ (c - η - a) η ζ) :=
    hW.isMorseChart.contMDiffOn.comp h2 fun y hy => hy.1
  have h4 : ContMDiffOn (𝓡 1) (𝓡∂ 2) ∞
      (fun y : M.carrier => χ'.symm (χ (Ψ (halfLineMk (c - η - a), y))))
      (footSet f χ p Ψ (c - η - a) η ζ) :=
    hW'.isMorseChart.contMDiffOn_symm.comp h3 fun y hy =>
      hW'.isMorseChart.bottomEdge_subset_target hH hη (hΨ.apply_mem_bottomEdge hW hc hη haη hy)
  have h5 : ContMDiffOn (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun y : M.carrier => G' (χ'.symm (χ (Ψ (halfLineMk (c - η - a), y)))))
      (footSet f χ p Ψ (c - η - a) η ζ) :=
    hΨ'.contMDiffOn_symm.comp h4 fun y hy => by
      change f' (χ'.symm (χ (Ψ (halfLineMk (c - η - a), y)))) < c
      rw [hW'.isMorseChart.apply_symm_of_mem_bottomEdge hH hη
        (hΨ.apply_mem_bottomEdge hW hc hη haη hy), hc']
      linarith
  exact contMDiff_snd.comp_contMDiffOn h5

include hW hc hΨ hW' hc' hΨ' hH hη haη in
/-- The attaching map is a local diffeomorphism at the feet of the slab. -/
theorem isLocalDiffeomorphAt_attachingMap {y : M.carrier}
    (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) :
    IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (attachingMap χ χ' Ψ G' (c - η - a)) y :=
  ⟨{ toFun := attachingMap χ χ' Ψ G' (c - η - a)
     invFun := attachingMap χ' χ Ψ' G (c - η - a)
     source := footSet f χ p Ψ (c - η - a) η ζ
     target := footSet f' χ' p' Ψ' (c - η - a) η ζ
     map_source' := fun _ hy => attachingMap_mem_footSet hW hc hΨ hW' hc' hΨ' hH hη haη hy
     map_target' := fun _ hy => attachingMap_mem_footSet hW' hc' hΨ' hW hc hΨ hH hη haη hy
     left_inv' := fun _ hy => attachingMap_attachingMap hW hc hΨ hW' hc' hΨ' hH hη haη hy
     right_inv' := fun _ hy => attachingMap_attachingMap hW' hc' hΨ' hW hc hΨ hH hη haη hy
     open_source := hΨ.isOpen_footSet hW hc hη haη
     open_target := hΨ'.isOpen_footSet hW' hc' hη haη
     contMDiffOn_toFun := contMDiffOn_attachingMap hW hc hΨ hW' hc' hΨ' hH hη haη
     contMDiffOn_invFun := contMDiffOn_attachingMap hW' hc' hΨ' hW hc hΨ hH hη haη },
    hy, fun _ _ => rfl⟩

end Attach

/-! ### The attaching map preserves orientation -/

section Orient

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
  {p : W.carrier} {Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {G : W.carrier → EuclideanHalfSpace 1 × M.carrier}
  {W' : BordismB M' N'} {f' : W'.carrier → ℝ}
  {X' : (x : W'.carrier) → TangentSpace (𝓡∂ 2) x} {χ' : OpenPartialHomeomorph W'.carrier ℂ}
  {p' : W'.carrier} {Ψ' : EuclideanHalfSpace 1 × M'.carrier → W'.carrier}
  {G' : W'.carrier → EuclideanHalfSpace 1 × M'.carrier}
  {a b b' c r ε₁ ε₂ t t' η ζ : ℝ}

variable (hW : IsElementary W f X χ p a b r ε₁ ε₂ t) (hc : f p = c)
  (hΨ : IsCollarFlow W f X a c Ψ G)
  (hW' : IsElementary W' f' X' χ' p' a b' r ε₁ ε₂ t') (hc' : f' p' = c)
  (hΨ' : IsCollarFlow W' f' X' a c Ψ' G')
  (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
  (hdef : ε₁ = ε₂ → η < 2 * ζ) (hη : 0 < η) (haη : a < c - η)

include hW hc hΨ hH hdef hη haη in
/-- The flow line of a foot of the slab stays in the slab from the bottom edge up to the
critical level, and is a flow line there. -/
theorem IsCollarFlow.flowsTo_of_mem_footSet {y : M.carrier}
    (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) {σ : EuclideanHalfSpace 1}
    (hσ₀ : c - η - a ≤ σ.1 0) (hσ : σ.1 0 < c - a) :
    FlowsTo W f X (σ.1 0 - (c - η - a)) (Ψ (halfLineMk (c - η - a), y)) (Ψ (σ, y)) ∧
      Ψ (σ, y) ∈ chartSlab f χ p η ζ := by
  have hM := hW.isMorseOn
  have hX := hW.isGradientLike
  obtain ⟨z, hz1, hz2⟩ := (hΨ.flowsTo (σ, y) hσ).exists_split (σ := c - η - a)
    ⟨by linarith, hσ₀⟩
  have hz : z = Ψ (halfLineMk (c - η - a), y) :=
    FlowsTo.unique_right hM hX hz1 (hΨ.flowsTo_mk (by linarith) (by linarith) y)
  subst hz
  refine ⟨hz2, hW.isMorseChart.mem_chartSlab_of_flowsTo hX hH hdef hz2 hy ?_⟩
  rw [hΨ.apply_eq hM hX hσ, hc]
  change a + σ.1 0 ≤ c + η
  linarith

include hW hc hΨ hW' hc' hΨ' hH hdef hη haη in
/-- Between the bottom edge of the slab and the critical level, the charts carry the flow from
the feet of the first slab to the flow from their images under the attaching map. -/
theorem IsCollarFlow.symm_apply_eq_apply_attachingMap {y : M.carrier}
    (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ)
    {σ : EuclideanHalfSpace 1} (hσ₀ : c - η - a ≤ σ.1 0) (hσ : σ.1 0 < c - a) :
    χ'.symm (χ (Ψ (σ, y))) = Ψ' (σ, attachingMap χ χ' Ψ G' (c - η - a) y) := by
  obtain ⟨h1, h2⟩ := hΨ.flowsTo_of_mem_footSet hW hc hH hdef hη haη hy hσ₀ hσ
  have h3 := hW.isMorseChart.flowsTo_symm_comp hW.isGradientLike hW'.isMorseChart hH hdef h1 hy
    h2
  have hq := hΨ.apply_mem_bottomEdge hW hc hη haη hy
  have hlev : f' (χ'.symm (χ (Ψ (halfLineMk (c - η - a), y)))) = c - η := by
    rw [hW'.isMorseChart.apply_symm_of_mem_bottomEdge hH hη hq, hc']
  have h4 : FlowsTo W' f' X' (c - η - a)
      (W'.inCollar (halfLineMk 0, attachingMap χ χ' Ψ G' (c - η - a) y))
      (χ'.symm (χ (Ψ (halfLineMk (c - η - a), y)))) := by
    have h := hΨ'.flowsTo_snd (x := χ'.symm (χ (Ψ (halfLineMk (c - η - a), y))))
      (by rw [hlev]; linarith)
    rwa [hlev] at h
  have h5 := h4.trans h3
  have h6 : c - η - a + (σ.1 0 - (c - η - a)) = σ.1 0 := by ring
  rw [h6] at h5
  exact FlowsTo.unique_right hW'.isMorseOn hW'.isGradientLike h5
    (hΨ'.flowsTo (σ, attachingMap χ χ' Ψ G' (c - η - a) y) hσ)

include hW hc hΨ hW' hc' hΨ' hH hdef hη haη in
/-- The attaching map preserves orientation at the feet of the slab. -/
theorem preservesAt_attachingMap {y : M.carrier} (hy : y ∈ footSet f χ p Ψ (c - η - a) η ζ) :
    M.orientation.PreservesAt M'.orientation (attachingMap χ χ' Ψ G' (c - η - a)) y := by
  have hσ₁ : (halfLineMk (c - η / 2 - a) : EuclideanHalfSpace 1).1 0 = c - η / 2 - a :=
    halfLineCoord_mk_of_nonneg (by linarith)
  have hσ₁0 : c - η - a ≤ (halfLineMk (c - η / 2 - a) : EuclideanHalfSpace 1).1 0 := by
    rw [hσ₁]
    linarith
  have hσ₁c : (halfLineMk (c - η / 2 - a) : EuclideanHalfSpace 1).1 0 < c - a := by
    rw [hσ₁]
    linarith
  have hσ₁lt : c - η - a < (halfLineMk (c - η / 2 - a) : EuclideanHalfSpace 1).1 0 := by
    rw [hσ₁]
    linarith
  have hcoord : Continuous fun q : EuclideanHalfSpace 1 × M.carrier => q.1.1 0 :=
    continuous_halfLineCoord.comp continuous_fst
  -- the points and their memberships
  have hloc := isLocalDiffeomorphAt_attachingMap hW hc hΨ hW' hc' hΨ' hH hη haη hy
  have hflow := hΨ.symm_apply_eq_apply_attachingMap hW hc hW' hc' hΨ' hH hdef hη haη hy hσ₁0 hσ₁c
  have hx₁ := (hΨ.flowsTo_of_mem_footSet hW hc hH hdef hη haη hy hσ₁0 hσ₁c).2
  have hq₁ : χ (Ψ (halfLineMk (c - η / 2 - a), y)) ∈ χ'.target := by
    rw [hW'.isMorseChart.target_eq, ← hW.isMorseChart.target_eq]
    exact χ.map_source hx₁.1
  have hz₁ : f' (χ'.symm (χ (Ψ (halfLineMk (c - η / 2 - a), y)))) < c := by
    rw [hflow, hΨ'.apply_eq hW'.isMorseOn hW'.isGradientLike hσ₁c]
    change a + (halfLineMk (c - η / 2 - a) : EuclideanHalfSpace 1).1 0 < c
    linarith
  -- near the point above the foot, the product of the identity and the attaching map is the
  -- composite of the first flow, the charts and the inverse of the second flow
  have hev : (G' ∘ χ'.symm ∘ χ ∘ Ψ) =ᶠ[𝓝 (halfLineMk (c - η / 2 - a), y)]
      Prod.map id (attachingMap χ χ' Ψ G' (c - η - a)) := by
    have hO : ∀ᶠ q in 𝓝 ((halfLineMk (c - η / 2 - a), y) : EuclideanHalfSpace 1 × M.carrier),
        c - η - a < q.1.1 0 ∧ q.1.1 0 < c - a ∧ q.2 ∈ footSet f χ p Ψ (c - η - a) η ζ :=
      (hcoord.continuousAt.eventually (lt_mem_nhds hσ₁lt)).and
        ((hcoord.continuousAt.eventually (gt_mem_nhds hσ₁c)).and
          (continuous_snd.continuousAt.eventually
            ((hΨ.isOpen_footSet hW hc hη haη).mem_nhds hy)))
    filter_upwards [hO] with q hq
    have h1 := hΨ.symm_apply_eq_apply_attachingMap hW hc hW' hc' hΨ' hH hdef hη haη hq.2.2 hq.1.le
      hq.2.1
    change G' (χ'.symm (χ (Ψ (q.1, q.2)))) = _
    rw [h1, hΨ'.left_inv _ hq.2.1]
    rfl
  -- each of the four maps preserves orientation
  have hΨd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) Ψ (halfLineMk (c - η / 2 - a), y) :=
    (hΨ.contMDiffOn.contMDiffAt
      ((isOpen_setOf_halfLine_coord_lt (c - a)).mem_nhds hσ₁c)).mdifferentiableAt (by simp)
  have hχd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) χ (Ψ (halfLineMk (c - η / 2 - a), y)) :=
    (hW.isMorseChart.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hx₁.1)).mdifferentiableAt
      (by simp)
  have hχ'd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) χ'.symm
      (χ (Ψ (halfLineMk (c - η / 2 - a), y))) :=
    (hW'.isMorseChart.contMDiffOn_symm.contMDiffAt
      (χ'.open_target.mem_nhds hq₁)).mdifferentiableAt (by simp)
  have hG'd : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) G'
      (χ'.symm (χ (Ψ (halfLineMk (c - η / 2 - a), y)))) :=
    (hΨ'.contMDiffOn_symm.contMDiffAt ((isOpen_lt hW'.isMorseOn.contMDiff.continuous
      continuous_const).mem_nhds hz₁)).mdifferentiableAt (by simp)
  have hΨp := hΨ.preservesAt (halfLineMk (c - η / 2 - a), y) hσ₁c
  have hχp := hW.isMorseChart.preservesAt _ hx₁.1
  have hχ'p : PlanarDomain.planeOrientation.PreservesAt W'.orientation χ'.symm
      (χ (Ψ (halfLineMk (c - η / 2 - a), y))) := by
    have hs := χ'.map_target hq₁
    have h1 := Orientation.PreservesAt.of_comp_right (ψ := χ'.symm)
      (hW'.isMorseChart.preservesAt _ hs)
      ((Orientation.preservesAt_id W'.orientation _).congr_of_eventuallyEq
        (by filter_upwards [χ'.open_source.mem_nhds hs] with u hu using (χ'.left_inv hu).symm))
      (by rw [χ'.right_inv hq₁]; exact hχ'd)
      ((hW'.isMorseChart.contMDiffOn.contMDiffAt
        (χ'.open_source.mem_nhds hs)).mdifferentiableAt (by simp))
    rwa [χ'.right_inv hq₁] at h1
  have hG'p := hΨ'.preservesAt_symm _ hz₁
  have hd1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (χ ∘ Ψ)
      (halfLineMk (c - η / 2 - a), y) :=
    MDifferentiableAt.comp (halfLineMk (c - η / 2 - a), y) hχd hΨd
  have hd2 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) (χ'.symm ∘ χ ∘ Ψ)
      (halfLineMk (c - η / 2 - a), y) :=
    MDifferentiableAt.comp (halfLineMk (c - η / 2 - a), y) hχ'd hd1
  have h1 := hχp.comp hΨp hχd hΨd
  have h2 := Orientation.PreservesAt.comp (g := χ'.symm) (f := χ ∘ Ψ) hχ'p h1 hχ'd hd1
  have h3 := Orientation.PreservesAt.comp (g := G') (f := χ'.symm ∘ χ ∘ Ψ) hG'p h2 hG'd hd2
  exact Orientation.PreservesAt.snd_of_prodMap
    (p := ((halfLineMk (c - η / 2 - a), y) : EuclideanHalfSpace 1 × M.carrier))
    (h3.congr_of_eventuallyEq hev) (Orientation.preservesAt_id _ _)
    (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective mdifferentiableAt_id
    (hloc.mdifferentiableAt (by simp))

end Orient

/-! ### The attaching map of two elementary Morse data -/

section Main

variable {M N M₀ L : ClosedOrientedManifold 1}

/-- The attaching map.  For two elementary Morse data with the same critical value, chart
radius and signs, around a critical point that is not a minimum, the feet on the incoming end of
`W` of the flow lines through the bottom edge of the slab form an open set, on which the map `θ`
to the incoming end of `E`, sending the foot in `W` of a point of the bottom edge to the foot in
`E` of the point with the same chart coordinate, is an injective orientation-preserving local
diffeomorphism. -/
theorem IsElementary.exists_attachingMap {E : BordismB M₀ L} {F : E.carrier → ℝ}
    {XE : (x : E.carrier) → TangentSpace (𝓡∂ 2) x} {χE : OpenPartialHomeomorph E.carrier ℂ}
    {pE : E.carrier} {W : BordismB M N} {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {a t b r ε₁ ε₂ η ζ : ℝ}
    (hE : IsElementary E F XE χE pE a t r ε₁ ε₂ t) (hW : IsElementary W f X χ p a b r ε₁ ε₂ t)
    (hε₁ : ε₁ = -1) (hc : F pE = f p) (hη : 0 < η) (hζ : 0 < ζ) (haη : a < f p - η)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ) :
    ∃ (g : ℂ → M.carrier) (θ : M.carrier → M₀.carrier),
      ContinuousOn g (bottomEdge ε₁ ε₂ η ζ) ∧
      (∀ q ∈ bottomEdge ε₁ ε₂ η ζ,
        FlowsTo W f X (f p - η - a) (W.inCollar (halfLineMk 0, g q)) (χ.symm q) ∧
        FlowsTo E F XE (F pE - η - a) (E.inCollar (halfLineMk 0, θ (g q))) (χE.symm q)) ∧
      IsOpen (g '' bottomEdge ε₁ ε₂ η ζ) ∧
      ContMDiffOn (𝓡 1) (𝓡 1) ∞ θ (g '' bottomEdge ε₁ ε₂ η ζ) ∧
      InjOn θ (g '' bottomEdge ε₁ ε₂ η ζ) ∧
      ∀ y ∈ g '' bottomEdge ε₁ ε₂ η ζ, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ θ y ∧
        M.orientation.PreservesAt M₀.orientation θ y := by
  -- the critical point is the lowest one on both sides
  have hcritW : ∀ x ∈ criticalSet W f, f p ≤ f x := fun x hx => by
    by_contra hlt
    rw [hW.eq_of_le x hx (by linarith [hW.lt])] at hlt
    exact hlt le_rfl
  have hcritE : ∀ x ∈ criticalSet E F, f p ≤ F x := fun x hx => by
    by_contra hlt
    rw [hE.eq_of_le x hx (by linarith [hE.lt]), hc] at hlt
    exact hlt le_rfl
  -- the levels of the bottom edge
  have hlevW : ∀ q ∈ bottomEdge ε₁ ε₂ η ζ, f (χ.symm q) = f p - η := fun q hq =>
    hW.isMorseChart.apply_symm_of_mem_bottomEdge hH hη hq
  have hlevE : ∀ q ∈ bottomEdge ε₁ ε₂ η ζ, F (χE.symm q) = f p - η := fun q hq => by
    rw [hE.isMorseChart.apply_symm_of_mem_bottomEdge hH hη hq, hc]
  -- the incoming ends are not empty
  obtain ⟨q₀, hq₀⟩ : (bottomEdge ε₁ ε₂ η ζ).Nonempty := by
    rw [hε₁]
    exact bottomEdge_neg_nonempty hη hζ
  have hne : Nonempty M.carrier := by
    obtain ⟨y, -⟩ := hW.isGradientLike.exists_flowsTo_inCollar_of_lt hW.isMorseOn hcritW
      (x := χ.symm q₀) (by rw [hlevW q₀ hq₀]; linarith)
    exact ⟨y⟩
  have hne₀ : Nonempty M₀.carrier := by
    obtain ⟨y, -⟩ := hE.isGradientLike.exists_flowsTo_inCollar_of_lt hE.isMorseOn hcritE
      (x := χE.symm q₀) (by rw [hlevE q₀ hq₀]; linarith)
    exact ⟨y⟩
  -- the flows from the incoming ends
  obtain ⟨Ψ, G, hΨ⟩ := hW.isGradientLike.exists_isCollarFlow hW.isMorseOn
    (hW.lt.le.trans hW.le) hcritW
  obtain ⟨ΨE, GE, hΨE⟩ := hE.isGradientLike.exists_isCollarFlow hE.isMorseOn
    (hc ▸ hE.lt.le) hcritE
  have himg : (fun q => (G (χ.symm q)).2) '' bottomEdge ε₁ ε₂ η ζ =
      footSet f χ p Ψ (f p - η - a) η ζ := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hΨ.snd_mem_footSet hW rfl hH hη hq
    · intro hy
      exact ⟨χ (Ψ (halfLineMk (f p - η - a), y)), hΨ.apply_mem_bottomEdge hW rfl hη haη hy,
        hΨ.snd_symm_apply hη haη hy⟩
  refine ⟨fun q => (G (χ.symm q)).2, attachingMap χ χE Ψ GE (f p - η - a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn χ.symm (bottomEdge ε₁ ε₂ η ζ) :=
      χ.continuousOn_symm.mono (hW.isMorseChart.bottomEdge_subset_target hH hη)
    exact continuous_snd.comp_continuousOn
      (hΨ.contMDiffOn_symm.continuousOn.comp h1 fun q hq => by
        change f (χ.symm q) < f p
        rw [hlevW q hq]
        linarith)
  · intro q hq
    constructor
    · have h1 := hΨ.flowsTo_snd (x := χ.symm q) (by rw [hlevW q hq]; linarith)
      rwa [hlevW q hq] at h1
    · have h1 := hΨE.flowsTo_snd (x := χE.symm q) (by rw [hlevE q hq]; linarith)
      rw [hlevE q hq, ← hc] at h1
      have h2 : attachingMap χ χE Ψ GE (f p - η - a) (G (χ.symm q)).2 = (GE (χE.symm q)).2 := by
        unfold attachingMap
        rw [hΨ.apply_mk_snd_symm hW rfl hH hη hq,
          χ.right_inv (hW.isMorseChart.bottomEdge_subset_target hH hη hq)]
      rw [h2]
      exact h1
  · rw [himg]
    exact hΨ.isOpen_footSet hW rfl hη haη
  · rw [himg]
    exact contMDiffOn_attachingMap hW rfl hΨ hE hc hΨE hH hη haη
  · rw [himg]
    intro y₁ h₁ y₂ h₂ h
    have h3 := congrArg (attachingMap χE χ ΨE G (f p - η - a)) h
    rwa [attachingMap_attachingMap hW rfl hΨ hE hc hΨE hH hη haη h₁,
      attachingMap_attachingMap hW rfl hΨ hE hc hΨE hH hη haη h₂] at h3
  · rw [himg]
    intro y hy
    exact ⟨isLocalDiffeomorphAt_attachingMap hW rfl hΨ hE hc hΨE hH hη haη hy,
      preservesAt_attachingMap hW rfl hΨ hE hc hΨE hH hdef hη haη hy⟩

end Main

end BordismB
