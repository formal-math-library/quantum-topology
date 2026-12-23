import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.Covering.Continuation
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Turning numbers of developed annuli

Let a group act faithfully on the plane by isometries, and let an annulus be immersed in a space
with a structure modelled on the plane. If the structure develops the annulus with trivial holonomy,
the core of the annulus becomes a closed curve in the plane. Its turning number counts how often the
direction of short chords turns around.

* `HasTurningNumber`: the turning number of a closed curve in the plane.
* `exists_isDevelopingMap_of_family`: an isotopy of the annulus keeps trivial holonomy and the
  turning number.
* `hasTurningNumber_of_exp` and `HasTurningNumber.eq_or_eq_neg`: a circle that is run through `n`
  times has the turning number `n`, and its image under an isometry has the turning number `n`
  or `-n`.
-/

open Set Topology Filter

namespace AdditionalLemmas.EuclideanAnnulus

/-- A continuous real function on a neighbourhood of a point of the plane is not injective. -/
theorem not_injOn_of_mem_nhds {p : ℝ × ℝ} {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 p) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r W) : ¬ InjOn r W := by
  intro hi
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hW
  let q : ℝ → ℝ × ℝ := fun θ => (p.1 + η / 2 * Real.cos θ, p.2 + η / 2 * Real.sin θ)
  have hq : ∀ θ, q θ ∈ W := by
    intro θ
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [q, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hη)]
    have h1 := Real.abs_cos_le_one θ
    have h2 := Real.abs_sin_le_one θ
    constructor <;> nlinarith
  have hc : Continuous fun θ => r (q θ) :=
    hr.comp_continuous (by fun_prop) hq
  have hpi : ∀ θ, r (q (θ + Real.pi)) ≠ r (q θ) := by
    intro θ h
    have h' := hi (hq _) (hq _) h
    simp only [q, Real.cos_add_pi, Real.sin_add_pi, Prod.mk.injEq] at h'
    have h1 : Real.cos θ = 0 := by nlinarith [h'.1]
    have h2 : Real.sin θ = 0 := by nlinarith [h'.2]
    have := Real.sin_sq_add_cos_sq θ
    rw [h1, h2] at this
    norm_num at this
  obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge
    (f := fun θ => r (q (θ + Real.pi)) - r (q θ)) (c := 0)
    ((hc.comp (continuous_add_const Real.pi)).sub hc)
    (by
      by_cases h : r (q (0 + Real.pi)) - r (q 0) ≤ 0
      · exact ⟨0, h⟩
      · refine ⟨Real.pi, ?_⟩
        have : q (Real.pi + Real.pi) = q 0 := by simp [q, ← two_mul]
        rw [this]
        rw [zero_add] at h
        linarith)
    (by
      by_cases h : 0 ≤ r (q (0 + Real.pi)) - r (q 0)
      · exact ⟨0, h⟩
      · refine ⟨Real.pi, ?_⟩
        have : q (Real.pi + Real.pi) = q 0 := by simp [q, ← two_mul]
        rw [this]
        rw [zero_add] at h
        linarith)
  exact hpi θ (sub_eq_zero.1 hθ)

variable {G : Type*} [Group G] [MulAction G ℂ] [FaithfulSMul G ℂ] [IsIsometricSMul G ℂ]

/-- An isometry of the plane that fixes the values of an injective continuous function on a
neighbourhood of a point of the plane is the identity. -/
theorem eq_one_of_forall_smul_eq {p : ℝ × ℝ} {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 p) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f W) (hi : InjOn f W) {g : G} (hg : ∀ q ∈ W, g • f q = f q) : g = 1 := by
  refine FaithfulSMul.eq_of_smul_eq_smul (α := ℂ) fun b => ?_
  rw [one_smul]
  by_contra hb
  -- the fixed points of `g` lie on the bisector of `b` and `g • b`
  have key : ∀ q ∈ W, 2 * (f q * (starRingEnd ℂ) (g • b - b)).re =
      Complex.normSq (g • b) - Complex.normSq b := by
    intro q hq
    have h : dist (f q) (g • b) = dist (f q) b := by
      conv_lhs => rw [← hg q hq]
      exact dist_smul g _ _
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_sub] at h
    rw [map_sub, mul_sub, Complex.sub_re]
    linarith
  refine not_injOn_of_mem_nhds hW (r := fun q => (f q * (starRingEnd ℂ) (g • b - b)).im)
    (by fun_prop) fun q hq q' hq' h => hi hq hq' ?_
  refine mul_right_cancel₀ (b := (starRingEnd ℂ) (g • b - b)) ?_ (Complex.ext ?_ h)
  · rwa [Ne, map_eq_zero, sub_eq_zero]
  · linarith [key q hq, key q' hq']

/-- Two continuous complex functions on a preconnected space with the same exponential differ by a
constant multiple of `2πi`. -/
theorem exists_int_of_exp_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] [Nonempty A]
    {F F' : A → ℂ} (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ a, Complex.exp (F a) = Complex.exp (F' a)) :
    ∃ m : ℤ, ∀ a, F a = F' a + m * (2 * Real.pi * Complex.I) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h a₀)
  refine ⟨m, congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hF (by fun_prop)
    (funext fun a => Subtype.ext ?_) a₀ hm)⟩
  exact (h a).trans (Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast; ring⟩)

/-- The closed curve `s ↦ D (s, 0)` of period `2π` has the turning number `n`: for all small `ε ≠ 0`
the direction of the chord from `D (s, 0)` to `D (s + ε, 0)` turns `n` times around when `s` runs
through a period. -/
def HasTurningNumber (D : ℝ × ℝ → ℂ) (n : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∃ θ : ℝ → ℂ, Continuous θ ∧
    (∀ s, Complex.exp (θ s) = D (s + ε, 0) - D (s, 0)) ∧
    ∀ s, θ (s + 2 * Real.pi) = θ s + n * (2 * Real.pi * Complex.I)

/-- The turning number does not change in a family of locally injective maps. -/
theorem HasTurningNumber.of_family {E : (ℝ × ℝ) × ℝ → ℂ} (hE : Continuous E)
    (hi : ∀ x, ∃ W ∈ 𝓝 x, ∀ p q t, (p, t) ∈ W → (q, t) ∈ W → E (p, t) = E (q, t) → p = q)
    (hp : ∀ s u t, E ((s + 2 * Real.pi, u), t) = E ((s, u), t)) {n : ℤ}
    (h : HasTurningNumber (fun p => E (p, 0)) n) : HasTurningNumber (fun p => E (p, 1)) n := by
  have hne : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc 0 (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1,
      ε ≠ 0 → E ((x.1 + ε, 0), x.2) ≠ E ((x.1, 0), x.2) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun x _ => ?_
    obtain ⟨W, hW, hWi⟩ := hi ((x.1, 0), x.2)
    have c₁ : Continuous fun z : ℝ × (ℝ × ℝ) => ((z.2.1 + z.1, (0 : ℝ)), z.2.2) := by fun_prop
    have c₂ : Continuous fun z : ℝ × (ℝ × ℝ) => ((z.2.1, (0 : ℝ)), z.2.2) := by fun_prop
    filter_upwards [c₁.continuousAt.preimage_mem_nhds (x := (0, x)) (by simpa using hW),
      c₂.continuousAt.preimage_mem_nhds (x := (0, x)) hW] with z h₁ h₂ hz he
    simpa [hz] using hWi _ _ _ h₁ h₂ he
  filter_upwards [h, hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ε ⟨θ, hθ, hθe, hθp⟩ hε hε0
  -- the chords of all the curves, with the parameter of the family kept in `[0, 1]`
  let N : C(ℝ × ℝ, ℂ) := ⟨fun x => E ((x.1 + ε, 0), projIcc (0 : ℝ) 1 zero_le_one x.2) -
    E ((x.1, 0), projIcc (0 : ℝ) 1 zero_le_one x.2), by fun_prop⟩
  have hNp : ∀ t, Function.Periodic (fun s => N (s, t)) (2 * Real.pi) := fun t s => by
    simp only [N, ContinuousMap.coe_mk, hp, add_right_comm s]
  have hN : ∀ x, N x ≠ 0 := by
    rintro ⟨s, t⟩ h0
    obtain ⟨y, hy, hsy⟩ := (hNp t).exists_mem_Ico₀ Real.two_pi_pos s
    exact hε (y, projIcc (0 : ℝ) 1 zero_le_one t) ⟨⟨hy.1, hy.2.le⟩, Subtype.coe_prop _⟩ hε0
      (sub_eq_zero.1 (hsy.symm.trans h0))
  have hN0 : ∀ s, N (s, 0) = E ((s + ε, 0), 0) - E ((s, 0), 0) := fun s => by
    simp [N]
  have hN1 : ∀ s, N (s, 1) = E ((s + ε, 0), 1) - E ((s, 0), 1) := fun s => by
    simp [N]
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts N
    (a₀ := (0, 0)) ((hθe 0).trans (hN0 0).symm) hN
  have hL' : ∀ x, Complex.exp (L x) = N x := congrFun hL
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (F := fun x : ℝ × ℝ => L (x.1 + 2 * Real.pi, x.2))
    (F' := L) (by fun_prop) L.continuous fun x => by rw [hL', hL']; exact hNp x.2 x.1
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq (F := fun s => L (s, 0)) (F' := θ) (by fun_prop) hθ
    fun s => by rw [hL', hθe, hN0]
  have hmn : (m : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by
    have h1 := hm (0, 0)
    simp only [hk, hθp] at h1
    linear_combination -h1
  refine ⟨fun s => L (s, 1), by fun_prop, fun s => (hL' _).trans (hN1 s), fun s => ?_⟩
  rw [← hmn]
  exact hm (s, 1)

/-- A circle that is run through `n ≠ 0` times has the turning number `n`. -/
theorem hasTurningNumber_of_exp {D : ℝ × ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) {n : ℤ} (hn : n ≠ 0)
    (hD : ∀ s, D (s, 0) = c * Complex.exp (n * s * Complex.I)) : HasTurningNumber D n := by
  have hd : HasDerivAt (fun s : ℝ => c * Complex.exp (n * s * Complex.I))
      (c * (Complex.exp (n * (0 : ℝ) * Complex.I) * (n * 1 * Complex.I))) 0 :=
    (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (n : ℂ)).mul_const
      Complex.I).cexp.const_mul c
  filter_upwards [hd.eventually_ne (c := c) (by simp [hc, hn])] with ε hε
  refine ⟨fun s => Complex.log (c * Complex.exp (n * ε * Complex.I) - c) + n * s * Complex.I,
    by fun_prop, fun s => ?_, fun s => ?_⟩
  · rw [Complex.exp_add, Complex.exp_log (sub_ne_zero.2 hε), hD, hD, Complex.ofReal_add, mul_add,
      add_mul, Complex.exp_add]
    ring
  · push_cast
    ring

omit [FaithfulSMul G ℂ] in
/-- If an isometry of the plane takes a circle that is run through `n` times to a curve with the
turning number `m`, then `m = n` or `m = -n`. -/
theorem HasTurningNumber.eq_or_eq_neg {D : ℝ × ℝ → ℂ} {c : ℂ} {n m : ℤ}
    (hD : ∀ s, D (s, 0) = c * Complex.exp (n * s * Complex.I)) {g : G}
    (h : HasTurningNumber (fun p => g • D p) m) : m = n ∨ m = -n := by
  obtain ⟨ε, θ, hθ, hθe, hθp⟩ := h.exists
  -- the chords run through a circle `n` or `-n` times
  have key : ∀ (k : ℤ) (v : ℂ), (∀ s : ℝ, g • D (s + ε, 0) - g • D (s, 0) =
      v * Complex.exp (k * s * Complex.I)) → m = k := by
    intro k v hk
    obtain ⟨l, hl⟩ := exists_int_of_exp_eq (F := θ) (F' := fun s => θ 0 + k * s * Complex.I) hθ
      (by fun_prop) fun s => by rw [Complex.exp_add, hθe, hθe, hk, hk]; simp
    have h0 := hl 0
    have h1 := hl (0 + 2 * Real.pi)
    push_cast at h0 h1
    have h2 : (k - m : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination hθp 0 - h1 + h0
    have h3 := (mul_eq_zero.1 h2).resolve_right Complex.two_pi_I_ne_zero
    exact_mod_cast (sub_eq_zero.1 h3).symm
  have hD' : ∀ s : ℝ, D (s + ε, 0) - D (s, 0) =
      c * (Complex.exp (n * ε * Complex.I) - 1) * Complex.exp (n * s * Complex.I) := fun s => by
    rw [hD, hD, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
    ring
  let A : ℂ ≃ₗᵢ[ℝ] ℂ := (IsometryEquiv.constSMul g).toRealLinearIsometryEquiv
  have hA : ∀ x y, g • x - g • y = A (x - y) := fun x y => by
    rw [map_sub]
    simp [A]
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex A
  · refine Or.inl (key n (a * (c * (Complex.exp (n * ε * Complex.I) - 1))) fun s => ?_)
    rw [hA, hD', ha, rotation_apply]
    ring
  · refine Or.inr (key (-n) (a * (starRingEnd ℂ) (c * (Complex.exp (n * ε * Complex.I) - 1)))
      fun s => ?_)
    rw [hA, hD', ha, LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply,
      map_mul, ← Complex.exp_conj]
    simp [mul_assoc]

variable {M : Type*} [TopologicalSpace M] {S : GXStructure G ℂ M}

/-- An element of the group that fixes the values of a chart along a locally injective map of the
plane near a point is `1`. -/
theorem eq_one_of_eventually {κ : ℝ × ℝ → M} (hκ : Continuous κ)
    (hi : ∀ p q, dist p q < 1 → κ p = κ q → p = q) {φ : PartialHomeomorph M ℂ} (hφ : φ ∈ S.atlas)
    {p : ℝ × ℝ} (hp : κ p ∈ φ.source) {g : G} (hg : ∀ᶠ q in 𝓝 p, g • φ (κ q) = φ (κ q)) :
    g = 1 := by
  have hs : κ ⁻¹' φ.source ∈ 𝓝 p :=
    hκ.continuousAt.preimage_mem_nhds ((S.isOpen_source φ hφ).mem_nhds hp)
  refine eq_one_of_forall_smul_eq
    (inter_mem (inter_mem hs (Metric.ball_mem_nhds p (half_pos one_pos))) hg)
    (f := fun q => φ (κ q)) (φ.continuousOn.comp hκ.continuousOn fun q hq => hq.1.1)
    (fun q hq q' hq' h => hi q q' ?_ (φ.injOn hq.1.1 hq'.1.1 h)) fun q hq => hq.2
  have h1 := Metric.mem_ball.1 hq.1.2
  have h2 := Metric.mem_ball.1 hq'.1.2
  linarith [dist_triangle_right q q' p]

/-- Two maps that develop the same locally injective map of the plane differ by an element of the
group. -/
theorem exists_forall_eq_smul {κ : ℝ × ℝ → M} (hκ : Continuous κ)
    (hi : ∀ p q, dist p q < 1 → κ p = κ q → p = q) {D D' : ℝ × ℝ → ℂ}
    (hD : S.IsDevelopingMap κ D) (hD' : S.IsDevelopingMap κ D') : ∃ g : G, ∀ p, D' p = g • D p :=
  exists_forall_eq_smul_of_eventually_eq_smul (U := fun i : S.atlas => κ ⁻¹' i.1.source)
    (f := fun i p => i.1 (κ p))
    (fun p =>
      let ⟨φ, hφ, hp⟩ := S.exists_mem_source (κ p)
      ⟨⟨φ, hφ⟩, hp⟩)
    (fun i _ hp _ hg => eq_one_of_eventually hκ hi i.2 hp hg)
    (fun i p hp => hD p i.1 i.2 hp) fun i p hp => hD' p i.1 i.2 hp

/-- **Continuation along an isotopy.** Let `K` be a family of immersions of an annulus in `M`, given
on the universal covering of the annulus. If `D` develops the first of them with trivial holonomy,
some `D'` develops the last one with trivial holonomy and the same turning number. -/
theorem exists_isDevelopingMap_of_family {K : (ℝ × ℝ) × ℝ → M} (hK : Continuous K)
    (hi : ∀ t p q, dist p q < 1 → K (p, t) = K (q, t) → p = q)
    (hp : ∀ s u t, K ((s + 2 * Real.pi, u), t) = K ((s, u), t)) {D : ℝ × ℝ → ℂ}
    (hD : S.IsDevelopingMap (fun p => K (p, 0)) D)
    (hDp : ∀ s u, D (s + 2 * Real.pi, u) = D (s, u)) {n : ℤ} (hn : HasTurningNumber D n) :
    ∃ D' : ℝ × ℝ → ℂ, S.IsDevelopingMap (fun p => K (p, 1)) D' ∧
      (∀ s u, D' (s + 2 * Real.pi, u) = D' (s, u)) ∧ HasTurningNumber D' n := by
  have hslice : ∀ t : ℝ, Continuous fun p : ℝ × ℝ => (p, t) := fun t => by fun_prop
  let U : S.atlas → Set ((ℝ × ℝ) × ℝ) := fun i => K ⁻¹' i.1.source
  let f : S.atlas → (ℝ × ℝ) × ℝ → ℂ := fun i x => i.1 (K x)
  have hcov : ∀ x, ∃ i, x ∈ U i := fun x =>
    let ⟨φ, hφ, hx⟩ := S.exists_mem_source (K x)
    ⟨⟨φ, hφ⟩, hx⟩
  have hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1 :=
    fun i x hx g hg => eq_one_of_eventually (hK.comp (hslice x.2)) (hi x.2) i.2 hx
      ((hslice x.2).continuousAt.eventually hg)
  -- a continuation along the family that begins with `D`
  obtain ⟨E₀, hE₀⟩ := exists_forall_eventually_eq_smul (G := G) (U := U) (f := f)
    (fun i => (S.isOpen_source i.1 i.2).preimage hK) hcov
    (fun i j x hx =>
      let ⟨g, hg⟩ := S.transition i.1 i.2 j.1 j.2 (K x) hx
      ⟨g, hK.continuousAt.eventually hg⟩) hrigid
  obtain ⟨h, hh⟩ := exists_forall_eq_smul (hK.comp (hslice 0)) (hi 0) (D := fun p => E₀ (p, 0))
    (fun p φ hφ hp =>
      let ⟨g, hg⟩ := hE₀ ⟨φ, hφ⟩ (p, 0) hp
      ⟨g, (hslice 0).continuousAt.eventually hg⟩) hD
  let E : (ℝ × ℝ) × ℝ → ℂ := fun x => h • E₀ x
  have hE0 : ∀ p, E (p, 0) = D p := fun p => (hh p).symm
  have hE : ∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, E y = g • f i y := by
    intro i x hx
    obtain ⟨g, hg⟩ := hE₀ i x hx
    refine ⟨h * g, ?_⟩
    filter_upwards [hg] with y hy
    rw [mul_smul, ← hy]
  -- it has trivial holonomy
  let τ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun x => ((x.1.1 + 2 * Real.pi, x.1.2), x.2)
  have hτ : Continuous τ := by fun_prop
  have hKτ : ∀ x, K (τ x) = K x := fun x => hp _ _ _
  obtain ⟨k, hk⟩ := exists_forall_eq_smul_of_eventually_eq_smul (dev := E)
    (dev' := fun x => E (τ x)) hcov hrigid hE (fun i x hx => by
      obtain ⟨g, hg⟩ := hE i (τ x) (by rwa [mem_preimage, hKτ])
      refine ⟨g, ?_⟩
      filter_upwards [hτ.continuousAt.eventually hg] with y hy
      rw [hy]
      simp only [f, hKτ])
  have hk1 : k = 1 := by
    obtain ⟨i, hx⟩ := hcov (0, 0)
    obtain ⟨g, hg⟩ := hE i (0, 0) hx
    have h1 : g⁻¹ * k * g = 1 := by
      refine eq_one_of_eventually (hK.comp (hslice 0)) (hi 0) i.2 hx ?_
      filter_upwards [(hslice 0).continuousAt.eventually hg] with p hgp
      have h2 : k • E (p, 0) = E (p, 0) :=
        (hk (p, 0)).symm.trans (((hE0 _).trans (hDp p.1 p.2)).trans (hE0 p).symm)
      rw [hgp] at h2
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
      exact h2
    simpa [mul_assoc, inv_mul_eq_one] using h1
  have hEp : ∀ s u t, E ((s + 2 * Real.pi, u), t) = E ((s, u), t) := fun s u t => by
    have := hk ((s, u), t)
    rwa [hk1, one_smul] at this
  have hEc : Continuous E := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨i, hx⟩ := hcov x
    obtain ⟨g, hg⟩ := hE i x hx
    have hc : ContinuousAt (f i) x := ContinuousAt.comp (g := i.1)
      (i.1.continuousOn.continuousAt ((S.isOpen_source i.1 i.2).mem_nhds hx)) hK.continuousAt
    exact (((isometry_smul ℂ g).continuous.continuousAt).comp hc).congr
      (hg.mono fun y hy => hy.symm)
  refine ⟨fun p => E (p, 1), fun p φ hφ hx => ?_, fun s u => hEp s u 1,
    HasTurningNumber.of_family hEc (fun x => ?_) hEp ?_⟩
  · obtain ⟨g, hg⟩ := hE ⟨φ, hφ⟩ (p, 1) hx
    exact ⟨g, (hslice 1).continuousAt.eventually hg⟩
  · obtain ⟨i, hx⟩ := hcov x
    obtain ⟨g, hg⟩ := hE i x hx
    refine ⟨_, inter_mem (inter_mem hg (((S.isOpen_source i.1 i.2).preimage hK).mem_nhds hx))
      (Metric.ball_mem_nhds x (half_pos one_pos)), fun p q t hp' hq' hpq => hi t p q ?_ ?_⟩
    · have h1 := (dist_triangle_right (p, t) (q, t) x).trans_lt
        (add_lt_add (Metric.mem_ball.1 hp'.2) (Metric.mem_ball.1 hq'.2))
      rw [add_halves] at h1
      exact (le_max_left _ _).trans_lt h1
    · refine i.1.injOn hp'.1.2 hq'.1.2 (MulAction.injective g ?_)
      exact (hp'.1.1.symm.trans hpq).trans hq'.1.1
  · simpa only [hE0] using hn

end AdditionalLemmas.EuclideanAnnulus
