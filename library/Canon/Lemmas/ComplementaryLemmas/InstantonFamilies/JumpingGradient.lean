/-
A cylinder function without a gradient at a connection form that jumps across a wall of its curves.
-/
import Canon.Lemmas.InstantonFloer.HolonomySeries
import Canon.Lemmas.InstantonFloer.HopfTube
import Canon.Lemmas.InstantonFloer.SplitLink.Perturbation

/-!
# A cylinder function without a gradient

The gradient of a cylinder function at a smooth connection is a smooth form.  At a connection form
that jumps across a wall made of whole curves of the tube all holonomies exist, but the gradient
would have to jump too.  So a linear change from one cylinder function to another one need not be
smooth in the parameter at such a form.

## Main results

* `ComplementaryLemmas.eqOn_of_isVariation`: the gradient is local.
* `ComplementaryLemmas.eq_of_isVariation_wall`: the gradient on the two sides of a wall.
* `ComplementaryLemmas.exists_linear_change_greatHopf`: for the Hopf link with an arc, two cylinder
  functions, one with a gradient that is not zero at a form where the other one has no gradient.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric MeasureTheory SingularInstanton

noncomputable section

namespace ComplementaryLemmas

/-! ### The gradient is local -/

/-- If, along the forms supported in an open set, a function of connections is a multiple of another
one plus a constant, then its gradient is this multiple of that of the other one there. -/
theorem eqOn_of_isVariation {U V W : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hW : IsOpen W) {f f' : Form → ℝ} {B B' ν ν' : Form} (hν : IsVariation V f B ν)
    (hν' : IsVariation V f' B' ν') {k : ℝ}
    (h : ∀ b : Form, (∀ a, SmoothOn (b a) (sphere 0 1)) → (∀ a x, (b a x).re = 0) →
      (∀ a, ∀ x ∉ W, b a x = 0) → ∃ c, ∀ s : ℝ, f (B + s • b) = k * f' (B' + s • b) + c)
    (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V ∩ W) : ν a x = k • ν' a x := by
  classical
  let r (μ : Form) : Form := fun a x => if x ∈ V ∩ W then μ a x else 0
  have hr (μ : Form) (a x) (hx : x ∈ V ∩ W) : r μ a x = μ a x := if_pos hx
  have hVW : V ∩ W = (U ∩ W) ∩ sphere 0 1 := by rw [hV, Set.inter_right_comm]
  have hs {μ : Form} (hμ : ∀ a, SmoothOn (μ a) V) (a) : SmoothOn (r μ a) (V ∩ W) :=
    ((hμ a).mono fun _ h => h.1).congr fun x hx => hr μ a _ hx
  have hre {μ : Form} (hμ : ∀ a x, (μ a x).re = 0) (a x) : (r μ a x).re = 0 := by
    dsimp only [r]
    split_ifs
    exacts [hμ a x, rfl]
  have h1 : r ν = r (k • ν') := by
    refine form_eq_of_forall_sphere_integral_eq (hU.inter hW) hVW (hs hν.1)
      (hs fun a => (hν'.1 a).const_smul k) (hre hν.2.1) (hre fun a x => by simp [hν'.2.1 a x])
      (fun a x hx => if_neg hx) (fun a x hx => if_neg hx) fun b hb hb0 ⟨K, hKV, hK, hbK⟩ => ?_
    obtain ⟨c, hc⟩ := h b hb hb0 fun a x hx => hbK a x fun hxK => hx (hKV hxK).2
    have h2 := hν.2.2.2 b hb hb0 ⟨K, fun x hx => (hKV hx).1, hK, hbK⟩
    have h3 := ((hν'.2.2.2 b hb hb0 ⟨K, fun x hx => (hKV hx).1, hK, hbK⟩).const_mul k).add_const c
    have e (μ : Form) (y : ℍ[ℝ]) : ∑ a, ⟪r μ a y, b a y⟫ = ∑ a, ⟪μ a y, b a y⟫ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hy : y ∈ V ∩ W
      · rw [hr μ a y hy]
      · rw [hbK a y fun hyK => hy (hKV hyK), inner_zero_right, inner_zero_right]
    simp only [e]
    refine (h2.unique (h3.congr_of_eventuallyEq (.of_forall hc))).trans ?_
    rw [sphereIntegral, ← integral_const_mul]
    simp [Finset.mul_sum, real_inner_smul_left]
  have h2 := congrFun (congrFun h1 a) x
  rwa [hr ν a x hx, hr (k • ν') a x hx] at h2

/-! ### Cylinder functions of the real part of one holonomy -/

section Cylinder

variable {V : Set ℍ[ℝ]} {q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
  {μ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- For a connection with continuous imaginary values the real part of the holonomy around the
curves of a tube is a continuous function of the curve. -/
theorem continuousOn_re_holonomyAround (hq : IsCylinder V q (fun w => (w 0).re) μ) {B : Form}
    (hB : ∀ a, ContinuousOn (B a) V) (hB0 : ∀ a, ∀ x ∈ V, (B a x).re = 0) :
    ContinuousOn (fun y => (holonomyAround B fun τ => q 0 τ y).re) (closedBall 0 1) := by
  obtain ⟨hqs, hper, hqV, -⟩ := hq
  let c (τ : ℝ) (y : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℍ[ℝ] := q 0 τ y
  have hcV (τ y) : c τ y ∈ V := (hqV 0 τ y (mem_closedBall_zero_iff.1 y.2)).1
  have hc : Continuous fun p : ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => c p.1 p.2 :=
    (hqs 0).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hv : Continuous fun p : ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      deriv (fun τ => c τ p.2) p.1 := by
    have h1 (p : ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        deriv (fun τ => c τ p.2) p.1 = fderiv ℝ
          (fun r : ℝ × EuclideanSpace ℝ (Fin 2) => q 0 r.1 r.2) (p.1, p.2) (1, 0) := by
      have h2 : HasDerivAt (fun τ : ℝ => (τ, (p.2 : EuclideanSpace ℝ (Fin 2))))
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 _)
      exact (((hqs 0).differentiable (by simp) (p.1, (p.2 : _))).hasFDerivAt.comp_hasDerivAt p.1
        h2).deriv
    simp only [h1]
    exact (((hqs 0).continuous_fderiv (by simp)).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).clm_apply continuous_const
  have hα : Continuous fun p : ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      alongCurve B (fun τ => c τ p.2) p.1 := by
    have h1 (a) : Continuous fun p : ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        B a (c p.1 p.2) := (hB a).comp_continuous hc fun p => hcV p.1 p.2
    have h2 := hc.star.mul hv
    exact (((Quaternion.continuous_imI.comp h2).smul (h1 0)).add
      ((Quaternion.continuous_imJ.comp h2).smul (h1 1))).add
      ((Quaternion.continuous_imK.comp h2).smul (h1 2))
  obtain ⟨L, hL⟩ : ∃ L, ∀ τ y, ‖alongCurve B (fun τ => c τ y) τ‖ ≤ L := by
    obtain ⟨L, hL⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_univ (X := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))).bddAbove_image
        hα.norm.continuousOn
    refine ⟨L, fun τ y => ?_⟩
    have hp : Function.Periodic (fun τ => c τ y) (2 * Real.pi) := hper 0 y
    have h1 : Function.Periodic (fun t => alongCurve B (fun τ => c τ y) t) (2 * Real.pi) := by
      intro t
      have h2 : deriv (fun τ => c τ y) (t + 2 * Real.pi) = deriv (fun τ => c τ y) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · t) (funext hp)
      simp only [alongCurve, h2]
      rw [show c (t + 2 * Real.pi) y = c t y from hp t]
    obtain ⟨t, ht, e⟩ := h1.exists_mem_Ico₀ Real.two_pi_pos τ
    exact e ▸ hL ⟨(t, y), ⟨Set.Ico_subset_Icc_self ht, trivial⟩, rfl⟩
  obtain ⟨P, hP, -, hs⟩ := exists_holonomy_series (b := 0) hα (by simpa [alongCurve_zero] using
    continuous_const) hL (M := 0) (fun τ y => by rw [alongCurve_zero, norm_zero]) fun τ y => by
      simp [alongCurve, hB0 _ _ (hcV τ y)]
  refine continuousOn_iff_continuous_domRestrict.2 (Quaternion.continuous_re.comp ((hP 0).congr ?_))
  intro y
  have h1 := hs 0 y
  have h2 := hasSum_single (f := fun n => (0 : ℝ) ^ n • P n y) 0 fun n hn => by
    rw [zero_pow hn, zero_smul]
  rw [smul_zero, add_zero] at h1
  simpa using h2.unique h1

/-- For a connection form that is one of two connections with continuous imaginary values along each
curve of a tube, in a measurable way, the real part of the holonomy is integrable against the
density of the tube. -/
theorem integrable_re_holonomyAround (hq : IsCylinder V q (fun w => (w 0).re) μ) {B B₁ B₂ : Form}
    (hB₁ : ∀ a, ContinuousOn (B₁ a) V) (h₁ : ∀ a, ∀ x ∈ V, (B₁ a x).re = 0)
    (hB₂ : ∀ a, ContinuousOn (B₂ a) V) (h₂ : ∀ a, ∀ x ∈ V, (B₂ a x).re = 0)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D)
    (hBD : ∀ y, ‖y‖ ≤ 1 → y ∈ D → ∀ a τ, B a (q 0 τ y) = B₁ a (q 0 τ y))
    (hBD' : ∀ y, ‖y‖ ≤ 1 → y ∉ D → ∀ a τ, B a (q 0 τ y) = B₂ a (q 0 τ y)) :
    Integrable fun y => (holonomyAround B fun τ => q 0 τ y).re * μ y := by
  have hμ := hq.2.2.2.2.2.2
  obtain ⟨ρ, hρ, h0⟩ := hμ.2.2.1
  have hi {F : Form} (hF : ∀ a, ContinuousOn (F a) V) (hF0 : ∀ a, ∀ x ∈ V, (F a x).re = 0) :
      IntegrableOn (fun y => (holonomyAround F fun τ => q 0 τ y).re * μ y) (closedBall 0 1) :=
    ((continuousOn_re_holonomyAround hq hF hF0).mul
      hμ.1.continuous.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have h1 := (hi hB₁ h₁).integrable_of_forall_notMem_eq_zero fun y hy => by
    rw [h0 y (by rw [mem_closedBall_zero_iff] at hy; linarith), mul_zero]
  have h2 := (hi hB₂ h₂).integrable_of_forall_notMem_eq_zero fun y hy => by
    rw [h0 y (by rw [mem_closedBall_zero_iff] at hy; linarith), mul_zero]
  classical
  refine (Integrable.piecewise hD h1.integrableOn h2.integrableOn).congr (.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ 1
  · by_cases hyD : y ∈ D
    · rw [Set.piecewise_eq_of_mem _ _ _ hyD]
      exact congrArg (·.re * μ y) (holonomyAround_congr fun τ => alongCurve_congr fun a =>
        (hBD y hy hyD a τ).symm)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hyD]
      exact congrArg (·.re * μ y) (holonomyAround_congr fun τ => alongCurve_congr fun a =>
        (hBD' y hy hyD a τ).symm)
  · have h3 := h0 y (by linarith)
    simp [Set.piecewise, h3]

/-- If a form `b` vanishes on every curve of a tube along which two connection forms differ, then
the values of the cylinder function on the lines of direction `b` through them differ by a
constant. -/
theorem exists_cylinderFunctional_add_eq {B B' b : Form}
    (hi : ∀ s : ℝ, Integrable fun y => (holonomyAround (B + s • b) fun τ => q 0 τ y).re * μ y)
    (hi' : ∀ s : ℝ, Integrable fun y => (holonomyAround (B' + s • b) fun τ => q 0 τ y).re * μ y)
    (h : ∀ y, μ y ≠ 0 → (∀ a τ, b a (q 0 τ y) = 0) ∨ ∀ a τ, B a (q 0 τ y) = B' a (q 0 τ y)) :
    ∃ c, ∀ s : ℝ, cylinderFunctional q (fun w => (w 0).re) μ (B + s • b) =
      cylinderFunctional q (fun w => (w 0).re) μ (B' + s • b) + c := by
  refine ⟨∫ y, ((holonomyAround (B + (0 : ℝ) • b) fun τ => q 0 τ y).re * μ y -
    (holonomyAround (B' + (0 : ℝ) • b) fun τ => q 0 τ y).re * μ y), fun s => ?_⟩
  rw [← sub_eq_iff_eq_add']
  refine (integral_sub (hi s) (hi' s)).symm.trans (integral_congr_ae (.of_forall fun y => ?_))
  dsimp only
  by_cases hy : μ y = 0
  · simp [hy]
  have e (F : Form) (s : ℝ) (hb : ∀ a τ, b a (q 0 τ y) = 0) :
      (holonomyAround (F + s • b) fun τ => q 0 τ y) = holonomyAround F fun τ => q 0 τ y :=
    holonomyAround_congr fun τ => alongCurve_congr fun a => by simp [hb a τ]
  rcases h y hy with h1 | h1
  · rw [e B s h1, e B' s h1, e B 0 h1, e B' 0 h1]
  · have h2 (s : ℝ) : (holonomyAround (B + s • b) fun τ => q 0 τ y) =
        holonomyAround (B' + s • b) fun τ => q 0 τ y :=
      holonomyAround_congr fun τ => alongCurve_congr fun a => by simp [h1 a τ]
    rw [h2, h2, sub_self, sub_self]

/-- **The gradient on the two sides of a wall.**  Let a connection form be one smooth connection on
the curves of a tube on one side of a wall, and another one on the other curves.  Then a gradient of
the cylinder function at this form agrees on the two sides with the gradients at the two
connections.  The same holds if a function is added that depends on the connection over a closed set
only, away from this set. -/
theorem eq_of_isVariation_wall {U : Set ℍ[ℝ]} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hq : IsCylinder V q (fun w => (w 0).re) μ) {ℓ : ℍ[ℝ] → ℝ} (hℓ : Continuous ℓ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : MeasurableSet D)
    (hDℓ : ∀ τ y, ℓ (q 0 τ y) < 0 ↔ y ∈ D) {K : Set ℍ[ℝ]} (hK : IsClosed K) {p : Form → ℝ}
    (hp : ∀ B b : Form, (∀ a, ∀ x ∈ K, b a x = 0) → ∀ s : ℝ, p (B + s • b) = p B)
    {B B₁ B₂ ν ν₁ ν₂ : Form} (hB₁ : ∀ a, ContinuousOn (B₁ a) V)
    (h₁ : ∀ a, ∀ x ∈ V, (B₁ a x).re = 0) (hB₂ : ∀ a, ContinuousOn (B₂ a) V)
    (h₂ : ∀ a, ∀ x ∈ V, (B₂ a x).re = 0)
    (hBD : ∀ y, ‖y‖ ≤ 1 → y ∈ D → ∀ a τ, B a (q 0 τ y) = B₁ a (q 0 τ y))
    (hBD' : ∀ y, ‖y‖ ≤ 1 → y ∉ D → ∀ a τ, B a (q 0 τ y) = B₂ a (q 0 τ y))
    (hν₁ : IsVariation V (cylinderFunctional q (fun w => (w 0).re) μ) B₁ ν₁)
    (hν₂ : IsVariation V (cylinderFunctional q (fun w => (w 0).re) μ) B₂ ν₂) {s r : ℝ}
    (hν : IsVariation V
      (fun B => s * p B + r * cylinderFunctional q (fun w => (w 0).re) μ B) B ν)
    (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) (hxK : x ∉ K) :
    (ℓ x < 0 → ν a x = r • ν₁ a x) ∧ (0 < ℓ x → ν a x = r • ν₂ a x) := by
  have hVS : V ⊆ sphere 0 1 := fun x hx => (hV ▸ hx).2
  obtain ⟨ρ, hρ, h0⟩ := hq.2.2.2.2.2.2.2.2.1
  have hy1 {y : EuclideanSpace ℝ (Fin 2)} (hy : μ y ≠ 0) : ‖y‖ ≤ 1 := by
    by_contra h
    exact hy (h0 y (by linarith))
  have hc {b F : Form} (hb : ∀ a, SmoothOn (b a) (sphere 0 1)) (hF : ∀ a, ContinuousOn (F a) V)
      (s : ℝ) (a) : ContinuousOn ((F + s • b) a) V :=
    (hF a).add ((((hb a).continuousOn subset_rfl).mono hVS).const_smul s)
  have hr {b F : Form} (hb : ∀ a x, (b a x).re = 0) (hF : ∀ a, ∀ x ∈ V, (F a x).re = 0) (s : ℝ)
      (a x) (hx : x ∈ V) : ((F + s • b) a x).re = 0 := by simp [hF a x hx, hb a x]
  -- the integrals converge
  have hi {b : Form} (hb : ∀ a, SmoothOn (b a) (sphere 0 1)) (hb0 : ∀ a x, (b a x).re = 0)
      (s : ℝ) : Integrable fun y => (holonomyAround (B + s • b) fun τ => q 0 τ y).re * μ y :=
    integrable_re_holonomyAround hq (hc hb hB₁ s) (hr hb0 h₁ s) (hc hb hB₂ s) (hr hb0 h₂ s) hD
      (fun y hy hyD a τ => by simp [hBD y hy hyD a τ])
      fun y hy hyD a τ => by simp [hBD' y hy hyD a τ]
  have hi' {b F : Form} (hb : ∀ a, SmoothOn (b a) (sphere 0 1)) (hb0 : ∀ a x, (b a x).re = 0)
      (hF : ∀ a, ContinuousOn (F a) V) (hF0 : ∀ a, ∀ x ∈ V, (F a x).re = 0) (s : ℝ) :
      Integrable fun y => (holonomyAround (F + s • b) fun τ => q 0 τ y).re * μ y :=
    integrable_re_holonomyAround hq (hc hb hF s) (hr hb0 hF0 s) (hc hb hF s) (hr hb0 hF0 s)
      MeasurableSet.univ (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  constructor <;> intro hx0
  · refine eqOn_of_isVariation hU hV ((isOpen_lt hℓ continuous_const).inter hK.isOpen_compl) hν hν₁
      (fun b hb hb0 hbW => ?_) a ⟨hx, hx0, hxK⟩
    obtain ⟨c, hc⟩ := exists_cylinderFunctional_add_eq (hi hb hb0) (hi' hb hb0 hB₁ h₁)
      fun y hy => by
        by_cases hyD : y ∈ D
        · exact Or.inr (hBD y (hy1 hy) hyD)
        · exact Or.inl fun a τ => hbW a _ fun h => hyD ((hDℓ τ y).1 h.1)
    refine ⟨s * p B + r * c, fun t => ?_⟩
    rw [hc t, hp B b (fun a x hx => hbW a x fun h => h.2 hx) t]
    ring
  · refine eqOn_of_isVariation hU hV ((isOpen_lt continuous_const hℓ).inter hK.isOpen_compl) hν hν₂
      (fun b hb hb0 hbW => ?_) a ⟨hx, hx0, hxK⟩
    obtain ⟨c, hc⟩ := exists_cylinderFunctional_add_eq (hi hb hb0) (hi' hb hb0 hB₂ h₂)
      fun y hy => by
        by_cases hyD : y ∈ D
        · exact Or.inl fun a τ => hbW a _ fun h => h.1.not_gt ((hDℓ τ y).2 hyD)
        · exact Or.inr (hBD' y (hy1 hy) hyD)
    refine ⟨s * p B + r * c, fun t => ?_⟩
    rw [hc t, hp B b (fun a x hx => hbW a x fun h => h.2 hx) t]
    ring

/-- The real part of a holonomy of a connection with imaginary values is at most one, and so is its
average. -/
theorem cylinderFunctional_le_one (hq : IsCylinder V q (fun w => (w 0).re) μ) {B : Form}
    (hB : ∀ a, ∀ x ∈ V, (B a x).re = 0) : cylinderFunctional q (fun w => (w 0).re) μ B ≤ 1 := by
  obtain ⟨-, -, hqV, -, -, -, hμ, hμ0, ⟨ρ, hρ, h0⟩, h1⟩ := hq
  have hi : Integrable μ := hμ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => h0 y (by
      rw [mem_closedBall_zero_iff] at hy
      linarith))
  have h2 : ∀ y, ‖(holonomyAround B fun τ => q 0 τ y).re * μ y‖ ≤ μ y := fun y => by
    by_cases hy : ‖y‖ ≤ 1
    · rw [norm_mul, Real.norm_of_nonneg (hμ0 y)]
      refine mul_le_of_le_one_left (hμ0 y) ?_
      have h2 : ‖holonomyAround B fun τ => q 0 τ y‖ = 1 := norm_holonomyAround_of_re_eq_zero
        fun τ _ => by simp [alongCurve, hB _ _ (hqV 0 τ y hy).1]
      refine le_of_le_of_eq (abs_le_of_sq_le_sq ?_ (norm_nonneg _)) h2
      rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      nlinarith [sq_nonneg (holonomyAround B fun τ => q 0 τ y).imI,
        sq_nonneg (holonomyAround B fun τ => q 0 τ y).imJ,
        sq_nonneg (holonomyAround B fun τ => q 0 τ y).imK]
    · rw [h0 y (by linarith), mul_zero, norm_zero]
  exact (le_abs_self _).trans ((norm_integral_le_of_norm_le hi (.of_forall h2)).trans_eq h1)

end Cylinder

/-! ### Tubes of great circles beside the Hopf link -/

/-- The tube of great circles over the unit disc with centre `c` of the plane. -/
def farTube (c : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ℍ[ℝ] :=
  tubeCurve j τ (c + y)

/-- On a tube of great circles the function `z₁ z₂` is a positive multiple of the point of the
plane. -/
theorem hopfFn_tubeCurve (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    hopfFn (tubeCurve j τ y) = ((‖tubeBase y‖⁻¹) ^ 2 : ℝ) * ⟨y 0, y 1⟩ := by
  have h1 : coordOne (tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)) =
      ⟨Real.cos τ, Real.sin τ⟩ := by
    rw [tubeBase_mul_circle]
    rfl
  have h2 : coordTwo (tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)) =
      ⟨y 0 * Real.cos τ + y 1 * Real.sin τ, y 1 * Real.cos τ - y 0 * Real.sin τ⟩ := by
    rw [tubeBase_mul_circle]
    rfl
  rw [hopfFn, tubeCurve, map_smul, map_smul, h1, h2, smul_mul_smul_comm, Complex.real_smul, ← sq]
  congr 1
  apply Complex.ext
  · rw [Complex.mul_re]
    linear_combination y 0 * Real.cos_sq_add_sin_sq τ
  · rw [Complex.mul_im]
    linear_combination y 1 * Real.cos_sq_add_sin_sq τ

/-- **Cylinder functions beside the Hopf link with an arc**: they take the value `cos 2πs` at the
connection `s θ`. -/
theorem exists_isCylinder_farTube {c : EuclideanSpace ℝ (Fin 2)} (hc : c 0 ≤ -2) :
    ∃ μ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsCylinder greatHopf.complement (farTube c) (fun w => (w 0).re) μ ∧ ∀ s : ℝ,
        cylinderFunctional (farTube c) (fun w => (w 0).re) μ (fun b _ => s • imUnit b) =
          Real.cos (s * (2 * Real.pi)) := by
  obtain ⟨μ, h1, h2, h3, -, h4, h5, h6, h7, h8, h9⟩ := exists_isCylinder_tube
  have hd (j : Fin 1) : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => farTube c j p.1 p.2) =
      fun p => (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeCurve j p.1 p.2) ((0, c) + p) :=
    funext fun p => by simp [farTube]
  refine ⟨μ, ⟨fun j => ?_, fun j y => h2 j _, fun j τ y hy => ⟨?_, ?_⟩,
    fun j j' y _ => by rw [Subsingleton.elim j j'], h4, h5, h6, h7, h8, h9⟩, fun s => ?_⟩
  · rw [hd]
    exact (h1 j).comp (contDiff_const.add contDiff_id)
  · refine mem_complement_greatHopf_of_re_neg (norm_tubeCurve j τ _) ?_
    rw [farTube, re_hopfFn_tubeCurve]
    refine mul_neg_of_pos_of_neg (pow_pos (inv_pos.2 (norm_pos_iff.2 (tubeBase_ne_zero _))) 2) ?_
    have h11 := (le_abs_self (y 0)).trans ((PiLp.norm_apply_le y 0).trans hy)
    rw [PiLp.add_apply]
    linarith
  · rw [hd, fderiv_comp_add_left (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      tubeCurve j p.1 p.2) (0, c)]
    exact injective_fderiv_tubeCurve j _
  · have h10 : ∫ y, μ (y - c) = 1 := (integral_sub_right_eq_self μ _).trans h9
    rw [← cylinderFunctional_tube h10 s]
    refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_add_left_eq_self _ c)
    dsimp only
    rw [add_sub_cancel_left]
    rfl

/-- The points of a tube of great circles over the closed unit disc. -/
def farTubeSet (c : EuclideanSpace ℝ (Fin 2)) : Set ℍ[ℝ] :=
  (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => farTube c 0 p.1 p.2) ''
    (Set.Icc 0 (2 * Real.pi) ×ˢ closedBall 0 1)

/-- The tube over the closed disc is compact. -/
theorem isCompact_farTubeSet (c : EuclideanSpace ℝ (Fin 2)) : IsCompact (farTubeSet c) := by
  have h : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, c + p.2) := by fun_prop
  have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => farTube c 0 p.1 p.2 := by
    simpa only [farTube, Function.comp_def] using (contDiff_tubeCurve 0).continuous.comp h
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image h1

/-- The whole curves of the disc lie in the tube. -/
theorem farTube_mem (c : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) (τ : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : farTube c j τ y ∈ farTubeSet c := by
  have h : Function.Periodic (fun τ => farTube c 0 τ y) (2 * Real.pi) := fun τ => by
    simp [farTube, tubeCurve]
  obtain ⟨t, ht, e⟩ := h.exists_mem_Ico₀ Real.two_pi_pos τ
  exact ⟨(t, y), ⟨Set.Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hy⟩,
    e.symm.trans (by rw [Subsingleton.elim j 0])⟩

/-- The tubes over disjoint discs are disjoint. -/
theorem eq_of_tubeCurve_eq {j j' : Fin 1} {τ τ' : ℝ} {y y' : EuclideanSpace ℝ (Fin 2)}
    (h : tubeCurve j τ y = tubeCurve j' τ' y') : y = y' := by
  have h1 (j : Fin 1) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
      ‖coordOne (tubeCurve j τ y)‖ = ‖tubeBase y‖⁻¹ := by
    have h1 : coordOne (tubeBase y * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit 0)) =
        ⟨Real.cos τ, Real.sin τ⟩ := by
      rw [tubeBase_mul_circle]
      rfl
    have h2 : ‖(⟨Real.cos τ, Real.sin τ⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    rw [tubeCurve, map_smul, h1, norm_smul, h2, mul_one, norm_inv, norm_norm]
  have h2 := (h1 j τ y).symm.trans ((congrArg (‖coordOne ·‖) h).trans (h1 j' τ' y'))
  have h3 := (hopfFn_tubeCurve j τ y).symm.trans ((congrArg hopfFn h).trans
    (hopfFn_tubeCurve j' τ' y'))
  rw [h2] at h3
  have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (pow_ne_zero 2
    (inv_ne_zero (norm_ne_zero_iff.2 (tubeBase_ne_zero y'))))) h3
  ext k
  fin_cases k
  exacts [congrArg Complex.re h4, congrArg Complex.im h4]

/-! ### Linear combinations of two cylinder functions -/

/-- A linear combination of the cylinder functions of the real parts of two holonomies is a tame
holonomy perturbation. -/
theorem isTame_add {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
    {A₀ : Form} (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    {q q' : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} {μ μ' : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq : IsCylinder Γ.complement q (fun w => (w 0).re) μ)
    (hq' : IsCylinder Γ.complement q' (fun w => (w 0).re) μ') (r s : ℝ) :
    IsTame Γ.complement G A₀ (fun B => r * cylinderFunctional q (fun w => (w 0).re) μ B +
        s * cylinderFunctional q' (fun w => (w 0).re) μ' B) ∧
      IsHolonomyPerturbation Γ.complement G A₀ fun B =>
        r * cylinderFunctional q (fun w => (w 0).re) μ B +
          s * cylinderFunctional q' (fun w => (w 0).re) μ' B := by
  obtain ⟨C, hC⟩ := exists_forall_isTameSpace hG hA (F := fun i => if i = 0 then
      cylinderFunctional q (fun w => (w 0).re) μ else cylinderFunctional q' (fun w => (w 0).re) μ')
    fun i => by
      split_ifs
      · exact ⟨1, _, _, μ, hq, ⟨1, one_pos, fun j j' _ _ _ _ => by rw [Subsingleton.elim j j']⟩,
          rfl⟩
      · exact ⟨1, _, _, μ', hq', ⟨1, one_pos, fun j j' _ _ _ _ => by rw [Subsingleton.elim j j']⟩,
          rfl⟩
  replace hC := hC C fun _ => le_rfl
  have h0 (k : ℕ) (hk : k ∉ ({0, 1} : Finset ℕ)) :
      (Pi.single 0 r + Pi.single 1 s : ℕ → ℝ) k = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  have hs : (Pi.single 0 r + Pi.single 1 s : ℕ → ℝ) ∈ perturbationSequences C :=
    summable_of_ne_finset_zero (s := {0, 1}) fun k hk => by rw [h0 k hk, abs_zero, mul_zero]
  have e (B : Form) : r * cylinderFunctional q (fun w => (w 0).re) μ B +
      s * cylinderFunctional q' (fun w => (w 0).re) μ' B =
        ∑' i, (Pi.single 0 r + Pi.single 1 s : ℕ → ℝ) i * (if i = 0 then
          cylinderFunctional q (fun w => (w 0).re) μ else
            cylinderFunctional q' (fun w => (w 0).re) μ') B := by
    rw [tsum_eq_sum (s := {0, 1}) fun k hk => by rw [h0 k hk, zero_mul],
      Finset.sum_pair zero_ne_one]
    simp
  exact ⟨⟨⟨n, _, rfl, hG, hA⟩, _, C, hC, _, hs, fun B _ => e B⟩,
    ⟨_, C, hC.isPerturbationSpace hG hA, _, hs, funext e⟩⟩

/-! ### A linear change that is not smooth -/

section Hopf

variable {G : Gram} {A₀ : Form} {c : EuclideanSpace ℝ (Fin 2)} {μ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The cylinder function of a tube depends on the connection over the tube only. -/
theorem cylinderFunctional_farTube_congr {V : Set ℍ[ℝ]}
    (hμ : IsCylinder V (farTube c) (fun w => (w 0).re) μ) {B B' : Form}
    (h : ∀ a, ∀ x ∈ farTubeSet c, B a x = B' a x) :
    cylinderFunctional (farTube c) (fun w => (w 0).re) μ B =
      cylinderFunctional (farTube c) (fun w => (w 0).re) μ B' :=
  cylinderFunctional_congr (V := farTubeSet c) ⟨hμ.1, hμ.2.1, fun j τ _ hy =>
    ⟨farTube_mem c j τ hy, (hμ.2.2.1 j τ _ hy).2⟩, hμ.2.2.2⟩ h

/-- The gradient of the cylinder function of a tube beside a link with an arc is not zero
everywhere. -/
theorem exists_variation_farTube_ne_zero {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hG : IsOrbifoldMetric Γ G)
    (hA : IsSingularModel Γ A₀)
    (hμ : IsCylinder Γ.complement (farTube c) (fun w => (w 0).re) μ)
    (h : ∀ s : ℝ, cylinderFunctional (farTube c) (fun w => (w 0).re) μ (fun b _ => s • imUnit b) =
      Real.cos (s * (2 * Real.pi))) :
    ∃ B ∈ configurationSpace Γ.complement G A₀, ∃ a, ∃ x ∈ Γ.complement,
      variation Γ.complement (cylinderFunctional (farTube c) (fun w => (w 0).re) μ) B a x
        ≠ 0 := by
  have hv (s : ℝ) : ∃ B ∈ configurationSpace Γ.complement G A₀,
      cylinderFunctional (farTube c) (fun w => (w 0).re) μ B = Real.cos (s * (2 * Real.pi)) := by
    obtain ⟨B, hB, e⟩ := hμ.exists_mem_configurationSpace_eq hG hA
      (B := fun b _ => s • imUnit b) (fun a => contDiffOn_const) fun a x _ => by simp [re_imUnit]
    exact ⟨B, hB, e.trans (h s)⟩
  obtain ⟨B, hB, hne⟩ : ∃ B ∈ configurationSpace Γ.complement G A₀,
      cylinderFunctional (farTube c) (fun w => (w 0).re) μ B ≠
        cylinderFunctional (farTube c) (fun w => (w 0).re) μ A₀ := by
    obtain ⟨B, hB, h1⟩ := hv 0
    obtain ⟨B', hB', h2⟩ := hv (1 / 2)
    by_contra! h
    have h3 := (h B hB).trans (h B' hB').symm
    rw [h1, h2, zero_mul, Real.cos_zero, show 1 / 2 * (2 * Real.pi) = Real.pi by ring,
      Real.cos_pi] at h3
    norm_num at h3
  have h1 := (isTame_add hG hA hμ hμ 1 0).1.hasDifferentiableGradient
  simp only [one_mul, zero_mul, add_zero] at h1
  refine exists_variation_ne_zero hG hA h1 (isCompact_farTubeSet c) ?_
    (fun B B' h => cylinderFunctional_farTube_congr hμ h) hB hne
  rintro _ ⟨p, hp, rfl⟩
  exact (hμ.2.2.1 0 p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)).1

/-- A function of connections with a differentiable gradient has one at the singular connections. -/
theorem isVariation_variation {p : Form → ℝ}
    (hp : HasDifferentiableGradient greatHopf.complement G A₀ p) {B : Form}
    (hB : B ∈ configurationSpace greatHopf.complement G A₀) :
    IsVariation greatHopf.complement p B (variation greatHopf.complement p B) := by
  obtain ⟨ν, hν⟩ := (hp B hB).1
  rwa [hν.variation_eq greatHopf.isClosed_singularSet.isOpen_compl greatHopf.complement_eq_inter]

/-- The singular connections are continuous with imaginary values. -/
theorem continuousOn_of_mem_configurationSpace (hA : IsSingularModel greatHopf A₀) {B : Form}
    (hB : B ∈ configurationSpace greatHopf.complement G A₀) :
    (∀ a, ContinuousOn (B a) greatHopf.complement) ∧
      ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0 := by
  refine ⟨fun a => ?_, fun a x hx => ?_⟩
  · have h2 : SmoothOn (fun x => (B - A₀) a x + A₀ a x) greatHopf.complement :=
      (hB.2.1 a).add (hA.1 a)
    simpa using h2.continuousOn fun x hx => (greatHopf.complement_eq_inter ▸ hx).2
  · have h2 : (B a x - A₀ a x).re = 0 := (hB.2.2.1 x hx).2 a
    rwa [Quaternion.re_sub, hA.2.1 a x hx, sub_zero] at h2

/-- A singular connection that is zero on a tube, so that the cylinder function of the tube has a
maximum there. -/
theorem exists_isVariation_farTube_zero (hG : IsOrbifoldMetric greatHopf G)
    (hA : IsSingularModel greatHopf A₀)
    (hμ : IsCylinder greatHopf.complement (farTube c) (fun w => (w 0).re) μ)
    (h : ∀ s : ℝ, cylinderFunctional (farTube c) (fun w => (w 0).re) μ (fun b _ => s • imUnit b) =
      Real.cos (s * (2 * Real.pi))) :
    ∃ B ∈ configurationSpace greatHopf.complement G A₀, (∀ a, ∀ x ∈ farTubeSet c, B a x = 0) ∧
      IsVariation greatHopf.complement (cylinderFunctional (farTube c) (fun w => (w 0).re) μ) B
        0 := by
  have hK : farTubeSet c ⊆ greatHopf.complement := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hμ.2.2.1 0 p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)).1
  obtain ⟨B, hB, hB0⟩ := exists_mem_configurationSpace_eqOn hG hA (isCompact_farTubeSet c) hK
    isOpen_univ (Set.subset_univ _) (B := 0) (fun a => contDiffOn_const) fun a x => rfl
  have h1 := (isTame_add hG hA hμ hμ 1 0).1.hasDifferentiableGradient
  simp only [one_mul, zero_mul, add_zero] at h1
  refine ⟨B, hB, hB0, fun a => contDiffOn_const, fun a x => rfl, fun a x _ => rfl,
    fun b hb hb0 hbK => ?_⟩
  have h2 := (isVariation_variation h1 hB).2.2.2 b hb hb0 hbK
  have h3 : IsLocalMax
      (fun s : ℝ => cylinderFunctional (farTube c) (fun w => (w 0).re) μ (B + s • b)) 0 := by
    refine .of_forall fun s => ?_
    have h4 : cylinderFunctional (farTube c) (fun w => (w 0).re) μ (B + (0 : ℝ) • b) = 1 := by
      rw [zero_smul, add_zero]
      refine (cylinderFunctional_farTube_congr hμ fun a x hx => ?_).trans ((h 0).trans (by simp))
      rw [hB0 a x hx, zero_smul]
      rfl
    exact (cylinderFunctional_le_one hμ fun a x hx => by
      simp [(continuousOn_of_mem_configurationSpace hA hB).2 a x hx, hb0 a x]).trans_eq h4.symm
  convert h2 using 1
  rw [h3.hasDerivAt_eq_zero h2]
  simp [sphereIntegral]

/-- Through each point of a tube of great circles beside the Hopf link there is a wall made of whole
great circles, and a path that crosses it. -/
theorem exists_wall (τ : ℝ) {w : EuclideanSpace ℝ (Fin 2)} (hw : w 0 < 0) :
    ∃ (ℓ : ℍ[ℝ] → ℝ) (γ : ℝ → ℍ[ℝ]), Continuous ℓ ∧ Continuous γ ∧ γ 0 = tubeCurve 0 τ w ∧
      (∀ t, γ t ∈ greatHopf.complement) ∧ (∀ t < 0, ℓ (γ t) < 0) ∧ (∀ t > 0, 0 < ℓ (γ t)) ∧
      ∀ c, ∃ D, MeasurableSet D ∧ ∀ τ y, ℓ (farTube c 0 τ y) < 0 ↔ y ∈ D := by
  have hN (z) : 0 < ‖tubeBase z‖⁻¹ ^ 2 :=
    pow_pos (inv_pos.2 (norm_pos_iff.2 (tubeBase_ne_zero z))) 2
  have hℓ (τ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : (hopfFn (tubeCurve 0 τ z)).im -
      w 1 / w 0 * (hopfFn (tubeCurve 0 τ z)).re =
        ‖tubeBase z‖⁻¹ ^ 2 * (z 1 - w 1 / w 0 * z 0) := by
    simp only [hopfFn_tubeCurve, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hγ : Continuous fun t : ℝ => (τ, w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    fun_prop
  have hw1 : w 1 / w 0 * w 0 = w 1 := div_mul_cancel₀ _ hw.ne
  refine ⟨fun x => (hopfFn x).im - w 1 / w 0 * (hopfFn x).re,
    fun t => tubeCurve 0 τ (w + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
    (Complex.continuous_im.comp contDiff_hopfFn.continuous).sub
      (continuous_const.mul (Complex.continuous_re.comp contDiff_hopfFn.continuous)),
    by simpa only [Function.comp_def] using (contDiff_tubeCurve 0).continuous.comp hγ, by simp,
    fun t => ?_, fun t ht => ?_,
    fun t ht => ?_, fun c => ⟨{y | (c + y) 1 - w 1 / w 0 * (c + y) 0 < 0}, ?_, fun τ y => ?_⟩⟩
  · refine mem_complement_greatHopf_of_re_neg (norm_tubeCurve 0 τ _) ?_
    rw [re_hopfFn_tubeCurve]
    exact mul_neg_of_pos_of_neg (hN _) (by simpa using hw)
  · refine (hℓ τ _).trans_lt (mul_neg_of_pos_of_neg (hN _) ?_)
    simp [hw1, ht]
  · refine (mul_pos (hN _) ?_).trans_eq (hℓ τ _).symm
    simp [hw1, ht]
  · refine (isOpen_lt ?_ continuous_const).measurableSet
    fun_prop
  · exact (iff_of_eq (congrArg (· < 0) (hℓ τ (c + y)))).trans
      (smul_neg_iff_of_pos_left (hN (c + y)))

/-- The gradient of the cylinder function of a tube vanishes off the tube. -/
theorem mem_farTubeSet_of_ne_zero
    (hμ : IsCylinder greatHopf.complement (farTube c) (fun w => (w 0).re) μ) {B ν : Form}
    (hν : IsVariation greatHopf.complement (cylinderFunctional (farTube c) (fun w => (w 0).re) μ) B
      ν) {a : Fin 3} {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) (h : ν a x ≠ 0) :
    x ∈ farTubeSet c := by
  by_contra hxK
  refine h ((eqOn_of_isVariation greatHopf.isClosed_singularSet.isOpen_compl
    greatHopf.complement_eq_inter (isCompact_farTubeSet c).isClosed.isOpen_compl hν hν (k := 0)
    (fun b _ _ hb => ⟨cylinderFunctional (farTube c) (fun w => (w 0).re) μ B, fun s => ?_⟩) a
    ⟨hx, hxK⟩).trans (zero_smul _ _))
  rw [zero_mul, zero_add]
  exact cylinderFunctional_farTube_congr hμ fun a x hx => by simp [hb a x (not_not.2 hx)]

/-- The tubes over two distant discs are disjoint. -/
theorem notMem_farTubeSet {c' : EuclideanSpace ℝ (Fin 2)} (hc : c' 0 + 2 < c 0) {x : ℍ[ℝ]}
    (hx : x ∈ farTubeSet c) : x ∉ farTubeSet c' := by
  obtain ⟨p, hp, rfl⟩ := hx
  rintro ⟨p', hp', e⟩
  have h2 := congrArg (· 0) (eq_of_tubeCurve_eq e)
  have h3 := abs_le.1 ((PiLp.norm_apply_le p.2 0).trans (mem_closedBall_zero_iff.1 hp.2))
  have h4 := abs_le.1 ((PiLp.norm_apply_le p'.2 0).trans (mem_closedBall_zero_iff.1 hp'.2))
  simp only [PiLp.add_apply] at h2
  linarith [h3.1, h4.2]

/-- If a form is `r ν₁` on one side of a wall and zero on the other side, all forms being smooth,
then `r ν₁` is zero on the wall. -/
theorem smul_eq_zero_of_wall {ν ν₁ : Form} (hν : ∀ a, SmoothOn (ν a) greatHopf.complement)
    (hν₁ : ∀ a, SmoothOn (ν₁ a) greatHopf.complement) {γ : ℝ → ℍ[ℝ]} (hγ : Continuous γ)
    (hγV : ∀ t, γ t ∈ greatHopf.complement) {r : ℝ} {a : Fin 3}
    (h : ∀ᶠ t in nhds 0, (t < 0 → ν a (γ t) = r • ν₁ a (γ t)) ∧ (0 < t → ν a (γ t) = 0)) :
    r • ν₁ a (γ 0) = 0 := by
  have hV : greatHopf.complement ⊆ sphere 0 1 := fun x hx => (greatHopf.complement_eq_inter ▸ hx).2
  have h1 : Continuous fun t => ν a (γ t) := ((hν a).continuousOn hV).comp_continuous hγ hγV
  have h2 : Continuous fun t => r • ν₁ a (γ t) :=
    (((hν₁ a).continuousOn hV).comp_continuous hγ hγV).const_smul r
  have h3 : ν a (γ 0) = r • ν₁ a (γ 0) := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin 0 (Set.Iio 0))
      (h1.continuousAt.continuousWithinAt) (h2.continuousAt.continuousWithinAt) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht ht0
    exact ht.1 ht0
  have h4 : ν a (γ 0) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin 0 (Set.Ioi 0))
      (h1.continuousAt.continuousWithinAt) (tendsto_const_nhds (x := (0 : ℍ[ℝ]))) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht ht0
    exact ht.2 ht0
  rw [← h3, h4]

/-- **A linear change that is not smooth.**  Beside the Hopf link with an arc there are two cylinder
functions and a connection form at which the first one has a gradient that is not zero, while no
combination of the two that involves the second one has a gradient there. -/
theorem exists_isCylinder_not_isVariation (hG : IsOrbifoldMetric greatHopf G)
    (hA : IsSingularModel greatHopf A₀) :
    ∃ (q q' : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) (μ μ' : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder greatHopf.complement q (fun w => (w 0).re) μ ∧
      IsCylinder greatHopf.complement q' (fun w => (w 0).re) μ' ∧
      ∃ (B : Form) (a : Fin 3), ∃ x ∈ greatHopf.complement,
        variation greatHopf.complement (cylinderFunctional q (fun w => (w 0).re) μ) B a x ≠ 0 ∧
        ∀ s r : ℝ, r ≠ 0 → ¬∃ ν, IsVariation greatHopf.complement
          (fun B => s * cylinderFunctional q (fun w => (w 0).re) μ B +
            r * cylinderFunctional q' (fun w => (w 0).re) μ' B) B ν := by
  classical
  obtain ⟨c, c', hc, hc', hcc⟩ : ∃ c c' : EuclideanSpace ℝ (Fin 2), c 0 ≤ -2 ∧ c' 0 = -2 ∧
      c 0 + 2 < c' 0 := ⟨!₂[-5, 0], !₂[-2, 0], by norm_num, by norm_num, by norm_num⟩
  obtain ⟨μ₀, h₀, hc₀⟩ := exists_isCylinder_farTube hc
  obtain ⟨μ₁, h₁, hc₁⟩ := exists_isCylinder_farTube hc'.le
  obtain ⟨B₀, hB₀, a₀, x₀, hx₀, hne₀⟩ := exists_variation_farTube_ne_zero hG hA h₀ hc₀
  obtain ⟨B₁, hB₁, a₁, x₁, hx₁, hne₁⟩ := exists_variation_farTube_ne_zero hG hA h₁ hc₁
  obtain ⟨B₂, hB₂, hB₂0, hν₂⟩ := exists_isVariation_farTube_zero hG hA h₁ hc₁
  refine ⟨_, _, μ₀, μ₁, h₀, h₁, ?_⟩
  have hp₀ := (isTame_add hG hA h₀ h₀ 1 0).1.hasDifferentiableGradient
  have hp₁ := (isTame_add hG hA h₁ h₁ 1 0).1.hasDifferentiableGradient
  simp only [one_mul, zero_mul, add_zero] at hp₀ hp₁
  have hν₀ := isVariation_variation hp₀ hB₀
  have hν₁ := isVariation_variation hp₁ hB₁
  have hK₀ := (isCompact_farTubeSet c).isClosed
  have hx₁K := mem_farTubeSet_of_ne_zero h₁ hν₁ hx₁ hne₁
  obtain ⟨⟨τ, y⟩, hy, hx₁y⟩ := hx₁K
  have hw : (c' + y) 0 < 0 := by
    have h2 := (le_abs_self (y 0)).trans ((PiLp.norm_apply_le y 0).trans
      (mem_closedBall_zero_iff.1 hy.2))
    rw [PiLp.add_apply]
    linarith
  obtain ⟨ℓ, γ, hℓ, hγ, hγ0, hγV, hγ1, hγ2, hD⟩ := exists_wall τ hw
  obtain ⟨D, hD, hDℓ⟩ := hD c'
  let B : Form := fun a x => if x ∈ farTubeSet c then B₀ a x else if ℓ x < 0 then B₁ a x else 0
  have hBK₁ (a x) (hx : x ∈ farTubeSet c') : B a x = if ℓ x < 0 then B₁ a x else 0 :=
    if_neg (notMem_farTubeSet hcc hx)
  refine ⟨B, a₀, x₀, hx₀, ?_, fun s r hr => ?_⟩
  · have h2 : IsVariation greatHopf.complement
        (cylinderFunctional (farTube c) (fun w => (w 0).re) μ₀) B _ :=
      ⟨hν₀.1, hν₀.2.1, hν₀.2.2.1, fun b hb hb0 hbK =>
        (hν₀.2.2.2 b hb hb0 hbK).congr_of_eventuallyEq (.of_forall fun s =>
          cylinderFunctional_farTube_congr h₀ fun a x hx => by simp [B, hx])⟩
    rwa [h2.variation_eq greatHopf.isClosed_singularSet.isOpen_compl greatHopf.complement_eq_inter]
  rintro ⟨ν, hν⟩
  have hc₁ := continuousOn_of_mem_configurationSpace hA hB₁
  have hc₂ := continuousOn_of_mem_configurationSpace hA hB₂
  have key (t : ℝ) := eq_of_isVariation_wall greatHopf.isClosed_singularSet.isOpen_compl
    greatHopf.complement_eq_inter h₁ hℓ hD hDℓ hK₀ (fun B b hb s =>
      cylinderFunctional_farTube_congr h₀ fun a x hx => by simp [hb a x hx]) hc₁.1 hc₁.2 hc₂.1 hc₂.2
      (fun y hy hyD a τ => by rw [hBK₁ a _ (farTube_mem _ 0 τ hy), if_pos ((hDℓ τ y).2 hyD)])
      (fun y hy hyD a τ => by rw [hBK₁ a _ (farTube_mem _ 0 τ hy), if_neg (mt (hDℓ τ y).1 hyD),
        hB₂0 a _ (farTube_mem _ 0 τ hy)]) hν₁ hν₂ hν a₁ (hγV t)
  have hx₁γ : γ 0 = x₁ := hγ0.trans hx₁y
  have hev : ∀ᶠ t in nhds 0, γ t ∉ farTubeSet c :=
    hγ.continuousAt.eventually (hK₀.isOpen_compl.mem_nhds
      (hx₁γ ▸ notMem_farTubeSet hcc ⟨(τ, y), hy, hx₁y⟩))
  refine smul_ne_zero hr hne₁ (hx₁γ ▸ smul_eq_zero_of_wall hν.1 hν₁.1 hγ hγV (a := a₁) ?_)
  filter_upwards [hev] with t ht
  exact ⟨fun h => (key t ht).1 (hγ1 t h), fun h => ((key t ht).2 (hγ2 t h)).trans (smul_zero r)⟩

/-- **A linear change of the perturbation with a jump**: two holonomy perturbations for the Hopf
link with an arc, each of them one cylinder function, such that the gradient of
`(1 - r) f₀ + r f₁` at some connection form is not zero for `r = 0` and is missing, so that
`variation` is zero, for every other `r`. -/
theorem exists_linear_change_greatHopf (hG : IsOrbifoldMetric greatHopf G)
    (hA : IsSingularModel greatHopf A₀) :
    ∃ f₀ f₁ : Form → ℝ,
      (∀ r : ℝ, IsTame greatHopf.complement G A₀ (fun B => (1 - r) * f₀ B + r * f₁ B) ∧
        IsHolonomyPerturbation greatHopf.complement G A₀ fun B => (1 - r) * f₀ B + r * f₁ B) ∧
      ∃ (B : Form) (a : Fin 3), ∃ x ∈ greatHopf.complement,
        variation greatHopf.complement f₀ B a x ≠ 0 ∧ ∀ r ≠ 0,
          variation greatHopf.complement (fun B => (1 - r) * f₀ B + r * f₁ B) B = 0 := by
  obtain ⟨q, q', μ, μ', hq, hq', B, a, x, hx, hne, h⟩ := exists_isCylinder_not_isVariation hG hA
  exact ⟨_, _, fun r => isTame_add hG hA hq hq' (1 - r) r, B, a, x, hx, hne,
    fun r hr => dif_neg (h (1 - r) r hr)⟩

end Hopf

end ComplementaryLemmas
