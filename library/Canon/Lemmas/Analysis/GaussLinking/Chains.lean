/-
Chains of arcs: closed curves that run through finitely many arcs one after the other, and the
Gauss linking integral of two chains as the sum of the Gauss double integrals of their arcs.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Analysis.Staircase

/-!
# Chains of arcs and their Gauss linking integrals

A closed curve is often given as a cyclic sequence of arcs `γ q : ℝ → ℝ × ℝ × ℝ`, `q : ZMod k`,
each parametrised by the unit interval and ending where the next one starts.  The closed curve
`GaussLinking.chain γ` of period `1` runs through them one after the other; on the window
`[q / k, (q + 1) / k]` it rests at `γ q 0` during the first half and runs along `γ q`, following
Mathlib's smooth transition, during the second half.  Since it stops at the joints, the chain is as
smooth as the arcs, whatever their derivatives at the end points.

The Gauss linking integral of two chains is the sum over all pairs of arcs of the Gauss double
integral `GaussLinking.arcPairing` of the two arcs.

## Main definitions

* `GaussLinking.arcPairing`: the Gauss double integral of two arcs over the unit square.
* `GaussLinking.chain`: the closed curve running through a cyclic sequence of arcs.

## Main results

* `GaussLinking.arcPairing_congr`, `GaussLinking.arcPairing_comp`,
  `GaussLinking.arcPairing_comp_one_sub_left`, `GaussLinking.arcPairing_comp_one_sub_right`: the
  Gauss double integral only depends on the arcs over the unit interval, is invariant under
  changes of parameter that fix the end points, and changes sign when an arc is reversed.
* `GaussLinking.gaussLinking_eq_sum_arcPairing`: the Gauss linking integral of two closed curves
  is the sum of the Gauss double integrals of the arcs cut out by two subdivisions of a period.
* `GaussLinking.chain_eq`, `GaussLinking.contDiff_chain`, `GaussLinking.chain_periodic`: the
  values, the smoothness and the periodicity of a chain.
* `GaussLinking.exists_chain_eq`, `GaussLinking.exists_eq_chain`,
  `GaussLinking.exists_chain_eq_unique`: the points of a chain are those of its arcs, and a point
  met by the arcs only once, in the interior of an arc, is passed once per period, in the
  direction of the arc.
* `GaussLinking.gaussLinking_chain`: the Gauss linking integral of two chains is the sum of the
  Gauss double integrals of their arcs.
-/

open MeasureTheory Set

open scoped ContDiff

namespace GaussLinking

/-- The Gauss double integral of two arcs, each parametrised by the unit interval. -/
noncomputable def arcPairing (α β : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, gaussIntegrand (deriv α u) (deriv β v) (α u - β v)

/-- The closed curve of period `1` that runs through the arcs `γ q`, `q : ZMod k`, one after the
other, each along the unit interval, stopping at the joints. -/
noncomputable def chain {k : ℕ} (γ : ZMod k → ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  γ ((⌊k * t⌋ : ℤ) : ZMod k) (Real.smoothTransition (2 * (k * t - ⌊k * t⌋) - 1))

/-! ### The Gauss double integral of two arcs -/

/-- The Gauss integrand is linear in its first argument. -/
theorem gaussIntegrand_smul_left (r : ℝ) (a b d : ℝ × ℝ × ℝ) :
    gaussIntegrand (r • a) b d = r * gaussIntegrand a b d := by
  have h : det3 (r • a) b d = r * det3 a b d := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [gaussIntegrand, gaussIntegrand, h, mul_div_assoc]

/-- The Gauss double integral of two arcs only depends on the arcs over the unit interval. -/
theorem arcPairing_congr {α α' β β' : ℝ → ℝ × ℝ × ℝ} (hα : ∀ v ∈ Icc (0:ℝ) 1, α v = α' v)
    (hβ : ∀ v ∈ Icc (0:ℝ) 1, β v = β' v) (hdα : ∀ v ∈ Icc (0:ℝ) 1, deriv α v = deriv α' v)
    (hdβ : ∀ v ∈ Icc (0:ℝ) 1, deriv β v = deriv β' v) : arcPairing α β = arcPairing α' β' := by
  unfold arcPairing
  refine intervalIntegral.integral_congr fun u hu => intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hu hv
  simp only [hα u hu, hβ v hv, hdα u hu, hdβ v hv]

/-- The Gauss double integral of two affinely reparametrised arcs is the iterated integral of the
Gauss integrand of the two curves over the rectangle of parameters that the arcs cover. -/
theorem arcPairing_comp_add_mul (α β : ℝ → ℝ × ℝ × ℝ) (x₀ x₁ y₀ y₁ : ℝ) :
    arcPairing (fun v => α (x₀ + (x₁ - x₀) * v)) (fun v => β (y₀ + (y₁ - y₀) * v)) =
      ∫ u in x₀..x₁, ∫ v in y₀..y₁, gaussIntegrand (deriv α u) (deriv β v) (α u - β v) := by
  have hd : ∀ (c : ℝ → ℝ × ℝ × ℝ) (d l u : ℝ),
      deriv (fun v => c (d + l * v)) u = l • deriv c (d + l * u) := by
    intro c d l u
    have h := deriv_comp_mul_left l (fun w => c (d + w)) u
    rwa [deriv_comp_const_add] at h
  have e1 : ∀ x : ℝ, (y₁ - y₀) * ∫ v in (0:ℝ)..1,
      gaussIntegrand (deriv α x) (deriv β (y₀ + (y₁ - y₀) * v)) (α x - β (y₀ + (y₁ - y₀) * v)) =
      ∫ v in y₀..y₁, gaussIntegrand (deriv α x) (deriv β v) (α x - β v) := by
    intro x
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun v => gaussIntegrand (deriv α x) (deriv β v) (α x - β v)) (y₁ - y₀) y₀
    simpa using h
  have e2 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun u => ∫ v in y₀..y₁, gaussIntegrand (deriv α u) (deriv β v) (α u - β v)) (x₁ - x₀) x₀
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at e2
  unfold arcPairing
  rw [← e2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  dsimp only
  rw [← e1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [hd, gaussIntegrand_smul_left, gaussIntegrand_smul_right]
  ring

/-- Reversing the first arc changes the sign of the Gauss double integral. -/
theorem arcPairing_comp_one_sub_left (α β : ℝ → ℝ × ℝ × ℝ) :
    arcPairing (fun v => α (1 - v)) β = -arcPairing α β := by
  have h := arcPairing_comp_add_mul α β 1 0 0 1
  have e1 : (fun v : ℝ => α (1 + (0 - 1) * v)) = fun v => α (1 - v) := by
    funext v
    congr 1
    ring
  have e2 : (fun v : ℝ => β (0 + (1 - 0) * v)) = β := by
    funext v
    congr 1
    ring
  rw [e1, e2, intervalIntegral.integral_symm] at h
  exact h

/-- Reversing the second arc changes the sign of the Gauss double integral. -/
theorem arcPairing_comp_one_sub_right (α β : ℝ → ℝ × ℝ × ℝ) :
    arcPairing α (fun v => β (1 - v)) = -arcPairing α β := by
  have h := arcPairing_comp_add_mul α β 0 1 1 0
  have e1 : (fun v : ℝ => β (1 + (0 - 1) * v)) = fun v => β (1 - v) := by
    funext v
    congr 1
    ring
  have e2 : (fun v : ℝ => α (0 + (1 - 0) * v)) = α := by
    funext v
    congr 1
    ring
  rw [e1, e2] at h
  rw [h, arcPairing, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  exact intervalIntegral.integral_symm _ _

/-- **Change of parameters.** The Gauss double integral of two arcs that do not meet does not
change when the arcs are reparametrised by maps of the unit interval into itself that fix its
end points. -/
theorem arcPairing_comp {α β : ℝ → ℝ × ℝ × ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hne : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, α u ≠ β v) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hφm : ∀ u ∈ Icc (0:ℝ) 1, φ u ∈ Icc (0:ℝ) 1) (hψm : ∀ v ∈ Icc (0:ℝ) 1, ψ v ∈ Icc (0:ℝ) 1)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) :
    arcPairing (fun u => α (φ u)) (fun v => β (ψ v)) = arcPairing α β := by
  have hdα : ∀ u, deriv (fun u => α (φ u)) u = deriv φ u • deriv α (φ u) := fun u =>
    ((hα.differentiable one_ne_zero (φ u)).hasDerivAt.scomp u
      (hφ.differentiable one_ne_zero u).hasDerivAt).deriv
  have hdβ : ∀ v, deriv (fun v => β (ψ v)) v = deriv ψ v • deriv β (ψ v) := fun v =>
    ((hβ.differentiable one_ne_zero (ψ v)).hasDerivAt.scomp v
      (hψ.differentiable one_ne_zero v).hasDerivAt).deriv
  -- the kernel, extended continuously from the unit square to the plane
  set ρ : ℝ → ℝ := fun x => max 0 (min 1 x) with hρ
  have hρc : Continuous ρ := continuous_const.max (continuous_const.min continuous_id)
  have hρm : ∀ x, ρ x ∈ Icc (0:ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hρe : ∀ x ∈ Icc (0:ℝ) 1, ρ x = x := fun x hx => by
    simp only [hρ]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  set K : ℝ → ℝ → ℝ := fun x y =>
    gaussIntegrand (deriv α (ρ x)) (deriv β (ρ y)) (α (ρ x) - β (ρ y)) with hK
  have hKc : Continuous (Function.uncurry K) := by
    have hc : Continuous fun p : ℝ × ℝ =>
        (deriv α (ρ p.1), deriv β (ρ p.2), α (ρ p.1) - β (ρ p.2)) := by
      have h1 := hα.continuous_deriv le_rfl
      have h2 := hβ.continuous_deriv le_rfl
      have h3 := hα.continuous
      have h4 := hβ.continuous
      fun_prop
    exact continuousOn_gaussIntegrand.comp_continuous hc fun p =>
      sub_ne_zero.2 (hne _ (hρm _) _ (hρm _))
  have hKe : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      K x y = gaussIntegrand (deriv α x) (deriv β y) (α x - β y) := by
    intro x hx y hy
    simp only [hK, hρe x hx, hρe y hy]
  set g : ℝ → ℝ := fun x => ∫ y in (0:ℝ)..1, K x y with hg
  have hgc : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKc 0 1
  have e1 : arcPairing α β = ∫ x in (0:ℝ)..1, g x := by
    unfold arcPairing
    refine intervalIntegral.integral_congr fun x hx =>
      intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hx hy
    exact (hKe x hx y hy).symm
  have e2 : arcPairing (fun u => α (φ u)) (fun v => β (ψ v)) =
      ∫ u in (0:ℝ)..1, (g ∘ φ) u * deriv φ u := by
    unfold arcPairing
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    have e3 : ∫ v in (0:ℝ)..1, gaussIntegrand (deriv (fun u => α (φ u)) u)
        (deriv (fun v => β (ψ v)) v) (α (φ u) - β (ψ v)) =
        ∫ v in (0:ℝ)..1, deriv φ u * ((K (φ u) ∘ ψ) v * deriv ψ v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le zero_le_one] at hv
      simp only [hdα, hdβ, gaussIntegrand_smul_left, gaussIntegrand_smul_right,
        Function.comp_apply, hKe _ (hφm u hu) _ (hψm v hv)]
      ring
    have hKu : Continuous (K (φ u)) := hKc.comp (Continuous.prodMk_right (φ u))
    show ∫ v in (0:ℝ)..1, gaussIntegrand (deriv (fun u => α (φ u)) u)
        (deriv (fun v => β (ψ v)) v) (α (φ u) - β (ψ v)) = (g ∘ φ) u * deriv φ u
    rw [e3, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_deriv
      (fun x _ => (hψ.differentiable one_ne_zero x).hasDerivAt)
      (hψ.continuous_deriv le_rfl).continuousOn hKu, hψ0, hψ1, mul_comm]
    rfl
  rw [e1, e2, intervalIntegral.integral_comp_mul_deriv
    (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt)
    (hφ.continuous_deriv le_rfl).continuousOn hgc, hφ0, hφ1]

/-- The Gauss linking integral of two closed curves as the sum of the Gauss double integrals of
the arcs into which two subdivisions of a period cut them. -/
theorem gaussLinking_eq_sum_arcPairing {c c' : ℝ → ℝ × ℝ × ℝ} (h : ContDiff ℝ 1 c)
    (h' : ContDiff ℝ 1 c') (hp : Function.Periodic c 1) (hp' : Function.Periodic c' 1)
    (hne : ∀ s t, c s ≠ c' t) {m m' : ℕ} (a a' : ℕ → ℝ) (ha : a m = a 0 + 1)
    (ha' : a' m' = a' 0 + 1) :
    gaussLinking 1 c c' = ∑ q ∈ Finset.range m, ∑ r ∈ Finset.range m',
      arcPairing (fun v => c (a q + (a (q + 1) - a q) * v))
        (fun v => c' (a' r + (a' (r + 1) - a' r) * v)) := by
  have hK := continuous_gaussIntegrand_of_contDiff h h' hne
  have hin : ∀ s x y, IntervalIntegrable
      (fun t => gaussIntegrand (deriv c s) (deriv c' t) (c s - c' t)) volume x y := fun s x y =>
    (hK.comp (Continuous.prodMk_right s)).intervalIntegrable x y
  have hout : ∀ y₀ y₁ x₀ x₁, IntervalIntegrable
      (fun s => ∫ t in y₀..y₁, gaussIntegrand (deriv c s) (deriv c' t) (c s - c' t))
      volume x₀ x₁ := fun y₀ y₁ x₀ x₁ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s t => gaussIntegrand (deriv c s) (deriv c' t) (c s - c' t)) hK y₀
      y₁).intervalIntegrable x₀ x₁
  have e1 : ∀ s, ∫ t in a' 0..a' m', gaussIntegrand (deriv c s) (deriv c' t) (c s - c' t) =
      ∑ r ∈ Finset.range m', ∫ t in a' r..a' (r + 1),
        gaussIntegrand (deriv c s) (deriv c' t) (c s - c' t) := fun s =>
    (intervalIntegral.sum_integral_adjacent_intervals fun r _ => hin s _ _).symm
  simp only [arcPairing_comp_add_mul]
  rw [gaussLinking_eq_integral_square hp hp' (a 0) (a' 0), ← ha, ← ha']
  simp only [e1]
  rw [intervalIntegral.integral_finsetSum fun r _ => hout _ _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (intervalIntegral.sum_integral_adjacent_intervals fun q _ => hout _ _ _ _).symm

/-! ### Chains -/

variable {k k' : ℕ}

/-- For `q ≤ k * t ≤ q + 3 / 2` the chain is given by one formula: it rests at the starting point
of the arc `γ q`, runs along this arc, and rests at its end point. -/
theorem chain_eq {γ : ZMod k → ℝ → ℝ × ℝ × ℝ} (hj : ∀ q, γ q 1 = γ (q + 1) 0) {q : ℤ} {t : ℝ}
    (h1 : (q : ℝ) ≤ k * t) (h2 : k * t ≤ q + 3 / 2) :
    chain γ t = γ (q : ZMod k) (Real.smoothTransition (2 * (k * t - q) - 1)) := by
  have hf : ⌊(k : ℝ) * t⌋ = q ∨ ⌊(k : ℝ) * t⌋ = q + 1 := by
    have h3 : q ≤ ⌊(k : ℝ) * t⌋ := Int.le_floor.2 h1
    have h4 : ⌊(k : ℝ) * t⌋ < q + 2 := Int.floor_lt.2 (by push_cast; linarith)
    omega
  rcases hf with hf | hf
  · simp only [chain, hf]
  · have h5 : ((q + 1 : ℤ) : ℝ) ≤ k * t := by
      rw [← hf]
      exact Int.floor_le _
    push_cast at h5
    simp only [chain, hf]
    rw [Real.smoothTransition.zero_of_nonpos (by push_cast; linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    push_cast
    exact (hj _).symm

/-- A chain of arcs of class `C^n`, each ending where the next one starts, is of class `C^n`: no
condition on the derivatives of the arcs at the joints is needed, because the chain stops there. -/
theorem contDiff_chain {n : ℕ∞} {γ : ZMod k → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ q, ContDiff ℝ n (γ q))
    (hj : ∀ q, γ q 1 = γ (q + 1) 0) : ContDiff ℝ n (chain γ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨q, h1, h2⟩ : ∃ q : ℤ, (q : ℝ) < k * t ∧ (k : ℝ) * t < q + 3 / 2 := by
    refine ⟨⌈(k : ℝ) * t⌉ - 1, ?_, ?_⟩
    · have := Int.ceil_lt_add_one ((k : ℝ) * t)
      push_cast
      linarith
    · have := Int.le_ceil ((k : ℝ) * t)
      push_cast
      linarith
  have h3 : ContDiffAt ℝ n
      (fun t : ℝ => γ (q : ZMod k) (Real.smoothTransition (2 * (k * t - q) - 1))) t := by
    apply ContDiff.contDiffAt
    exact (hγ _).comp (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine h3.congr_of_eventuallyEq ?_
  have hcont : Continuous fun s : ℝ => (k : ℝ) * s := by fun_prop
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1 h2)] with s hs
  exact chain_eq hj hs.1.le hs.2.le

/-- A chain has period `1`. -/
theorem chain_periodic (γ : ZMod k → ℝ → ℝ × ℝ × ℝ) : Function.Periodic (chain γ) 1 := by
  intro t
  have h : ⌊(k : ℝ) * (t + 1)⌋ = ⌊(k : ℝ) * t⌋ + (k : ℤ) := by
    rw [mul_add, mul_one, ← Int.cast_natCast (R := ℝ) k, Int.floor_add_intCast]
  have h' : (k : ℝ) * (t + 1) - ((⌊(k : ℝ) * t⌋ + (k : ℤ) : ℤ) : ℝ) = k * t - ⌊(k : ℝ) * t⌋ := by
    push_cast
    ring
  simp only [chain, h, h']
  simp

/-- Every point of a chain is a point of one of its arcs, at a parameter of the unit interval. -/
theorem exists_chain_eq (γ : ZMod k → ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    ∃ q, ∃ v ∈ Icc (0:ℝ) 1, chain γ t = γ q v :=
  ⟨_, _, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

/-- Every point of an arc of a chain, at a parameter of the unit interval, is a point of the
chain. -/
theorem exists_eq_chain [NeZero k] {γ : ZMod k → ℝ → ℝ × ℝ × ℝ} (hj : ∀ q, γ q 1 = γ (q + 1) 0)
    (q : ZMod k) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : ∃ t, chain γ t = γ q v := by
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0:ℝ) 1, Real.smoothTransition s = v := by
    have h := intermediate_value_Icc (zero_le_one' ℝ)
      Real.smoothTransition.continuous.continuousOn
    rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
    exact h hv
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  refine ⟨((q.val : ℝ) + (s + 1) / 2) / k, ?_⟩
  have e : (k : ℝ) * (((q.val : ℝ) + (s + 1) / 2) / k) = ((q.val : ℤ) : ℝ) + (s + 1) / 2 := by
    push_cast
    field_simp
  rw [chain_eq hj (q := (q.val : ℤ)) (by rw [e]; linarith [hs.1]) (by rw [e]; linarith [hs.2]), e]
  have e' : 2 * (((q.val : ℤ) : ℝ) + (s + 1) / 2 - ((q.val : ℤ) : ℝ)) - 1 = s := by ring
  rw [e', Int.cast_natCast, ZMod.natCast_zmod_val]

/-- A point that lies on exactly one arc, at exactly one parameter, strictly inside the arc, is
passed once per period by the chain, with velocity a positive multiple of that of the arc. -/
theorem exists_chain_eq_unique [NeZero k] {γ : ZMod k → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ q, ContDiff ℝ 1 (γ q))
    (hj : ∀ q, γ q 1 = γ (q + 1) 0) {p : ℝ × ℝ × ℝ} {q₀ : ZMod k} {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hp : γ q₀ v₀ = p) (hu : ∀ q, ∀ v ∈ Icc (0:ℝ) 1, γ q v = p → q = q₀ ∧ v = v₀) :
    ∃ t₀ : ℝ, ∃ r : ℝ, 0 < r ∧ chain γ t₀ = p ∧ deriv (chain γ) t₀ = r • deriv (γ q₀) v₀ ∧
      ∀ t, chain γ t = p → ∃ m : ℤ, t = t₀ + m := by
  have hk : (0:ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  -- the parameter `s₀` of the smooth transition at which the arc reaches `p`
  obtain ⟨s₀, hs₀, hσ⟩ : ∃ s ∈ Icc (0:ℝ) 1, Real.smoothTransition s = v₀ := by
    have h := intermediate_value_Icc (zero_le_one' ℝ)
      Real.smoothTransition.continuous.continuousOn
    rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h
    exact h (Ioo_subset_Icc_self hv₀)
  have hs₀0 : 0 < s₀ := by
    rcases hs₀.1.eq_or_lt with h | h
    · rw [← h, Real.smoothTransition.zero] at hσ
      exact absurd hσ hv₀.1.ne
    · exact h
  have hs₀1 : s₀ < 1 := by
    rcases hs₀.2.eq_or_lt with h | h
    · rw [h, Real.smoothTransition.one] at hσ
      exact absurd hσ.symm hv₀.2.ne
    · exact h
  set t₀ : ℝ := ((q₀.val : ℝ) + (s₀ + 1) / 2) / k with ht₀
  have e : (k : ℝ) * t₀ = ((q₀.val : ℤ) : ℝ) + (s₀ + 1) / 2 := by
    rw [ht₀]
    push_cast
    field_simp
  have hq₀ : (((q₀.val : ℤ)) : ZMod k) = q₀ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  -- near `t₀` the chain is a reparametrisation of the arc `γ q₀`
  have hloc : ∀ᶠ t in nhds t₀, chain γ t =
      γ q₀ (Real.smoothTransition (2 * (k * t - ((q₀.val : ℤ) : ℝ)) - 1)) := by
    have hcont : Continuous fun s : ℝ => (k : ℝ) * s := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := ((q₀.val : ℤ) : ℝ)) (b := ((q₀.val : ℤ) : ℝ) + 3 / 2)
        (by rw [e]; linarith) (by rw [e]; linarith))] with t ht
    rw [chain_eq hj ht.1.le ht.2.le, hq₀]
  have e' : 2 * ((k : ℝ) * t₀ - ((q₀.val : ℤ) : ℝ)) - 1 = s₀ := by
    rw [e]
    ring
  have hσd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s₀)
      (2 * ((k : ℝ) * t₀ - ((q₀.val : ℤ) : ℝ)) - 1) := by
    rw [e']
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ => 2 * ((k : ℝ) * t - ((q₀.val : ℤ) : ℝ)) - 1) (2 * k) t₀ := by
    have h := ((((hasDerivAt_id t₀).const_mul (k : ℝ)).sub_const
      ((q₀.val : ℤ) : ℝ)).const_mul 2).sub_const 1
    simpa using h
  have hγd : HasDerivAt (γ q₀) (deriv (γ q₀) v₀)
      (Real.smoothTransition (2 * ((k : ℝ) * t₀ - ((q₀.val : ℤ) : ℝ)) - 1)) := by
    rw [e', hσ]
    exact ((hγ q₀).differentiable one_ne_zero _).hasDerivAt
  have hfull := hγd.scomp t₀ (hσd.comp t₀ hin)
  refine ⟨t₀, deriv Real.smoothTransition s₀ * (2 * k),
    mul_pos (Real.deriv_smoothTransition_pos hs₀0 hs₀1) (by positivity), ?_, ?_, ?_⟩
  · rw [hloc.self_of_nhds, e', hσ, hp]
  · rw [Filter.EventuallyEq.deriv_eq hloc]
    exact hfull.deriv
  · intro t ht
    obtain ⟨hq, hv⟩ := hu _ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ht
    -- the position inside the window is that of `t₀`
    have hx : 2 * ((k : ℝ) * t - ⌊(k : ℝ) * t⌋) - 1 = s₀ := by
      set x : ℝ := 2 * ((k : ℝ) * t - ⌊(k : ℝ) * t⌋) - 1 with hxdef
      have hx1 : x < 1 := by
        have := Int.lt_floor_add_one ((k : ℝ) * t)
        rw [hxdef]
        linarith
      have hx0 : 0 < x := by
        by_contra hneg
        rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hneg)] at hv
        exact hv₀.1.ne hv
      rcases lt_trichotomy x s₀ with h | h | h
      · have := Real.smoothTransition_lt_of_lt hx0.le hs₀1.le h
        rw [hv, hσ] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := Real.smoothTransition_lt_of_lt hs₀0.le hx1.le h
        rw [hv, hσ] at this
        exact absurd this (lt_irrefl _)
    -- the window is that of `t₀`, up to a multiple of `k`
    rw [← hq₀, ZMod.intCast_eq_intCast_iff_dvd_sub] at hq
    obtain ⟨m, hm⟩ := hq
    have hm' : ((q₀.val : ℤ) : ℝ) - ⌊(k : ℝ) * t⌋ = k * m := by exact_mod_cast hm
    refine ⟨-m, ?_⟩
    have h3 : (k : ℝ) * t = k * (t₀ + ((-m : ℤ) : ℝ)) := by
      push_cast
      rw [mul_add, e]
      linarith
    exact mul_left_cancel₀ hk.ne' h3

/-! ### The Gauss linking integral of two chains -/

/-- The sum of a function over the residues `0, …, k - 1` is its sum over `ZMod k`. -/
theorem sum_range_natCast_zmod [NeZero k] (f : ZMod k → ℝ) :
    ∑ q ∈ Finset.range k, f (q : ZMod k) = ∑ q, f q :=
  Finset.sum_nbij' (fun i => (i : ZMod k)) (fun x => x.val) (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.2 (ZMod.val_lt x))
    (fun _ hi => ZMod.val_natCast_of_lt (Finset.mem_range.1 hi))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

/-- Over the window of parameters `(q + 1/4 + v) / k`, `0 ≤ v ≤ 1`, the chain is the arc `γ q`
reparametrised by `v ↦ Real.smoothTransition (2 * v - 1 / 2)`, with the same velocity. -/
theorem chain_window [NeZero k] {γ : ZMod k → ℝ → ℝ × ℝ × ℝ} (hj : ∀ q, γ q 1 = γ (q + 1) 0)
    (q : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    chain γ ((q + 1 / 4 + v) / k) = γ (q : ZMod k) (Real.smoothTransition (2 * v - 1 / 2)) ∧
      deriv (fun v : ℝ => chain γ ((q + 1 / 4 + v) / k)) v =
        deriv (fun v : ℝ => γ (q : ZMod k) (Real.smoothTransition (2 * v - 1 / 2))) v := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have key : ∀ w : ℝ, -(1 / 4) ≤ w → w ≤ 5 / 4 →
      chain γ ((q + 1 / 4 + w) / k) =
        γ (q : ZMod k) (Real.smoothTransition (2 * w - 1 / 2)) := by
    intro w h1 h2
    have e : (k : ℝ) * ((q + 1 / 4 + w) / k) = ((q : ℤ) : ℝ) + (1 / 4 + w) := by
      push_cast
      field_simp
      ring
    rw [chain_eq hj (q := (q : ℤ)) (by rw [e]; linarith) (by rw [e]; linarith), e]
    have e' : 2 * (((q : ℤ) : ℝ) + (1 / 4 + w) - ((q : ℤ) : ℝ)) - 1 = 2 * w - 1 / 2 := by ring
    rw [e', Int.cast_natCast]
  refine ⟨key v (by linarith [hv.1]) (by linarith [hv.2]), Filter.EventuallyEq.deriv_eq ?_⟩
  filter_upwards [Icc_mem_nhds (show -(1 / 4) < v by linarith [hv.1])
    (show v < 5 / 4 by linarith [hv.2])] with w hw
  exact key w hw.1 hw.2

/-- The Gauss linking integral of two chains is the sum of the Gauss double integrals of their
arcs. -/
theorem gaussLinking_chain [NeZero k] [NeZero k'] {γ : ZMod k → ℝ → ℝ × ℝ × ℝ}
    {δ : ZMod k' → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ q, ContDiff ℝ 1 (γ q)) (hδ : ∀ r, ContDiff ℝ 1 (δ r))
    (hjγ : ∀ q, γ q 1 = γ (q + 1) 0) (hjδ : ∀ r, δ r 1 = δ (r + 1) 0)
    (hne : ∀ q r, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, γ q u ≠ δ r v) :
    gaussLinking 1 (chain γ) (chain δ) = ∑ q, ∑ r, arcPairing (γ q) (δ r) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hk' : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k')
  have hc : ContDiff ℝ 1 (chain γ) := contDiff_chain (n := 1) hγ hjγ
  have hc' : ContDiff ℝ 1 (chain δ) := contDiff_chain (n := 1) hδ hjδ
  have hne' : ∀ s t, chain γ s ≠ chain δ t := by
    intro s t
    obtain ⟨q, u, hu, e⟩ := exists_chain_eq γ s
    obtain ⟨r, v, hv, e'⟩ := exists_chain_eq δ t
    rw [e, e']
    exact hne q r u hu v hv
  -- the reparametrisation of each arc
  set θ : ℝ → ℝ := fun v => Real.smoothTransition (2 * v - 1 / 2) with hθdef
  have hθ : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθm : ∀ v ∈ Icc (0:ℝ) 1, θ v ∈ Icc (0:ℝ) 1 := fun v _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ0 : θ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hθ1 : θ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [gaussLinking_eq_sum_arcPairing hc hc' (chain_periodic γ) (chain_periodic δ) hne'
    (m := k) (m' := k') (fun q => ((q : ℝ) + 1 / 4) / k) (fun r => ((r : ℝ) + 1 / 4) / k')
    (by push_cast; field_simp; ring) (by push_cast; field_simp; ring),
    ← sum_range_natCast_zmod fun q => ∑ r, arcPairing (γ q) (δ r)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← sum_range_natCast_zmod fun r => arcPairing (γ q) (δ r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e₁ : (fun v : ℝ => chain γ (((q : ℝ) + 1 / 4) / k +
      ((((q + 1 : ℕ) : ℝ) + 1 / 4) / k - ((q : ℝ) + 1 / 4) / k) * v)) =
      fun v : ℝ => chain γ ((q + 1 / 4 + v) / k) := by
    funext v
    congr 1
    push_cast
    ring
  have e₂ : (fun v : ℝ => chain δ (((r : ℝ) + 1 / 4) / k' +
      ((((r + 1 : ℕ) : ℝ) + 1 / 4) / k' - ((r : ℝ) + 1 / 4) / k') * v)) =
      fun v : ℝ => chain δ ((r + 1 / 4 + v) / k') := by
    funext v
    congr 1
    push_cast
    ring
  rw [e₁, e₂, arcPairing_congr (α' := fun v => γ q (θ v)) (β' := fun v => δ r (θ v))
    (fun v hv => (chain_window hjγ q hv).1) (fun v hv => (chain_window hjδ r hv).1)
    (fun v hv => (chain_window hjγ q hv).2) (fun v hv => (chain_window hjδ r hv).2)]
  exact arcPairing_comp (hγ q) (hδ r) (hne q r) hθ hθ hθm hθm hθ0 hθ1 hθ0 hθ1

end GaussLinking
