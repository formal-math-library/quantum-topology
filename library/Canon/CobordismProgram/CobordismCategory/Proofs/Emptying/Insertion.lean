import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Bordant
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.SlabMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Inserting a bordism to the empty member in a slab

Let a sliced family agree, over an open set of parameters and in a slab across a vector `τ` of
`Y`, with invariant members which are bordant to the empty one along a vector `η` of `Y`
orthogonal to `τ`.  Pulling the bordism back along a map which pushes the points along `η`, by an
amount growing with a function of the parameter and of the height, puts the bordism into the slab:
where the function is `1` the new members avoid the middle of the slab near zero in the direction
`η`, and where it vanishes nothing changes.

## Main results

* `CobordismProgram.Emptying.IsSliced.exists_insertion`
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ η : E} {α β : ℝ}
  {T : Submodule ℝ E} {G : E →L[ℝ] E}

/-- A linear map which pushes along `η` by a form in the coordinates along `τ` and `η` is
transverse to a subspace, if this contains `η` whenever the map forgets the coordinate along
`η`. -/
theorem range_push_sup_eq_top [FiniteDimensional ℝ E] (hη₁ : ‖η‖ = 1) (hτη : ⟪τ, η⟫_ℝ = 0)
    (hG : ∀ v, G v = v + (β * ⟪τ, v⟫_ℝ + (α - 1) * ⟪η, v⟫_ℝ) • η)
    (h₀ : α = 0 → β = 0 ∧ η ∈ T) : G.range ⊔ T = ⊤ := by
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη₁, one_pow]
  refine eq_top_iff.2 fun x _ ↦ ?_
  by_cases hα : α = 0
  · refine Submodule.mem_sup.2 ⟨G x, ⟨x, rfl⟩, ⟪η, x⟫_ℝ • η, T.smul_mem _ (h₀ hα).2, ?_⟩
    simp [hG, (h₀ hα).1, hα]
  · have hinj : Function.Injective G := by
      refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      rw [hG] at hv
      have hτv : ⟪τ, v⟫_ℝ = 0 := by
        simpa [inner_add_right, real_inner_smul_right, hτη] using congrArg (⟪τ, ·⟫_ℝ) hv
      have hηv : ⟪η, v⟫_ℝ = 0 := by
        have h := congrArg (⟪η, ·⟫_ℝ) hv
        simp only [inner_add_right, real_inner_smul_right, hτv, hηη, inner_zero_right] at h
        have : α * ⟪η, v⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hα
      simpa [hτv, hηv] using hv
    exact Submodule.mem_sup_left
      (LinearMap.injective_iff_surjective (f := G.toLinearMap).1 hinj x)

/-- A vector orthogonal to a subspace containing `τ` and mapped into it by such a push, which
does not turn `η` backwards, vanishes. -/
theorem eq_zero_of_orthogonal_push (hη₁ : ‖η‖ = 1)
    (hG : ∀ v, G v = v + (β * ⟪τ, v⟫_ℝ + (α - 1) * ⟪η, v⟫_ℝ) • η) (hα : 0 ≤ α) (hτT : τ ∈ T)
    (h₀ : α = 0 → η ∈ T) {v : E} (hv : G v ∈ T) (hort : v ∈ Tᗮ) : v = 0 := by
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη₁, one_pow]
  have hτv : ⟪τ, v⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hτT hort
  have h := Submodule.inner_right_of_mem_orthogonal hv hort
  rw [hG, inner_add_left, real_inner_smul_left, hτv] at h
  have hsq : ‖v - ⟪η, v⟫_ℝ • η‖ ^ 2 + α * ⟪η, v⟫_ℝ ^ 2 = 0 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hηη, real_inner_comm η v] at h ⊢
    linear_combination h
  have hp := mul_nonneg hα (sq_nonneg ⟪η, v⟫_ℝ)
  have hs := sq_nonneg ‖v - ⟪η, v⟫_ℝ • η‖
  have hvη : v = ⟪η, v⟫_ℝ • η :=
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))
  suffices h₁ : ⟪η, v⟫_ℝ = 0 by rw [hvη, h₁, zero_smul]
  by_cases hα₀ : α = 0
  · exact Submodule.inner_right_of_mem_orthogonal (h₀ hα₀) hort
  · exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 (show α * ⟪η, v⟫_ℝ ^ 2 = 0 by linarith)).resolve_left hα₀)

variable [FiniteDimensional ℝ E] {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {P : Type}
  [TopologicalSpace P] {u w : P → Member D}

/-- A bordism to the empty member pushed along `η` in proportion to a function `m s * χ t` of the
parameter and the height: the members are the invariant ones where the function vanishes and avoid
`|⟪η, e⟫| ≤ 1` where it is `1`. -/
theorem IsBordant.exists_isSliced_push (hB : IsBordant D d Y η w fun _ ↦ emptyMember D)
    (hτ : τ ∈ Y) (hη : η ∈ Y) (hη₁ : ‖η‖ = 1) (hτη : ⟪τ, η⟫_ℝ = 0) (m : C(P, ℝ))
    (hm : ∀ s, m s ∈ Icc 0 1) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχI : ∀ t, χ t ∈ Icc 0 1) :
    ∃ v : P → Member D, IsSliced D d Y v ∧
      (∀ s e, (∀ᶠ x in 𝓝 e, m s * χ ⟪τ, x⟫_ℝ = 0) → v s e = w s e) ∧
        ∀ s, ∀ e ∈ carrier (v s), m s * χ ⟪τ, e⟫_ℝ = 1 → 1 < |⟪η, e⟫_ℝ| := by
  obtain ⟨hinv, B, A, b, hBs, hBi, hBv⟩ := hB
  have hηη : ⟪η, η⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hη₁, one_pow]
  have harc : 0 < Real.arctan 1 := by rw [Real.arctan_one]; linarith [Real.pi_pos]
  set c := (|b - A + 1| + 1) / Real.arctan 1 with hc
  have hc₀ : 0 < c := div_pos (by positivity) harc
  let g : E × P → E := fun q ↦ q.1 + (A - 1 + c * (m q.2 * χ ⟪τ, q.1⟫_ℝ) *
    Real.arctan (⟪η, q.1⟫_ℝ + 2) - ⟪η, q.1⟫_ℝ) • η
  have hg : IsSmoothAlongFibres g univ := by
    refine IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.1 + (A - 1 +
      c * (x.2 * χ ⟪τ, x.1⟫_ℝ) * Real.arctan (⟪η, x.1⟫_ℝ + 2) - ⟪η, x.1⟫_ℝ) • η)
      ?_ m.continuous _
    have hin : ∀ z : E, ContDiff ℝ ∞ fun x : E × ℝ ↦ ⟪z, x.1⟫_ℝ :=
      fun z ↦ contDiff_const.inner ℝ contDiff_fst
    exact contDiff_fst.add (((contDiff_const.add ((contDiff_const.mul
      (contDiff_snd.mul (hχ.comp (hin τ)))).mul
        (Real.contDiff_arctan.comp ((hin η).add contDiff_const)))).sub (hin η)).smul
          contDiff_const)
  have hgη : ∀ q, ⟪η, g q⟫_ℝ = A - 1 + c * (m q.2 * χ ⟪τ, q.1⟫_ℝ) *
      Real.arctan (⟪η, q.1⟫_ℝ + 2) := fun q ↦ by
    simp only [g, inner_add_right, real_inner_smul_right, hηη]
    ring
  -- the derivative
  have hd : ∀ q, ∀ v, fibreDeriv g q v = v + (c * (m q.2 * deriv χ ⟪τ, q.1⟫_ℝ) *
      Real.arctan (⟪η, q.1⟫_ℝ + 2) * ⟪τ, v⟫_ℝ + (c * (m q.2 * χ ⟪τ, q.1⟫_ℝ) *
        (1 / (1 + (⟪η, q.1⟫_ℝ + 2) ^ 2)) - 1) * ⟪η, v⟫_ℝ) • η := fun q v ↦ by
    have ht : HasFDerivAt (fun e ↦ ⟪τ, e⟫_ℝ) (innerSL ℝ τ) q.1 := (innerSL ℝ τ).hasFDerivAt
    have hy : HasFDerivAt (fun e ↦ ⟪η, e⟫_ℝ) (innerSL ℝ η) q.1 := (innerSL ℝ η).hasFDerivAt
    have h₁ := (((hχ.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := ⟪τ, q.1⟫_ℝ)).comp_hasFDerivAt q.1 ht).const_mul (m q.2) |>.const_mul c
    have h₂ := (Real.hasDerivAt_arctan _).comp_hasFDerivAt q.1 (hy.add_const 2)
    have h : HasFDerivAt (fun e ↦ g (e, q.2)) _ q.1 :=
      (hasFDerivAt_id q.1).add ((((h₁.mul h₂).const_add (A - 1)).sub hy).smul_const η)
    rw [fibreDeriv, h.fderiv]
    simp
    module
  -- the height being unmoved, the bordism is the invariant member there
  have hlow : ∀ s x, ⟪η, x⟫_ℝ < A → x ∈ carrier (B s) →
      x ∈ carrier (w s) ∧ tangentSpan (carrier (B s)) x = tangentSpan (carrier (w s)) x := by
    intro s x hx hxB
    have hev : carrier (B s) =ᶠ[𝓝 x] carrier (w s) := by
      filter_upwards [(isOpen_lt (f := fun y : E ↦ ⟪η, y⟫_ℝ) (continuous_const.inner continuous_id)
        continuous_const).mem_nhds hx] with y hy
      exact congrArg (fun o : Option D.Value ↦ o.isSome = true) ((hBv s y).1 (le_of_lt hy))
    exact ⟨hev.eq_of_nhds.mp hxB,
      congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 hev))⟩
  have hzero : ∀ q, g q ∈ carrier (B q.2) →
      c * (m q.2 * χ ⟪τ, q.1⟫_ℝ) * (1 / (1 + (⟪η, q.1⟫_ℝ + 2) ^ 2)) = 0 →
        c * (m q.2 * deriv χ ⟪τ, q.1⟫_ℝ) * Real.arctan (⟪η, q.1⟫_ℝ + 2) = 0 ∧
          η ∈ tangentSpan (carrier (B q.2)) (g q) := fun q hq h0 ↦ by
    have hμ : m q.2 * χ ⟪τ, q.1⟫_ℝ = 0 := by
      have : (1 : ℝ) / (1 + (⟪η, q.1⟫_ℝ + 2) ^ 2) ≠ 0 := by positivity
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right this)).resolve_left hc₀.ne'
    constructor
    · rcases mul_eq_zero.1 hμ with h | h
      · simp [h]
      · have : IsLocalMin χ ⟪τ, q.1⟫_ℝ := Eventually.of_forall fun t ↦ by
          rw [h]; exact (hχI t).1
        simp [this.deriv_eq_zero]
    · obtain ⟨hw, hT⟩ := hlow q.2 (g q) (by rw [hgη, hμ]; simp) hq
      rw [hT]
      exact (hinv q.2).1.le_tangentSpan hw hη
  have hτT : ∀ q, g q ∈ carrier (B q.2) → τ ∈ tangentSpan (carrier (B q.2)) (g q) := fun q hq ↦
    (hBi q.2).le_tangentSpan hq
      ⟨hτ, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hτη⟩
  set v : P → Member D := fun s ↦ transfer ((fun e ↦ g (e, s)) ⁻¹' carrier (B s))
    (fun e ↦ g (e, s)) (fun _ ↦ ContinuousLinearMap.id ℝ E) fun _ ↦ B s with hv
  have hfam : IsFamily D d univ v := by
    refine hBs.isFamily.transfer_preimage (f := id) (K := fun _ ↦ ContinuousLinearMap.id ℝ E) hg
      continuous_id continuousOn_const
      (fun q hq ↦ range_push_sup_eq_top hη₁ hτη (hd q) (hzero q hq))
      fun q hq x hx hort ↦ eq_zero_of_orthogonal_push hη₁ (hd q) ?_ (hτT q hq)
        (fun h ↦ (hzero q hq h).2) hx hort
    have := (hm q.2).1
    have := (hχI ⟪τ, q.1⟫_ℝ).1
    positivity
  have hcar : ∀ s e, e ∈ carrier (v s) → g (e, s) ∈ carrier (B s) := fun s e he ↦ by
    rw [hv, carrier_transfer (μ := fun _ ↦ B s) (g := fun e ↦ g (e, s))
      (C := (fun e ↦ g (e, s)) ⁻¹' carrier (B s)) fun _ h ↦ h] at he
    exact he
  refine ⟨v, hBs.of_map hfam continuous_id (g := fun s e ↦ g (e, s)) hcar (fun s e ↦ ?_)
    (fun s₀ R ↦ ?_), fun s e he ↦ ?_, fun s e he h1 ↦ ?_⟩
  · simp only [g, map_add, map_smul, Submodule.starProjection_eq_self_iff.2 hη]
    abel
  · refine ⟨R + (|A - 1| + c * 2 + R), Eventually.of_forall fun s e hR ↦ ?_⟩
    simp only [g, map_add, map_smul, Submodule.starProjection_eq_self_iff.2 hη]
    refine (norm_add_le _ _).trans (add_le_add hR ?_)
    rw [norm_smul, hη₁, mul_one, Real.norm_eq_abs]
    have hμ : |c * (m s * χ ⟪τ, e⟫_ℝ) * Real.arctan (⟪η, e⟫_ℝ + 2)| ≤ c * 2 := by
      have h₁ : m s * χ ⟪τ, e⟫_ℝ ≤ 1 := mul_le_one₀ (hm s).2 (hχI _).1 (hχI _).2
      have h₂ : |Real.arctan (⟪η, e⟫_ℝ + 2)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.arctan_lt_pi_div_two (⟪η, e⟫_ℝ + 2),
          Real.neg_pi_div_two_lt_arctan (⟪η, e⟫_ℝ + 2), Real.pi_le_four]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc₀.le (mul_nonneg (hm s).1 (hχI _).1)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        nlinarith [abs_nonneg (Real.arctan (⟪η, e⟫_ℝ + 2)), mul_nonneg (hm s).1 (hχI ⟪τ, e⟫_ℝ).1])
        hc₀.le
    have hPe : |⟪η, e⟫_ℝ| ≤ R := by
      rw [← Submodule.starProjection_eq_self_iff.2 hη, Submodule.inner_starProjection_left_eq_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rwa [hη₁, one_mul]
    calc _ ≤ |A - 1 + c * (m s * χ ⟪τ, e⟫_ℝ) * Real.arctan (⟪η, e⟫_ℝ + 2)| + |⟪η, e⟫_ℝ| :=
          abs_sub _ _
      _ ≤ |A - 1| + c * 2 + R :=
          add_le_add ((abs_add_le _ _).trans (add_le_add_right hμ _)) hPe
  · -- where the push vanishes
    have hg0 : ∀ x : E, m s * χ ⟪τ, x⟫_ℝ = 0 → g (x, s) = x + (A - 1 - ⟪η, x⟫_ℝ) • η :=
      fun x hx ↦ by simp [g, hx]
    have hBw : ∀ x : E, m s * χ ⟪τ, x⟫_ℝ = 0 → B s (g (x, s)) = w s x := fun x hx ↦ by
      rw [(hBv s _).1 (by rw [hgη]; simp [hx]), hg0 x hx, (hinv s).1 _ (Y.smul_mem _ hη)]
    have hμe := hBw e he.self_of_nhds
    have hev : (fun x ↦ g (x, s)) ⁻¹' carrier (B s) =ᶠ[𝓝 e] carrier (w s) :=
      he.mono fun x hx ↦ congrArg (fun o : Option D.Value ↦ o.isSome = true) (hBw x hx)
    have hT : e ∈ carrier (w s) →
        tangentSpan (carrier (B s)) (g (e, s)) = tangentSpan (carrier (w s)) e := fun hew ↦ by
      rw [(hlow s _ (by rw [hgη]; simp [he.self_of_nhds])
        (hev.eq_of_nhds.mpr hew)).2]
      simp only [hg0 e he.self_of_nhds]
      exact tangentSpan_add fun x ↦ (hinv s).1.mem_carrier_add (Y.smul_mem _ hη)
    refine transfer_eq (m := w s) (fun h ↦ ?_) hμe hev hT fun _ _ _ ↦ rfl
    have := hBs.isFamily.isAdmissible ⟨(g (e, s), s), hev.eq_of_nhds.mpr h⟩
    rw [hT h] at this
    convert this using 1
    simp only [fieldValue, hμe]
  · by_contra hle
    have hle' := abs_le.1 (not_lt.1 hle)
    have h2 : Real.arctan 1 ≤ Real.arctan (⟪η, e⟫_ℝ + 2) :=
      Real.arctan_mono (by linarith)
    have h3 : b ≤ ⟪η, g (e, s)⟫_ℝ := by
      rw [hgη, h1, mul_one]
      have h4 : c * Real.arctan 1 = |b - A + 1| + 1 := div_mul_cancel₀ _ harc.ne'
      nlinarith [le_abs_self (b - A + 1)]
    have := hcar s e he
    simp [carrier, (hBv s _).2 h3, emptyMember] at this

/-- A bordism to the empty member inserted in a slab: the family is changed only in the slab and
where `m` is nonzero, and where `m` is `1` it avoids `|⟪η, e⟫| ≤ 1` at the height `a`. -/
theorem IsSliced.exists_insertion (hu : IsSliced D d Y u)
    (hB : IsBordant D d Y η w fun _ ↦ emptyMember D) (hτ : τ ∈ Y) (hη : η ∈ Y)
    (hη₁ : ‖η‖ = 1) (hτη : ⟪τ, η⟫_ℝ = 0) {r a : ℝ} (hr : 0 < r) (m : C(P, ℝ))
    (hm : ∀ s, m s ∈ Icc 0 1) {O : Set P} (hO : IsOpen O) (hmO : tsupport m ⊆ O)
    (huw : ∀ s ∈ O, ∀ e, |⟪τ, e⟫_ℝ - a| < r → u s e = w s e) :
    ∃ u' : P → Member D, IsSliced D d Y u' ∧ (∀ s, m s = 0 → u' s = u s) ∧
      (∀ s e, r ≤ |⟪τ, e⟫_ℝ - a| → u' s e = u s e) ∧
        ∀ s, m s = 1 → ∀ e ∈ carrier (u' s), ⟪τ, e⟫_ℝ = a → 1 < |⟪η, e⟫_ℝ| := by
  classical
  let χ : ℝ → ℝ := fun t ↦ 1 - stepAround a (r / 4) (r / 2) t
  have hχI : ∀ t, χ t ∈ Icc 0 1 := fun t ↦
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχout : ∀ t, r / 2 ≤ |t - a| → χ t = 0 := fun t ht ↦
    sub_eq_zero.2 (stepAround_eq_one (by linarith) (by linarith) ht).symm
  have hχa : χ a = 1 := by
    have : stepAround a (r / 4) (r / 2) a = 0 :=
      stepAround_eq_zero (by linarith) (by simp; linarith)
    simp [χ, this]
  obtain ⟨v, hv, hv₀, hv₁⟩ := hB.exists_isSliced_push hτ hη hη₁ hτη m hm
    (contDiff_const.sub (contDiff_stepAround a _ _)) hχI
  let u' : P → Member D := fun s e ↦ if s ∈ O ∧ |⟪τ, e⟫_ℝ - a| < r then v s e else u s e
  have hout : ∀ s e, (∀ᶠ x in 𝓝 e, m s * χ ⟪τ, x⟫_ℝ = 0) → u' s e = u s e := fun s e h ↦ by
    by_cases hse : s ∈ O ∧ |⟪τ, e⟫_ℝ - a| < r
    · rw [show u' s e = v s e from if_pos hse, hv₀ s e h, huw s hse.1 e hse.2]
    · exact if_neg hse
  have hc : Continuous fun q : E × P ↦ |⟪τ, q.1⟫_ℝ - a| :=
    ((continuous_const.inner continuous_fst).sub continuous_const).abs
  have hfam : IsFamily D d univ u' := by
    refine IsFamily.of_local (fun _ ↦ subset_univ _) fun e _ s ↦ ?_
    by_cases hse : s ∈ O ∧ |⟪τ, e⟫_ℝ - a| < r
    · exact ⟨{q | q.2 ∈ O} ∩ {q | |⟪τ, q.1⟫_ℝ - a| < r}, v, univ,
        (hO.preimage continuous_snd).inter (isOpen_lt hc continuous_const), hse, hv.isFamily,
        trivial, fun q hq ↦ if_pos hq⟩
    · refine ⟨{q | q.2 ∉ tsupport m} ∪ {q | r / 2 < |⟪τ, q.1⟫_ℝ - a|}, u, univ,
        ((isClosed_tsupport m).isOpen_compl.preimage continuous_snd).union
          (isOpen_lt continuous_const hc), ?_, hu.isFamily, trivial, fun q hq ↦ hout _ _ ?_⟩
      · by_cases hs : s ∈ tsupport m
        · refine Or.inr ?_
          have := not_and.1 hse (hmO hs)
          show r / 2 < |⟪τ, e⟫_ℝ - a|
          linarith
        · exact Or.inl hs
      · rcases hq with h | h
        · exact Eventually.of_forall fun x ↦ by rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
        · have hc' : Continuous fun x : E ↦ |⟪τ, x⟫_ℝ - a| :=
            ((continuous_const.inner continuous_id).sub continuous_const).abs
          filter_upwards [(isOpen_lt continuous_const hc').mem_nhds h] with x hx
          rw [hχout _ hx.le, mul_zero]
  refine ⟨u', ⟨hfam, fun s₀ R ↦ ?_⟩, fun s hs ↦ funext fun e ↦
    hout s e (Eventually.of_forall fun x ↦ by rw [hs, zero_mul]),
    fun s e he ↦ if_neg fun h ↦ not_lt.2 he h.2, fun s hs e he hea ↦ ?_⟩
  · obtain ⟨C₁, h₁⟩ := hv.bounded s₀ R
    obtain ⟨C₂, h₂⟩ := hu.bounded s₀ R
    refine ⟨max C₁ C₂, ?_⟩
    filter_upwards [h₁, h₂] with s hs₁ hs₂ e he hR
    by_cases hse : s ∈ O ∧ |⟪τ, e⟫_ℝ - a| < r
    · have : (v s e).isSome = true := by rwa [← show u' s e = v s e from if_pos hse]
      exact (hs₁ e this hR).trans (le_max_left _ _)
    · have : (u s e).isSome = true := by rwa [← show u' s e = u s e from if_neg hse]
      exact (hs₂ e this hR).trans (le_max_right _ _)
  · have hse : s ∈ O ∧ |⟪τ, e⟫_ℝ - a| < r :=
      ⟨hmO (subset_tsupport _ (by simp [hs])), by simpa [hea] using hr⟩
    refine hv₁ s e ?_ (show m s * χ ⟪τ, e⟫_ℝ = 1 by rw [hs, hea, hχa, one_mul])
    show (v s e).isSome = true
    rw [← show u' s e = v s e from if_pos hse]
    exact he

end CobordismProgram.Emptying
