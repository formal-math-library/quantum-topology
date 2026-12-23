/-
Two trajectories near a trajectory with the same start, with the same phases, are equal.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceDynamics
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalUniqueness

/-!
# Uniqueness of trajectories near a trajectory

Let the adjoint linearised equation with gauge fixing along a trajectory `Z` have solutions of
bounded integral up to finitely many test paths orthogonal to the orbits along `Z`.  Two
trajectories with the same start that are near `Z` and have the same pairings with the test paths
are equal.  The radius depends only on the bounds, not on the trajectories.

* `FarTopology.InstantonClosed.exists_radius_eq_of_phases_near`: uniqueness of two trajectories;
  `FarTopology.InstantonClosed.exists_radius_eq_of_phases`: the case of `Z` and a second one.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β γ γ' : Form M} {Z B B' : ℝ → Form M}

/-- The part of second order is continuous in the time. -/
theorem continuous_secondOrder (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B)
    (hB' : IsFlowLine P π α γ' B') (hα : IsConnection α) (hβ : IsConnection β)
    (hγ : IsConnection γ) (hγ' : IsConnection γ') :
    Continuous fun t => vectorFieldForm P π (hB'.1 t) - vectorFieldForm P π (hB.1 t) -
      formHessian P π (hZ.1 t) (diffField e (hB.1 t) (hB'.1 t)) := by
  have hv : ∀ {A : ℝ → Form M} {γ₁ : Form M} (hA : IsFlowLine P π α γ₁ A), IsConnection γ₁ →
      Continuous fun t => vectorFieldForm P π (hA.1 t) := fun {A γ₁} hA hγ₁ => by
    have hu := isBddPairPath_sub_of_isFlowLine hA hα hγ₁ hα
    refine continuous_induced_rng.2 ((continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_fields hu.timeDeriv t).continuousAt).congr fun t => toPair_injective ?_)
    rw [IsBddPairPath.toPair_fieldPath, Function.comp_apply, vectorFieldForm, toPair_toFormFields]
    refine Prod.ext (funext fun x => by simp [timeDeriv]) (funext fun a => funext fun x => ?_)
    simp [timeDeriv, deriv_sub_const, hA.2.2.1]
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_flowLine hZ hα hβ
  set huB := isBddPairPath_sub_of_isFlowLine hB hα hγ hα
  set huB' := isBddPairPath_sub_of_isFlowLine hB' hα hγ' hα
  have hb : ∀ t, (diffField e (hB.1 t) (hB'.1 t) : PairFields e) =
      huB'.fieldPath t - huB.fieldPath t := fun t => toPair_injective <| by
    rw [map_sub, IsBddPairPath.toPair_fieldPath, IsBddPairPath.toPair_fieldPath, toPair_diffField]
    simp
  refine ((hv hB' hγ').sub (hv hB hγ)).sub ?_
  refine ((formProj (e := e)).mkContinuous 1
    (fun v => (norm_formProj_le v).trans_eq (one_mul _).symm)).continuous.comp
      ((continuous_hessianEnd_fieldPath P π huB' hZ.1 hL hlip).sub
        (continuous_hessianEnd_fieldPath P π huB hZ.1 hL hlip)) |>.congr fun t => ?_
  show formProj (_ - _) =
    formProj (hessianEnd P π (hZ.1 t) (diffField e (hB.1 t) (hB'.1 t) : PairFields e))
  rw [hb, map_sub (hessianEnd P π (hZ.1 t))]

omit [T2Space M] in
/-- Along a trajectory the gauge action is Lipschitz relative to itself. -/
theorem exists_lipschitz_gaugeEnd (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) :
    ∃ L', 0 ≤ L' ∧ ∀ t₀ t (ψ : functionFields e),
      ‖gaugeEnd (hZ.1 t) ψ - gaugeEnd (hZ.1 t₀) ψ‖ ≤
        L' * |t - t₀| * ‖gaugeEnd (hZ.1 t) ψ‖ := by
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_flowLine hZ hα hβ
  refine ⟨2 * ‖hessianBracket‖ * L / κ, by positivity, fun t₀ t ψ => ?_⟩
  have he : ‖gaugeEnd (hZ.1 t) ψ - gaugeEnd (hZ.1 t₀) ψ‖ =
      ‖bracketMap (diffField e (hZ.1 t₀) (hZ.1 t)).1 ψ.1‖ := by
    rw [Submodule.coe_norm, Submodule.coe_sub, gaugeEnd_diffField (hZ.1 t₀) (hZ.1 t),
      add_sub_cancel_left]
  rw [he]
  refine (norm_bracketMap_le (by positivity) (norm_toFormFields_apply_le _ (by positivity)
    (fun a x => hlip t₀ t a x)) _).trans ?_
  rw [← Submodule.coe_norm, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκ]
  calc ‖hessianBracket‖ * (2 * (L * |t - t₀|)) * ‖ψ‖ * κ
      = 2 * ‖hessianBracket‖ * L * |t - t₀| * (κ * ‖ψ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hκd t ψ) (by positivity)

variable {κ c ε : ℝ} {ι : Type} [Fintype ι]

/-- **The bound at one time**: the difference of two trajectories is bounded by the constraint
and a small multiple of its supremum. -/
theorem norm_diffField_le (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B)
    (hB' : IsFlowLine P π α γ' B') (hα : IsConnection α) (hβ : IsConnection β)
    (hγ : IsConnection γ) (hγ' : IsConnection γ') (hκ : 0 < κ) (hc : 0 ≤ c)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖)
    (h : ι → ℝ → formFields e) (hh : ∀ i, Continuous (h i))
    (horth : ∀ i t ψ, ⟪h i t, gaugeEnd (hZ.1 t) ψ⟫ = 0)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
          ((∑ i, m i • h i t - ρ t • f : formFields e) : PairFields e)) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖)
    (hε : 0 ≤ ε)
    (hN : ∀ t, ‖vectorFieldForm P π (hB'.1 t) - vectorFieldForm P π (hB.1 t) -
      formHessian P π (hZ.1 t) (diffField e (hB.1 t) (hB'.1 t))‖ ≤
        ε * ‖diffField e (hB.1 t) (hB'.1 t)‖)
    {S Yb : ℝ} (hS : ∀ t, ‖diffField e (hB.1 t) (hB'.1 t)‖ ≤ S) {y : ℝ → ℝ}
    (hgauss : ∀ t ψ, |⟪diffField e (hB.1 t) (hB'.1 t), gaugeEnd (hZ.1 t) ψ⟫| ≤
      y t * ‖gaugeEnd (hZ.1 t) ψ‖)
    (hy : ∀ t, y t ∈ Icc 0 Yb)
    (hphase : ∀ i, ∀ᶠ R in atTop,
      ∫ t in -R..R, ⟪diffField e (hB.1 t) (hB'.1 t), h i t⟫ = 0) (t : ℝ) :
    ‖diffField e (hB.1 t) (hB'.1 t)‖ ≤ 3 * y t + c * 3 * ε * S := by
  obtain ⟨L', hL', hlip⟩ := exists_lipschitz_gaugeEnd hZ hα hβ hκ hκd
  refine norm_le_of_adjoint (X := formFields e) (Y := functionFields e)
    (G := fun t => gaugeEnd (hZ.1 t))
    (d := fun t => gaugeEnd (hZ.1 t)) (H := fun t => formHessian P π (hZ.1 t)) (a := 1)
    (b := fun t => diffField e (hB.1 t) (hB'.1 t))
    (N := fun t => vectorFieldForm P π (hB'.1 t) - vectorFieldForm P π (hB.1 t) -
      formHessian P π (hZ.1 t) (diffField e (hB.1 t) (hB'.1 t)))
    one_pos hκ hκd (fun t ψ => by rw [one_mul, real_inner_self_eq_norm_sq])
    (fun t ψ => hasDerivAt_gaugeEnd_flowLine hZ hα hβ ψ t)
    (fun t₀ => ⟨L', hL', fun t _ => hlip t₀ t⟩)
    (fun t x η hη => exists_nearly_orthogonal _ x hη) hh horth ?_
    (fun t => (hasDerivAt_diffField hB hB' hα hγ hγ' t).congr_deriv (by simp))
    (continuous_secondOrder hZ hB hB' hα hβ hγ hγ') hN hε hS hgauss hy hphase hc (by norm_num) t
  intro ρ f l r' hlr hρ hρs
  obtain ⟨v, hv, m, hv0, hv0', heq, hint⟩ := hadj ρ f l r' hlr hρ hρs
  obtain ⟨hp, hu, hdp, hrow, hrow'⟩ := adjoint_rows hZ hv heq
  have hp' : ∀ {w : PairPath M} (hw : IsBddPairPath e w) (t : ℝ),
      HasDerivAt (fun s => funProj (hw.fieldPath s)) (funProj (hw.timeDeriv.fieldPath t)) t :=
    fun hw t => ((funProj (e := e)).mkContinuous 2 norm_funProj_le).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_fields hw t)
  refine ⟨_, _, fun t => funProj (hv.timeDeriv.timeDeriv.fieldPath t), _, _, m, hp,
    hp' hv.timeDeriv, hu, continuous_iff_continuousAt.2 fun t =>
      (hp' hv.timeDeriv.timeDeriv t).continuousAt, hdp, hdp, hrow, fun t x => ?_,
    squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_funProj_le _)
      (by simpa using hv0.const_mul 2),
    squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_funProj_le _)
      (by simpa using hv0'.const_mul 2),
    squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_formProj_le _) hv0, hint⟩
  have h' : formProj (hv.timeDeriv.fieldPath t) + gaugeEnd (hZ.1 t) (funProj (hv.fieldPath t)) +
      ρ t • f - ∑ i, m i • h i t =
      -formHessian P π (hZ.1 t) (formProj (hv.fieldPath t)) := by
    rw [eq_sub_of_add_eq (hrow' t)]
    abel
  rw [h', inner_neg_left, inner_formHessian, neg_add_cancel]

/-- The constraint of two trajectories, moved to a third one near the first of them. -/
theorem abs_inner_gaugeEnd_base_le (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B)
    (hB' : IsFlowLine P π α γ' B') (hα : IsConnection α) (hγ : IsConnection γ)
    (hγ' : IsConnection γ') (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) {ν Y : ℝ → ℝ}
    (hV : ∀ t a x, ‖vectorField P π (B t) a x‖ ≤ ν t ∧ ‖vectorField P π (B' t) a x‖ ≤ ν t)
    (hν : ∀ t, 0 ≤ ν t) (hYd : ∀ t, HasDerivAt Y (ν t * ‖diffField e (hB.1 t) (hB'.1 t)‖) t)
    {Y₀ : ℝ} (hY : Tendsto Y atBot (𝓝 Y₀)) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ t a x, ‖B t a x - Z t a x‖ ≤ r) (t : ℝ) (hY0 : 0 ≤ Y t - Y₀) (ψ : functionFields e) :
    |⟪diffField e (hB.1 t) (hB'.1 t), gaugeEnd (hZ.1 t) ψ⟫| ≤
      (4 * ‖hessianBracket‖ / κ * (Y t - Y₀) +
          2 * ‖hessianBracket‖ / κ * r * ‖diffField e (hB.1 t) (hB'.1 t)‖) *
        ‖gaugeEnd (hZ.1 t) ψ‖ := by
  have h1 := abs_inner_gaugeEnd_le hB hB' hα hγ hγ' hV hν hYd hY ψ t
  set u := diffField e (hB.1 t) (hB'.1 t)
  have h2 : |⟪(u : PairFields e), bracketMap (diffField e (hZ.1 t) (hB.1 t)).1 ψ.1⟫| ≤
      ‖(u : PairFields e)‖ * (‖hessianBracket‖ * (2 * r) * ‖ψ.1‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_bracketMap_le (mul_nonneg zero_le_two hr) (norm_toFormFields_apply_le _ hr
        (hd t)) ψ.1) (norm_nonneg _))
  rw [← Submodule.coe_norm, ← Submodule.coe_norm] at h2
  have e2 : ⟪u, gaugeEnd (hB.1 t) ψ⟫ = ⟪u, gaugeEnd (hZ.1 t) ψ⟫ +
      ⟪(u : PairFields e), bracketMap (diffField e (hZ.1 t) (hB.1 t)).1 ψ.1⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_inner, gaugeEnd_diffField (hZ.1 t) (hB.1 t),
      inner_add_right]
  have h3 : ∀ {v : ℝ}, 0 ≤ v → v * ‖ψ‖ ≤ v / κ * ‖gaugeEnd (hZ.1 t) ψ‖ := fun {v} hv => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_assoc, mul_comm ‖ψ‖]
    exact mul_le_mul_of_nonneg_left (hκd t ψ) hv
  have h4 := mul_le_mul_of_nonneg_right
    (h3 (mul_nonneg zero_le_four (norm_nonneg hessianBracket))) hY0
  have h5 := mul_le_mul_of_nonneg_left (h3 (mul_nonneg zero_le_two (norm_nonneg hessianBracket)))
    (mul_nonneg hr (norm_nonneg u))
  rw [e2, abs_le] at h1
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable (P π) in
/-- The part of second order of two trajectories at a third connection near both. -/
theorem exists_norm_secondOrder_le : ∃ E : ℝ, 0 ≤ E ∧ ∀ {A A' A₀ : Form M}
    (hA₀ : IsConnection A₀) (hA : IsConnection A) (hA' : IsConnection A') (r : ℝ), 0 < r →
    (∀ a x, ‖A a x - A₀ a x‖ ≤ r ∧ ‖A' a x - A₀ a x‖ ≤ r) →
      ‖vectorFieldForm P π hA' - vectorFieldForm P π hA -
        formHessian P π hA₀ (diffField e hA hA')‖ ≤ E * r * ‖diffField e hA hA'‖ := by
  obtain ⟨E, hE0, hE⟩ := exists_norm_velocity_sub_formHessian_le P π
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  refine ⟨2 * E + C, by positivity, fun {A A' A₀} hA₀ hA hA' r hr hd => ?_⟩
  set u := diffField e hA hA'
  have hd' : ∀ a x, ‖A' a x - A a x‖ ≤ 2 * r := fun a x => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A₀ a x) _).trans ?_
    rw [norm_sub_rev (A₀ a x)]
    linarith [(hd a x).1, (hd a x).2]
  have e1 : ∀ x y z : formFields e, x - z = (x - y) + (y - z) := fun _ _ _ => by abel
  rw [e1 _ (formHessian P π hA u), show (2 * E + C) * r * ‖u‖ =
    E * (2 * r) * ‖u‖ + C * r * ‖u‖ by ring]
  refine (norm_add_le _ _).trans (add_le_add (hE hA hA' (2 * r) (by positivity) hd') ?_)
  show ‖formProj (hessianEnd P π hA (u : PairFields e)) -
    formProj (hessianEnd P π hA₀ (u : PairFields e))‖ ≤ _
  rw [← map_sub]
  exact (norm_formProj_le _).trans (hC hA₀ hA r hr (fun a x => (hd a x).1) _)

variable (P π)

/-- **Uniqueness of two trajectories near a trajectory.**  There is a radius, depending only on
the bounds, such that two trajectories within it of a third one with the same start, with the same
pairings with its test paths, are equal: the bounds are the lowest value `κ` of the gauge action
along the third, the constant `c` of the adjoint solutions, and the integral `K` of a bound of
the velocities. -/
theorem exists_radius_eq_of_phases_near {κ c K : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) : ∃ r > 0,
    ∀ {α β γ γ' : Form M} {Z B B' : ℝ → Form M}, IsConnection α → IsConnection β →
    IsConnection γ → IsConnection γ' →
    ∀ (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B) (hB' : IsFlowLine P π α γ' B'),
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) →
    ∀ {ι : Type} [Fintype ι] (h : ι → ℝ → formFields e), (∀ i, Continuous (h i)) →
    (∀ i t ψ, ⟪h i t, gaugeEnd (hZ.1 t) ψ⟫ = 0) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
          ((∑ i, m i • h i t - ρ t • f : formFields e) : PairFields e)) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) →
    (∀ t a x, ‖vectorField P π (B t) a x‖ ≤ ν t ∧ ‖vectorField P π (B' t) a x‖ ≤ ν t) →
    (∀ t a x, ‖B t a x - Z t a x‖ ≤ r ∧ ‖B' t a x - Z t a x‖ ≤ r) →
    (∀ i, ∀ᶠ R in atTop, ∫ t in -R..R, ⟪diffField e (hB.1 t) (hB'.1 t), h i t⟫ = 0) →
    B' = B := by
  obtain ⟨E, hE0, hE⟩ := exists_norm_secondOrder_le P π
  set k := 4 * ‖hessianBracket‖ / κ with hk
  set j := 2 * ‖hessianBracket‖ / κ with hj
  have hk0 : 0 ≤ k := by positivity
  have hj0 : 0 ≤ j := by positivity
  set q := 6 * j + c * 6 * E * Real.exp (6 * (k * K)) with hq
  have hq0 : 0 ≤ q := by positivity
  set r := 1 / (q + 1) with hr
  have hr0 : 0 < r := by positivity
  have hqr : q * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by linarith)]
    linarith
  refine ⟨r, hr0, fun {α β γ γ' Z B B'} hα hβ hγ hγ' hZ hB hB' hκd {ι} _ h hh horth hadj ν n hν
    hν0 hn hnK hV hsup hphase => ?_⟩
  set b : ℝ → formFields e := fun t => diffField e (hB.1 t) (hB'.1 t)
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_diffField hB hB' hα hγ hγ' t).continuousAt
  have hd : ∀ t a x, ‖B' t a x - B t a x‖ ≤ 2 * r := fun t a x => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z t a x) _).trans ?_
    rw [norm_sub_rev (Z t a x)]
    linarith [(hsup t a x).1, (hsup t a x).2]
  have hN : ∀ t, ‖vectorFieldForm P π (hB'.1 t) - vectorFieldForm P π (hB.1 t) -
      formHessian P π (hZ.1 t) (b t)‖ ≤ E * r * ‖b t‖ := fun t =>
    hE (hZ.1 t) (hB.1 t) (hB'.1 t) r hr0 (hsup t)
  have h6 : 6 * j * r ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hr0.le) hqr.le
  set S₀ := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * (2 * r)
  have hbS : ∀ t, ‖b t‖ ≤ S₀ := fun t => by
    rw [Submodule.coe_norm]
    refine norm_fields_le _ (by positivity) fun x => ?_
    rw [toPair_diffField]
    exact ⟨by simpa using hr0.le, fun a => hd t a x⟩
  have hS₀ : 0 ≤ S₀ := (norm_nonneg _).trans (hbS 0)
  -- the primitive of the rate times the difference
  set μ : ℝ → ℝ := fun t => ν t * ‖b t‖
  have hμc : Continuous μ := hν.mul hbc.norm
  set Y : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, μ s
  have hYd : ∀ t, HasDerivAt Y (μ t) t := fun t => (hμc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hYmono : Monotone Y := monotone_of_deriv_nonneg (fun t => (hYd t).differentiableAt)
    fun t => by rw [(hYd t).deriv]; exact mul_nonneg (hν0 t) (norm_nonneg _)
  have hYn : Monotone fun t => S₀ * n t - Y t :=
    monotone_of_deriv_nonneg (fun t => (((hn t).const_mul S₀).sub (hYd t)).differentiableAt)
      fun t => by
        rw [(((hn t).const_mul S₀).fun_sub (hYd t)).deriv, sub_nonneg, mul_comm S₀]
        exact mul_le_mul_of_nonneg_left (hbS t) (hν0 t)
  have hYdiff : ∀ s t, s ≤ t → Y t - Y s ≤ S₀ * K := fun s t hst => by
    have h1 := hYn hst
    have h2 := mul_le_mul_of_nonneg_left (hnK t).2 hS₀
    have h3 := mul_nonneg hS₀ (hnK s).1
    simp only at h1
    linarith
  have hK0 : 0 ≤ K := (hnK 0).1.trans (hnK 0).2
  have hYb : BddBelow (range Y) := ⟨Y 0 - S₀ * K, forall_mem_range.2 fun t => by
    rcases le_total t 0 with ht | ht
    · linarith [hYdiff t 0 ht]
    · linarith [hYmono ht, mul_nonneg hS₀ hK0]⟩
  set y : ℝ → ℝ := fun t => k * (Y t - ⨅ s, Y s)
  have hy : ∀ t, y t ∈ Icc 0 (k * (S₀ * K)) := fun t => by
    refine ⟨mul_nonneg hk0 (sub_nonneg.2 (ciInf_le hYb t)), mul_le_mul_of_nonneg_left ?_ hk0⟩
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_ciInf fun s => ?_
    rcases le_total s t with hst | hst
    · linarith [hYdiff s t hst]
    · linarith [hYmono hst, mul_nonneg hS₀ hK0]
  -- the constraint at the second trajectory, moved to the first
  have hgauss : ∀ t ψ, |⟪b t, gaugeEnd (hZ.1 t) ψ⟫| ≤
      (y t + j * r * ‖b t‖) * ‖gaugeEnd (hZ.1 t) ψ‖ :=
    fun t => abs_inner_gaugeEnd_base_le hZ hB hB' hα hγ hγ' hκ hκd hV hν0 hYd
      (tendsto_atBot_ciInf hYmono hYb) hr0.le (fun t a x => (hsup t a x).1) t
      (sub_nonneg.2 (ciInf_le hYb t))
  have hbound : ∀ S, (∀ t, ‖b t‖ ≤ S) → ∀ t, ‖b t‖ ≤ 6 * y t + c * 6 * (E * r) * S :=
    fun S hS t => by
      have h := norm_diffField_le hZ hB hB' hα hβ hγ hγ' hκ hc hκd h hh horth hadj
        (ε := E * r) (by positivity) hN hS (y := fun t => y t + j * r * ‖b t‖)
        (Yb := k * (S₀ * K) + j * r * S₀) hgauss
        (fun t => ⟨add_nonneg (hy t).1 (by positivity),
          add_le_add (hy t).2 (mul_le_mul_of_nonneg_left (hbS t) (by positivity))⟩) hphase t
      linarith [mul_le_mul_of_nonneg_right h6 (norm_nonneg (b t))]
  have hzero : ∀ t, b t = 0 := fun t =>
    eq_zero_of_bound (y := y) (y' := fun t => k * μ t) (μ := fun t => k * ν t)
      (m := fun t => k * n t) (K := k * K) (by norm_num : (0 : ℝ) < 6) (by positivity)
      ⟨S₀, hbS⟩ hbound
      (fun t => ((hYd t).sub_const _).const_mul k) (fun t => by simp [μ, mul_assoc])
      (fun t => mul_nonneg hk0 (hν0 t)) (fun t => (hn t).const_mul k)
      (fun t => ⟨mul_nonneg hk0 (hnK t).1, mul_le_mul_of_nonneg_left (hnK t).2 hk0⟩)
      (by simpa using ((tendsto_atBot_ciInf hYmono hYb).sub_const (⨅ s, Y s)).const_mul k)
      (lt_of_le_of_lt ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) hj0)) hr0.le)) hqr) t
  funext t
  have h := congrArg (fun x : formFields e => (toPair (x : PairFields e)).2) (hzero t)
  simp only [b, toPair_diffField, ZeroMemClass.coe_zero, map_zero, Prod.snd_zero] at h
  exact sub_eq_zero.1 h

/-- **Uniqueness near a trajectory.**  There is a radius, depending only on the bounds, such that
a trajectory within it of another one with the same start, orthogonal to the test paths, is that
one: the bounds are the lowest value `κ` of the gauge action along the first, the constant `c` of
the adjoint solutions, and the integral `K` of a bound of both velocities. -/
theorem exists_radius_eq_of_phases {κ c K : ℝ} (hκ : 0 < κ) (hc : 0 ≤ c) : ∃ r > 0,
    ∀ {α β γ : Form M} {Z B : ℝ → Form M}, IsConnection α → IsConnection β → IsConnection γ →
    ∀ (hZ : IsFlowLine P π α β Z) (hB : IsFlowLine P π α γ B),
    (∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖) →
    ∀ {ι : Type} [Fintype ι] (h : ι → ℝ → formFields e), (∀ i, Continuous (h i)) →
    (∀ i t ψ, ⟪h i t, gaugeEnd (hZ.1 t) ψ⟫ = 0) →
    (∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ι → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
          ((∑ i, m i • h i t - ρ t • f : formFields e) : PairFields e)) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖) →
    ∀ (ν n : ℝ → ℝ), Continuous ν → (∀ t, 0 ≤ ν t) → (∀ t, HasDerivAt n (ν t) t) →
    (∀ t, n t ∈ Icc 0 K) →
    (∀ t a x, ‖vectorField P π (Z t) a x‖ ≤ ν t ∧ ‖vectorField P π (B t) a x‖ ≤ ν t) →
    (∀ t a x, ‖B t a x - Z t a x‖ ≤ r) →
    (∀ i, ∀ᶠ R in atTop, ∫ t in -R..R, ⟪diffField e (hZ.1 t) (hB.1 t), h i t⟫ = 0) →
    B = Z := by
  obtain ⟨r, hr, huniq⟩ := exists_radius_eq_of_phases_near P π (K := K) hκ hc
  exact ⟨r, hr, fun hα hβ hγ hZ hB hκd _ _ h hh horth hadj ν n hν hν0 hn hnK hV hsup hphase =>
    huniq hα hβ hβ hγ hZ hZ hB hκd h hh horth hadj ν n hν hν0 hn hnK hV
      (fun t a x => ⟨by simpa using hr.le, hsup t a x⟩) hphase⟩

end FarTopology.InstantonClosed

end
