/-
The terms of the equation of the flow lines near a given one.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Superposition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The equation near a path

Let the circle act on the solutions of `y' + D y + N ε y = 0`, with the generator `J`.  Near a path
`y` the paths `z = y + v` which solve `z' + D z + N ε z + ⟪J y, v⟫ J z = 0` are the flow lines, each
rotated by a certain angle which depends on the time.  The terms of order zero of this equation act
smoothly on the bounded paths `v` and the parameters `ε`.

## Main results

* `SemilinearFlow.exists_nearbyTerm`: the map and its derivative.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (mulOp mulOp_apply)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The constant path of a parameter beside a bounded path, as a linear map. -/
def besidePath : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ P × H × H) :=
  have hle (q : (ℝ →ᵇ H) × P) (t : ℝ) : ‖(q.2, q.1 t, (0 : H))‖ ≤ ‖q‖ :=
    norm_prod_le_iff.2 ⟨norm_snd_le q, norm_prod_le_iff.2
      ⟨(q.1.norm_coe_le_norm t).trans (norm_fst_le q), norm_zero.trans_le (norm_nonneg q)⟩⟩
  LinearMap.mkContinuous
    { toFun := fun q => .ofNormedAddCommGroup (fun t => (q.2, q.1 t, 0)) (by fun_prop) ‖q‖ (hle q)
      map_add' := fun q q' => by ext t <;> simp
      map_smul' := fun c q => by ext t <;> simp }
    1 fun q => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg q)).2 (hle q)

theorem besidePath_apply (q : (ℝ →ᵇ H) × P) (t : ℝ) : besidePath q t = (q.2, q.1 t, 0) := rfl

/-- The derivative of a map of two variables. -/
theorem fderiv_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → H → E} {ε : P}
    {z : H} (h : DifferentiableAt ℝ (fun p : P × H => f p.1 p.2) (ε, z)) (p : P) (u : H) :
    fderiv ℝ (fun p : P × H => f p.1 p.2) (ε, z) (p, u) =
      fderiv ℝ (fun ε => f ε z) ε p + fderiv ℝ (f ε) z u := by
  have h1 := h.hasFDerivAt.comp ε (hasFDerivAt_prodMk_left (𝕜 := ℝ) ε z)
  have h2 := h.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) ε z)
  simp only [Function.comp_def] at h1 h2
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  simp

/-- **The terms near a path**, with the directions of the circles made stable, form a smooth map of
bounded paths and parameters. -/
theorem exists_nearbyTerm (J : H →L[ℝ] H) {U : Set H} (hU : IsOpen U) {N : P → H → H}
    (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U)) {y : ℝ →ᵇ H} {K : Set H}
    (hK : IsCompact K) (hKU : K ⊆ U) (hy : ∀ t, y t ∈ K) (ε₀ : P) :
    ∃ R : (ℝ →ᵇ H) × P → (ℝ →ᵇ H), ContDiffAt ℝ ∞ R (0, ε₀) ∧ R (0, ε₀) = 0 ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ →ᵇ H), ε₀), (∀ t, y t + q.1 t ∈ U ∧ R q t =
          N q.2 (y t + q.1 t) + ⟪J (y t), q.1 t⟫ • J (y t + q.1 t) - N ε₀ (y t)) ∧
        DifferentiableAt ℝ R q ∧ ∀ v p t, fderiv ℝ R q (v, p) t =
          fderiv ℝ (fun ε => N ε (y t + q.1 t)) q.2 p + fderiv ℝ (N q.2) (y t + q.1 t) (v t) +
            ⟪J (y t), v t⟫ • J (y t + q.1 t) + ⟪J (y t), q.1 t⟫ • J (v t) := by
  -- the terms as a function of the parameter, the difference and the base point
  set V : Set (P × H × H) := {p | p.2.2 + p.2.1 ∈ U}
  set Φ : P × H × H → H := fun p =>
    N p.1 (p.2.2 + p.2.1) + ⟪J p.2.2, p.2.1⟫ • J (p.2.2 + p.2.1)
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hΦ : ContDiffOn ℝ ∞ Φ V := by
    have h1 : ContDiff ℝ ∞ fun p : P × H × H => ⟪J p.2.2, p.2.1⟫ :=
      (J.contDiff.comp (contDiff_snd.comp contDiff_snd)).inner ℝ (contDiff_fst.comp contDiff_snd)
    refine (hN.comp (f := fun p : P × H × H => (p.1, p.2.2 + p.2.1)) ?_ fun p hp =>
      ⟨mem_univ _, hp⟩).add (ContDiff.contDiffOn ?_) <;> fun_prop
  have hΦ' {p : P × H × H} (hp : p ∈ V) (r : P) (u : H) : fderiv ℝ Φ p (r, u, 0) =
      fderiv ℝ (fun ε => N ε (p.2.2 + p.2.1)) p.1 r + fderiv ℝ (N p.1) (p.2.2 + p.2.1) u +
        ⟪J p.2.2, u⟫ • J (p.2.2 + p.2.1) + ⟪J p.2.2, p.2.1⟫ • J u := by
    obtain ⟨ε, v, a⟩ := p
    have hp' : a + v ∈ U := hp
    have h1 : DifferentiableAt ℝ (fun p : P × H => N p.1 p.2) (ε, a + v) :=
      (hN.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp'⟩)).differentiableAt (by simp)
    set ℓ₁ : P × H × H →L[ℝ] H := .fst ℝ H H ∘L .snd ℝ P (H × H)
    set ℓ₂ : P × H × H →L[ℝ] H := .snd ℝ H H ∘L .snd ℝ P (H × H)
    set ℓ : P × H × H →L[ℝ] P × H := (ContinuousLinearMap.fst ℝ P (H × H)).prod (ℓ₂ + ℓ₁)
    have h2 : HasFDerivAt (fun p : P × H × H => N p.1 (p.2.2 + p.2.1))
        (fderiv ℝ (fun p : P × H => N p.1 p.2) (ε, a + v) ∘L ℓ) (ε, v, a) :=
      HasFDerivAt.comp (f := ℓ) (ε, v, a) h1.hasFDerivAt ℓ.hasFDerivAt
    have h3 := ((J ∘L ℓ₂).hasFDerivAt (x := (ε, v, a))).inner ℝ ℓ₁.hasFDerivAt
    have h4 := h3.smul ((J ∘L (ℓ₂ + ℓ₁)).hasFDerivAt (x := (ε, v, a)))
    have h5 : HasFDerivAt Φ _ (ε, v, a) := h2.add h4
    have h6 : ℓ (r, u, 0) = (r, u) := by simp [ℓ, ℓ₁, ℓ₂]
    rw [h5.fderiv, add_apply, ContinuousLinearMap.comp_apply, h6, fderiv_pair h1]
    simp [ℓ₁, ℓ₂]
    abel
  let c₁ : ℝ →ᵇ P × H × H := .ofNormedAddCommGroup (fun t => (0, 0, y t)) (by fun_prop) ‖y‖
    fun t => by simpa using y.norm_coe_le_norm t
  set L : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ P × H × H) := besidePath
  set c : (ℝ →ᵇ H) × P → (ℝ →ᵇ P × H × H) := fun q => L q + c₁
  have hc (q : (ℝ →ᵇ H) × P) (t : ℝ) : c q t = (q.2, q.1 t, y t) := by
    simp [c, c₁, L, besidePath_apply]
  have hc' : Continuous c := L.continuous.add continuous_const
  have hK' : IsCompact ({ε₀} ×ˢ {0} ×ˢ K : Set (P × H × H)) :=
    isCompact_singleton.prod (isCompact_singleton.prod hK)
  have hKV : ({ε₀} ×ˢ {0} ×ˢ K : Set (P × H × H)) ⊆ V := fun p ⟨_, hp, hp'⟩ => by
    show p.2.2 + p.2.1 ∈ U
    rw [show p.2.1 = 0 from hp, add_zero]
    exact hKU hp'
  have hcK (t : ℝ) : c (0, ε₀) t ∈ ({ε₀} ×ˢ {0} ×ˢ K : Set (P × H × H)) := by
    rw [hc]
    exact ⟨rfl, rfl, hy t⟩
  have hcs : ContDiff ℝ ∞ c := L.contDiff.add contDiff_const
  have hcd (q) : HasFDerivAt c L q := L.hasFDerivAt.add_const c₁
  have h1 : ContDiffAt ℝ ∞ (fun q => superpose Φ (c q)) (0, ε₀) :=
    ContDiffAt.comp (g := superpose Φ) (0, ε₀) (contDiffAt_superpose hV hΦ hK' hKV hcK)
      hcs.contDiffAt
  have h0 := (eventually_superpose_apply hV hΦ hK' hKV hcK).self_of_nhds
  refine ⟨fun q => superpose Φ (c q) - superpose Φ (c (0, ε₀)), h1.sub contDiffAt_const,
    sub_self _, ?_⟩
  filter_upwards [hc'.continuousAt.eventually (eventually_superpose_apply hV hΦ hK' hKV hcK),
    hc'.continuousAt.eventually (eventually_hasFDerivAt_superpose hV hΦ hK' hKV hcK)] with q h2 h3
  have h4 : HasFDerivAt (fun q => superpose Φ (c q) - superpose Φ (c (0, ε₀)))
      (mulOp (superpose (fderiv ℝ Φ) (c q)) ∘L L) q := (h3.1.comp q (hcd q)).sub_const _
  refine ⟨fun t => ⟨?_, ?_⟩, h4.differentiableAt, fun v p t => ?_⟩
  · have h5 := (h2 t).1
    rwa [hc] at h5
  · rw [BoundedContinuousFunction.sub_apply, (h2 t).2, (h0 t).2, hc, hc]
    simp [Φ]
  · rw [h4.fderiv]
    show superpose (fderiv ℝ Φ) (c q) t (p, v t, 0) = _
    rw [h3.2 t, hΦ' (h2 t).1, hc]

end SemilinearFlow
