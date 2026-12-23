/-
The symplectic form at the reducible classes of genus two.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.AbelianForm
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.FamilyCoordinates

/-!
# The symplectic form does not extend to the reducible classes

For `(g, n, d) = (2, 2, 0)` the moduli space is a projective space, with four holomorphic sections
of the prequantum line bundle as homogeneous coordinates.  In these coordinates the symplectic form
of the irreducible locus is not continuous at the reducible classes.

## Main results

* `Checks.ReducibleForm.exists_reducible`: there are reducible classes that are not central.
* `Checks.ReducibleForm.not_eventually_symplecticForm_eq`: the symplectic form is not continuous
  there.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Filter Metric Topology
open FurtherNotions.HitchinFormula
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace Checks.ReducibleForm

/-- There are reducible representations that are not central. -/
theorem exists_reducible : ∃ ρ : Tip.Rep,
    (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∉ irreducibleModuli 2 2 0 ∧
      ∀ x, ρ.1 (some x) ∉ Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  set u := Tip.flat (0, 1, 0)
  have hu1 : ‖u‖ = 1 := (Tip.norm_flat_eq_one_iff _).2 (by simp)
  have h1 : u * u * star u * star u = 1 := by
    rw [mul_assoc u u, Tip.mul_star_of_norm hu1, mul_one, Tip.mul_star_of_norm hu1]
  obtain ⟨ρ, hρ⟩ := Tip.exists_quad_eq (a := fun _ => u) (fun _ => hu1)
    ((congrArg₂ (· * ·) h1 h1).trans (one_mul 1))
  refine ⟨ρ, fun h => Tip.mk_mem_irreducibleModuli.1 h (hρ ▸ fun _ _ => rfl), fun x hx => ?_⟩
  obtain ⟨U, hU⟩ := Tip.exists_quat_eq ((Tip.norm_flat_eq_one_iff (0, 0, 1)).2 (by simp))
  have h2 := congrArg Tip.quat (Subgroup.mem_center_iff.1 hx U)
  rw [map_mul, map_mul, hU, show Tip.quat (ρ.1 (some x)) = u from congrFun hρ x] at h2
  have h3 := (Tip.commute_flat_iff _ _).1 h2
  simp at h3

/-- **The symplectic form is not continuous at the reducible classes**: let `W` be homogeneous
coordinates of the moduli space for `(2, 2, 0)` and `a` the affine coordinates `W / W_i`.  Near a
reducible class that is not central the symplectic form is not the pullback by `a` of a two-form
that is continuous at that class. -/
theorem not_eventually_symplecticForm_eq {Q : QuantumModuli 2 2 0}
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (W : ProjectiveFrame Q h hh 4) {i : Fin 4} {a : SpecialUnitaryModuli 2 2 0 → Fin 4 → ℂ}
    (ha : ∀ p, W.toFun p i ≠ 0 → a (Q.proj p) = (W.toFun p i)⁻¹ • W.toFun p)
    {ρ : Tip.Rep} (hρ : Quotient.mk'' ρ ∉ irreducibleModuli 2 2 0) {x₀ : Fin 2 × Fin 2}
    (hx₀ : ρ.1 (some x₀) ∉ Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    {p₀ : Q.Total} (hp₀ : Q.proj p₀ = Quotient.mk'' ρ) (hi : W.toFun p₀ i ≠ 0)
    {Ω : (Fin 4 → ℂ) → (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) →L[ℝ] ℝ}
    (hΩ : ContinuousAt Ω (a (Quotient.mk'' ρ))) : letI := Q.charted
    ¬ ∀ᶠ m in 𝓝 (Quotient.mk'' ρ), ∀ (hm : m ∈ irreducibleModuli 2 2 0)
      (v w : TangentSpace (𝓡 (moduliDim 2 2)) (⟨m, hm⟩ : irreducibleModuli 2 2 0)),
        Q.symplecticForm ⟨m, hm⟩ v w = Ω (a m)
          (mfderiv (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 4 → ℂ)
            (fun m : irreducibleModuli 2 2 0 => a m.1) ⟨m, hm⟩ v)
          (mfderiv (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 4 → ℂ)
            (fun m : irreducibleModuli 2 2 0 => a m.1) ⟨m, hm⟩ w) := by
  let := Q.charted
  have := Q.isManifold
  intro H
  -- the family at the class
  have hc : Tip.IsCommuting (Tip.quad ρ) :=
    not_not.1 fun h0 => hρ (Tip.mk_mem_irreducibleModuli.2 h0)
  have h0 : Tip.dotIm (Tip.quad ρ x₀) (Tip.quad ρ x₀) ≠ 0 := fun h0 => hx₀ <| by
    have h1 : Tip.quad ρ x₀ = ((Tip.quad ρ x₀).re : Quaternion ℝ) := by
      rw [Tip.dotIm] at h0
      ext <;> simp <;> nlinarith
    refine Subgroup.mem_center_iff.2 fun g => Tip.quat_injective ?_
    rw [map_mul, map_mul, show Tip.quat (ρ.1 (some x₀)) = Tip.quad ρ x₀ from rfl, h1]
    exact (Quaternion.coe_commutes _ _).symm
  obtain ⟨ε, c, s, hε, ρ', hρ', hcs, hs, hsl, hq⟩ := Tip.exists_quad_eq_shift hc h0
  obtain ⟨r, hr, G, rfl, hG, -⟩ := Tip.exists_abelianRep hcs hs hsl hq
  rw [← hρ'] at hp₀ hΩ H
  have hB0 := mem_ball_self (x := (0 : Tip.AbelianCoord)) hr
  have hGq := Tip.contDiffAt_quad_abelianRep hG hB0
  -- the affine coordinates along the family
  obtain ⟨Z, hZ, -, hWZ⟩ := exists_contDiffAt_coordinates W.continuous_toFun
    W.mem_verlindeFibre W.ne_zero hGq
  have hZi : Z 0 i ≠ 0 := fun h1 => by
    obtain ⟨b, hb⟩ := hWZ.self_of_nhds p₀ hp₀
    exact hi (by rw [hb, Pi.smul_apply, h1, smul_zero])
  let B : Tip.AbelianCoord → Fin 4 → ℂ := fun y => a (Quotient.mk'' (G y))
  have hBZ : B =ᶠ[𝓝 0] fun y => (Z y i)⁻¹ • Z y := by
    filter_upwards [hWZ, (continuousAt_pi.1 hZ.continuousAt i).eventually_ne hZi] with y hy hyi
    obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective (Quotient.mk'' (G y))
    obtain ⟨b, hb⟩ := hy p hp
    have hb0 : b ≠ 0 := fun h1 => W.ne_zero p (by rw [hb, h1, zero_smul])
    have h1 := ha p (by rw [hb]; exact mul_ne_zero hb0 hyi)
    rw [hp, hb, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hb0, one_mul] at h1
    exact h1
  have hB : ContDiffAt ℝ ∞ B 0 :=
    (((contDiffAt_pi.1 hZ i).inv hZi).smul hZ).congr_of_eventuallyEq hBZ
  have hB' : ∀ η : Fin 2 → ℝ, fderiv ℝ B 0 (0, η) = 0 := fun η => by
    refine apply_eq_zero_of_even (hB.differentiableAt (by simp)).hasFDerivAt ?_
    have h1 : ∀ η : Fin 2 → ℝ, ∀ᶠ u : ℝ in 𝓝 0, (0, u • η) ∈ ball (0 : Tip.AbelianCoord) r :=
      fun η => ContinuousAt.eventually_mem (by fun_prop) (isOpen_ball.mem_nhds (by simpa using hr))
    filter_upwards [h1 η, h1 (-η)] with u h2 h3
    rw [smul_neg] at h3
    simp only [B, Prod.smul_mk, Prod.neg_mk, smul_neg, neg_zero, smul_zero]
    rw [Tip.mk_abelianRep_neg hG h2 h3]
  let T : Tip.AbelianCoord → ℝ := fun y =>
    Ω (B y) (fderiv ℝ B y (0, ![1, 0])) (fderiv ℝ B y (0, ![0, 1]))
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt T 0 := by
      have h2 : ContinuousAt (fderiv ℝ B) 0 := (hB.fderiv_right (m := 0) (by simp)).continuousAt
      have h3 : ContinuousAt (fun y => Ω (B y)) 0 := hΩ.comp (f := B) hB.continuousAt
      exact (h3.clm_apply (h2.clm_apply continuousAt_const)).clm_apply
        (h2.clm_apply continuousAt_const)
    have h2 := h1.tendsto
    simpa only [T, hB', map_zero] using h2
  -- the symplectic form along the family
  obtain ⟨τ, hτ⟩ : ∃ τ : Quaternion ℝ →L[ℝ] ℝ, ∀ q, τ q = 2 * q.re :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun q => 2 * q.re
        map_add' := fun p q => by simp; ring
        map_smul' := fun a q => by simp; ring }, fun q => rfl⟩
  set K : ℝ := 2 * ampleMultiple 2 0 * (1 / (16 * Real.pi ^ 2))
  have hK0 : K ≠ 0 := mul_ne_zero (ampleMultiple_pos Q).ne' (by positivity)
  obtain ⟨σ, hσ, hform⟩ := exists_wordForm_abelianRep hr hG hcs hs hτ
  let V : Tip.AbelianCoord → ℝ := fun y =>
    wordForm τ (fun y => quatHom (G y)) (surfaceWord 2) y (0, ![1, 0]) (0, ![0, 1])
  have hV : Tendsto V (𝓝 0) (𝓝 σ) := by
    have h1 : V 0 = σ := (hform _ _).trans (by simp)
    rw [← h1]
    exact (contDiffAt_wordForm (contDiffAt_quatHom hGq) _ _ _).continuousAt
  have key : ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord), y.2 ≠ 0 → K * V y = T y ∨ K * V y = 0 := by
    filter_upwards [(continuousAt_mk_abelianRep hG hB0).eventually H, ball_mem_nhds 0 hr]
      with y hy hyB h0
    obtain ⟨F, hF⟩ := exists_isSmoothFamilyAt hG hyB h0
    obtain ⟨hd, h1⟩ := symplecticForm_family Q (hF.mono fun q hq => hq.2) (0, ![1, 0]) (0, ![0, 1])
    rw [wordForm_holonomyHom hτ (hF.mono fun q hq => hq.1)
      (Tip.contDiffAt_quad_abelianRep hG hyB)] at h1
    have hFB : (fun q => a (F q).toModuli.1) =ᶠ[𝓝 y] B :=
      hF.mono fun q hq => congrArg a (congrArg Quotient.mk'' hq.1)
    have h2 : (F y).toModuli.1 = Quotient.mk'' (G y) := congrArg Quotient.mk'' hF.self_of_nhds.1
    have h3 := h1.symm.trans ((h2 ▸ hy) (F y).toModuli.2 _ _)
    by_cases hda : MDifferentiableAt (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 4 → ℂ)
        (fun m : irreducibleModuli 2 2 0 => a m.1) (F y).toModuli
    · left
      have h4 : ∀ v, mfderiv (𝓡 (moduliDim 2 2)) 𝓘(ℝ, Fin 4 → ℂ)
          (fun m : irreducibleModuli 2 2 0 => a m.1) (F y).toModuli
            (mfderiv 𝓘(ℝ, Tip.AbelianCoord) (𝓡 (moduliDim 2 2)) (fun q => (F q).toModuli) y v) =
          fderiv ℝ B y v := fun v => by
        rw [← hFB.fderiv_eq, ← mfderiv_eq_fderiv]
        exact (DFunLike.congr_fun (mfderiv_comp y hda hd) v).symm
      exact h3.trans ((congrArg₂ (fun u v => Ω (a (F y).toModuli.1) u v) (h4 _) (h4 _)).trans
        (congrArg (fun m => Ω (a m) _ _) h2))
    · right
      rw [mfderiv_zero_of_not_mdifferentiableAt hda] at h3
      exact h3.trans (map_zero (Ω (a (F y).toModuli.1) 0))
  have h1 : ∀ᶠ y in 𝓝 (0 : Tip.AbelianCoord), y.2 ≠ 0 → False := by
    have h2 : Tendsto (fun y => K * V y - T y) (𝓝 0) (𝓝 (K * σ - 0)) := (hV.const_mul K).sub hT
    filter_upwards [key, h2.eventually_ne (by rw [sub_zero]; exact mul_ne_zero hK0 hσ),
      (hV.const_mul K).eventually_ne (mul_ne_zero hK0 hσ)] with y hy h3 h4 h0
    exact (hy h0).elim (fun h5 => h3 (sub_eq_zero.2 h5)) h4
  have h2 : Tendsto (fun t : ℝ => ((0, fun _ => t) : Tip.AbelianCoord)) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (f := fun t : ℝ => ((0, fun _ => t) : Tip.AbelianCoord)) (by fun_prop)
      0 0 rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  exact ht fun h3 => ht0 (congrFun h3 0)

end Checks.ReducibleForm
