/-
Proof of the formula of Kirk and Klassen for Dehn fillings.
-/
import Canon.Gauge.KirkKlassen.Proofs.InvariantBasePoint
import Canon.Gauge.KirkKlassen.Proofs.Path
import Canon.Gauge.KirkKlassen.Statements
import Canon.Lemmas.Analysis.PiecewiseCombination
import Canon.Lemmas.Gauge.DiagonalHolonomy
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Gauge.KirkKlassen.FillingTube

/-!
# The Chern–Simons invariants of Dehn fillings

The filling solid torus is a tube in the filled manifold, with meridian `m ^ p * l ^ q` and
longitude `m ^ r₀ * l ^ s₀`.  The path formula there, for the angles `p α + q β` and
`r₀ α + s₀ β`, starts at the trivial representation, of invariant zero.

## Main result

* `Gauge.chernSimonsInvariant_eq_of_dehnFilling_proved`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set

noncomputable section

namespace Gauge

open Matrix (specialUnitaryGroup)

/-- A word in two elements that `g` conjugates to diagonal matrices with the angles `a` and `b` is
conjugated to the diagonal matrix with the combined angle. -/
theorem coe_conj_zpow_mul_zpow {g X Y : specialUnitaryGroup (Fin 2) ℂ} {a b : ℝ}
    (hX : ((g * X * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * a),
        Complex.exp (-(2 * Real.pi * Complex.I * a))])
    (hY : ((g * Y * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * b),
        Complex.exp (-(2 * Real.pi * Complex.I * b))])
    (m n : ℤ) :
    ((g * (X ^ m * Y ^ n) * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * ((m * a + n * b : ℝ) : ℂ)),
        Complex.exp (-(2 * Real.pi * Complex.I * ((m * a + n * b : ℝ) : ℂ)))] := by
  have key : ∀ (Z : specialUnitaryGroup (Fin 2) ℂ) (c : ℝ) (k : ℤ),
      ((g * Z * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * c),
          Complex.exp (-(2 * Real.pi * Complex.I * c))] →
      ((g * Z ^ k * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * ((k * c : ℝ) : ℂ)),
          Complex.exp (-(2 * Real.pi * Complex.I * ((k * c : ℝ) : ℂ)))] := by
    intro Z c k h
    set z : ℂ := 2 * Real.pi * Complex.I * c with hz
    have hre : z.re = 0 := by simp [hz]
    have h1 : g * Z * g⁻¹ = diagonalHom z hre (Multiplicative.ofAdd 1) := by
      refine Subtype.ext (h.trans ?_)
      rw [coe_diagonalHom]
      simp
    rw [← conj_zpow, h1, ← map_zpow, coe_diagonalHom]
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_one, Int.cast_id, ← Complex.exp_int_mul, hz]
    congr 2 <;> push_cast <;> ring_nf
  rw [show g * (X ^ m * Y ^ n) * g⁻¹ = g * X ^ m * g⁻¹ * (g * Y ^ n * g⁻¹) by group,
    Submonoid.coe_mul, key X a m hX, key Y b n hY, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf

/-- If `g` conjugates the unit to the diagonal matrix of the angle `a`, then `a` is an integer. -/
theorem exists_int_of_coe_conj_one {g : specialUnitaryGroup (Fin 2) ℂ} {a : ℝ}
    (h : ((g * 1 * g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * a),
        Complex.exp (-(2 * Real.pi * Complex.I * a))]) : ∃ k : ℤ, a = k := by
  rw [mul_one, mul_inv_cancel] at h
  have h0 := congrFun (congrFun h 0) 0
  simp only [OneMemClass.coe_one, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero] at h0
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h0.symm
  refine ⟨k, ?_⟩
  have : (a : ℂ) = k := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [mul_comm _ (k : ℂ), ← hk]
  exact_mod_cast this

/-- **The formula of Kirk and Klassen for Dehn fillings**, proved.

Route: the filling torus is an orientation-preserving tube of its core
(`Gauge.exists_fillingTube`, by `Manifold3.SurgeryData.exists_tube` and the uniqueness of tubes
`Knot.Tube.exists_path_meridian_parallel_sphere`), so the published cut and paste is replaced by
the path formula (`Gauge.chernSimonsInvariant_sub_eq_neg_two_integral_proved`) in the filled
manifold for the angles `p α + q β` and `r α + s β`, from the trivial representation
(`Gauge.isChernSimonsInvariant_one_zero`); the change of the integral is
`IsPiecewiseContDiffOn.integral_linearCombination`, the group of the filling
`GukovManolescu.IsKnotSurgery.surjective_map_exterior_and_ker_eq_normalClosure`, and uniqueness of
the invariant `Gauge.existsUnique_isChernSimonsInvariant`. -/
theorem chernSimonsInvariant_eq_of_dehnFilling_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hT₀ : T.IsZeroFramed)
    (x₀ : T.exterior)
    (_hx₀ : (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (0, 1))
    (m l : Path x₀ x₀)
    (hm : ∀ u : unitInterval, (m u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * (u : ℝ) * Complex.I)))
    (hl : ∀ u : unitInterval, (l u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (-(2 * Real.pi * (u : ℝ)), 1))
    (p q r s : ℤ) (hpq : p * s - q * r = 1)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (hψ : GukovManolescu.IsKnotSurgery K p (-q) oM ψ)
    (j : C(T.exterior, M)) (hj : ∀ x, j x = ψ x) :
    (Function.Surjective (FundamentalGroup.map j x₀) ∧
      (FundamentalGroup.map j x₀).ker = Subgroup.normalClosure
        {FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) ^ p *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) ^ q}) ∧
    (∀ σ : FundamentalGroup M (j x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃! c, IsChernSimonsInvariant oM σ c) ∧
    ∀ (ρ : ℝ → FundamentalGroup T.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (α β : ℝ → ℝ) (g : ℝ → Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ γ, ContinuousOn (fun t => ρ t γ) (Icc 0 1)) → ρ 0 = 1 → ContinuousOn g (Icc 0 1) →
      IsPiecewiseContDiffOn α 0 1 → IsPiecewiseContDiffOn β 0 1 → α 0 = 0 → β 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((g t * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) * (g t)⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * α t),
            Complex.exp (-(2 * Real.pi * Complex.I * α t))] ∧
        ((g t * ρ t (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) * (g t)⁻¹ :
            Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * β t),
            Complex.exp (-(2 * Real.pi * Complex.I * β t))]) →
      ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) ^ p *
        ρ 1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ^ q = 1 →
      (∃ k : ℤ, p * α 1 + q * β 1 = k) ∧
      α 1 * β 1 - (p * α 1 + q * β 1) * (r * α 1 + s * β 1) =
        -(p * r * α 1 ^ 2) - 2 * q * r * α 1 * β 1 - q * s * β 1 ^ 2 ∧
      ∃ ρ' : FundamentalGroup M (j x₀) →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ρ'.comp (FundamentalGroup.map j x₀) = ρ 1 ∧
        ∀ c, IsChernSimonsInvariant oM ρ' c →
          c = (((-2 * ∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 -
            (p * α 1 + q * β 1) * (r * α 1 + s * β 1) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨hsurj, hker⟩ :=
    hψ.surjective_map_exterior_and_ker_eq_normalClosure T hT hT₀ m l hm hl j hj
  refine ⟨⟨hsurj, hker⟩, fun σ => existsUnique_isChernSimonsInvariant oM σ, ?_⟩
  intro ρ α β g hρc hρ0 _ hα hβ hα0 hβ0 hdiag hkill
  set μ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)
  set L := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)
  obtain ⟨hd1, hd2⟩ := hdiag 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p * α 1 + q * β 1 = k := by
    have h := coe_conj_zpow_mul_zpow hd1 hd2 p q
    rw [hkill] at h
    exact exists_int_of_coe_conj_one h
  have hdet : (p : ℝ) * s - q * r = 1 := by exact_mod_cast hpq
  refine ⟨⟨k, hk⟩, by linear_combination (-(α 1 * β 1)) * hdet, ?_⟩
  -- The representation of the group of the filling.
  let ρ' : FundamentalGroup M (j x₀) →* specialUnitaryGroup (Fin 2) ℂ :=
    (FundamentalGroup.map j x₀).liftOfSurjective hsurj
      ⟨ρ 1, by
        rw [hker]
        refine Subgroup.normalClosure_le_normal ?_
        rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_zpow,
          map_zpow, hkill]⟩
  have hρ' : ρ'.comp (FundamentalGroup.map j x₀) = ρ 1 :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨ρ', hρ', fun c hc => ?_⟩
  -- The path formula in the filled manifold.
  obtain ⟨K', T', x', m', l', γ, Θ, r₀, s₀, hT', hx', hm', hl', hdet₀, hΘm, hΘl, hcompat⟩ :=
    exists_fillingTube T hT hT₀ x₀ m l hm hl p q oM ψ hψ j hj
  let incl : C(T'.exterior, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨-, -, -, hform⟩ := chernSimonsInvariant_sub_eq_neg_two_integral_proved oM K' T' hT' x' hx'
    m' l' hm' hl' incl fun _ => rfl
  set α' : ℝ → ℝ := fun t => p * α t + q * β t with hα'
  set β' : ℝ → ℝ := fun t => r₀ * α t + s₀ * β t with hβ'
  let ρ₁ : FundamentalGroup M (incl x') →* specialUnitaryGroup (Fin 2) ℂ :=
    ρ'.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom
  obtain ⟨c₁, hc₁, -⟩ := existsUnique_isChernSimonsInvariant oM ρ₁
  have hcc : c₁ = c :=
    (existsUnique_isChernSimonsInvariant oM ρ').unique (hc₁.of_path γ ρ') hc
  have hmain := hform (fun t => (ρ t).comp Θ) α' β'
    (fun a => hρc (Θ a)) (hα.linearCombination hβ p q) (hα.linearCombination hβ r₀ s₀)
    (fun t ht => ⟨g t, by
      obtain ⟨h1, h2⟩ := hdiag t ht
      constructor
      · rw [MonoidHom.comp_apply, hΘm, map_mul, map_zpow, map_zpow]
        exact coe_conj_zpow_mul_zpow h1 h2 p q
      · rw [MonoidHom.comp_apply, hΘl, map_mul, map_zpow, map_zpow]
        exact coe_conj_zpow_mul_zpow h1 h2 r₀ s₀⟩)
    (by rw [hρ0]; rfl)
    (by rw [MonoidHom.comp_apply, hΘm, map_mul, map_zpow, map_zpow, hkill])
    1 ρ₁ 0 c₁ (by
      rw [hρ0]
      exact MonoidHom.ext fun a => rfl)
    (MonoidHom.ext fun a => (congrArg ρ' (hcompat a)).trans (DFunLike.congr_fun hρ' (Θ a)))
    (isChernSimonsInvariant_one_zero oM (incl x')) hc₁
  rw [sub_zero, hcc] at hmain
  rw [hmain]
  -- Compare the two expressions.
  have hdet' : (p : ℝ) * s₀ - q * r₀ = 1 := by exact_mod_cast hdet₀
  have hI : ∫ t in (0 : ℝ)..1, β' t * deriv α' t =
      (∫ t in (0 : ℝ)..1, β t * deriv α t) +
        (q * r₀ * (α 1 * β 1) + p * r₀ / 2 * α 1 ^ 2 + q * s₀ / 2 * β 1 ^ 2) := by
    rw [hα.integral_linearCombination hβ hdet', hα0, hβ0]
    ring
  set n : ℤ := (r - r₀) * s₀ - (s - s₀) * r₀ with hn
  have hr : (r : ℝ) - r₀ = n * p := by
    have : r - r₀ = n * p := by
      rw [hn]
      linear_combination (-(r - r₀)) * hdet₀ + r₀ * (hpq - hdet₀)
    exact_mod_cast this
  have hs : (s : ℝ) - s₀ = n * q := by
    have : s - s₀ = n * q := by
      rw [hn]
      linear_combination (-(s - s₀)) * hdet₀ + s₀ * (hpq - hdet₀)
    exact_mod_cast this
  have hdiff : -2 * (∫ t in (0 : ℝ)..1, β' t * deriv α' t) -
      ((-2 * ∫ t in (0 : ℝ)..1, β t * deriv α t) + α 1 * β 1 -
        (p * α 1 + q * β 1) * (r * α 1 + s * β 1)) = ((n * k ^ 2 : ℤ) : ℝ) := by
    rw [hI]
    push_cast
    linear_combination ((p : ℝ) * α 1 + q * β 1) * α 1 * hr +
      ((p : ℝ) * α 1 + q * β 1) * β 1 * hs + (α 1 * β 1) * hdet' +
      (n : ℝ) * ((p : ℝ) * α 1 + q * β 1 + k) * hk
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨n * k ^ 2, (zsmul_one _).trans hdiff.symm⟩

end Gauge
