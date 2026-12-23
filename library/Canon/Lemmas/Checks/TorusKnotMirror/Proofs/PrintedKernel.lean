/-
The theorem of Fang and Zong with the recursion kernel as printed.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirror
import Canon.Lemmas.AlgebraicGeometry.Moduli.GenusZero.Integrals
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.MarkedGraphs
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.Homfly.FangZong.GluedSum
import Canon.Lemmas.FurtherNotions.RecursionTorusKnot
import Canon.Lemmas.StatementNotions.TorusKnotMirror.SignChange

/-!
# The printed recursion kernel and the sign of the open potentials

With `X = e^(-x)` and `Y = e^(-y)` the recursion of the mirror curve has the kernel that Fang and
Zong print.  The open potentials of the brane of a torus knot are then `(-1)^(g-1) Q^n` times the
divisible parts of the potentials of the curve.  So the printed sign `(-1)^(g-1+n)` is right only if
the number `n` of boundaries is even.

## Main results

* `Checks.TorusKnotPrintedKernel.openInvariant_one_ne_zero`: spheres with at least three boundaries
  of winding one.
* `Checks.TorusKnotPrintedKernel.exists_hasDivisiblePart`: the sign with the printed kernel.
* `Checks.TorusKnotPrintedKernel.not_hasSum`: the sign, as we formalise it, fails in Lean for odd `n`.
-/

noncomputable section

namespace Checks.TorusKnotPrintedKernel

open Filter MeasureTheory TopologicalRecursion GromovWitten GromovWitten.TorusKnotBrane
open StatementNotions.TorusKnotMirror Homfly.TorusKnot
open scoped Topology

variable {P Q : ℕ} {γ δ : ℤ}

/-- In degree zero the spheres with at least three boundaries, all of winding one, are counted by a
number other than zero. -/
theorem openInvariant_one_ne_zero (hP : 0 < P) (hQ : 0 < Q) (n : ℕ) :
    openInvariant P Q 0 0 (fun _ : Fin (n + 3) => 1) ≠ 0 := by
  have hw : ∏ i, tangentWeights P Q 0 i ≠ 0 := by
    rw [Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (by positivity)) (Nat.cast_ne_zero.2 hP.ne'))
      (Nat.cast_ne_zero.2 hQ.ne')
  have hD : diskFactor P Q 1 ≠ 0 := by
    unfold diskFactor
    refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (by positivity)
    exact Finset.prod_ne_zero_iff.2 fun m _ => by positivity
  rw [openInvariant_nil hP hQ 0 0 fun _ => one_pos,
    FurtherTheory.TorusKnotBrane.closedGraphSum_degree_zero_disc,
    FurtherTheory.TorusKnotBrane.weightsAt_one, List.map_nil, List.map_nil, List.prod_nil, mul_one]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hD) ?_
  rw [Multiset.coe_nil, vertex_eq_ite, if_neg (by omega), if_neg (by omega)]
  refine mul_ne_zero (zpow_ne_zero _ hw) (ne_of_gt ?_)
  simp only [Nat.cast_one, div_one, inv_one, one_pow, Finset.prod_const_one, one_mul,
    hodgeIntegral_zero_prod_dual, psiNumber_genusZero, eq_ratCast, Rat.cast_id]
  have hpos : ∀ d : Multiset ℕ, 0 < ((d.card - 3).factorial : ℚ) /
      (d.map fun j => (j.factorial : ℚ)).prod := fun d =>
    div_pos (by positivity) (Multiset.prod_pos fun a ha => by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ha
      positivity)
  refine Finset.sum_pos' (fun k _ => ?_)
    ⟨fun j => if j = 0 then ⟨n, by omega⟩ else 0, Finset.mem_univ _, ?_⟩
  · rw [GenusZero.multinomial]
    split_ifs
    · exact (hpos _).le
    · exact le_rfl
  · rw [GenusZero.multinomial, if_pos]
    · exact hpos _
    · simp

/-- The value of the mirror curve for these spheres is not zero for small `q`. -/
theorem eventually_mirrorValue_ne_zero (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (n : ℕ) :
    ∀ᶠ q in 𝓝 (0 : ℂ), mirrorValue P hQ 0 (fun _ : Fin (n + 3) => 1) q ≠ 0 := by
  have hc : Continuous fun q => mirrorValue P hQ 0 (fun _ : Fin (n + 3) => 1) q := by
    unfold mirrorValue
    fun_prop
  refine hc.continuousAt.eventually_ne fun h0 => ?_
  have hA := congrArg (PowerSeries.coeff 0) (isGlued_zero hP hQ hPQ (n + 2) fun _ => 1)
  set K : List ℕ+ := List.ofFn fun _ : Fin (n + 2) => Q.toPNat hQ * 1 with hK
  set S := (evalSigma (PowerSeries.C : ℂ →+* PowerSeries ℂ) (fun j => 1 - PowerSeries.X ^ (j + 1))
    (cumulant (gPos ((P : ℂ) / Q)) (Q.toPNat hQ * 1) K)).coeff (2 * ((0 : ℕ) : ℤ) - 1 + (n + 2 : ℕ))
    with hS
  have hs := hasSum_eval_gluedPoly (f := (P : ℂ) / Q) (g := 0) (m := Q.toPNat hQ * 1) (K := K)
    (a := fun d => PowerSeries.coeff d S) (by
      rw [hK, List.length_ofFn, ← hK, ← hS]
      exact PowerSeries.ext fun d => PowerSeries.coeff_mk _ _) 0
  have h1 := hs.unique (hasSum_single 0 fun d hd => by simp [hd])
  have h2 : (gluedPoly ((P : ℂ) / Q) 0 (Q.toPNat hQ * 1) K).eval 0 = 0 := by
    simpa [mirrorValue, hK] using h0
  rw [h2, pow_zero, mul_one] at h1
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, ← h1, mul_zero, Rat.cast_eq_zero] at hA
  exact openInvariant_one_ne_zero hP hQ n hA

/-- **The sign with the printed kernel**: if `X = e^(-x)` and `Y = e^(-y)`, the open potential is
`(-1)^(g-1) Q^n` times the divisible part, for any number `n` of boundaries. -/
theorem exists_hasDivisiblePart (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (hdet : (Q : ℤ) * δ - P * γ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      let dx := fun U => -logDeriv (mirrorX P Q q) U
      let dy := fun U => -logDeriv (mirrorY γ δ q) U
      (∃ R σ ω, IsGenusZeroInvariants dx dy R σ ω) ∧ (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
        ∀ R σ ω, IsGenusZeroInvariants dx dy R σ ω → ∀ ρ, IsMirrorCoordinate P Q q ρ →
          ∀ g n : ℕ, 0 < n → 2 < 2 * g + n →
            ∃ a, HasDivisiblePart Q (fun η => potential (ω g n) fun i => ρ (η i)) a ∧
              ∀ (μ : Fin n → ℕ) (τ : ℂ), Complex.exp τ = q → ∃ f : ℕ → ℂ,
                (∀ d, HasSum (fun ℓ => ((MvPowerSeries.coeff (Finsupp.single 1 ℓ)
                  (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
                    (openPotential P Q g n))) : ℚ) : ℂ) * τ ^ ℓ) (f d)) ∧
                HasSum f ((-1) ^ ((g : ℤ) - 1) * (Q : ℂ) ^ n * a μ) := by
  obtain ⟨ε, hε, H⟩ := exists_curve_of_isGlued hP hQ hdet fun g =>
    isGlued (hasHodgeNumbers g) hP hQ hPQ
  refine ⟨ε, hε, fun q hq0 hq => ?_⟩
  intro dx dy
  obtain ⟨R, -, -, ⟨σ, hσ⟩, hρ, hrest⟩ := H q hq0 hq
  obtain ⟨ω₀, hω₀⟩ := (hrest σ hσ).1
  have key : ∀ R' σ' ω, IsGenusZeroInvariants dx dy R' σ' ω →
      IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R' σ'
        fun g n p => (-1) ^ n * ω g n p := fun R' σ' ω h =>
    isGenusZeroInvariants_neg_neg_iff.1 (FurtherNotions.Recursion.neg h)
  have hω₁ := isGenusZeroInvariants_neg_neg_iff.2 (FurtherNotions.Recursion.neg hω₀)
  rw [neg_neg (mirrorDy γ δ q)] at hω₁
  refine ⟨⟨R, σ, _, hω₁⟩, hρ, ?_⟩
  intro R' σ' ω hω ρ hρ' g n hn hs
  have hω' := key R' σ' ω hω
  obtain rfl : R' = R := Finset.ext fun a => (hω'.1.1 a).trans (hω₀.1.1 a).symm
  obtain ⟨a, ⟨c, hc, hac⟩, hμ⟩ := ((hrest σ' hω'.2.1).2 _ hω' ρ hρ').2.2 g n hn hs
  have hsq : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  refine ⟨fun μ => (-1) ^ n * a μ, ⟨fun e => (-1) ^ n * c e, ?_, fun μ => by simp only [hac]⟩,
    fun μ τ hτ => ?_⟩
  · filter_upwards [hc] with η hη
    have h := hη.mul_left ((-1 : ℂ) ^ n)
    simp only [potential, integral_const_mul] at h ⊢
    rw [mul_left_comm, ← mul_assoc ((-1 : ℂ) ^ n), hsq, one_mul] at h
    simpa only [mul_assoc] using h
  · obtain ⟨f, hf, hsum⟩ := hμ μ τ hτ
    refine ⟨f, hf, ?_⟩
    rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast] at hsum
    convert hsum using 1
    ring

/-- **The sign, as we formalise it, fails in Lean for odd `n`**: with the kernel as we read it, no value of the series in `τ₁` of the
potential of the spheres with `n` boundaries, at the windings one, is `(-1)^(g-1+n) Q^n` times the
coefficient of the divisible part. -/
theorem not_hasSum (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (hdet : (Q : ℤ) * δ - P * γ = 1) {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      let dx := fun U => -logDeriv (mirrorX P Q q) U
      let dy := fun U => -logDeriv (mirrorY γ δ q) U
      (∃ R σ ω, IsGenusZeroInvariants dx dy R σ ω) ∧ (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
        ∀ R σ ω, IsGenusZeroInvariants dx dy R σ ω → ∀ ρ, IsMirrorCoordinate P Q q ρ →
          ∀ a, HasDivisiblePart Q (fun η => potential (ω 0 n) fun i => ρ (η i)) a →
            ∀ τ : ℂ, Complex.exp τ = q → ∀ f : ℕ → ℂ,
              (∀ d, HasSum (fun ℓ => ((MvPowerSeries.coeff (Finsupp.single 1 ℓ)
                (PowerSeries.coeff d (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
                  (openPotential P Q 0 n))) : ℚ) : ℂ) * τ ^ ℓ) (f d)) →
              ¬ HasSum f ((-1) ^ ((0 : ℤ) - 1 + n) * (Q : ℂ) ^ n * a fun _ => 1) := by
  obtain ⟨ε, hε, H⟩ := exists_hasDivisiblePart hP hQ hPQ hdet
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨ε', hε', H'⟩ := Metric.eventually_nhds_iff.1
    (eventually_mirrorValue_ne_zero hP hQ hPQ m)
  refine ⟨min ε ε', lt_min hε hε', fun q hq0 hq => ?_⟩
  obtain ⟨h1, h2, h⟩ := H q hq0 (hq.trans_le (min_le_left _ _))
  refine ⟨h1, h2, fun R σ ω hω ρ hρ a ha τ hτ f hf hS => ?_⟩
  obtain ⟨a', ha', hμ⟩ := h R σ ω hω ρ hρ 0 (m + 3) (by omega) (by omega)
  obtain ⟨f', hf', hS'⟩ := hμ (fun _ => 1) τ hτ
  obtain rfl : f' = f := funext fun d => (hf' d).unique (hf d)
  have haa : a (fun _ => 1) = a' fun _ => 1 := by
    obtain ⟨c, hc, hac⟩ := ha
    obtain ⟨c', hc', hac'⟩ := ha'
    have hcc := coeff_eq_zero_of_hasSum (c := fun e => c e - c' e) (by
      filter_upwards [hc, hc'] with η h h'
      simpa [sub_mul] using h.sub h')
    rw [hac, hac']
    exact sub_eq_zero.1 (congrFun hcc fun _ => Q * 1)
  have hS0 : HasSum f' 0 := by
    have e := hS.unique hS'
    rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, hn.neg_one_pow, haa] at e
    rwa [← self_eq_neg.1 (e.symm.trans (by push_cast; ring))]
  obtain ⟨f'', hf'', hS''⟩ := hasSum_openPotential hP (isGlued_zero hP hQ hPQ) q (h := m + 2)
    (s := 1) (a := fun μ => if h : ∀ i, 0 < μ i then
      (-1 : ℂ) ^ (((0 : ℕ) : ℤ) - 1) * mirrorValue P hQ 0 (fun i => ⟨μ i, h i⟩) q else 0)
    (fun μ ⟨i, hi⟩ => dif_neg fun h => (h i).ne' hi)
    (fun w => by rw [one_mul, dif_pos fun i => (w i).pos]; rfl) (fun _ => 1) τ hτ
  obtain rfl : f'' = f' := funext fun d => (hf'' d).unique (hf' d)
  have e := hS''.unique hS0
  rw [one_mul, dif_pos fun _ => one_pos] at e
  exact H' (by rw [dist_zero_right]; exact hq.trans_le (min_le_right _ _))
    ((mul_eq_zero.1 e).resolve_left (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))

end Checks.TorusKnotPrintedKernel

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
