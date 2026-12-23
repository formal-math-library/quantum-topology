/-
Tests of the labels and model solutions of knots.
-/
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Gauge.KapustinWitten.Sanity
import Canon.Gauge.PrincipalTriple.Sanity
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleWitnesses
import Canon.Lemmas.StatementNotions.NahmPole.RotationKnot
import Canon.Lemmas.StatementNotions.NahmPole.SU2Knot
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for the model knot solutions

The labels are the dominant weights of the dual group: for `SU(2)`, whose dual is `SO(3)`, the
even natural multiples of `t₀`, for `SO(3)` all natural multiples, for `SU(3)` the diagonal
`i (a, b, c)` with integers `a ≥ b ≥ c` of sum zero.  Each label has exactly one model solution,
in closed form for the first two groups; that of the label zero is the Nahm pole.  The closed form
of charge one is a model for `SO(3)` and none for `SU(2)`.
-/

noncomputable section

namespace KapustinWitten.Sanity

open Set Filter SU2Rep SU2Knot
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- The trivial label. -/
theorem isKnotLabel_zero : IsKnotLabel G t 0 := by
  refine ⟨zero_mem _, by simp, by simp, fun X _ hX _ m hm => ?_⟩
  have : ((m : ℂ) * Complex.I) • X = 0 := by simpa using hm.symm
  rcases smul_eq_zero.1 this with h | h
  · simp only [mul_eq_zero, Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero] at h
    exact h.ge
  · exact absurd h hX

/-- `Φ = ∑ tₐ dxᵃ / y`. -/
def poleHiggs (t : Fin 3 → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![(z 3)⁻¹ • t 0, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0]

theorem jet_poleHiggs (z : Coord) (hz : 0 < z 3) : jet (poleHiggs t) z = poleJet t (z 3) := by
  refine Prod.ext rfl (funext fun μ => funext fun ν => ?_)
  have hd : HasFDerivAt (fun v : Coord => (v 3)⁻¹)
      ((-(z 3 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
    (hasDerivAt_inv hz.ne').comp_hasFDerivAt z (hasFDerivAt_apply 3 z)
  have key : ∀ a, fderiv ℝ (fun v : Coord => (v 3)⁻¹ • t a) z =
      ((-(z 3 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight
        (t a) := fun a => (hd.smul_const _).fderiv
  change fderiv ℝ (fun v => poleHiggs t v ν) z (Pi.single μ 1) = _
  fin_cases ν <;> simp [poleHiggs, key] <;> fin_cases μ <;> simp [poleJet, inv_pow]

/-- **The model solution of the label zero is the Nahm pole.** -/
theorem isModelKnotSolution_pole (hp : Gauge.IsPrincipalTriple G t) :
    IsModelKnotSolution G t 0 0 (poleHiggs t) := by
  have ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
    fun a => Submodule.subset_span (hp.1 a)
  obtain ⟨h0, h1, h2⟩ := hp.2.1
  have hinv : ContDiffOn ℝ ∞ (fun z : Coord => (z 3)⁻¹) {z | 0 < z 3} :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => (ne_of_gt hz)
  have hlog : ContDiffOn ℝ ∞ (fun z : Coord => Real.log (z 3)) {z | 0 < z 3} :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.log fun z hz => (ne_of_gt hz)
  refine ⟨⟨hp, isKnotLabel_zero⟩, contDiffOn_const, contDiffOn_pi.2 fun μ => ?_,
    fun z hz => ⟨fun μ => ?_, ?_⟩,
    fun z => Real.log (z 3) • t 0, hlog.smul contDiffOn_const, fun z hz => ?_, ?_, ?_⟩
  · fin_cases μ <;> simp [poleHiggs]
    exacts [hinv.smul contDiffOn_const, hinv.smul contDiffOn_const, hinv.smul contDiffOn_const,
      contDiffOn_const]
  · refine ⟨by simp, ?_⟩
    fin_cases μ <;> simp [poleHiggs] <;> exact Submodule.smul_mem _ _ (ht _)
  · rw [jet_poleHiggs z hz, show jet (0 : Coord → Fin 4 → Matrix n n ℂ) z = 0 by
      refine Prod.ext rfl (funext fun μ => funext fun ν => ?_); simp [jet]]
    exact Prod.ext (funext₂ (equations_nahm t h0 h1 h2 _)) (equations_pole t (z 3)).1
  · refine ⟨Submodule.smul_mem _ _ (ht 0), by simp, fun w h _ => by simp [h], fun c hc => ?_⟩
    simp [Real.log_mul hc.ne' hz.ne', add_smul, add_comm]
  · intro z _ _
    simpa using tendsto_const_nhds
  · intro z hz
    have hd : HasFDerivAt (fun v : Coord => Real.log (v 3) • t 0)
        (((z 3)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight
          (t 0)) z :=
      ((hasFDerivAt_apply 3 z).log hz.ne').smul_const _
    refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_⟩, fun _ => ?_⟩
    · rw [hd.fderiv]; simp
    · rw [hd.fderiv]; simp
    · rw [hd.fderiv]; simp [poleHiggs]
    · have he : t 0 * (t 1 - Complex.I • t 2) - (t 1 - Complex.I • t 2) * t 0 =
          Complex.I • (t 1 - Complex.I • t 2) := by
        have e : t 0 * (t 1 - Complex.I • t 2) - (t 1 - Complex.I • t 2) * t 0 =
            (t 0 * t 1 - t 1 * t 0) + Complex.I • (t 2 * t 0 - t 0 * t 2) := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
        rw [e, h0, h2, smul_sub, smul_smul, Complex.I_mul_I]; simp [add_comm]
      have hc := exp_mul_mul_exp_neg (A := Complex.I • Real.log (z 3) • t 0)
        (e := t 1 - Complex.I • t 2) (c := ((-Real.log (z 3) : ℝ) : ℂ)) (by
          simp only [smul_mul_assoc, mul_smul_comm]
          rw [← smul_sub, ← smul_sub, he, ← Complex.coe_smul, smul_smul, smul_smul]
          congr 1
          push_cast
          linear_combination (Real.log (z 3) : ℂ) * Complex.I_mul_I)
      simp only [smul_zero, NormedSpace.exp_zero, mul_one, one_mul]
      rw [hc, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hz]
      simp [poleHiggs, ← Complex.coe_smul (z 3)⁻¹, smul_sub, smul_comm Complex.I]

/-! ### `SU(2)` -/

/-- **For `SU(2)` every even natural number `m` labels a model knot solution**, with potential
`log P · t₀`, `P = ((R + y) ^ (m + 1) - (R - y) ^ (m + 1)) / (2 (m + 1))`. -/
theorem isModelKnotSolution_su2 (k : ℕ) :
    IsModelKnotSolution (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      (((2 * k : ℕ) : ℝ) • diagonalTriple 0) (su2KnotA 1 (2 * k)) (su2KnotPhi 1 (2 * k)) :=
  KnotPoleWitnesses.isModelKnotSolution_su2Knot ⟨k, two_mul k⟩

/-- **Only the values at `y > 0` matter**: fields that agree there are model solutions together. -/
theorem isModelKnotSolution_congr {H : Matrix n n ℂ} {A A' Φ Φ' : Coord → Fin 4 → Matrix n n ℂ}
    (hA : ∀ z : Coord, 0 < z 3 → A' z = A z) (hΦ : ∀ z : Coord, 0 < z 3 → Φ' z = Φ z)
    (h : IsModelKnotSolution G t H A Φ) : IsModelKnotSolution G t H A' Φ' :=
  TripleKnot.isModelKnotSolution_congr hA hΦ h

/-- The coordinates on a matrix of `su(2)` that commutes with `t₀`. -/
theorem exists_smul_of_commute {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Submodule.span ℝ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    (hc : M * diagonalTriple 0 = diagonalTriple 0 * M) : ∃ q : ℝ, M = q • diagonalTriple 0 := by
  obtain ⟨u, v, w, rfl⟩ :=
    mem_su2_iff_exists.1 (le_of_eq Gauge.span_lieAlgebra_specialUnitaryGroup_two hM)
  rw [diagonalTriple, Matrix.cons_val_zero, su2Mat_commute_iff] at hc
  obtain ⟨-, hw, hv⟩ := hc
  have hv' : v = 0 := by linarith
  have hw' : w = 0 := by linarith
  subst hv' hw'
  refine ⟨2 * u, ?_⟩
  rw [← (su2Mat_half (2 * u)).1]
  ring_nf

/-- **The pole off the knot belongs to the definition**: the solutions of the same ansatz with
`P = (a (R + y) ^ (m + 1) - (R - y) ^ (m + 1) / a) / (2 (m + 1))`, `a > 1`, which stay bounded at
the boundary off the knot, are not model solutions. -/
theorem not_isModelKnotSolution_su2_shifted (a : ℝ) (ha : 1 < a) (m : ℕ) :
    ¬ IsModelKnotSolution (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      ((m : ℝ) • diagonalTriple 0) (su2KnotA a m) (su2KnotPhi a m) := by
  rintro ⟨-, -, -, -, Q, -, hprop, hlim, hf⟩
  have key : ∀ w : Coord, 0 < w 3 → w 1 ^ 2 + w 2 ^ 2 ≠ 0 →
      Q w = Real.log (knotP a m w) • diagonalTriple 0 := by
    intro w hw hr
    obtain ⟨q, hq⟩ := exists_smul_of_commute (hprop w hw).1 (hprop w hw).2.1
    have hζ : (⟨w 1, w 2⟩ : ℂ) ≠ 0 := fun h => hr (by
      have h1 : w 1 = 0 := congrArg Complex.re h
      have h2 : w 2 = 0 := congrArg Complex.im h
      simp [h1, h2])
    have h1 := ((hf w hw).2 hr).symm.trans ((su2Knot_ansatz a ha.le m hw).2 hr)
    rw [hq, su2_conjugation _ m hζ, su2_conjugation _ m hζ] at h1
    have h2 := congrFun (congrFun h1 0) 1
    rw [diagonalTriple_eq.2] at h2
    simp at h2
    have h3 : Real.exp q = knotP a m w := by
      rw [div_eq_mul_inv, div_eq_mul_inv] at h2
      have h5 := inv_injective (mul_left_cancel₀ (pow_ne_zero m hζ) h2)
      have h6 : q = Real.log (knotP a m w) := by
        have := congrArg Complex.re h5
        rwa [Complex.exp_ofReal_re, Complex.exp_ofReal_re, Real.exp_eq_exp] at this
      rw [h6, Real.exp_log (knotP_pos a ha.le m hw)]
    rw [hq, ← h3, Real.log_exp]
  let p : ℝ → Coord := fun s => ![0, 1, 0, s]
  have hp : Continuous p := by fun_prop
  have hpz : Tendsto p (𝓝[>] 0) (𝓝[{w | 0 < w 3}] (p 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hp.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => by simpa [p] using hs⟩
  have h := ((hlim (p 0) (by simp [p]) (by simp [p])).comp hpz).congr'
    (f₂ := fun s => (Real.log (knotP a m (p s)) - Real.log s) • diagonalTriple 0)
    (eventually_nhdsWithin_of_forall fun s hs => by
      have h3 : 0 < p s 3 := by simpa [p] using hs
      simp only [Function.comp]
      rw [key (p s) h3 (by simp [p])]
      simp [p, sub_smul])
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M 0 0).im
      map_add' := by intros; simp
      map_smul' := by intros; simp [Complex.real_smul] }
  have hL : ∀ x : ℝ, L (x • diagonalTriple 0) = x / 2 := fun x => by
    show ((x • diagonalTriple 0) 0 0).im = x / 2
    simp [diagonalTriple_eq.1, Complex.real_smul]; ring
  have h4 : Tendsto (fun s => Real.log (knotP a m (p s)) - Real.log s) (𝓝[>] 0) (𝓝 0) := by
    have h5 := ((L.continuous.tendsto 0).comp h).const_mul 2
    simp only [Function.comp_def, hL, map_zero, mul_zero] at h5
    simpa [mul_div_cancel₀] using h5
  have hPz : 0 < knotP a m (p 0) := by
    have : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    simp [knotP, knotR, p]
    exact div_pos (by linarith) (by positivity)
  have hPc : Tendsto (fun s => Real.log (knotP a m (p s))) (𝓝[>] 0)
      (𝓝 (Real.log (knotP a m (p 0)))) := by
    have hc : Continuous fun s => knotP a m (p s) := by unfold knotP knotR; fun_prop
    exact ((hc.tendsto 0).log hPz.ne').mono_left nhdsWithin_le_nhds
  have h6 := hPc.sub h4
  simp only [sub_sub_cancel, sub_zero] at h6
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ h6

/-- **The labels of `SU(2)` are exactly the even natural multiples of `t₀`**, the dominant weights
of `SO(3)`, zero among them. -/
theorem isKnotLabel_su2_iff (H : Matrix (Fin 2) (Fin 2) ℂ) :
    IsKnotLabel (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple H ↔
      ∃ k : ℕ, H = ((2 * k : ℕ) : ℝ) • diagonalTriple 0 := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ KnotPoleWitnesses.isKnotLabel_two_mul k⟩
  obtain ⟨x, rfl⟩ := exists_smul_of_commute h.1 h.2.1
  obtain ⟨hx, hexp⟩ := (TripleKnot.isKnotLabel_smul_iff
    KnotPoleWitnesses.isPrincipalTriple_diagonalTriple
    KnotPoleWitnesses.diagonalTriple_zero_ne_zero).1 h
  rw [KnotPoleWitnesses.exp_smul_diagonalTriple] at hexp
  have h00 : Complex.exp (x * Real.pi * Complex.I) = 1 := by
    simpa using congrFun (congrFun hexp 0) 0
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h00
  have hxj : x = 2 * j := by
    have := congrArg Complex.im hj
    simp at this
    nlinarith [Real.pi_pos]
  have hj0 : 0 ≤ j := by exact_mod_cast (show (0 : ℝ) ≤ j by linarith)
  refine ⟨j.toNat, ?_⟩
  congr 1
  push_cast
  rw [hxj, show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg hj0]

/-- The coweight `t₀` of the adjoint group is no label of `SU(2)`. -/
theorem not_isKnotLabel_su2 :
    ¬ IsKnotLabel (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple (diagonalTriple 0) := by
  intro h
  obtain ⟨k, hk⟩ := (isKnotLabel_su2_iff _).1 h
  have h00 := congrFun (congrFun hk 0) 0
  simp [diagonalTriple_eq.1, Complex.ext_iff] at h00
  have : 2 * k = 1 := by exact_mod_cast (show ((2 * k : ℕ) : ℝ) = 1 by push_cast; linarith)
  omega

/-- **The label is seen by the fields**: the pole is the model solution of no label but zero. -/
theorem eq_zero_of_isModelKnotSolution_pole {k : ℕ}
    (h : IsModelKnotSolution (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      ((k : ℝ) • diagonalTriple 0) 0 (poleHiggs diagonalTriple)) : k = 0 := by
  obtain ⟨-, -, -, -, Q, hQ, hprop, -, hf⟩ := h
  set e : Coord := Pi.single 3 1 with he
  have he3 : 0 < e 3 := by simp [he]
  have hline : HasDerivAt (fun c : ℝ => c • e) e 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const e
  have hQd : HasFDerivAt Q (fderiv ℝ Q e) ((1 : ℝ) • e) := by
    rw [one_smul]
    exact ((hQ.differentiableOn (by simp)).differentiableAt
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds he3)).hasFDerivAt
  have h1 : HasDerivAt (fun c : ℝ => Q (c • e)) (fderiv ℝ Q e e) 1 :=
    hQd.comp_hasDerivAt (1 : ℝ) hline
  have h2 : HasDerivAt (fun c : ℝ =>
        Q e + Real.log c • (diagonalTriple 0 + (k : ℝ) • diagonalTriple 0))
      (diagonalTriple 0 + (k : ℝ) • diagonalTriple 0) 1 := by
    have h := ((Real.hasDerivAt_log one_ne_zero).smul_const
      (diagonalTriple 0 + (k : ℝ) • diagonalTriple 0)).const_add (Q e)
    rw [inv_one] at h
    exact h.congr_deriv (one_smul ℝ (diagonalTriple 0 + (k : ℝ) • diagonalTriple 0))
  have heq := h1.unique (h2.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds (one_pos (α := ℝ))) fun c hc =>
      ((hprop e he3).2.2.2 c hc)))
  have hy := (hf e he3).1.2.2.2.2.2
  rw [show fderiv ℝ Q e (Pi.single 3 1) = fderiv ℝ Q e e from rfl, heq] at hy
  simp [poleHiggs, he] at hy
  rcases hy with hy | hy
  · exact hy
  · exact absurd (congrFun (congrFun hy 0) 0) (by simp [diagonalTriple_eq.1])

/-- **The model of a label only**: the closed form of charge one is none for `SU(2)`. -/
theorem not_isModelKnotSolution_su2_one :
    ¬ IsModelKnotSolution (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple (diagonalTriple 0)
      (su2KnotA 1 1) (su2KnotPhi 1 1) := fun h => not_isKnotLabel_su2 h.1.2

/-- **The model of a principal triple only**: zero fields are none for the zero triple. -/
theorem not_isModelKnotSolution_zeroTriple :
    ¬ IsModelKnotSolution (Matrix.specialUnitaryGroup (Fin 2) ℂ) (fun _ => 0) 0 0 0 :=
  fun h => Gauge.PrincipalTripleSanity.not_isPrincipalTriple_zero h.1.1

/-! ### `SO(3)` and `SU(3)` -/

/-- **The labels of `SO(3)` are exactly the natural multiples of `t₀`**, the dominant weights of
`SU(2)`. -/
theorem isKnotLabel_so3_iff (H : Matrix (Fin 3) (Fin 3) ℂ) :
    IsKnotLabel ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      RotationKnot.rotationTriple H ↔ ∃ k : ℕ, H = (k : ℝ) • RotationKnot.rotationTriple 0 :=
  RotationKnot.isKnotLabel_iff H

/-- **The model of charge one**, of the smallest label of `SO(3)`: `A₁ = x² R⁻² t₀`,
`A₂ = -x¹ R⁻² t₀`, `Φ₀ = (y⁻¹ + y R⁻²) t₀`, `Φ₁ - i Φ₂ = ζ (t₁ - i t₂) / (y R)`. -/
theorem isModelKnotSolution_so3_one :
    IsModelKnotSolution ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      RotationKnot.rotationTriple (RotationKnot.rotationTriple 0)
      (KnotModelOne.connection RotationKnot.rotationTriple)
      (KnotModelOne.higgs RotationKnot.rotationTriple) :=
  RotationKnot.isModelKnotSolution_connection

/-- Traceless matrices are in the complexified Lie algebra of `SU(3)`. -/
theorem mem_span_lieAlgebra_su3 {X : Matrix (Fin 3) (Fin 3) ℂ} (h : X.trace = 0) :
    X ∈ Submodule.span ℂ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 3) ℂ)) := by
  have h' : Xᴴ.trace = 0 := by rw [Matrix.trace_conjTranspose, h, star_zero]
  rw [show X = (1 / 2 : ℂ) • (X - Xᴴ) + (-Complex.I / 2) • (Complex.I • (X + Xᴴ)) by
    simp only [smul_sub, smul_add, smul_smul]; match_scalars <;>
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;>
    refine (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
  · simp
  · simp [h, h']
  · simp [Matrix.conjTranspose_smul, add_comm]
  · simp [h, h']

/-- **The labels of `SU(3)`**, for `t₀ = i diag(1, 0, -1)`: the diagonal `i (a, b, c)` with integers
`a ≥ b ≥ c` of sum zero, so that neither the coweights of the adjoint group that fail this, as
`i (2, -1, -1) / 3`, nor the elements outside the Weyl chamber are labels. -/
theorem isKnotLabel_su3_iff {t : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ}
    (ht : t 0 = Matrix.diagonal ![Complex.I, 0, -Complex.I]) (H : Matrix (Fin 3) (Fin 3) ℂ) :
    IsKnotLabel (Matrix.specialUnitaryGroup (Fin 3) ℂ) t H ↔
      ∃ a b c : ℤ, c ≤ b ∧ b ≤ a ∧ a + b + c = 0 ∧
        H = Matrix.diagonal fun i => ((![a, b, c] i : ℤ) : ℂ) * Complex.I := by
  constructor
  · rintro ⟨hmem, hc, hexp, hdom⟩
    obtain ⟨hskew, htr⟩ := (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff H).1
      ((Gauge.coe_span_lieAlgebra_specialUnitaryGroup (Fin 3)).le hmem)
    have hd : H = Matrix.diagonal fun i => ((H i i).im : ℂ) * Complex.I := by
      ext i j
      have hij := congrFun (congrFun hc i) j
      have hs := congrFun (congrFun hskew i) j
      rw [ht] at hij
      simp [Matrix.conjTranspose_apply, Complex.ext_iff] at hij hs
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] at hij hs ⊢ <;>
        (try constructor) <;> linarith
    set x : Fin 3 → ℝ := fun i => (H i i).im
    have hint : ∀ i, ∃ j : ℤ, x i = j := fun i => by
      have e : (2 * Real.pi) • H =
          Matrix.diagonal fun i => ((2 * Real.pi * x i : ℝ) : ℂ) * Complex.I := by
        rw [hd]
        ext i j
        by_cases hij : i = j <;> simp [hij, x, Complex.real_smul]
        ring
      rw [e, Matrix.exp_diagonal] at hexp
      have hi := congrFun (congrFun hexp i) i
      simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ] at hi
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hi
      have := congrArg Complex.im hj
      simp at this
      exact ⟨j, by nlinarith [Real.pi_pos]⟩
    choose j hj using hint
    have hroot : ∀ p q : Fin 3, p ≠ q →
        (![Complex.I, 0, -Complex.I] p - ![Complex.I, 0, -Complex.I] q = Complex.I) →
        j q ≤ j p := fun p q hpq h1 => by
      have key : ∀ d : Fin 3 → ℂ, Matrix.diagonal d * Matrix.single p q (1 : ℂ) -
          Matrix.single p q 1 * Matrix.diagonal d = (d p - d q) • Matrix.single p q 1 := fun d => by
        ext a b
        rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
        by_cases h : p = a ∧ q = b
        · obtain ⟨rfl, rfl⟩ := h
          simp only [Matrix.single_apply_same, smul_eq_mul]
          ring
        · simp [Matrix.single_apply_of_ne _ _ _ _ _ h]
      have h := hdom _ (mem_span_lieAlgebra_su3 (Matrix.trace_single_eq_of_ne p q _ hpq))
        (fun h => one_ne_zero ((Matrix.single_apply_same p q (1 : ℂ)).symm.trans
          (congrFun (congrFun h p) q))) (by rw [ht, key, h1])
        (x p - x q) (by
          rw [hd, key]
          congr 1
          simp [x]; ring)
      exact_mod_cast (show (j q : ℝ) ≤ j p by rw [← hj, ← hj]; linarith)
    refine ⟨j 0, j 1, j 2, hroot 1 2 (by decide) (by simp), hroot 0 1 (by decide) (by simp), ?_, ?_⟩
    · have : (j 0 : ℝ) + j 1 + j 2 = 0 := by
        rw [← hj, ← hj, ← hj]
        simpa [Matrix.trace_fin_three, x] using congrArg Complex.im htr
      exact_mod_cast this
    · rw [hd]
      congr 1
      funext i
      rw [show (H i i).im = (j i : ℝ) from hj i]
      fin_cases i <;> simp
  · rintro ⟨a, b, c, hcb, hba, hsum, rfl⟩
    refine ⟨Submodule.subset_span ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩),
      by simp [ht, Matrix.diagonal_mul_diagonal, mul_comm], ?_, fun X _ hX0 hX m hm => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have : (a : ℂ) + b + c = 0 := by exact_mod_cast hsum
      simp [Fin.sum_univ_three]
      linear_combination Complex.I * this
    · have e : (2 * Real.pi) • (Matrix.diagonal fun i => ((![a, b, c] i : ℤ) : ℂ) * Complex.I) =
          Matrix.diagonal fun i => ((![a, b, c] i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        ext i j
        by_cases hij : i = j <;> simp [hij, Complex.real_smul]
        ring
      rw [e, Matrix.exp_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_int_mul_two_pi_mul_I]
    · obtain ⟨p, q, hpq⟩ : ∃ p q, X p q ≠ 0 := by
        by_contra h
        push Not at h
        exact hX0 (by ext p q; exact h p q)
      have e1 := congrFun (congrFun hX p) q
      have e2 := congrFun (congrFun hm p) q
      rw [ht] at e1
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at e1 e2
      have e1' := mul_right_cancel₀ hpq
        (show (![Complex.I, 0, -Complex.I] p - ![Complex.I, 0, -Complex.I] q) * X p q =
          Complex.I * X p q by linear_combination e1)
      have e2' := congrArg Complex.im (mul_right_cancel₀ hpq
        (show (((![a, b, c] p : ℤ) : ℂ) * Complex.I - ((![a, b, c] q : ℤ) : ℂ) * Complex.I) *
            X p q = ((m : ℂ) * Complex.I) * X p q by linear_combination e2))
      have hba' : (b : ℝ) ≤ a := by exact_mod_cast hba
      have hcb' : (c : ℝ) ≤ b := by exact_mod_cast hcb
      fin_cases p <;> fin_cases q <;> simp [Complex.ext_iff] at e1' e2' <;> linarith

/-! ### Existence and uniqueness -/

/-- **Each label has exactly one model solution.** -/
theorem exists_isModelKnotSolution_unique (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {H : Matrix n n ℂ} (hH : IsKnotLabel G t H) :
    ∃ A Φ : Coord → Fin 4 → Matrix n n ℂ, IsModelKnotSolution G t H A Φ ∧
      ∀ A' Φ', IsModelKnotSolution G t H A' Φ' → ∀ z : Coord, 0 < z 3 → A' z = A z ∧ Φ' z = Φ z :=
  exists_unique_modelKnotSolution hG ht hH

/-- **Scale invariance**: the connection and the Higgs field along the knot of a model are
homogeneous of degree `-1`. -/
theorem smul_isModelKnotSolution_apply {H : Matrix n n ℂ}
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (h : IsModelKnotSolution G t H A Φ) {c : ℝ} (hc : 0 < c)
    {z : Coord} (hz : 0 < z 3) :
    (∀ μ, c • A (c • z) μ = A z μ) ∧ c • Φ (c • z) 0 = Φ z 0 := by
  obtain ⟨-, -, -, -, Q, hQc, hQ, -, hform⟩ := h
  have hcz : 0 < (c • z) 3 := by simpa using mul_pos hc hz
  have hU : IsOpen {w : Coord | 0 < w 3} :=
    isOpen_lt continuous_const (continuous_apply 3)
  have hd : HasFDerivAt Q (fderiv ℝ Q (c • z)) (c • z) :=
    ((hQc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hcz)).hasFDerivAt
  have h1 := hd.comp z ((hasFDerivAt_id z).const_smul c)
  have h2 : HasFDerivAt (fun w => Q w + Real.log c • (t 0 + H)) (fderiv ℝ Q z) z :=
    ((hQc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt.add_const _
  have key := h1.unique (h2.congr_of_eventuallyEq
    (eventually_of_mem (hU.mem_nhds hz) fun w hw => (hQ w hw).2.2.2 c hc))
  have hv : ∀ v : Coord, c • fderiv ℝ Q (c • z) v = fderiv ℝ Q z v := fun v => by
    rw [← key]; exact (map_smul (fderiv ℝ Q (c • z)) c v).symm
  obtain ⟨⟨a0, a3, -, a1, a2, f0⟩, -⟩ := hform z hz
  obtain ⟨⟨b0, b3, -, b1, b2, g0⟩, -⟩ := hform (c • z) hcz
  refine ⟨fun μ => ?_, by rw [f0, g0]; exact hv _⟩
  fin_cases μ
  · simp [a0, b0]
  · simp [a1, b1, hv]
  · simp [a2, b2, hv]
  · simp [a3, b3]

end KapustinWitten.Sanity

end
