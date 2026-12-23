import Canon.Lemmas.BandInsulator.SymbolOp

/-!
# Symbols and estimates

A multiplier that is nonnegative as an operator has nonnegative values, one that is bijective has
invertible values, and the operator depends continuously on the symbol and conversely.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.re_nonneg_of_mulOp_nonneg`: positivity of the symbol.
* `AltlandZirnbauer.LatticeSymmetry.isUnit_of_bijective_mulOp`: invertibility of the symbol.
* `AltlandZirnbauer.LatticeSymmetry.continuous_mulOp_iff`: continuity in a parameter.
-/

noncomputable section

open KTheory MeasureTheory
open scoped InnerProductSpace Matrix

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d) {m m' : ℕ}

/-- Conjugation of values conjugates inner products. -/
lemma inner_conjValue (g : σ.sym) (v w : EuclideanSpace ℂ (Fin m)) :
    ⟪σ.conjValue g v, σ.conjValue g w⟫_ℂ = signConj (σ.antiunitary g) ⟪v, w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [σ.conjValue_apply, σ.conjValue_apply]
  rcases Int.units_eq_one_or (σ.antiunitary g) with e | e <;> simp [signConj, e]

/-- Conjugation of scalars by a sign commutes with sums of series. -/
lemma signConj_tsum {ι : Type*} (r : ℤˣ) (u : ι → ℂ) :
    signConj r (∑' i, u i) = ∑' i, signConj r (u i) := by
  rcases Int.units_eq_one_or r with rfl | rfl
  · simp [signConj]
  · rw [show signConj (-1) = starRingEnd ℂ from if_neg (by decide)]
    exact Complex.conj_tsum u

/-- Motion by a symmetry conjugates inner products by its sign. -/
lemma inner_twistOp (g : σ.sym) (f f' : σ.LatticeSpace m) :
    ⟪σ.twistOp g f, σ.twistOp g f'⟫_ℂ = signConj (σ.antiunitary g) ⟪f, f'⟫_ℂ := by
  let e : σ.translations ≃ σ.translations :=
    ⟨σ.conjTranslation g⁻¹, σ.conjTranslation g,
      fun l => by rw [conjTranslation_conjTranslation, mul_inv_cancel, conjTranslation_one],
      fun l => by rw [conjTranslation_conjTranslation, inv_mul_cancel, conjTranslation_one]⟩
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, signConj_tsum]
  refine (tsum_congr fun l => ?_).trans
    (e.tsum_eq fun l => signConj (σ.antiunitary g)
      ⟪(f : σ.translations → EuclideanSpace ℂ (Fin m)) l,
        (f' : σ.translations → EuclideanSpace ℂ (Fin m)) l⟫_ℂ)
  exact σ.inner_conjValue g _ _

/-- The lattice function whose transform is a scalar function times a vector. -/
def tensorFun (φ : C(σ.Torus, ℂ)) (v : EuclideanSpace ℂ (Fin m)) : σ.LatticeSpace m :=
  ∑ i, v i • σ.insertComponent i (σ.coefficients φ)

/-- A component of such a function. -/
lemma component_tensorFun (φ : C(σ.Torus, ℂ)) (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    σ.component i (σ.tensorFun φ v) = v i • σ.coefficients φ := by
  simp only [tensorFun, map_sum, map_smul, component_insertComponent]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The form of a symbol on a vector, as a function. -/
def formFun (K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)) (v : EuclideanSpace ℂ (Fin m)) :
    C(σ.Torus, ℂ) :=
  ⟨fun χ => star v.ofLp ⬝ᵥ (K χ *ᵥ v.ofLp), by fun_prop⟩

/-- A multiplier paired with such functions. -/
lemma inner_tensorFun_mulOp (K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)) (φ : C(σ.Torus, ℂ))
    (v : EuclideanSpace ℂ (Fin m)) :
    ⟪σ.tensorFun φ v, σ.mulOp K (σ.tensorFun φ v)⟫_ℂ =
      ⟪σ.coefficients φ, σ.coefficients (σ.formFun K v * φ)⟫_ℂ := by
  have h : σ.formFun K v * φ =
      ∑ i, ∑ j, ((starRingEnd ℂ) (v i) * v j) • (σ.entry K i j * φ) := by
    ext χ
    simp [formFun, dotProduct, Matrix.mulVec, entry_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [inner_eq_sum_component, h]
  simp only [component_tensorFun, component_mulOp, map_sum, map_smul, scalarOp_coefficients,
    inner_sum, inner_smul_left, inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A real function which is nonnegative as a multiplier of coefficients has nonnegative values. -/
lemma nonneg_of_inner_coefficients {w : C(σ.Torus, ℝ)}
    (h : ∀ φ : C(σ.Torus, ℂ), 0 ≤ (⟪σ.coefficients φ, σ.coefficients
      ((⟨fun χ => (w χ : ℂ), Complex.continuous_ofReal.comp w.continuous⟩ : C(σ.Torus, ℂ)) *
        φ)⟫_ℂ).re)
    (χ : σ.Torus) : 0 ≤ w χ := by
  let φ : C(σ.Torus, ℂ) := ⟨fun χ => (Real.sqrt (max (-w χ) 0) : ℂ), by fun_prop⟩
  have hstar : star φ = φ := ContinuousMap.ext fun χ => Complex.conj_ofReal _
  have key : (⟨fun χ => (w χ : ℂ), Complex.continuous_ofReal.comp w.continuous⟩ :
      C(σ.Torus, ℂ)) * φ = -(φ * (φ * φ)) := by
    ext χ
    simp only [φ, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.neg_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_inj]
    rcases le_total (-w χ) 0 with hw | hw
    · simp [max_eq_right hw]
    · rw [max_eq_left hw]
      linear_combination Real.sqrt (-w χ) * Real.mul_self_sqrt hw
  have h1 := h φ
  rw [key, map_neg, inner_neg_right, Complex.neg_re, ← σ.scalarOp_coefficients φ (φ * φ)] at h1
  have hadj : ContinuousLinearMap.adjoint (σ.scalarOp φ) = σ.scalarOp φ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hstar]
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, σ.scalarOp_coefficients,
    inner_self_eq_norm_sq_to_K] at h1
  have h2 : σ.coefficients (φ * φ) = 0 := by
    rw [← norm_eq_zero]
    have h3 : ‖σ.coefficients (φ * φ)‖ ^ 2 ≤ 0 := by simpa [← Complex.ofReal_pow] using h1
    nlinarith [norm_nonneg (σ.coefficients (φ * φ))]
  have h4 : φ * φ = 0 := σ.coefficients_injective (by rw [h2, map_zero])
  have h5 := DFunLike.congr_fun h4 χ
  simp only [φ, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply,
    ← Complex.ofReal_mul, Complex.ofReal_eq_zero,
    Real.mul_self_sqrt (le_max_right _ _)] at h5
  linarith [le_max_left (-w χ) 0]

/-- A multiplier which is nonnegative as an operator has nonnegative values. -/
theorem re_nonneg_of_mulOp_nonneg {K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)}
    (hK : ∀ χ, (K χ).IsHermitian) (h : ∀ f, 0 ≤ (⟪f, σ.mulOp K f⟫_ℂ).re) (χ : σ.Torus)
    (v : Fin m → ℂ) : 0 ≤ (star v ⬝ᵥ (K χ *ᵥ v)).re := by
  let u : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 v
  let w : C(σ.Torus, ℝ) := ⟨fun χ => (σ.formFun K u χ).re,
    Complex.continuous_re.comp (σ.formFun K u).continuous⟩
  refine σ.nonneg_of_inner_coefficients (w := w) (fun φ => ?_) χ
  have e : (⟨fun χ => (w χ : ℂ), Complex.continuous_ofReal.comp w.continuous⟩ : C(σ.Torus, ℂ)) =
      σ.formFun K u :=
    ContinuousMap.ext fun χ =>
      Complex.ext (by simp [w]) (by
        simp only [ContinuousMap.coe_mk, Complex.ofReal_im]
        have him := (hK χ).im_star_dotProduct_mulVec_self u.ofLp
        exact him.symm)
  rw [e, ← σ.inner_tensorFun_mulOp]
  exact h _

/-- A bijective multiplier has invertible values. -/
theorem isUnit_of_bijective_mulOp {K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)}
    (h : Function.Bijective (σ.mulOp K)) (χ : σ.Torus) : IsUnit (K χ) := by
  let e := ContinuousLinearEquiv.ofBijective (σ.mulOp K) (LinearMap.ker_eq_bot.2 h.1)
    (LinearMap.range_eq_top.2 h.2)
  set c := ‖(e.symm : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m)‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hb : ∀ f, ‖f‖ ≤ c * ‖σ.mulOp K f‖ := fun f => by
    have h1 : ‖e.symm (σ.mulOp K f)‖ ≤ c * ‖σ.mulOp K f‖ :=
      ((e.symm : σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by simp [c]) (norm_nonneg _))
    rwa [show e.symm (σ.mulOp K f) = f from e.symm_apply_apply f] at h1
  let L : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ) :=
    ⟨fun χ => (K χ)ᴴ, K.continuous.matrix_conjTranspose⟩
  let M : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ) :=
    ⟨fun χ => (K χ)ᴴ * K χ, L.continuous.matrix_mul K.continuous⟩
  let One : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ) := ContinuousMap.const _ 1
  let D : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ) := (c ^ 2 : ℂ) • M - One
  have hD : ∀ χ, (D χ).IsHermitian := fun χ =>
    (show ((c ^ 2 : ℂ) • ((K χ)ᴴ * K χ) - 1).IsHermitian from
      ((Matrix.isHermitian_conjTranspose_mul_self (K χ)).smul
        (show IsSelfAdjoint ((c : ℂ) ^ 2) by simp [IsSelfAdjoint])).sub Matrix.isHermitian_one)
  have hpos := σ.re_nonneg_of_mulOp_nonneg (K := D) hD (fun f => by
    rw [σ.mulOp_sub, σ.mulOp_smul, σ.mulOp_one One (fun _ => rfl),
      ← σ.mulOp_comp L K M (fun _ => rfl), ← σ.adjoint_mulOp K L (fun _ => rfl)]
    simp only [_root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have h1 : ‖f‖ ^ 2 ≤ (c * ‖σ.mulOp K f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb f) 2
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    nlinarith) χ
  refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 (by_contra fun hne => ?_)
  have h1 := hpos (v - w)
  have h0 : K χ *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hvw
  simp only [D, M, One, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    h0, Matrix.mulVec_zero, smul_zero, Matrix.one_mulVec, zero_sub, dotProduct_neg,
    Complex.neg_re] at h1
  have p1 : 0 < (star (v - w) ⬝ᵥ (v - w)).re := by
    open ComplexOrder in exact (Complex.pos_iff.1 (Matrix.dotProduct_star_self_pos_iff.2 hne)).1
  linarith

/-- A family of multipliers is norm continuous just if the family of symbols is jointly
continuous. -/
theorem continuous_mulOp_iff {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {K : X → C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)} :
    Continuous (fun t => σ.mulOp (K t)) ↔ Continuous fun p : X × σ.Torus => K p.1 p.2 := by
  constructor
  · intro h
    refine continuous_matrix fun i j => ?_
    have hd : Continuous fun t => σ.entry (K t) i j := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto t))
      rw [← σ.mulOp_sub, show σ.entry (K s) i j - σ.entry (K t) i j = σ.entry (K s - K t) i j
        from rfl]
      exact σ.norm_entry_le_norm_mulOp _ i j
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hd⟩
  · intro h
    have hd : ∀ i j, Continuous fun t => σ.entry (K t) i j := fun i j =>
      ContinuousMap.continuous_of_continuous_uncurry _ (h.matrix_elem i j)
    refine continuous_iff_continuousAt.2 fun t => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (by
      simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_iff_norm_sub_tendsto_zero.1 ((hd i j).tendsto t))
    rw [← σ.mulOp_sub]
    exact σ.norm_mulOp_le (K s - K t)

end AltlandZirnbauer.LatticeSymmetry

end
