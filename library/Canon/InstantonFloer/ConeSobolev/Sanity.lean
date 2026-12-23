/-
Tests for covariant derivatives and Sobolev completions of orbifold forms.
-/
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Canon.InstantonFloer.ConeSobolev
import Canon.Lemmas.InstantonFloer.ConeSpheres
import Canon.Lemmas.InstantonFloer.ConeSpheresTwisted

/-!
# Tests for the Sobolev norm and completion

* In polar coordinates the Christoffel symbols are `Γ^r_{θθ} = -r` and `Γ^θ_{rθ} = 1/r`.
* The covariant derivative of a function differentiates by the connection as well.
* A 2-form `dx₀ ∧ dx₁` has length one; halving the coordinate vectors divides it by four.
* Two completions give each section the same norm and are isometric in a unique way on them;
  the zero space completes only sections of norm zero.
* On the two spheres the axis, a function, and the area form of the first sphere along the axis,
  a 2-form, have squared norm `8π²` in every Sobolev space of index zero.
-/

namespace ConeSobolevSanity

open Matrix InstantonFloer MeasureTheory
open scoped ENNReal

noncomputable section

/-- The metric of polar coordinates in the first two variables. -/
def polar (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, (1 + x 0) ^ 2, 1, 1]

theorem partialDeriv_polar (μ a b : Fin 4) :
    partialDeriv μ (fun y => polar y a b) 0 =
      if μ = 0 ∧ a = 1 ∧ b = 1 then 2 else 0 := by
  by_cases h : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h
    have e : (fun y : Coord => polar y 1 1) = fun y => (1 + y 0) ^ 2 := funext fun y => by simp [polar]
    rw [partialDeriv, e]
    have hd : HasFDerivAt (fun y : Coord => (1 + y 0) ^ 2)
        ((2 : ℝ) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) 0 := by
      have := (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (0 : Fin 4)
        (0 : Coord))).const_add 1).pow 2
      simpa using this
    rw [hd.fderiv]
    fin_cases μ <;> simp
  · rw [if_neg fun h' => h h'.2, partialDeriv]
    have e : (fun y : Coord => polar y a b) = fun _ => if a = b then (1 : ℝ) else 0 := by
      funext y; fin_cases a <;> fin_cases b <;> simp_all [polar]
    rw [e, fderiv_fun_const]
    simp

/-- Polar coordinates: `Γ^r_{θθ} = -r` and `Γ^θ_{rθ} = 1 / r` at `r = 1 + x₀ = 1`. -/
theorem christoffel_polar :
    christoffel polar 0 1 1 0 = -1 ∧
      christoffel polar 0 0 1 1 = 1 ∧
      christoffel polar 0 1 0 1 = 1 := by
  have hG : polar 0 = 1 := by
    rw [polar, ← diagonal_one]; congr 1; funext s; fin_cases s <;> simp
  simp [christoffel, partialDeriv_polar, hG, Matrix.one_apply]

/-- Polar coordinates: `∇_r dθ = -dθ / r`, the connection acting on covectors with a minus. -/
theorem covDeriv_polar :
    covDeriv polar (fun _ _ => 0)
      (fun _ (ν : Fin 1 → Fin 4) => if ν 0 = 1 then ![(1 : ℝ), 0, 0] else 0) 0 ![0, 1] =
        ![-1, 0, 0] := by
  have hG : polar 0 = 1 := by
    rw [polar, ← diagonal_one]; congr 1; funext s; fin_cases s <;> simp
  funext s
  fin_cases s <;>
    simp [covDeriv, Fin.tail, partialDeriv, christoffel_polar, Fin.sum_univ_four]

/-- The covariant derivative of a constant function is its bracket with the connection. -/
theorem covDeriv_const (A : Coord → Fin 4 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (x : Coord) (μ : Fin 4) :
    covDeriv (fun _ => 1) A (fun _ (_ : Fin 0 → Fin 4) => v) x ![μ] =
      crossProduct (A x μ) v := by
  simp [covDeriv, partialDeriv]

/-- The bracket is the cross product: `[e₁, e₂] = e₃`. -/
theorem covDeriv_bracket :
    covDeriv (fun _ => 1) (fun _ _ => ![1, 0, 0])
      (fun _ (_ : Fin 0 → Fin 4) => ![(0 : ℝ), 1, 0]) 0 ![0] = ![0, 0, 1] := by
  rw [covDeriv_const]
  funext s
  fin_cases s <;> simp [cross_apply]

/-- `dx₀ ∧ dx₁` has length one for the standard metric, and `1/4²` for the metric four times it. -/
theorem length_two_form :
    let v : (Fin 2 → Fin 4) → Fin 3 → ℝ := fun idx =>
      if idx = ![0, 1] then ![1, 0, 0] else if idx = ![1, 0] then ![-1, 0, 0] else 0
    tensorLengthSq 1 v / (2 : ℕ).factorial = 1 ∧
      tensorLengthSq ((4 : ℝ) • 1) v / (2 : ℕ).factorial = 1 / 16 := by
  intro v
  have h4 : ((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 :=
    inv_eq_right_inv (by simp [smul_smul])
  have key : ∀ c : ℝ, ∀ G : Matrix (Fin 4) (Fin 4) ℝ, G⁻¹ = c • 1 →
      tensorLengthSq G v = 2 * c ^ 2 := by
    intro c G hG
    have hv : ∀ idx, idx ∉ ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 4)) → v idx = 0 := by
      intro idx hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [v, hi.1, hi.2]
    unfold tensorLengthSq
    rw [← Finset.sum_subset (Finset.subset_univ {![0, 1], ![1, 0]}) fun idx _ hi => by
      simp [hv idx hi]]
    rw [Finset.sum_pair (by decide),
      ← Finset.sum_subset (Finset.subset_univ {![0, 1], ![1, 0]}) fun idx _ hi => by
        simp [hv idx hi],
      ← Finset.sum_subset (Finset.subset_univ {![0, 1], ![1, 0]}) fun idx _ hi => by
        simp [hv idx hi],
      Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [v, hG, Fin.prod_univ_two, Matrix.one_apply]
    ring
  rw [key 1 1 (by simp), key (1 / 4) _ h4]
  norm_num [Nat.factorial]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

/-- The zero section has norm zero. -/
theorem sobolevNormSq_zero (p k : ℕ) : B.sobolevNormSq (p := p) k 0 = 0 := by
  have hz : ∀ G A, ∀ l, iterCovDeriv G A (0 : TensorField p) l = 0 := by
    intro G A l
    induction l with
    | zero => rfl
    | succ l ih =>
      funext r idx
      simp [iterCovDeriv, covDeriv, ih, partialDeriv]
  refine Finset.sum_eq_zero fun l _ => ?_
  have he : B.energyDensity l (0 : B.Index → TensorField p) = 0 := by
    funext x
    simp [ConeBundle.energyDensity, hz, tensorLengthSq]
  simp [he]

/-- Two completions give every section the same norm. -/
theorem norm_eq {p k : ℕ} {N : Submodule ℝ (B.Index → TensorField p)} {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {e : N →ₗ[ℝ] H} {e' : N →ₗ[ℝ] H'} (h : B.IsNormCompletion k N H e)
    (h' : B.IsNormCompletion k N H' e') (a : N) : ‖e a‖ = ‖e' a‖ := by
  have := (h.2 a).trans (h'.2 a).symm
  rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- An isometry of completions that respects the sections is unique. -/
theorem isometry_unique {p k : ℕ} {N : Submodule ℝ (B.Index → TensorField p)} {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {e : N →ₗ[ℝ] H} {e' : N →ₗ[ℝ] H'} (h : B.IsNormCompletion k N H e)
    (f g : H →L[ℝ] H') (hf : ∀ a, f (e a) = e' a) (hg : ∀ a, g (e a) = e' a) : f = g :=
  ContinuousLinearMap.ext fun x => congrFun (h.1.equalizer f.continuous g.continuous
    (funext fun a => (hf a).trans (hg a).symm)) x

/-- A section of nonzero norm is not sent to zero: the zero map completes only norm zero. -/
theorem not_isSobolevCompletion_zero {p k : ℕ} {N : Submodule ℝ (B.Index → TensorField p)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (a : N)
    (ha : B.sobolevNormSq k (a : B.Index → TensorField p) ≠ 0) :
    ¬ B.IsNormCompletion k N H (0 : N →ₗ[ℝ] H) := fun h =>
  ha (by simpa using (h.2 a).symm)


/-- The elements completed for `p = 2` are forms: they vanish on a repeated slot. -/
theorem forms_two_self (a : B.forms 2) (i : B.Index) (x : Coord) (μ : Fin 4) :
    (a : B.Index → TensorField 2) i x ![μ, μ] = 0 := by
  have h := a.2.2.2.1 i x ![μ, μ] (Equiv.swap 0 1)
  have e : ![μ, μ] ∘ (Equiv.swap (0 : Fin 2) 1) = ![μ, μ] := by
    funext s; fin_cases s <;> simp
  rw [e, Equiv.Perm.sign_swap (by decide)] at h
  simp at h
  funext s
  have hs : (a : B.Index → TensorField 2) i x ![μ, μ] s = -(a : B.Index → TensorField 2) i x ![μ, μ] s :=
    congrFun h s
  change (a : B.Index → TensorField 2) i x ![μ, μ] s = 0
  linarith

/-- On the unit cube with the standard metric the chart measure is one half. -/
theorem chartMeasure_cube :
    chartMeasure id (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) (fun _ => 1) Set.univ = 2⁻¹ := by
  rw [chartMeasure, Measure.map_id, withDensity_const, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_pi_pi]
  simp [ENNReal.ofReal_inv_of_pos]

/-- Scaling a section by `c` scales the square of its norm by `c²`. -/
theorem sobolevNormSq_smul {p : ℕ} (k : ℕ) (c : ℝ) (a : B.Index → TensorField p) :
    B.sobolevNormSq k (c • a) = ENNReal.ofReal (c ^ 2) * B.sobolevNormSq k a := by
  have hl : ∀ G A (b : TensorField p) l,
      iterCovDeriv G A (c • b) l = c • iterCovDeriv G A b l := by
    intro G A b l
    induction l with
    | zero => rfl
    | succ l ih =>
      funext x idx
      have hd : ∀ μ, partialDeriv μ (fun y => c • iterCovDeriv G A b l y (Fin.tail idx)) x =
          c • partialDeriv μ (fun y => iterCovDeriv G A b l y (Fin.tail idx)) x := fun μ => by
        rw [partialDeriv, ← Pi.smul_def, fderiv_const_smul_field]
        rfl
      simp only [iterCovDeriv, covDeriv, ih, Pi.smul_apply, map_smul, hd]
      simp only [smul_sub, smul_add, Finset.smul_sum, smul_comm c]
  have ht : ∀ {q : ℕ} G (v : (Fin q → Fin 4) → Fin 3 → ℝ),
      tensorLengthSq G (c • v) = c ^ 2 * tensorLengthSq G v := by
    intro q G v
    simp only [tensorLengthSq, Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let _ : MeasurableSpace X := borel X
  have he : ∀ l x, B.energyDensity l (c • a) x =
      ENNReal.ofReal (c ^ 2) * B.energyDensity l a x := by
    intro l x
    simp only [ConeBundle.energyDensity, Pi.smul_apply, hl, ht, mul_div_assoc,
      ENNReal.ofReal_mul (sq_nonneg c), ENNReal.mul_iSup]
  simp only [ConeBundle.sobolevNormSq, he, Finset.mul_sum,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

open ConeBundleSanity

/-- The constant function along the axis of the half turn. -/
def axis : spheres.Index → TensorField 0 := fun _ _ _ => ![0, 0, 1]

theorem energy_axis (l : ℕ) (x : OnePoint ℂ × OnePoint ℂ) :
    spheres.energyDensity l axis x = if l = 0 then 1 else 0 := by
  have hz : ∀ {q : ℕ}, covDeriv gram (fun _ => 0) (0 : TensorField q) = 0 := by
    intro q
    funext y idx
    simp [covDeriv, partialDeriv]
  have hi : ∀ l, iterCovDeriv gram (fun _ => 0) (fun _ (_ : Fin 0 → Fin 4) => ![(0 : ℝ), 0, 1])
      (l + 1) = 0 := by
    intro l
    induction l with
    | zero => funext y idx; simp [iterCovDeriv, covDeriv, partialDeriv]
    | succ l ih => rw [iterCovDeriv, ih, hz]
  obtain ⟨i, y, -, hy⟩ := spheres.exists_chart x
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = complexW y :=
    ⟨_, Complex.cpow_nat_inv_pow (complexW y) two_ne_zero⟩
  have hr : spheres.coverChart i (point (complexA y) w) = x := by
    rw [← hy]
    change chart i _ = chart i y
    simp only [chart, complexA_cover, complexW_cover]
    rw [show complexA (point (complexA y) w) = complexA y from Complex.ext rfl rfl,
      show complexW (point (complexA y) w) = w from Complex.ext rfl rfl, hw]
  rcases l with - | l
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun j => iSup_le fun r => iSup_le fun _ => iSup_le fun _ => ?_
      simp [iterCovDeriv, tensorLengthSq, axis, dotProduct, Fin.sum_univ_three]
    · refine le_iSup_of_le i (le_iSup_of_le (point (complexA y) w)
        (le_iSup_of_le trivial (le_iSup_of_le hr ?_)))
      simp [iterCovDeriv, tensorLengthSq, axis, dotProduct, Fin.sum_univ_three]
  · refine le_antisymm ?_ bot_le
    refine iSup_le fun j => iSup_le fun r => iSup_le fun _ => iSup_le fun _ => ?_
    change ENNReal.ofReal (tensorLengthSq (gram r)
      (iterCovDeriv gram (fun _ => 0) (fun _ (_ : Fin 0 → Fin 4) => ![(0 : ℝ), 0, 1]) (l + 1) r) / _) ≤ _
    simp [hi, tensorLengthSq]

/-- The norm of the axis is finite and not zero: it is the volume of `X ∖ S`. -/
theorem sobolevNormSq_axis (k : ℕ) :
    spheres.sobolevNormSq k axis ≠ 0 ∧ spheres.sobolevNormSq k axis ≠ ⊤ := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  have hn : spheres.sobolevNormSq k axis = spheres.volume surfaceᶜ := by
    simp only [ConeBundle.sobolevNormSq, energy_axis]
    rw [Finset.sum_eq_single 0] <;> simp +contextual
  have hg : ∀ r : Coord, Real.sqrt (gram r).det = factor (complexA r) * factor (complexW r) := by
    intro r
    rw [gram, det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    rw [show factor (complexA r) * factor (complexA r) * factor (complexW r) *
      factor (complexW r) = (factor (complexA r) * factor (complexW r)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (factor_pos _).le (factor_pos _).le)]
  have hm : ∀ i : Bool × Bool, Measurable (spheres.coverChart i) := fun i => by
    refine (Continuous.measurable ?_)
    refine Continuous.prodMk ?_ ?_
    · simp only [complexA_cover]
      exact (isOpenEmbedding_affine i.1).continuous.comp (coe_clmA ▸ clmA.continuous)
    · simp only [complexW_cover]
      exact (isOpenEmbedding_affine i.2).continuous.comp
        ((coe_clmW ▸ clmW.continuous).pow 2)
  have hS : MeasurableSet surfaceᶜ :=
    ((isClosed_singleton.union isClosed_singleton).preimage
      continuous_snd).measurableSet.compl
  have hμ : ∀ i : Bool × Bool,
      chartMeasure (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i) surfaceᶜ =
        ∫⁻ r in spheres.coverChart i ⁻¹' surfaceᶜ,
          ENNReal.ofReal (factor (complexA r) * factor (complexW r) / 2) := by
    intro i
    rw [chartMeasure, Measure.map_apply (hm i) hS, withDensity_apply _ (hm i hS)]
    simp [ConeBundle.coverDomain, spheres, hg]
  rw [hn]
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 := nonpos_iff_eq_zero.1 (h0 ▸ le_iSup (fun i =>
      chartMeasure (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i))
      ((false, false) : Bool × Bool) surfaceᶜ)
    rw [hμ] at h1
    have hopen : IsOpen (spheres.coverChart ((false, false) : Bool × Bool) ⁻¹' surfaceᶜ) := by
      have : spheres.coverChart ((false, false) : Bool × Bool) ⁻¹' surfaceᶜ =
          clmW ⁻¹' {0}ᶜ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, coe_clmW]
        refine not_congr ((affine_mem (b := false)).trans ?_)
        rw [complexW_cover, pow_eq_zero_iff two_ne_zero]
      exact this ▸ isClosed_singleton.isOpen_compl.preimage clmW.continuous
    have hmeas : Measurable fun r : Coord =>
        ENNReal.ofReal (factor (complexA r) * factor (complexW r) / 2) := by
      simp only [factor, Complex.normSq_apply, complexA, complexW]
      fun_prop
    rw [setLIntegral_eq_zero_iff hopen.measurableSet hmeas] at h1
    have hne : (spheres.coverChart ((false, false) : Bool × Bool) ⁻¹' surfaceᶜ).Nonempty :=
      ⟨![0, 0, 1, 0], fun e => by
        have := (affine_mem (b := false)).1 e
        rw [complexW_cover, pow_eq_zero_iff two_ne_zero] at this
        simp [complexW, Complex.ext_iff] at this⟩
    have h2 : (volume : Measure Coord)
        (spheres.coverChart ((false, false) : Bool × Bool) ⁻¹' surfaceᶜ) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (h1.mono fun r hr hmem => by
        have := hr hmem
        simp only [ENNReal.ofReal_eq_zero] at this
        linarith [mul_pos (factor_pos (complexA r)) (factor_pos (complexW r))])
    exact (hopen.measure_pos volume hne).ne' h2
  · refine ne_top_of_le_ne_top ?_ (iSup_le (a := Measure.sum fun i =>
      chartMeasure (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i))
      (fun i => Measure.le_sum _ i) surfaceᶜ)
    have hfin : Fintype spheres.Index := inferInstanceAs (Fintype (Bool × Bool))
    rw [Measure.sum_fintype, Measure.finsetSum_apply]
    refine ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top ?_
      ((hμ i).le.trans (setLIntegral_le_lintegral _ _))
    have hint : Integrable (fun r : Coord => ∏ s, 4 * (1 + r s ^ 2)⁻¹) :=
      Integrable.fintype_prod fun _ => integrable_inv_one_add_sq.const_mul 4
    refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun r => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have key : ∀ u v : ℝ, factor ⟨u, v⟩ ≤ 4 * (1 + u ^ 2)⁻¹ * (4 * (1 + v ^ 2)⁻¹) := by
      intro u v
      have h1 : 0 < (1 + u ^ 2) * (1 + v ^ 2) := by positivity
      calc factor ⟨u, v⟩ ≤ 4 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
            refine div_le_div_of_nonneg_left (by norm_num) h1 ?_
            simp only [Complex.normSq_mk]
            nlinarith [mul_self_nonneg u, mul_self_nonneg v, sq_nonneg (u * v), sq_nonneg (u * u),
              sq_nonneg (v * v)]
        _ ≤ 4 * 4 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
            gcongr; norm_num
        _ = _ := by field_simp
    rw [Fin.prod_univ_four]
    have hA := key (r 0) (r 1)
    have hW := key (r 2) (r 3)
    have := mul_le_mul hA hW (factor_pos _).le ((factor_pos _).le.trans hA)
    have hpos := mul_pos (factor_pos (complexA r)) (factor_pos (complexW r))
    simp only [complexA, complexW] at hpos ⊢
    nlinarith

/-- The line of the axis has a Sobolev completion, in which the axis is not zero. -/
theorem exists_isSobolevCompletion_line (k : ℕ) :
    ∃ e : (ℝ ∙ axis) →ₗ[ℝ] ℝ,
      spheres.IsNormCompletion k (ℝ ∙ axis) ℝ e ∧ ∀ a, e a = 0 → a = 0 := by
  obtain ⟨h0, htop⟩ := sobolevNormSq_axis k
  have hne : axis ≠ 0 := fun e => by
    have := congrFun (congrFun (congrFun (congrFun e (false, false)) 0) Fin.elim0) 2
    change (1 : ℝ) = 0 at this
    exact one_ne_zero this
  let φ := (LinearEquiv.toSpanNonzeroSingleton ℝ _ axis hne).symm
  let m := Real.sqrt (spheres.sobolevNormSq k axis).toReal
  have hm : 0 < m := Real.sqrt_pos.2 (ENNReal.toReal_pos h0 htop)
  refine ⟨m • φ.toLinearMap, ⟨Function.Surjective.denseRange fun y => ⟨φ.symm (y / m), ?_⟩,
    fun a => ?_⟩, fun a ha => φ.injective ?_⟩
  · simp [mul_div_cancel₀ _ hm.ne']
  · obtain ⟨t, rfl⟩ := φ.symm.surjective a
    have e : ((φ.symm t : ℝ ∙ axis) : spheres.Index → TensorField 0) = t • axis := rfl
    rw [e, sobolevNormSq_smul]
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.ofReal_mul (sq_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htop, mul_comm]
  · simpa [hm.ne'] using ha

/-! ### The Sobolev space of index zero of orbifold functions on the two spheres -/

theorem exists_rep (x : OnePoint ℂ × OnePoint ℂ) : ∃ (i : spheres.Index) (r : Coord),
    spheres.coverChart i r = x ∧ ∀ s, |r s| ≤ 1 := by
  have hsphere : ∀ z : OnePoint ℂ, ∃ b a, affine b a = z ∧ Complex.normSq a ≤ 1 := by
    intro z
    induction z using OnePoint.rec with
    | infty => exact ⟨true, 0, by simp [affine, flip_zero], by simp⟩
    | coe a =>
      rcases le_total (Complex.normSq a) 1 with h | h
      · exact ⟨false, a, rfl, h⟩
      · have ha : a ≠ 0 := fun e => by simp [e] at h; linarith
        exact ⟨true, a⁻¹, by simp [affine, flip_coe (inv_ne_zero ha)], by
          rw [Complex.normSq_inv]; exact inv_le_one_of_one_le₀ h⟩
  obtain ⟨b, a, ha, ha1⟩ := hsphere x.1
  obtain ⟨b', c, hc, hc1⟩ := hsphere x.2
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = c := ⟨_, Complex.cpow_nat_inv_pow c two_ne_zero⟩
  have hw1 : Complex.normSq w ≤ 1 := by
    rw [← hw, map_pow] at hc1
    nlinarith [Complex.normSq_nonneg w]
  rw [Complex.normSq_apply] at ha1 hw1
  refine ⟨(b, b'), point a w, ?_, ?_⟩
  · change chart (b, b') (branchedCover (point a w)) = x
    simp only [chart, complexA_cover, complexW_cover]
    rw [show complexA (point a w) = a from rfl, show complexW (point a w) = w from rfl, hw]
    exact Prod.ext ha hc
  · intro s
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    fin_cases s <;> simp [point] <;>
      nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im, mul_self_nonneg w.re,
        mul_self_nonneg w.im]

/-- A function on the orbifold charts, read at a chosen point over each point of `X`. -/
def descend (q : spheres.Index → Coord → ℝ) (x : OnePoint ℂ × OnePoint ℂ) : ℝ :=
  q (exists_rep x).choose (exists_rep x).choose_spec.choose

/-- A function on the orbifold charts has one value over each point off the surface. -/
def Agrees (q : spheres.Index → Coord → ℝ) : Prop :=
  ∀ i j r r', spheres.coverChart i r = spheres.coverChart j r' →
    spheres.coverChart i r ∉ surface → q i r = q j r'

theorem descend_eq {q : spheres.Index → Coord → ℝ} (hq : Agrees q) {i : spheres.Index} {r : Coord}
    (hS : spheres.coverChart i r ∉ surface) : descend q (spheres.coverChart i r) = q i r := by
  have h := (exists_rep (spheres.coverChart i r)).choose_spec.choose_spec.1
  exact hq _ _ _ _ h (by rw [h]; exact hS)

theorem isOpenMap_coverChart (i : spheres.Index) : IsOpenMap (spheres.coverChart i) := by
  have hsq : IsOpenMap fun w : ℂ => w ^ 2 := by
    refine (AnalyticOnNhd.is_constant_or_isOpenMap fun w _ => by fun_prop).resolve_left ?_
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [← h0] at h1
    norm_num at h1
  have hp : IsOpenMap fun y : Coord => (complexA y, complexW y) := by
    refine IsOpenMap.of_inverse (f' := fun p : ℂ × ℂ => point p.1 p.2) ?_ ?_ point_complex
    · exact continuous_pi fun s => by fin_cases s <;> simp [point] <;> fun_prop
    · exact fun p => by simp [complexA, complexW, point]
  have e : spheres.coverChart i =
      Prod.map (affine i.1) (affine i.2 ∘ fun w => w ^ 2) ∘
        fun y => (complexA y, complexW y) := by
    funext y
    change chart i (branchedCover y) = _
    simp [chart, complexA_cover, complexW_cover]
  rw [e]
  exact ((isOpenEmbedding_affine i.1).isOpenMap.prodMap
    ((isOpenEmbedding_affine i.2).isOpenMap.comp hsq)).comp hp

theorem isClosed_surface : IsClosed surface :=
  (isClosed_singleton.union isClosed_singleton).preimage continuous_snd

theorem continuous_coverChart (i : spheres.Index) : Continuous (spheres.coverChart i) := by
  refine Continuous.prodMk ?_ ?_
  · simp only [complexA_cover]
    exact (isOpenEmbedding_affine i.1).continuous.comp (coe_clmA ▸ clmA.continuous)
  · simp only [complexW_cover]
    exact (isOpenEmbedding_affine i.2).continuous.comp ((coe_clmW ▸ clmW.continuous).pow 2)

theorem continuousOn_descend {q : spheres.Index → Coord → ℝ} (hq : Agrees q)
    (hc : ∀ i, Continuous (q i)) : ContinuousOn (descend q) surfaceᶜ := by
  intro x hx
  obtain ⟨i, r, rfl, -⟩ := exists_rep x
  refine ContinuousAt.continuousWithinAt ?_
  refine Filter.Tendsto.mono_left ?_ ((isOpenMap_coverChart i).nhds_le r)
  rw [Filter.tendsto_map'_iff, descend_eq hq hx]
  refine (hc i).continuousAt.tendsto.congr' ?_
  exact Filter.eventually_of_mem
    ((isClosed_surface.isOpen_compl.preimage (continuous_coverChart i)).mem_nhds hx)
    fun s hs => (descend_eq hq hs).symm

theorem volume_compl :
    spheres.volume surfaceᶜ ≠ 0 ∧ spheres.volume surfaceᶜ ≠ ⊤ := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have hn : spheres.sobolevNormSq 0 axis = spheres.volume surfaceᶜ := by
    simp [ConeBundle.sobolevNormSq, energy_axis]
  exact hn ▸ sobolevNormSq_axis 0

theorem integrableOn_descend {q : spheres.Index → Coord → ℝ} (hq : Agrees q)
    (hc : ∀ i, Continuous (q i)) :
    @IntegrableOn _ _ (borel _) _ _ (descend q) surfaceᶜ spheres.volume := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  have hK : IsCompact (Set.univ.pi fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  choose C hC using fun i => hK.exists_bound_of_continuousOn (hc i).continuousOn
  have hfin : Fintype spheres.Index := inferInstanceAs (Fintype (Bool × Bool))
  refine IntegrableOn.of_bound volume_compl.2.lt_top
    ((continuousOn_descend hq hc).aestronglyMeasurable isClosed_surface.isOpen_compl.measurableSet)
    (∑ i, |C i|) ((ae_restrict_iff' isClosed_surface.isOpen_compl.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => ?_))
  obtain ⟨i, r, rfl, hr⟩ := exists_rep x
  rw [descend_eq hq hx]
  exact ((hC i r fun s _ => abs_le.1 (hr s)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- The scalar product of two functions or, for `l ≠ 0`, of their differentials in the metric. -/
def levelProd : ℕ → (spheres.Index → TensorField 0) → (spheres.Index → TensorField 0) →
    spheres.Index → Coord → ℝ
  | 0, a, b, i, r => a i r Fin.elim0 ⬝ᵥ b i r Fin.elim0
  | _ + 1, a, b, i, r => ((gram r)⁻¹ * Matrix.of fun μ ν : Fin 4 =>
      partialDeriv μ (fun y => a i y Fin.elim0) r ⬝ᵥ
        partialDeriv ν (fun y => b i y Fin.elim0) r).trace

theorem contDiff_component (a : spheres.forms 0) (i : spheres.Index) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun r => a.1 i r Fin.elim0 :=
  contDiff_pi.2 fun s => contDiffOn_univ.1 (a.2.1 i Fin.elim0 s)

theorem inv_gram (r : Coord) : (gram r)⁻¹ = Matrix.diagonal ![(factor (complexA r))⁻¹,
    (factor (complexA r))⁻¹, (factor (complexW r))⁻¹, (factor (complexW r))⁻¹] :=
  inv_eq_right_inv (by
    rw [gram, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext s
    fin_cases s <;> simp [(factor_pos _).ne'])

theorem continuous_levelProd (l : ℕ) (a b : spheres.forms 0) (i : spheres.Index) :
    Continuous (levelProd l a.1 b.1 i) := by
  cases l with
  | zero =>
    show Continuous fun r => ∑ t, a.1 i r Fin.elim0 t * b.1 i r Fin.elim0 t
    exact continuous_finsetSum _ fun t _ => ((continuous_apply t).comp
      (contDiff_component a i).continuous).mul
        ((continuous_apply t).comp (contDiff_component b i).continuous)
  | succ l =>
    have hd : ∀ (c : spheres.forms 0) (μ : Fin 4),
        Continuous fun r => partialDeriv μ (fun y => c.1 i y Fin.elim0) r := fun c μ =>
      ((contDiff_component c i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hf : ∀ L : Coord →L[ℝ] ℂ, Continuous fun r => (factor (L r))⁻¹ := fun L => by
      refine Continuous.inv₀ ?_ fun r => (factor_pos _).ne'
      exact continuous_const.div ((continuous_const.add
        (Complex.continuous_normSq.comp L.continuous)).pow 2) fun r => pow_ne_zero _ (by
          have := Complex.normSq_nonneg (L r)
          linarith)
    have hA := hf clmA
    have hW := hf clmW
    rw [coe_clmA] at hA
    rw [coe_clmW] at hW
    show Continuous fun r => levelProd (l + 1) a.1 b.1 i r
    simp only [levelProd, Matrix.trace, Matrix.diag, inv_gram, diagonal_mul, of_apply]
    refine continuous_finsetSum _ fun μ _ => Continuous.mul ?_
      (continuous_finsetSum _ fun t _ => ((continuous_apply t).comp (hd a μ)).mul
        ((continuous_apply t).comp (hd b μ)))
    fin_cases μ
    exacts [hA, hA, hW, hW]

theorem levelProd_comm (l : ℕ) (a b : spheres.Index → TensorField 0) :
    levelProd l a b = levelProd l b a := by
  funext i r
  cases l with
  | zero => exact dotProduct_comm _ _
  | succ l =>
    simp only [levelProd, Matrix.trace, Matrix.diag, inv_gram, diagonal_mul, of_apply,
      dotProduct_comm]

theorem levelProd_nonneg (l : ℕ) (a : spheres.Index → TensorField 0) (i : spheres.Index)
    (r : Coord) : 0 ≤ levelProd l a a i r := by
  cases l with
  | zero =>
    show 0 ≤ ∑ t, a i r Fin.elim0 t * a i r Fin.elim0 t
    exact Finset.sum_nonneg fun t _ => mul_self_nonneg _
  | succ l =>
    simp only [levelProd, Matrix.trace, Matrix.diag, inv_gram, diagonal_mul, of_apply]
    refine Finset.sum_nonneg fun μ _ => mul_nonneg ?_
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    fin_cases μ <;> exact inv_nonneg.2 (factor_pos _).le

theorem levelProd_add (l : ℕ) (a b c : spheres.forms 0) :
    levelProd l (a.1 + b.1) c.1 = levelProd l a.1 c.1 + levelProd l b.1 c.1 := by
  funext i r
  cases l with
  | zero => exact add_dotProduct _ _ _
  | succ l =>
    have hd : ∀ μ, partialDeriv μ (fun y => (a.1 + b.1) i y Fin.elim0) r =
        partialDeriv μ (fun y => a.1 i y Fin.elim0) r +
          partialDeriv μ (fun y => b.1 i y Fin.elim0) r := fun μ => by
      simp only [partialDeriv, Pi.add_apply]
      rw [fderiv_fun_add ((contDiff_component a i).differentiable (by simp)).differentiableAt
        ((contDiff_component b i).differentiable (by simp)).differentiableAt]
      rfl
    simp only [Pi.add_apply, levelProd, Matrix.trace, Matrix.diag, inv_gram, diagonal_mul,
      of_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [← mul_add, ← add_dotProduct, ← hd]
      rfl

theorem levelProd_smul (l : ℕ) (t : ℝ) (a c : spheres.forms 0) :
    levelProd l (t • a.1) c.1 = t • levelProd l a.1 c.1 := by
  funext i r
  cases l with
  | zero => exact smul_dotProduct t (a.1 i r Fin.elim0) (c.1 i r Fin.elim0)
  | succ l =>
    have hd : ∀ μ, partialDeriv μ (fun y => (t • a.1) i y Fin.elim0) r =
        t • partialDeriv μ (fun y => a.1 i y Fin.elim0) r := fun μ => by
      simp only [partialDeriv, Pi.smul_apply]
      rw [fderiv_fun_const_smul
        ((contDiff_component a i).differentiable (by simp)).differentiableAt]
      rfl
    simp only [Pi.smul_apply, levelProd, Matrix.trace, Matrix.diag, inv_gram, diagonal_mul,
      of_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [smul_eq_mul, mul_left_comm, ← smul_eq_mul t, ← smul_dotProduct, ← hd]
      rfl

theorem agrees_levelProd (l : ℕ) (a b : spheres.forms 0) : Agrees (levelProd l a.1 b.1) := by
  intro i j r r' h hS
  obtain ⟨U, φ, Q, hQ, hU, hrU, rfl, hφ, hall⟩ := exists_lift_frames h
  have hQQ : Qᵀ * Q = 1 := by
    rcases hQ with rfl | rfl
    · simp
    · simp [halfTurn, diagonal_transpose, diagonal_mul_diagonal]
      funext s
      fin_cases s <;> simp
  have hdot : ∀ v w : Fin 3 → ℝ, Q *ᵥ v ⬝ᵥ Q *ᵥ w = v ⬝ᵥ w := fun v w => by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hQQ, vecMul_one]
  have key : ∀ c : spheres.forms 0, ∀ᶠ s in nhds r,
      c.1 j (φ s) Fin.elim0 = Q *ᵥ c.1 i s Fin.elim0 := fun c =>
    Filter.eventually_of_mem (Filter.inter_mem (hU.mem_nhds hrU)
      ((isClosed_surface.isOpen_compl.preimage (continuous_coverChart i)).mem_nhds hS))
      fun s hs => by
        have := c.2.2.2.2 i j U φ hU (Set.subset_univ _) (Set.mapsTo_univ _ _) hφ
          (fun q hq => (hall q hq).1) s hs.1 hs.2 Fin.elim0
        simp [Unique.eq_default (Fin.elim0 : Fin 0 → Fin 4)] at this ⊢
        rw [this, (hall s hs.1).2.2.1 hs.2]
        rfl
  cases l with
  | zero =>
    simp only [levelProd]
    rw [(key a).self_of_nhds, (key b).self_of_nhds, hdot]
  | succ l =>
    have hd : DifferentiableAt ℝ φ r :=
      (hφ.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)
    have hder : ∀ (c : spheres.forms 0) (μ : Fin 4),
        Q *ᵥ partialDeriv μ (fun y => c.1 i y Fin.elim0) r =
          ∑ ρ, jacobian φ r ρ μ • partialDeriv ρ (fun y => c.1 j y Fin.elim0) (φ r) := by
      intro c μ
      have hcj : DifferentiableAt ℝ (fun y => c.1 j y Fin.elim0) (φ r) :=
        ((contDiff_component c j).differentiable (by simp)).differentiableAt
      have hci : DifferentiableAt ℝ (fun y => c.1 i y Fin.elim0) r :=
        ((contDiff_component c i).differentiable (by simp)).differentiableAt
      have h1 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
        (f₁ := (fun y => c.1 j y Fin.elim0) ∘ φ)
        (f := (Matrix.mulVecLin Q).toContinuousLinearMap ∘ fun y => c.1 i y Fin.elim0) (key c)
      rw [fderiv_comp r hcj hd,
        ((Matrix.mulVecLin Q).toContinuousLinearMap.hasFDerivAt.comp r hci.hasFDerivAt).fderiv]
        at h1
      have h2 := congrArg (fun L : Coord →L[ℝ] Fin 3 → ℝ => L (Pi.single μ 1)) h1
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply] at h2
      simp only [partialDeriv, jacobian, of_apply, ← h2, ← map_smul, ← map_sum]
      exact congrArg _ (pi_eq_sum_univ' (fderiv ℝ φ r (Pi.single μ 1)))
    set J := jacobian φ r
    have hP : (Matrix.of fun μ ν : Fin 4 => partialDeriv μ (fun y => a.1 i y Fin.elim0) r ⬝ᵥ
        partialDeriv ν (fun y => b.1 i y Fin.elim0) r) =
        Jᵀ * (Matrix.of fun μ ν : Fin 4 =>
          partialDeriv μ (fun y => a.1 j y Fin.elim0) (φ r) ⬝ᵥ
            partialDeriv ν (fun y => b.1 j y Fin.elim0) (φ r)) * J := by
      ext μ ν
      simp only [of_apply]
      rw [← hdot, hder, hder]
      simp only [Matrix.mul_apply, of_apply, transpose_apply, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hJ : IsUnit J.det := (hall r hrU).2.1.ne'.isUnit
    have hG : Jᵀ * gram (φ r) * J = gram r := (hall r hrU).2.2.2
    simp only [levelProd]
    rw [hP, ← hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (J⁻¹)ᵀ, ← transpose_mul, mul_nonsing_inv _ hJ, transpose_one, one_mul,
      trace_mul_comm]
    simp only [mul_assoc, mul_nonsing_inv _ hJ, mul_one]

theorem length_eq_levelProd (a : spheres.Index → TensorField 0) {l : ℕ} (hl : l ≤ 1)
    (i : spheres.Index) (r : Coord) :
    tensorLengthSq (spheres.metric i r)
      (iterCovDeriv (spheres.metric i) (spheres.connection i) (a i) l r) / (0 : ℕ).factorial =
        levelProd l a a i r := by
  rcases l with - | l
  · simp [iterCovDeriv, tensorLengthSq, levelProd,
      Unique.eq_default (Fin.elim0 : Fin 0 → Fin 4)]
  · obtain rfl : l = 0 := by omega
    change tensorLengthSq (gram r) (covDeriv gram (fun _ => 0) (a i) r) / _ = _
    unfold tensorLengthSq
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp only [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp fun v : Fin 1 → Fin 4 => (_ : ℝ)]
    simp [levelProd, covDeriv, inv_gram, Matrix.trace, Matrix.diagonal_apply]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [show Fin.tail (uniqueElim μ : Fin 1 → Fin 4) = (Fin.elim0 : Fin 0 → Fin 4) from
        Subsingleton.elim _ _]

theorem energy_eq_levelProd (a : spheres.forms 0) {l : ℕ} (hl : l ≤ 1)
    {x : OnePoint ℂ × OnePoint ℂ} (hx : x ∉ surface) :
    spheres.energyDensity l a.1 x = ENNReal.ofReal (descend (levelProd l a.1 a.1) x) := by
  refine le_antisymm (iSup_le fun i => iSup_le fun r => iSup_le fun _ => iSup_le fun e => ?_) ?_
  · subst e
    rw [descend_eq (agrees_levelProd l a a) hx, length_eq_levelProd a.1 hl]
  · obtain ⟨i, r, rfl, -⟩ := exists_rep x
    refine le_iSup_of_le i (le_iSup_of_le r (le_iSup_of_le trivial (le_iSup_of_le rfl ?_)))
    rw [descend_eq (agrees_levelProd l a a) hx, length_eq_levelProd a.1 hl]

/-- The smooth orbifold functions on the two spheres, to carry their product of index `k`. -/
def LevelSpace (_k : ℕ) : Type := spheres.forms 0

instance (k : ℕ) : AddCommGroup (LevelSpace k) := inferInstanceAs (AddCommGroup (spheres.forms 0))

instance (k : ℕ) : Module ℝ (LevelSpace k) := inferInstanceAs (Module ℝ (spheres.forms 0))

/-- The product of index `k` of smooth orbifold functions, for `k ≤ 1`: the sum of the `L²`
products of the functions and, for `k = 1`, of their differentials. -/
@[reducible]
def levelCore (k : ℕ) : PreInnerProductSpace.Core ℝ (LevelSpace k) :=
  letI : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  let v : LevelSpace k → spheres.forms 0 := id
  have hint : ∀ l (a b : LevelSpace k), IntegrableOn (descend (levelProd l (v a).1 (v b).1))
      surfaceᶜ spheres.volume := fun l a b =>
    integrableOn_descend (agrees_levelProd l (v a) (v b)) (continuous_levelProd l (v a) (v b))
  { inner := fun a b => ∑ l ∈ Finset.range (k + 1),
      ∫ x in surfaceᶜ, descend (levelProd l (v a).1 (v b).1) x ∂spheres.volume
    conj_inner_symm := fun a b => by simp [levelProd_comm _ (v b).1]
    re_inner_nonneg := fun a => by
      simp only [RCLike.re_to_real]
      exact Finset.sum_nonneg fun l _ => integral_nonneg fun x => levelProd_nonneg l _ _ _
    add_left := fun a b c => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_add (hint l a c) (hint l b c)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrFun (congrFun (levelProd_add l (v a) (v b) (v c)) _) _)
    smul_left := fun a b t => by
      simp only [conj_trivial, Finset.mul_sum, ← integral_const_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrFun (congrFun (levelProd_smul l t (v a) (v b)) _) _) }

/-- The orbifold functions on the two spheres have Sobolev spaces of index zero and one, in
which they are not all zero. -/
theorem exists_isSobolevCompletion {k : ℕ} (hk : k ≤ 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : spheres.forms 0 →ₗ[ℝ] H), spheres.IsSobolevCompletion 0 k H e ∧ e ≠ 0 := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  let _ : PreInnerProductSpace.Core ℝ (LevelSpace k) := levelCore k
  let _ : SeminormedAddCommGroup (LevelSpace k) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ (LevelSpace k) := InnerProductSpace.ofCore (levelCore k)
  let f : spheres.forms 0 →ₗ[ℝ] UniformSpace.Completion (LevelSpace k) :=
    { toFun := fun a => UniformSpace.Completion.coe' (α := LevelSpace k) a
      map_add' := fun a b => UniformSpace.Completion.coe_add (α := LevelSpace k) a b
      map_smul' := fun c a => UniformSpace.Completion.coe_smul (X := LevelSpace k) c a }
  have key : ∀ a : spheres.forms 0,
      ENNReal.ofReal (‖f a‖ ^ 2) = spheres.sobolevNormSq k a.1 := by
    intro a
    have hc : ∀ c : LevelSpace k,
        ‖(c : UniformSpace.Completion (LevelSpace k))‖ ^ 2 = inner ℝ c c :=
      fun c => by rw [UniformSpace.Completion.norm_coe, real_inner_self_eq_norm_sq]
    have hn : ‖f a‖ ^ 2 = ∑ l ∈ Finset.range (k + 1),
        ∫ x in surfaceᶜ, descend (levelProd l a.1 a.1) x ∂spheres.volume :=
      hc a
    rw [hn, ENNReal.ofReal_sum_of_nonneg (f := fun l => ∫ x in surfaceᶜ,
        descend (levelProd l a.1 a.1) x ∂spheres.volume) fun l _ =>
      integral_nonneg fun x => levelProd_nonneg l _ _ _, ConeBundle.sobolevNormSq]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrableOn_descend (agrees_levelProd l a a) (continuous_levelProd l a a))
      (Filter.Eventually.of_forall fun x => levelProd_nonneg l _ _ _)]
    exact setLIntegral_congr_fun isClosed_surface.isOpen_compl.measurableSet fun x hx =>
      (energy_eq_levelProd a ((Finset.mem_range_succ_iff.1 hl).trans hk) hx).symm
  refine ⟨_, inferInstance, inferInstance, inferInstance, f,
    ⟨UniformSpace.Completion.denseRange_coe (α := LevelSpace k), key⟩, fun h => ?_⟩
  have h0 := key ⟨axis, axis_mem_forms⟩
  simp [h] at h0
  exact (sobolevNormSq_axis k).1 h0.symm

/-! ### Uniqueness and the dependence on the index -/

/-- Two Sobolev spaces of the same index are isometric by exactly one map that respects the
forms. -/
theorem isometryEquiv_existsUnique {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {T : Set Y} (C : ConeBundle Y T) {p k : ℕ} {H H' : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {e : C.forms p →ₗ[ℝ] H} {e' : C.forms p →ₗ[ℝ] H'} (h : C.IsSobolevCompletion p k H e)
    (h' : C.IsSobolevCompletion p k H' e') :
    ∃! f : H ≃ₗᵢ[ℝ] H', ∀ a, f (e a) = e' a := by
  have hn : ∀ a, ‖e' a‖ = ‖e a‖ := norm_eq C h' h
  have hex : ∃ c, ∀ a, ‖e' a‖ ≤ c * ‖e a‖ := ⟨1, fun a => by rw [one_mul, hn]⟩
  let g : H →L[ℝ] H' := e'.extendOfNorm e
  have hg : ∀ a, g (e a) = e' a := LinearMap.extendOfNorm_eq h.1 hex
  have hiso : ∀ x, ‖g x‖ = ‖x‖ := fun x => congrFun
    (h.1.equalizer g.continuous.norm continuous_norm (funext fun a => by simp [hg, hn])) x
  let gi : H →ₗᵢ[ℝ] H' := ⟨g.toLinearMap, hiso⟩
  have hsurj : Function.Surjective gi := by
    have hcl : IsClosed (Set.range gi) := gi.isometry.isClosedEmbedding.isClosed_range
    intro y
    have hsub : Set.range e' ⊆ Set.range gi := by
      rintro _ ⟨a, rfl⟩
      exact ⟨e a, hg a⟩
    exact closure_minimal hsub hcl (h'.1 y)
  refine ⟨LinearIsometryEquiv.ofSurjective gi hsurj, hg, fun f hf => ?_⟩
  refine LinearIsometryEquiv.ext fun x => congrFun (h.1.equalizer f.continuous g.continuous
    (funext fun a => (hf a).trans (hg a).symm)) x

/-- The zero map is the Sobolev space of no index of the functions on the two spheres. -/
theorem zero_not_isSobolevCompletion (k : ℕ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    ¬ spheres.IsSobolevCompletion 0 k H (0 : spheres.forms 0 →ₗ[ℝ] H) :=
  not_isSobolevCompletion_zero spheres ⟨axis, axis_mem_forms⟩ (sobolevNormSq_axis k).1

/-- The function on the two spheres which is the height of the first along the axis. -/
def heightAxis : spheres.forms 0 := by
  refine ⟨fun (i : Bool × Bool) r _ => height i.1 (complexA r) • ![(0 : ℝ), 0, 1],
    fun i idx s => ?_, fun i x hx => absurd trivial hx, fun _ _ _ σ => ?_,
    fun i j U φ _ _ _ _ hl r hr _ idx => ?_⟩
  · have hd : ∀ r : Coord, (1 : ℝ) + Complex.normSq (complexA r) ≠ 0 := fun r => by
      linarith [Complex.normSq_nonneg (complexA r)]
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun r : Coord => Complex.normSq (complexA r) := by
      simp only [Complex.normSq_apply, complexA]
      fun_prop
    refine ContDiff.contDiffOn ?_
    simp only [Pi.smul_apply, smul_eq_mul, height]
    split_ifs
    · exact (hc.div (contDiff_const.add hc) hd).mul contDiff_const
    · exact (contDiff_const.div (contDiff_const.add hc) hd).mul contDiff_const
  · rw [Subsingleton.elim σ 1]; simp
  · simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
      one_smul]
    have e : height j.1 (complexA (φ r)) = height i.1 (complexA r) := by
      refine height_eq ?_
      have := congrArg Prod.fst (hl r hr)
      change affine j.1 (complexA (branchedCover (φ r))) =
        affine i.1 (complexA (branchedCover r)) at this
      rwa [complexA_cover, complexA_cover] at this
    rw [e]
    change _ = frames i j r (φ r) *ᵥ _
    unfold frames
    split_ifs
    · rw [one_mulVec]
    · funext s; fin_cases s <;> simp [halfTurn, mulVec_diagonal]

theorem energy_heightAxis (r : Coord) (h0 : 1 < r 0) (h0' : r 0 < 2) (h1 : |r 1| < 1) :
    ENNReal.ofReal (1 / 1296) ≤
      spheres.energyDensity 1 heightAxis.1 (spheres.coverChart ((false, false) : Bool × Bool) r) := by
  refine le_iSup_of_le ((false, false) : Bool × Bool)
    (le_iSup_of_le r (le_iSup_of_le trivial (le_iSup_of_le rfl ?_)))
  refine ENNReal.ofReal_le_ofReal ?_
  have hval : ∀ (s : Fin 4) (idx : Fin 0 → Fin 4), partialDeriv s
      (fun y : Coord => (heightAxis.1 ((false, false) : Bool × Bool) y idx)) r =
      (if s = 0 then -(2 * r 0) / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2 else
        if s = 1 then -(2 * r 1) / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2 else 0) •
          ![(0 : ℝ), 0, 1] := by
    intro s idx
    have hp := fun t : Fin 4 => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) t r
    have hne : (1 : ℝ) + (r 0 * r 0 + r 1 * r 1) ≠ 0 := by
      linarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1)]
    have hD := ((((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).const_add 1)
    have hf := (HasFDerivAt.smul_const ((hasDerivAt_inv hne).comp_hasFDerivAt r hD)
      ![(0 : ℝ), 0, 1])
    have e : (fun y : Coord => (heightAxis.1 ((false, false) : Bool × Bool) y idx)) =
        fun y => ((1 + (y 0 * y 0 + y 1 * y 1))⁻¹) • ![(0 : ℝ), 0, 1] := by
      funext y
      simp [heightAxis, height, complexA, Complex.normSq_apply]
    have hf' : HasFDerivAt (fun y : Coord => (1 + (y 0 * y 0 + y 1 * y 1))⁻¹ • ![(0 : ℝ), 0, 1])
        _ r := hf
    rw [partialDeriv, e, hf'.fderiv]
    fin_cases s <;> simp <;> ring_nf <;> simp
  have hA : 1 / 4 ≤ (factor (complexA r))⁻¹ := by
    rw [one_div]
    refine inv_anti₀ (factor_pos _) (div_le_self (by norm_num) ?_)
    nlinarith [Complex.normSq_nonneg (complexA r)]
  have hW : 0 ≤ (factor (complexW r))⁻¹ := inv_nonneg.2 (factor_pos _).le
  have hinv : (gram r)⁻¹ = Matrix.diagonal ![(factor (complexA r))⁻¹, (factor (complexA r))⁻¹,
      (factor (complexW r))⁻¹, (factor (complexW r))⁻¹] :=
    inv_eq_right_inv (by
      rw [gram, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext s
      fin_cases s <;> simp [(factor_pos _).ne'])
  have key : tensorLengthSq (spheres.metric ((false, false) : Bool × Bool) r)
      (iterCovDeriv (spheres.metric ((false, false) : Bool × Bool))
        (spheres.connection ((false, false) : Bool × Bool))
        (heightAxis.1 ((false, false) : Bool × Bool)) 1 r) =
      (factor (complexA r))⁻¹ *
        ((2 * r 0 / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2) ^ 2 +
          (2 * r 1 / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2) ^ 2) := by
    change tensorLengthSq (gram r) (covDeriv gram (fun _ => 0)
      (heightAxis.1 ((false, false) : Bool × Bool)) r) = _
    unfold tensorLengthSq
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp only [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp fun v : Fin 1 → Fin 4 => (_ : ℝ)]
    simp [covDeriv, hval, hinv, Fin.sum_univ_four, Matrix.diagonal_apply]
    ring
  rw [key, Nat.factorial_zero, Nat.cast_one, div_one]
  have hlo : 1 / 18 ≤ 2 * r 0 / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2 := by
    have hr1 : r 1 * r 1 ≤ 1 := by nlinarith [abs_lt.1 h1]
    have hS : 1 + (r 0 * r 0 + r 1 * r 1) ≤ 6 := by nlinarith
    have hpos : 0 < 1 + (r 0 * r 0 + r 1 * r 1) := by
      linarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1)]
    rw [le_div_iff₀ (pow_pos hpos 2)]
    nlinarith [mul_self_nonneg (r 0), mul_self_nonneg (r 1)]
  have hsq : (1 / 18) ^ 2 ≤ (2 * r 0 / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlo 2
  nlinarith [sq_nonneg (2 * r 1 / (1 + (r 0 * r 0 + r 1 * r 1)) ^ 2)]

/-- The derivative of the height of the first sphere at the point `1`, along the real axis. -/
theorem partialDeriv_height_one :
    partialDeriv 0 (fun y : Coord => height false (complexA y)) (point 1 1) = -(1 / 2) := by
  have hp := fun t : Fin 4 =>
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) t (point 1 1)
  have hne : (1 : ℝ) + ((point 1 1) 0 * (point 1 1) 0 + (point 1 1) 1 * (point 1 1) 1) ≠ 0 := by
    simp [point]
  have hD := (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).const_add 1
  have hf := (hasDerivAt_inv hne).comp_hasFDerivAt (point 1 1) hD
  have e : (fun y : Coord => height false (complexA y)) =
      fun y => (1 + (y 0 * y 0 + y 1 * y 1))⁻¹ := by
    funext y
    simp [height, complexA, Complex.normSq_apply]
  have hf' : HasFDerivAt (fun y : Coord => (1 + (y 0 * y 0 + y 1 * y 1))⁻¹) _ (point 1 1) := hf
  rw [partialDeriv, e, hf'.fderiv]
  simp [point]
  norm_num

/-- The connection enters the derivatives in the norm: for the connection `d height` along the
axis, the first energy of a constant section across the axis is not zero, although its plain
derivatives vanish. -/
theorem energy_twisted :
    twistedSpheres.energyDensity 1 (fun _ _ (_ : Fin 0 → Fin 4) => ![(1 : ℝ), 0, 0])
      (twistedSpheres.coverChart ((false, false) : Bool × Bool) (point 1 1)) ≠ 0 := by
  let i : twistedSpheres.Index := ((false, false) : Bool × Bool)
  intro h
  have hle : ENNReal.ofReal (tensorLengthSq (twistedSpheres.metric i (point 1 1))
      (iterCovDeriv (twistedSpheres.metric i) (twistedSpheres.connection i)
        (fun _ (_ : Fin 0 → Fin 4) => ![(1 : ℝ), 0, 0]) 1 (point 1 1)) / (0 : ℕ).factorial) ≤
      twistedSpheres.energyDensity 1 (fun _ _ (_ : Fin 0 → Fin 4) => ![(1 : ℝ), 0, 0])
        (twistedSpheres.coverChart i (point 1 1)) :=
    le_iSup_of_le i (le_iSup_of_le (point 1 1)
      (le_iSup_of_le trivial (le_iSup_of_le rfl le_rfl)))
  rw [h] at hle
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  refine absurd hle (not_le.2 (div_pos ?_ (by simp)))
  have hinv : (gram (point 1 1))⁻¹ = Matrix.diagonal
      ![(factor (complexA (point 1 1)))⁻¹, (factor (complexA (point 1 1)))⁻¹,
        (factor (complexW (point 1 1)))⁻¹, (factor (complexW (point 1 1)))⁻¹] :=
    inv_eq_right_inv (by
      rw [gram, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext s
      fin_cases s <;> simp [(factor_pos _).ne'])
  change 0 < tensorLengthSq (gram (point 1 1)) (covDeriv gram
    (fun r μ => partialDeriv μ (fun y => height false (complexA y)) r • ![(0 : ℝ), 0, 1])
    (fun _ (_ : Fin 0 → Fin 4) => ![(1 : ℝ), 0, 0]) (point 1 1))
  simp only [tensorLengthSq, hinv]
  rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  simp only [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp fun v : Fin 1 → Fin 4 => (_ : ℝ)]
  have h0 : (0 : ℝ) < (factor (complexA (point 1 1)))⁻¹ := inv_pos.2 (factor_pos _)
  have h2 : (0 : ℝ) ≤ (factor (complexW (point 1 1)))⁻¹ := (inv_pos.2 (factor_pos _)).le
  simp [covDeriv, partialDeriv, Fin.sum_univ_four, Matrix.diagonal_apply, cross_apply]
  rw [show fderiv ℝ (fun y : Coord => height false (complexA y)) (point 1 1) (Pi.single 0 1) =
    -(1 / 2) from partialDeriv_height_one]
  nlinarith [mul_nonneg h0.le (mul_self_nonneg (fderiv ℝ (fun y : Coord => height false (complexA y))
      (point 1 1) (Pi.single 1 1))),
    mul_nonneg h2 (mul_self_nonneg (fderiv ℝ (fun y : Coord => height false (complexA y))
      (point 1 1) (Pi.single 2 1))),
    mul_nonneg h2 (mul_self_nonneg (fderiv ℝ (fun y : Coord => height false (complexA y))
      (point 1 1) (Pi.single 3 1)))]

/-- The index matters: no map is the Sobolev space both of index zero and of index one. -/
theorem isSobolevCompletion_index (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : spheres.forms 0 →ₗ[ℝ] H) :
    ¬ (spheres.IsSobolevCompletion 0 0 H e ∧ spheres.IsSobolevCompletion 0 1 H e) := by
  rintro ⟨h0, h1⟩
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  have e0 := h0.2 heightAxis
  have e1 := h1.2 heightAxis
  rw [e0] at e1
  simp only [ConeBundle.sobolevNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.range_zero, Finset.sum_empty] at e0 e1
  have hfin : (∫⁻ x in surfaceᶜ, spheres.energyDensity 0 heightAxis.1 x ∂spheres.volume) ≠ ⊤ :=
    e0 ▸ ENNReal.ofReal_ne_top
  have hzero : (∫⁻ x in surfaceᶜ, spheres.energyDensity 1 heightAxis.1 x ∂spheres.volume) = 0 := by
    refine (ENNReal.add_right_inj hfin).1 ?_
    rw [add_zero]
    exact e1.symm
  let W : Set Coord := {r | 1 < r 0 ∧ r 0 < 2 ∧ |r 1| < 1 ∧ 1 < r 2}
  have hW : IsOpen W := by
    refine (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt (continuous_apply 1).abs continuous_const).inter
          (isOpen_lt continuous_const (continuous_apply 2))))
  let V := spheres.coverChart ((false, false) : Bool × Bool) '' W
  have hV : IsOpen V := isOpenMap_coverChart _ W hW
  have hVS : V ⊆ surfaceᶜ := by
    rintro _ ⟨r, hr, rfl⟩ he
    have := (affine_mem (b := false)).1 he
    rw [complexW_cover, pow_eq_zero_iff two_ne_zero, complexW_eq_zero] at this
    linarith [hr.2.2.2, this.1]
  have hle : ENNReal.ofReal (1 / 1296) * spheres.volume V ≤ 0 :=
    calc ENNReal.ofReal (1 / 1296) * spheres.volume V
        = ∫⁻ _ in V, ENNReal.ofReal (1 / 1296) ∂spheres.volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in V, spheres.energyDensity 1 heightAxis.1 x ∂spheres.volume := by
          refine setLIntegral_mono' hV.measurableSet ?_
          rintro _ ⟨r, hr, rfl⟩
          exact energy_heightAxis r hr.1 hr.2.1 hr.2.2.1
      _ ≤ ∫⁻ x in surfaceᶜ, spheres.energyDensity 1 heightAxis.1 x ∂spheres.volume :=
          lintegral_mono_set hVS
      _ = 0 := hzero
  have hvol : spheres.volume V = 0 := by
    simpa using (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hle)).resolve_left
      (by simp)
  let i₀ : spheres.Index := ((false, false) : Bool × Bool)
  have hc : chartMeasure (spheres.coverChart i₀) (spheres.coverDomain i₀) (spheres.metric i₀) V = 0 :=
    nonpos_iff_eq_zero.1 (hvol ▸ le_iSup (fun i =>
      chartMeasure (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i)) i₀ V)
  have hm : Measurable (spheres.coverChart i₀) := by
    refine (Continuous.prodMk ?_ ?_).measurable
    · simp only [complexA_cover]
      exact (isOpenEmbedding_affine _).continuous.comp (coe_clmA ▸ clmA.continuous)
    · simp only [complexW_cover]
      exact (isOpenEmbedding_affine _).continuous.comp ((coe_clmW ▸ clmW.continuous).pow 2)
  have hdet : ∀ r : Coord, 0 < (gram r).det := fun r => by
    rw [gram, det_diagonal]
    exact Finset.prod_pos fun s _ => by fin_cases s <;> exact factor_pos _
  rw [chartMeasure, Measure.map_apply hm hV.measurableSet,
    withDensity_apply _ (hm hV.measurableSet)] at hc
  have hsub : ∫⁻ r in W, ENNReal.ofReal (Real.sqrt (gram r).det / 2) = 0 := by
    refine nonpos_iff_eq_zero.1 (le_trans (lintegral_mono_set (t := spheres.coverChart i₀ ⁻¹' V)
      fun r hr => ?_) (le_of_eq ?_))
    · exact (⟨r, hr, rfl⟩ : spheres.coverChart i₀ r ∈ V)
    · simpa [ConeBundle.coverDomain, spheres] using hc
  have hmeas : Measurable fun r : Coord => ENNReal.ofReal (Real.sqrt (gram r).det / 2) := by
    simp only [gram, det_diagonal, Fin.prod_univ_four, factor, Complex.normSq_apply, complexA,
      complexW, Matrix.cons_val]
    fun_prop
  rw [setLIntegral_eq_zero_iff hW.measurableSet hmeas] at hsub
  have h2 : (volume : Measure Coord) W = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hsub.mono fun r hr hmem => by
      have := hr hmem
      simp only [ENNReal.ofReal_eq_zero] at this
      linarith [Real.sqrt_pos.2 (hdet r)])
  exact (hW.measure_pos volume ⟨![3 / 2, 0, 2, 0], by norm_num, by norm_num, by simp,
    show (1 : ℝ) < 2 by norm_num⟩).ne' h2

/-! ### The value of the norm on the two spheres -/

section Value

open scoped Real ContDiff Topology

/-- The points with both complex coordinates nonzero, which lie in all four orbifold charts. -/
def generic : Set Coord := {r | complexA r ≠ 0 ∧ complexW r ≠ 0}

theorem measurableSet_generic : MeasurableSet generic := by
  have h : generic = clmA ⁻¹' {0}ᶜ ∩ clmW ⁻¹' {0}ᶜ := by
    ext r; simp [generic, coe_clmA, coe_clmW]
  rw [h]
  exact ((measurableSet_singleton 0).compl.preimage clmA.continuous.measurable).inter
    ((measurableSet_singleton 0).compl.preimage clmW.continuous.measurable)

theorem generic_ae_eq_univ : (generic : Set Coord) =ᵐ[volume] (Set.univ : Set Coord) := by
  rw [ae_eq_univ]
  refine measure_mono_null (t := {r : Coord | r 0 = 0} ∪ {r : Coord | r 2 = 0}) ?_
    (measure_union_null ?_ ?_)
  · intro r hr
    simp only [generic, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hr
    rcases hr with h | h
    · exact Or.inl (congrArg Complex.re h : (complexA r).re = (0 : ℂ).re)
    · exact Or.inr (congrArg Complex.re h : (complexW r).re = (0 : ℂ).re)
  · rw [volume_pi]; exact Measure.pi_hyperplane _ _ _
  · rw [volume_pi]; exact Measure.pi_hyperplane _ _ _

/-- The change from the first orbifold chart to the chart `i`. -/
def toChart (i : Bool × Bool) : Coord → Coord := move (false, false) i 1

theorem complexA_toChart (i : Bool × Bool) (r : Coord) :
    complexA (toChart i r) = change' false i.1 (complexA r) := Complex.ext rfl rfl

theorem complexW_toChart (i : Bool × Bool) (r : Coord) :
    complexW (toChart i r) = change' false i.2 (complexW r) := by
  rw [toChart, show complexW (move (false, false) i 1 r) =
    1 * change' false i.2 (complexW r) from Complex.ext rfl rfl, one_mul]

theorem toChart_toChart (i : Bool × Bool) (r : Coord) : toChart i (toChart i r) = r := by
  have h : ∀ (b : Bool) (a : ℂ), change' false b (change' false b a) = a := by
    intro b a; cases b <;> simp [change']
  rw [← point_complex (toChart i (toChart i r)), complexA_toChart, complexW_toChart,
    complexA_toChart, complexW_toChart, h, h, point_complex]

theorem toChart_mem_generic (i : Bool × Bool) {r : Coord} (hr : r ∈ generic) :
    toChart i r ∈ generic := by
  have h : ∀ (b : Bool) (a : ℂ), a ≠ 0 → change' false b a ≠ 0 := by
    intro b a ha; cases b <;> simp [change', ha]
  exact ⟨complexA_toChart i r ▸ h _ _ hr.1, complexW_toChart i r ▸ h _ _ hr.2⟩

theorem coverChart_toChart (i : Bool × Bool) {r : Coord} (hr : r ∈ generic) :
    spheres.coverChart i (toChart i r) =
      spheres.coverChart ((false, false) : Bool × Bool) r := by
  change chart i _ = chart _ _
  refine Prod.ext ?_ ?_
  · simp only [chart, complexA_cover, complexA_toChart]
    exact affine_change (.inr hr.1)
  · simp only [chart, complexW_cover, complexW_toChart]
    have e : change' false i.2 (complexW r) ^ 2 = change' false i.2 (complexW r ^ 2) := by
      cases i.2 <;> simp [change']
    rw [e]
    exact affine_change (.inr (pow_ne_zero 2 hr.2))

theorem differentiableAt_toChart (i : Bool × Bool) {r : Coord} (hr : r ∈ generic) :
    DifferentiableAt ℝ (toChart i) r :=
  (contDiffAt_move (.inr hr.1) (.inr hr.2)).differentiableAt (by simp)

/-- The measure density of an orbifold chart of the two spheres. -/
def density (r : Coord) : ℝ≥0∞ :=
  ENNReal.ofReal (factor (complexA r) * factor (complexW r) / 2)

theorem density_toChart (i : Bool × Bool) {r : Coord} (hr : r ∈ generic) :
    ENNReal.ofReal |(fderiv ℝ (toChart i) r).det| * density (toChart i r) = density r := by
  have hd : (fderiv ℝ (toChart i) r).det = (jacobian (toChart i) r).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rw [LinearMap.toMatrix'_apply]
    simp [jacobian]
  rw [hd, toChart, jacobian_move (.inr hr.1) (.inr hr.2), det_blockJacobian, one_mul,
    abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)), density,
    ← ENNReal.ofReal_mul (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
  rw [← toChart, complexA_toChart, complexW_toChart, density]
  congr 1
  rw [← factor_change (b := false) (b' := i.1) (.inr hr.1),
    ← factor_change (b := false) (b' := i.2) (.inr hr.2)]
  ring

/-- The first orbifold chart. -/
abbrev firstChart : spheres.Index := ((false, false) : Bool × Bool)

theorem measurable_coverChart (i : spheres.Index) :
    @Measurable Coord (OnePoint ℂ × OnePoint ℂ) _ (borel _) (spheres.coverChart i) := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  refine (Continuous.prodMk ?_ ?_).measurable
  · simp only [complexA_cover]
    exact (isOpenEmbedding_affine _).continuous.comp (coe_clmA ▸ clmA.continuous)
  · simp only [complexW_cover]
    exact (isOpenEmbedding_affine _).continuous.comp ((coe_clmW ▸ clmW.continuous).pow 2)

theorem chartMeasure_apply (i : spheres.Index) {V : Set (OnePoint ℂ × OnePoint ℂ)}
    (hV : MeasurableSet[borel _] V) :
    @chartMeasure _ (borel _) (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i) V =
      ∫⁻ r in spheres.coverChart i ⁻¹' V, density r := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have hm := measurable_coverChart i
  rw [chartMeasure, Measure.map_apply hm hV, withDensity_apply _ (hm hV)]
  have hg : ∀ r : Coord, Real.sqrt (gram r).det = factor (complexA r) * factor (complexW r) := by
    intro r
    rw [gram, det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    rw [show factor (complexA r) * factor (complexA r) * factor (complexW r) *
      factor (complexW r) = (factor (complexA r) * factor (complexW r)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (factor_pos _).le (factor_pos _).le)]
  simp [ConeBundle.coverDomain, spheres, hg, density]

/-- The orbifold charts of the two spheres give one measure. -/
theorem chartMeasure_eq (i : Bool × Bool) :
    @chartMeasure _ (borel _) (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i) =
      @chartMeasure _ (borel _) (spheres.coverChart firstChart)
        (spheres.coverDomain firstChart)
        (spheres.metric firstChart) := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  refine Measure.ext fun V hV => ?_
  refine (chartMeasure_apply i hV).trans (Eq.trans ?_ (chartMeasure_apply firstChart hV).symm)
  set P := spheres.coverChart firstChart ⁻¹' V
  have hae : ∀ Q : Set Coord, Q =ᵐ[volume] (Q ∩ generic : Set Coord) := fun Q => by
    simpa using ((ae_eq_refl Q).inter generic_ae_eq_univ).symm
  have himg : toChart i '' (P ∩ generic) = spheres.coverChart i ⁻¹' V ∩ generic := by
    ext r
    constructor
    · rintro ⟨q, ⟨hq, hg⟩, rfl⟩
      exact ⟨by rw [Set.mem_preimage, coverChart_toChart i hg]; exact hq,
        toChart_mem_generic i hg⟩
    · rintro ⟨hr, hg⟩
      refine ⟨toChart i r, ⟨?_, toChart_mem_generic i hg⟩, toChart_toChart i r⟩
      have h := coverChart_toChart i (toChart_mem_generic i hg)
      rw [toChart_toChart] at h
      change spheres.coverChart firstChart (toChart i r) ∈ V
      exact (congrArg (· ∈ V) h).mp hr
  have hP : MeasurableSet (P ∩ generic) :=
    ((measurable_coverChart _) hV).inter measurableSet_generic
  rw [setLIntegral_congr (hae _), setLIntegral_congr (hae P), ← himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP
      (fun x hx => (differentiableAt_toChart i hx.2).hasFDerivAt.hasFDerivWithinAt)
      fun a _ b _ h => by rw [← toChart_toChart i a, h, toChart_toChart]]
  exact setLIntegral_congr_fun hP fun x hx => density_toChart i hx.2

/-- The area of the round sphere in an affine coordinate is `4π`. -/
theorem lintegral_factor : ∫⁻ a : ℂ, ENNReal.ofReal (factor a) = ENNReal.ofReal (4 * π) := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  let h : ℝ → ℝ := fun s => 4 * s / (1 + s ^ 2) ^ 2
  have e : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      ENNReal.ofReal (factor (Complex.polarCoord.symm p)) = ENNReal.ofReal (h p.1) * 1 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    rw [smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hp1.le, factor,
      Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, sq_abs]
    congr 1
    simp only [h]
    ring
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e]
  have ht : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π := rfl
  rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun s : ℝ => ENNReal.ofReal (h s)) (g := fun _ : ℝ => (1 : ℝ≥0∞))
      (by fun_prop) aemeasurable_const]
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -2 * (1 + s ^ 2)⁻¹) (h s) s := by
    intro s
    have hne : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_pow 2 s).const_add 1).inv hne).const_mul (-2 : ℝ)).congr_deriv ?_
    simp only [h]
    field_simp
    ring
  have hl : Filter.Tendsto (fun s : ℝ => -2 * (1 + s ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (Filter.tendsto_atTop_add_const_left _ 1
      (Filter.tendsto_pow_atTop (α := ℝ) two_ne_zero))).const_mul (-2 : ℝ)
    simpa using this
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ h s := fun s hs => by
    have : 0 < s := hs
    simp only [h]; positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hpos hl
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpos)),
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hpos hl,
    setLIntegral_const, Real.volume_Ioo, one_mul, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem measurePreserving_complex :
    MeasurePreserving (fun r : Coord => (complexA r, complexW r)) volume volume := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ)
    (finSumFinEquiv (m := 2) (n := 2))).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  have h3 := Complex.volume_preserving_equiv_pi.symm
  have h := (h3.prod h3).comp (h2.comp h1)
  rw [← Measure.volume_eq_prod] at h
  have hfun : (fun r : Coord => (complexA r, complexW r)) =
      (Prod.map ⇑Complex.measurableEquivPi.symm ⇑Complex.measurableEquivPi.symm ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin 2 => ℝ) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ)
          (finSumFinEquiv (m := 2) (n := 2))).symm) := by
    funext r
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
      simp [complexA, complexW, Complex.measurableEquivPi, MeasurableEquiv.piCongrLeft,
        MeasurableEquiv.sumPiEquivProdPi] <;> rfl
  rw [hfun]
  exact h

/-- The value of the volume: `4π` times half of `4π`. -/
theorem volume_compl_eq : spheres.volume surfaceᶜ = ENNReal.ofReal (8 * π ^ 2) := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have : BorelSpace (OnePoint ℂ × OnePoint ℂ) := ⟨rfl⟩
  have hv : spheres.volume = chartMeasure (spheres.coverChart firstChart)
      (spheres.coverDomain firstChart)
      (spheres.metric firstChart) :=
    le_antisymm (iSup_le fun i => (chartMeasure_eq i).le)
      (le_iSup (fun i : spheres.Index =>
        chartMeasure (spheres.coverChart i) (spheres.coverDomain i) (spheres.metric i))
        firstChart)
  have hS : MeasurableSet surfaceᶜ := isClosed_surface.isOpen_compl.measurableSet
  rw [hv]
  refine (chartMeasure_apply firstChart hS).trans ?_
  have hae : spheres.coverChart firstChart ⁻¹' surfaceᶜ =ᵐ[volume]
      (Set.univ : Set Coord) := by
    refine ae_eq_univ.2 (measure_mono_null ?_ (ae_eq_univ.1 generic_ae_eq_univ))
    intro r hr hg
    refine hr fun hm => hg.2 ?_
    have h0 := (affine_mem (b := false)).1 hm
    rwa [complexW_cover, pow_eq_zero_iff two_ne_zero] at h0
  rw [setLIntegral_congr hae, Measure.restrict_univ]
  have hF : Measurable fun a : ℂ => ENNReal.ofReal (factor a) := by
    simp only [factor, Complex.normSq_apply]
    fun_prop
  have e : density = fun r => (fun z : ℂ × ℂ => ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (factor z.1) * ENNReal.ofReal (factor z.2))) (complexA r, complexW r) := by
    funext r
    simp only [density]
    rw [← ENNReal.ofReal_mul (factor_pos _).le, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [e, measurePreserving_complex.lintegral_comp (f := fun z : ℂ × ℂ => ENNReal.ofReal (1 / 2) *
      (ENNReal.ofReal (factor z.1) * ENNReal.ofReal (factor z.2)))
      (((hF.comp measurable_fst).mul (hF.comp measurable_snd)).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod,
    lintegral_prod_mul hF.aemeasurable hF.aemeasurable, lintegral_factor,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- A value: in every Sobolev space the axis has squared length `8π²`, the orbifold volume of the
two spheres, the second one counted with one half on its branched double cover. -/
theorem norm_axis_eq (k : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : spheres.forms 0 →ₗ[ℝ] H) (h : spheres.IsSobolevCompletion 0 k H e) :
    ‖e ⟨axis, axis_mem_forms⟩‖ ^ 2 = 8 * π ^ 2 := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have hn : spheres.sobolevNormSq k axis = ENNReal.ofReal (8 * π ^ 2) := by
    simp only [ConeBundle.sobolevNormSq, energy_axis]
    rw [Finset.sum_eq_single 0] <;> simp +contextual [volume_compl_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).1
    ((h.2 ⟨axis, axis_mem_forms⟩).trans hn)

/-! ### A 2-form: the area of the first sphere along the axis -/

/-- The alternating symbol of the first two coordinates. -/
def areaSymbol (idx : Fin 2 → Fin 4) : ℝ :=
  (if idx 0 = 0 ∧ idx 1 = 1 then 1 else 0) - (if idx 0 = 1 ∧ idx 1 = 0 then 1 else 0)

theorem sum_areaSymbol (g : Fin 4 → Fin 4 → ℝ) :
    ∑ idx : Fin 2 → Fin 4, g (idx 0) (idx 1) * areaSymbol idx = g 0 1 - g 1 0 := by
  rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  simp [areaSymbol, Fin.sum_univ_four]
  ring

/-- The area form of the round first sphere along the axis of the half turn, in each chart. -/
def areaTensor : spheres.Index → TensorField 2 :=
  fun _ r idx => (factor (complexA r) * areaSymbol idx) • ![(0 : ℝ), 0, 1]

/-- The area form along the axis is an orbifold 2-form. -/
theorem areaTensor_mem_forms : areaTensor ∈ spheres.forms 2 := by
  refine ⟨fun i idx s => ?_, fun i x hx => absurd trivial hx, fun i x idx σ => ?_,
    fun i j U φ hU _ _ hφ hl r hr _ idx => ?_⟩
  · refine ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun r : Coord => 1 + Complex.normSq (complexA r) := by
      simp only [Complex.normSq_apply, complexA]
      fun_prop
    simp only [areaTensor, Pi.smul_apply, smul_eq_mul, factor]
    exact ((contDiff_const.div (h1.pow 2) fun x =>
      pow_ne_zero _ (by linarith [Complex.normSq_nonneg (complexA x)])).mul contDiff_const).mul
      contDiff_const
  · have key : areaSymbol (idx ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * areaSymbol idx := by
      obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
      · simp
      · simp [areaSymbol, and_comm, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [areaTensor, key, smul_smul]
    congr 1
    ring
  · obtain ⟨c, hc, hca⟩ : ∃ c : ℂ, Complex.normSq c * factor (complexA (φ r)) = factor (complexA r) ∧
        ∀ μ, complexA (fun ν => jacobian φ r ν μ) = c * complexA (Pi.single μ 1) := by
      have heq : ∀ q ∈ U, complexA (φ q) = change' i.1 j.1 (complexA q) ∧
          (i.1 = j.1 ∨ complexA q ≠ 0) := by
        intro q hq
        have h := congrArg Prod.fst (hl q hq)
        change affine j.1 (complexA (branchedCover (φ q))) =
          affine i.1 (complexA (branchedCover q)) at h
        rw [complexA_cover, complexA_cover] at h
        exact eq_change h.symm
      refine ⟨changeDeriv i.1 j.1 (complexA r), ?_, fun μ => ?_⟩
      · rw [(heq r hr).1]
        exact factor_change (heq r hr).2
      · have hd : HasFDerivAt φ (fderiv ℝ φ r) r :=
          ((hφ.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
        have h1 : HasFDerivAt (fun q => clmA (φ q)) (clmA.comp (fderiv ℝ φ r)) r :=
          clmA.hasFDerivAt.comp r hd
        have hder := hasDerivAt_change (heq r hr).2
        have h2' : HasFDerivAt (change' i.1 j.1) _ (clmA r) :=
          (congrFun coe_clmA r).symm ▸ hder.complexToReal_fderiv
        have h2 := h2'.comp r clmA.hasFDerivAt
        have he : (fun q => clmA (φ q)) =ᶠ[nhds r] change' i.1 j.1 ∘ clmA :=
          Filter.eventually_of_mem (hU.mem_nhds hr) fun q hq => by
            simp [coe_clmA, (heq q hq).1]
        have := congrArg (fun L : Coord →L[ℝ] ℂ => L (Pi.single μ 1))
          (h1.unique (h2.congr_of_eventuallyEq he))
        simpa [coe_clmA, jacobian] using this
    simp only [areaTensor, Fin.prod_univ_two, smul_smul, ← Finset.sum_smul]
    have hsum : ∑ idx' : Fin 2 → Fin 4, jacobian φ r (idx' 0) (idx 0) *
        jacobian φ r (idx' 1) (idx 1) * (factor (complexA (φ r)) * areaSymbol idx') =
        factor (complexA r) * areaSymbol idx := by
      calc _ = factor (complexA (φ r)) * ∑ idx' : Fin 2 → Fin 4,
            jacobian φ r (idx' 0) (idx 0) * jacobian φ r (idx' 1) (idx 1) * areaSymbol idx' := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sum_areaSymbol (fun a b => jacobian φ r a (idx 0) * jacobian φ r b (idx 1)), ← hc]
          have hre := fun μ => congrArg Complex.re (hca μ)
          have him := fun μ => congrArg Complex.im (hca μ)
          simp only [complexA, Complex.mul_re, Complex.mul_im] at hre him
          rw [hre (idx 0), hre (idx 1), him (idx 0), him (idx 1), Complex.normSq_apply]
          simp only [areaSymbol, Pi.single_apply]
          generalize idx 0 = a
          generalize idx 1 = b
          fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;> simp
    rw [hsum, Matrix.mulVec_smul]
    congr 1
    change _ = frames i j r (φ r) *ᵥ _
    unfold frames
    split_ifs
    · rw [one_mulVec]
    · funext s; fin_cases s <;> simp [halfTurn, mulVec_diagonal]

/-- The area form has length one at every point of every chart. -/
theorem length_areaTensor (i : spheres.Index) (r : Coord) :
    tensorLengthSq (spheres.metric i r) (areaTensor i r) / (2 : ℕ).factorial = 1 := by
  have hinv : (gram r)⁻¹ = Matrix.diagonal ![(factor (complexA r))⁻¹, (factor (complexA r))⁻¹,
      (factor (complexW r))⁻¹, (factor (complexW r))⁻¹] :=
    inv_eq_right_inv (by
      rw [gram, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext s
      fin_cases s <;> simp [(factor_pos _).ne'])
  have hne := (factor_pos (complexA r)).ne'
  change tensorLengthSq (gram r)
    (fun idx => (factor (complexA r) * areaSymbol idx) • ![(0 : ℝ), 0, 1]) / _ = 1
  simp only [tensorLengthSq, hinv]
  rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp fun v => _, Fintype.sum_prod_type]
  simp [areaSymbol, Fin.sum_univ_four, Fin.prod_univ_two, Matrix.diagonal, dotProduct,
    Fin.sum_univ_three, Nat.factorial]
  field_simp


/-- The energy density of index zero of the area form is one: the length of a 2-form is the full
contraction divided by two. -/
theorem energyDensity_areaTensor (x : OnePoint ℂ × OnePoint ℂ) :
    spheres.energyDensity 0 areaTensor x = 1 := by
  refine le_antisymm (iSup_le fun i => iSup_le fun r => iSup_le fun _ => iSup_le fun _ => ?_) ?_
  · rw [show tensorLengthSq (spheres.metric i r) (iterCovDeriv (spheres.metric i)
      (spheres.connection i) (areaTensor i) 0 r) / (2 : ℕ).factorial = 1 from length_areaTensor i r]
    simp
  · obtain ⟨i, r, rfl, -⟩ := exists_rep x
    refine le_iSup_of_le i (le_iSup_of_le r (le_iSup_of_le trivial (le_iSup_of_le rfl ?_)))
    rw [show tensorLengthSq (spheres.metric i r) (iterCovDeriv (spheres.metric i)
      (spheres.connection i) (areaTensor i) 0 r) / (2 : ℕ).factorial = 1 from length_areaTensor i r]
    simp

/-- A value for 2-forms: in the Sobolev space of index zero the area form of the first sphere
along the axis has squared length `8π²`. -/
theorem norm_areaTensor_eq (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : spheres.forms 2 →ₗ[ℝ] H) (h : spheres.IsSobolevCompletion 2 0 H e) :
    ‖e ⟨areaTensor, areaTensor_mem_forms⟩‖ ^ 2 = 8 * π ^ 2 := by
  let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
  have hn : spheres.sobolevNormSq 0 areaTensor = ENNReal.ofReal (8 * π ^ 2) := by
    simp [ConeBundle.sobolevNormSq, energyDensity_areaTensor, volume_compl_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).1
    ((h.2 ⟨areaTensor, areaTensor_mem_forms⟩).trans hn)

/-- The zero map is the Sobolev space of no 2-forms of index zero. -/
theorem zero_not_isSobolevCompletion_two (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    ¬ spheres.IsSobolevCompletion 2 0 H (0 : spheres.forms 2 →ₗ[ℝ] H) := fun h => by
  have h0 := norm_areaTensor_eq H 0 h
  simp [Real.pi_ne_zero] at h0

end Value

end

end ConeSobolevSanity
