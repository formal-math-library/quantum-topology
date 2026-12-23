import Canon.NumberTheory.Automorphic.TraceFormula.InvariantLocal
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A circle acting on a Hilbert space with one-dimensional `K`-types

`SO(2) = ℝ/ℤ` acts on a Hilbert space `V` with an orthonormal basis `b_n`, `n ∈ ℤ`, by
`ρ(t) b_n = e^{2πint} b_n` (`rotation`). The `K`-finite vectors are the span of the `b_n`
(`kFinite`); the operators `b_n ↦ u_n b_n`, `|u_n| = 1`, preserve it (`diagonalUnit`).

In rank one, `R_B(ν) b_n = e^{iφ_n(ν(1))} b_n`, `R_B̄ = 1` give the `(G,M)`-family
`R_Q(ν)⁻¹ R_Q(ν + Λ)`, whose value at `Λ = 0` is `b_n ↦ φ_n'(ν(1)) b_n` (`gmFamilyValue_kTypeR`).
This operator is unbounded when the `φ_n'(ν(1))` are.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace ComplementaryLemmas.WeightedCharacter

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem orthonormal_rescale (b : HilbertBasis ι ℂ V) (u : ι → Circle) :
    Orthonormal ℂ fun i => (u i : ℂ) • b i := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  split_ifs with h
  · subst h
    rw [mul_one, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  · simp

theorem span_rescale (b : HilbertBasis ι ℂ V) (u : ι → Circle) :
    Submodule.span ℂ (Set.range b) ≤ Submodule.span ℂ (Set.range fun i => (u i : ℂ) • b i) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h : b i = ((u i)⁻¹ : Circle) • ((u i : ℂ) • b i) := by
    rw [Circle.smul_def, smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _),
      one_smul]
  rw [SetLike.mem_coe, h, Circle.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Bounded operators that agree on a Hilbert basis are equal. -/
theorem ext_basis (b : HilbertBasis ι ℂ V) {S T : V →L[ℂ] V} (h : ∀ i, S (b i) = T (b i)) :
    S = T := by
  refine ContinuousLinearMap.ext_on (s := Set.range b)
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  exact h i

/-- The `K`-finite vectors: the span of the basis. -/
abbrev kFinite (b : HilbertBasis ι ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range b)

theorem basis_mem_kFinite (b : HilbertBasis ι ℂ V) (i : ι) : b i ∈ kFinite b :=
  Submodule.subset_span ⟨i, rfl⟩

variable [CompleteSpace V]

/-- The Hilbert basis `u_i b_i`, `|u_i| = 1`. -/
def rescale (b : HilbertBasis ι ℂ V) (u : ι → Circle) : HilbertBasis ι ℂ V :=
  HilbertBasis.mk (orthonormal_rescale b u) <| by
    rw [← b.dense_span]
    exact Submodule.topologicalClosure_mono (span_rescale b u)

/-- The unitary operator `b_i ↦ u_i b_i`, `|u_i| = 1`. -/
def diagonal (b : HilbertBasis ι ℂ V) (u : ι → Circle) : V →L[ℂ] V :=
  ((b.repr.trans (rescale b u).repr.symm).toContinuousLinearEquiv : V →L[ℂ] V)

theorem diagonal_apply (b : HilbertBasis ι ℂ V) (u : ι → Circle) (i : ι) :
    diagonal b u (b i) = (u i : ℂ) • b i := by
  classical
  change (rescale b u).repr.symm (b.repr (b i)) = _
  rw [b.repr_self, (rescale b u).repr_symm_single, rescale, HilbertBasis.coe_mk]

theorem diagonal_mul (b : HilbertBasis ι ℂ V) (u v : ι → Circle) :
    diagonal b (u * v) = diagonal b u * diagonal b v :=
  ext_basis b fun i => by
    rw [mul_apply_eq_comp, diagonal_apply, diagonal_apply, map_smul, diagonal_apply,
      smul_smul, Pi.mul_apply, Circle.coe_mul, mul_comm]

theorem diagonal_one (b : HilbertBasis ι ℂ V) : diagonal b 1 = 1 :=
  ext_basis b fun i => by simp [diagonal_apply]

theorem diagonal_mem (b : HilbertBasis ι ℂ V) (u : ι → Circle) :
    ∀ v ∈ kFinite b, (diagonal b u : V →ₗ[ℂ] V) v ∈ kFinite b := fun v hv => by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [ContinuousLinearMap.coe_coe, diagonal_apply]
    exact Submodule.smul_mem _ _ (basis_mem_kFinite b i)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- `b_i ↦ u_i b_i`, `|u_i| = 1`, as an invertible operator on the `K`-finite vectors. -/
def diagonalUnit (b : HilbertBasis ι ℂ V) (u : ι → Circle) : (kFinite b →ₗ[ℂ] kFinite b)ˣ where
  val := (diagonal b u : V →ₗ[ℂ] V).restrict (diagonal_mem b u)
  inv := (diagonal b u⁻¹ : V →ₗ[ℂ] V).restrict (diagonal_mem b u⁻¹)
  val_inv := by
    ext v
    change diagonal b u (diagonal b u⁻¹ v) = v
    rw [← mul_apply_eq_comp, ← diagonal_mul, mul_inv_cancel, diagonal_one,
      one_apply_eq_self]
  inv_val := by
    ext v
    change diagonal b u⁻¹ (diagonal b u v) = v
    rw [← mul_apply_eq_comp, ← diagonal_mul, inv_mul_cancel, diagonal_one,
      one_apply_eq_self]

theorem coe_diagonalUnit_apply (b : HilbertBasis ι ℂ V) (u : ι → Circle) (v : kFinite b) :
    ((diagonalUnit b u : kFinite b →ₗ[ℂ] kFinite b) v : V) = diagonal b u v :=
  rfl

/-- `SO(2) = ℝ/ℤ`, written multiplicatively. -/
def SO2 : Type := Multiplicative UnitAddCircle

namespace SO2

instance : CommGroup SO2 := inferInstanceAs (CommGroup (Multiplicative UnitAddCircle))

instance : TopologicalSpace SO2 := inferInstanceAs (TopologicalSpace UnitAddCircle)

instance : MeasurableSpace SO2 := inferInstanceAs (MeasurableSpace UnitAddCircle)

/-- The angle in `ℝ/ℤ`. -/
def angle : SO2 →* Multiplicative UnitAddCircle := MonoidHom.id _

/-- The character `e^{2πint}`. -/
def character (n : ℤ) (t : SO2) : ℂ := fourier n (angle t).toAdd

/-- The Haar probability measure. -/
def haar : Measure SO2 := (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- `∫ e^{-2πimt} e^{2πint} dt = δ_{mn}`. -/
theorem integral_character (m n : ℤ) :
    ∫ t, character (-m) t * character n t ∂haar = if m = n then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (orthonormal_fourier (T := 1))) m n
  rw [ContinuousMap.inner_toLp] at h
  rw [← h]
  change ∫ t, fourier (-m) t * fourier n t ∂AddCircle.haarAddCircle = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [fourier_neg]
  exact mul_comm _ _

end SO2

/-- The representation `ρ(t) b_n = e^{2πint} b_n` of `SO(2)`. -/
def rotation (b : HilbertBasis ℤ ℂ V) : SO2 →* (V →L[ℂ] V) where
  toFun t := diagonal b fun n => AddCircle.toCircle (n • (SO2.angle t).toAdd)
  map_one' := by
    rw [← diagonal_one b]
    congr 1
    funext n
    simp
  map_mul' s t := by
    rw [← diagonal_mul]
    congr 1
    funext n
    simp [AddCircle.toCircle_add]

theorem rotation_apply (b : HilbertBasis ℤ ℂ V) (t : SO2) (n : ℤ) :
    rotation b t (b n) = SO2.character n t • b n :=
  diagonal_apply b _ n

/-- The coroots `Δ_B^∨ = 1`, `Δ_B̄^∨ = -1` of a group of rank one. -/
def coroots (q : Bool) (_ : Fin 1) : ℝ := if q then 1 else -1

/-- The normalised intertwining operators `R_B(ν) b_n = e^{iφ_n(ν(1))} b_n`, `R_B̄ = 1` on the
`K`-finite vectors. -/
def kTypeR (b : HilbertBasis ι ℂ V) (φ : ι → ℝ → ℝ) :
    Bool → (ℝ →L[ℝ] ℝ) → (kFinite b →ₗ[ℂ] kFinite b)ˣ
  | true, ν => diagonalUnit b fun n => Circle.exp (φ n (ν 1))
  | false, _ => 1

theorem inv_diagonalUnit_mul (b : HilbertBasis ι ℂ V) (u u' : ι → Circle) (v : kFinite b) :
    ((↑(diagonalUnit b u)⁻¹ * ↑(diagonalUnit b u') : Module.End ℂ (kFinite b)) v : V) =
      diagonal b (u⁻¹ * u') v := by
  rw [diagonal_mul]
  rfl

theorem kTypeR_family_apply (b : HilbertBasis ι ℂ V) (φ : ι → ℝ → ℝ) (q : Bool) (ν Λ : ℝ →L[ℝ] ℝ)
    (v : kFinite b) (c : ℂ) (n : ι) (hv : (v : V) = c • b n) :
    (TraceFormula.normalizedIntertwiningFamily (kTypeR b φ) ν q Λ v : V) =
      (if q then Complex.exp ((φ n (ν 1 + Λ 1) - φ n (ν 1) : ℝ) * Complex.I) else 1) • (v : V) := by
  cases q
  · simp [TraceFormula.normalizedIntertwiningFamily, kTypeR]
  · refine (inv_diagonalUnit_mul b (fun n => Circle.exp (φ n (ν 1)))
      (fun n => Circle.exp (φ n ((ν + Λ) 1))) v).trans ?_
    rw [hv, map_smul, diagonal_apply, smul_comm, Pi.mul_apply, Pi.inv_apply, ← Circle.exp_neg,
      ← Circle.exp_add, Circle.coe_exp, neg_add_eq_sub]
    rfl

theorem volume_parallelepiped_coroots (q : Bool) : volume (parallelepiped (coroots q)) = 1 := by
  cases q
  · have h : parallelepiped (coroots false) = Icc (-1) 0 := by
      ext x
      rw [mem_parallelepiped_iff]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        have h0' := h0 0
        have h1' := h1 0
        simp only [Pi.zero_apply, Pi.one_apply] at h0' h1'
        simp only [Fin.sum_univ_one, coroots, smul_eq_mul, mem_Icc]
        constructor <;> simp <;> linarith
      · intro hx
        refine ⟨fun _ => -x, ⟨fun _ => by simp; linarith [hx.2], fun _ => by simp; linarith [hx.1]⟩,
          by simp [coroots]⟩
    rw [h, Real.volume_Icc]
    norm_num
  · have h : parallelepiped (coroots true) = Icc 0 1 := by
      ext x
      rw [mem_parallelepiped_iff]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        have h0' := h0 0
        have h1' := h1 0
        simp only [Pi.zero_apply, Pi.one_apply] at h0' h1'
        simp only [Fin.sum_univ_one, coroots, smul_eq_mul, mem_Icc]
        constructor <;> simp <;> linarith
      · intro hx
        exact ⟨fun _ => x, ⟨fun _ => hx.1, fun _ => hx.2⟩, by simp [coroots]⟩
    rw [h, Real.volume_Icc]
    norm_num

theorem theta_coroots (q : Bool) (ν : ℝ →L[ℝ] ℝ) :
    (volume : Measure ℝ).thetaPolynomial (coroots q)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) =
      Complex.I * (if q then (ν 1 : ℂ) else -(ν 1 : ℂ)) := by
  rw [Measure.thetaPolynomial, volume_parallelepiped_coroots, Fin.prod_univ_one]
  cases q <;> simp [coroots]

/-- The `ν` off the hyperplanes. -/
def regular : Set (ℝ →L[ℝ] ℝ) := {ν | ∀ p, (volume : Measure ℝ).thetaPolynomial (coroots p)
  (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) ≠ 0}

theorem apply_one_ne_zero {ν : ℝ →L[ℝ] ℝ} (hν : ν ∈ regular) : ν 1 ≠ 0 := fun h => by
  have h1 := hν true
  rw [theta_coroots, h] at h1
  simp at h1

theorem mem_closure_regular : (0 : ℝ →L[ℝ] ℝ) ∈ closure regular := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨(ε / 2) • ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · rw [regular, Set.mem_ofPred_eq]
    intro p
    rw [theta_coroots]
    cases p <;> simp [hε.ne']
  · rw [dist_zero_left, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith

theorem tendsto_slope_exp {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    Tendsto (fun t : ℝ => (Complex.I * t)⁻¹ *
      (Complex.exp ((φ (x + t) - φ x : ℝ) * Complex.I) - 1)) (𝓝[≠] 0) (𝓝 (deriv φ x : ℝ)) := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((φ (x + t) - φ x : ℝ) * Complex.I))
      (Complex.I * (deriv φ x : ℝ)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => φ (x + t)) (deriv φ x) 0 :=
      HasDerivAt.comp_const_add x 0 (by rw [add_zero]; exact hφ.hasDerivAt)
    have h1 := ((h0.sub_const (φ x)).ofReal_comp.mul_const Complex.I).cexp
    simpa [mul_comm] using h1
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).div_const Complex.I
  rw [mul_div_cancel_left₀ _ Complex.I_ne_zero] at h2
  refine h2.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => ?_)
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  rw [slope_def_module]
  simp only [sub_zero, add_zero, sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- The `(G,M)`-family `c_B(Λ) = e^{i(φ(x + Λ(1)) - φ(x))}`, `c_B̄ = 1` has the value `φ'(x)` at
`0`. -/
theorem tendsto_gmFamily_exp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {φ : ℝ → ℝ}
    {x : ℝ} (hφ : DifferentiableAt ℝ φ x) (v : W) :
    Tendsto (fun Λ : ℝ →L[ℝ] ℝ => ∑ p, ((volume : Measure ℝ).thetaPolynomial (coroots p)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ Λ.toLinearMap ∘ₗ LinearMap.id)))⁻¹ •
        (if p then Complex.exp ((φ (x + Λ 1) - φ x : ℝ) * Complex.I) else 1) • v) (𝓝[regular] 0)
      (𝓝 (((deriv φ x : ℝ) : ℂ) • v)) := by
  have hT : Tendsto (fun ν : ℝ →L[ℝ] ℝ => ν 1) (𝓝[regular] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto'
      0 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ν hν =>
        apply_one_ne_zero hν⟩
  refine (((tendsto_slope_exp hφ).comp hT).smul_const v).congr' (eventually_nhdsWithin_of_forall
    fun ν hν => ?_)
  have h1 : (ν 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (apply_one_ne_zero hν)
  beta_reduce
  rw [Fintype.sum_bool, theta_coroots, theta_coroots]
  simp only [Function.comp_apply, ↓reduceIte, Bool.false_eq_true, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

/-- `R_M b_n = φ_n'(ν(1)) b_n`. -/
theorem gmFamilyValue_kTypeR (b : HilbertBasis ι ℂ V) (φ : ι → ℝ → ℝ) (ν : ℝ →L[ℝ] ℝ) (n : ι)
    (hφ : DifferentiableAt ℝ (φ n) (ν 1)) (v : kFinite b) (c : ℂ) (hv : (v : V) = c • b n) :
    TraceFormula.gmFamilyValue volume LinearMap.id coroots (fun q (Λ : ℝ →L[ℝ] ℝ) =>
      (TraceFormula.normalizedIntertwiningFamily (kTypeR b φ) ν q Λ v : V)) 0 =
      ((deriv (φ n) (ν 1) : ℝ) : ℂ) • (v : V) := by
  simp only [kTypeR_family_apply b φ _ ν _ v c n hv]
  have := mem_closure_iff_nhdsWithin_neBot.1 mem_closure_regular
  exact (tendsto_gmFamily_exp hφ (v : V)).limUnder_eq

/-- `L²(SO(2))`. -/
abbrev L2 : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

/-- `∫ e^{-2πimt} ρ(t) dt` is the projection to the line of `b_m`. -/
theorem integratedOperator_rotation (b : HilbertBasis ℤ ℂ V) (m n : ℤ) :
    Representation.integratedOperator (rotation b) SO2.haar (SO2.character (-m)) (b n) =
      (if m = n then 1 else 0 : ℂ) • b n := by
  simp only [Representation.integratedOperator, rotation_apply, smul_smul]
  rw [integral_smul_const, SO2.integral_character]

theorem integratedOperator_rotation_mem (b : HilbertBasis ℤ ℂ V) (m n : ℤ) :
    Representation.integratedOperator (rotation b) SO2.haar (SO2.character (-m)) (b n) ∈
      kFinite b := by
  rw [integratedOperator_rotation]
  exact Submodule.smul_mem _ _ (basis_mem_kFinite b n)

/-- `SO(2) × ℝ`, the group `SO(2)` with a central factor. -/
def CentralSO2 : Type := SO2 × Multiplicative ℝ

namespace CentralSO2

instance : CommGroup CentralSO2 := inferInstanceAs (CommGroup (SO2 × Multiplicative ℝ))

instance : TopologicalSpace CentralSO2 := inferInstanceAs (TopologicalSpace (SO2 × ℝ))

instance : MeasurableSpace CentralSO2 := inferInstanceAs (MeasurableSpace (SO2 × ℝ))

/-- `(t,z) ↦ t`. -/
def rotationPart : CentralSO2 →* SO2 := MonoidHom.fst SO2 (Multiplicative ℝ)

/-- `H_G(t,z) = z`. -/
def height : CentralSO2 →* Multiplicative ℝ := MonoidHom.snd SO2 (Multiplicative ℝ)

/-- `t ↦ (t,Z)`, the fibre of `H_G` over `Z`. -/
def fibre (Z : ℝ) (t : SO2) : CentralSO2 := (t, Multiplicative.ofAdd Z)

theorem rotationPart_fibre (Z : ℝ) (t : SO2) : rotationPart (fibre Z t) = t :=
  rfl

theorem height_fibre (Z : ℝ) (t : SO2) : (height (fibre Z t)).toAdd = Z :=
  rfl

/-- The Haar measure of `SO(2)` on the fibre of `H_G` over `Z`. -/
def haar (Z : ℝ) : Measure CentralSO2 := SO2.haar.map (fibre Z)

/-- The function `e^{2πint} g(z)`. -/
def weight (n : ℤ) (g : ℝ → ℂ) (x : CentralSO2) : ℂ :=
  SO2.character n (rotationPart x) * g (height x).toAdd

theorem integral_haar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (Z : ℝ)
    (F : CentralSO2 → W) : ∫ x, F x ∂haar Z = ∫ t, F (fibre Z t) ∂SO2.haar :=
  have h₀ : MeasurableEmbedding fun t : SO2 => (t, Z) := MeasurableEmbedding.id.prodMk_right Z
  have h : MeasurableEmbedding (fibre Z) := by
    unfold fibre
    exact h₀
  h.integral_map F

/-- For `f(t,z) = e^{-2πimt} g(z)` the operator of `f^Z` is `g(Z)` times the projection to the line
of `b_m`. -/
theorem integratedOperator_fibre (b : HilbertBasis ℤ ℂ V) (m : ℤ) (g : ℝ → ℂ) (Z : ℝ) (n : ℤ) :
    Representation.integratedOperator ((rotation b).comp rotationPart) (haar Z)
      ({x | (height x).toAdd = Z}.indicator (weight (-m) g)) (b n) =
      (g Z * if m = n then 1 else 0) • b n := by
  rw [Representation.integratedOperator, integral_haar]
  simp only [MonoidHom.comp_apply, rotation_apply, smul_smul, rotationPart_fibre]
  rw [integral_smul_const, ← SO2.integral_character, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Set.indicator_of_mem (show fibre Z t ∈ {x | (height x).toAdd = Z} from rfl), weight,
    rotationPart_fibre, height_fibre]
  ring

theorem integratedOperator_fibre_mem (b : HilbertBasis ℤ ℂ V) (m : ℤ) (g : ℝ → ℂ) (Z : ℝ) (n : ℤ) :
    Representation.integratedOperator ((rotation b).comp rotationPart) (haar Z)
      ({x | (height x).toAdd = Z}.indicator (weight (-m) g)) (b n) ∈ kFinite b := by
  rw [integratedOperator_fibre]
  exact Submodule.smul_mem _ _ (basis_mem_kFinite b n)

end CentralSO2

/-- The phase of the normalised intertwining operator of the spherical principal series of
`SL(2, ℝ)` on the vector of weight `2n`: there the operator is
`e^{iφ_n(ν)} = ∏_{j < |n|} (2j + 1 - iν) / (2j + 1 + iν)`. -/
def slTwoPhase (n : ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n.natAbs, -2 * Real.arctan (x / (2 * j + 1))

theorem hasDerivAt_slTwoPhase (n : ℤ) (x : ℝ) :
    HasDerivAt (slTwoPhase n)
      (-2 * ∑ j ∈ Finset.range n.natAbs, (2 * j + 1) / ((2 * j + 1) ^ 2 + x ^ 2)) x := by
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h0 : (0 : ℝ) < 2 * j + 1 := by positivity
  have h := (((hasDerivAt_id x).div_const (2 * j + 1 : ℝ)).arctan).const_mul (-2)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

/-- Lebesgue measure on `𝔞_M^* = Hom(ℝ, ℝ)`. -/
def dualVolume : Measure (ℝ →L[ℝ] ℝ) :=
  (volume : Measure ℝ).map (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ))

theorem integral_dualVolume {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : ℝ → W) :
    ∫ ν : ℝ →L[ℝ] ℝ, F (ν 1) ∂dualVolume = ∫ x, F x := by
  have he : MeasurableEmbedding (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)) :=
    ContinuousLinearMap.toSpanSingletonCLE.toHomeomorph.measurableEmbedding
  rw [dualVolume, he.integral_map]
  simp

end ComplementaryLemmas.WeightedCharacter
