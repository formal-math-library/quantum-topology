import Canon.Algebra.Vertex.OperatorFormalism
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Complex ConformalFieldTheory CFT MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

namespace OperatorFormalismSanity

/-- The plane, to be charted by `id` and `exp`. -/
def ExpLine : Type := ℂ

instance : TopologicalSpace ExpLine := inferInstanceAs (TopologicalSpace ℂ)

instance : ChartedSpace ℂ ExpLine where
  atlas := {OpenPartialHomeomorph.refl ℂ, Complex.expOpenPartialHomeomorph}
  chartAt _ := OpenPartialHomeomorph.refl ℂ
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_insert _ _

/-- The charts `id` and `exp` are holomorphic, with holomorphic inverses `id` and `log` on their
images. -/
lemma differentiable_atlas_expLine (e : OpenPartialHomeomorph ℂ ℂ)
    (he : e ∈ ({OpenPartialHomeomorph.refl ℂ, Complex.expOpenPartialHomeomorph} :
      Set (OpenPartialHomeomorph ℂ ℂ))) :
    Differentiable ℂ e ∧ DifferentiableOn ℂ e.symm e.target := by
  rcases he with rfl | rfl
  · exact ⟨differentiable_id, differentiableOn_id⟩
  · exact ⟨Complex.differentiable_exp,
      fun z hz => (differentiableAt_log (hz : z ∈ slitPlane)).differentiableWithinAt⟩

/-- The transitions of the `id`/`exp` atlas are holomorphic on their open domains. -/
lemma contDiffOn_transition_expLine (e e' : OpenPartialHomeomorph ℂ ℂ)
    (he : e ∈ ({OpenPartialHomeomorph.refl ℂ, Complex.expOpenPartialHomeomorph} :
      Set (OpenPartialHomeomorph ℂ ℂ)))
    (he' : e' ∈ ({OpenPartialHomeomorph.refl ℂ, Complex.expOpenPartialHomeomorph} :
      Set (OpenPartialHomeomorph ℂ ℂ))) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  refine DifferentiableOn.contDiffOn ?_ (e.symm ≫ₕ e').open_source
  rw [OpenPartialHomeomorph.coe_trans]
  exact (differentiable_atlas_expLine e' he').1.comp_differentiableOn
    ((differentiable_atlas_expLine e he).2.mono fun x hx => hx.1)

/-- The `id`/`exp` atlas is complex-analytic: every transition is holomorphic on its open
domain. -/
instance : IsManifold 𝓘(ℂ) ω ExpLine := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id_eq, Set.inter_univ, Function.id_comp, Function.comp_id]
  exact contDiffOn_transition_expLine e e' he he'

/-- The identity chart of `ExpLine`. -/
def reflChart : atlas ℂ ExpLine := ⟨OpenPartialHomeomorph.refl ℂ, Set.mem_insert _ _⟩

/-- The `exp` chart of `ExpLine`. -/
def expChart : atlas ℂ ExpLine :=
  ⟨Complex.expOpenPartialHomeomorph, Set.mem_insert_of_mem _ rfl⟩

/-- A chart of the plane given by a holomorphic map with holomorphic inverse lies in the analytic
maximal atlas. -/
lemma mem_maximalAtlas_plane (e : OpenPartialHomeomorph ℂ ℂ)
    (h₁ : DifferentiableOn ℂ e e.source) (h₂ : DifferentiableOn ℂ e.symm e.target) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  intro e' he'
  rw [chartedSpaceSelf_atlas] at he'
  subst he'
  simp only [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_trans]
  have key : ∀ f : OpenPartialHomeomorph ℂ ℂ, DifferentiableOn ℂ f f.source →
      DifferentiableOn ℂ f.symm f.target → f ∈ contDiffGroupoid ω 𝓘(ℂ) := by
    intro f hf hf'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, Set.preimage_id_eq, Set.inter_univ, Function.id_comp, Function.comp_id]
    exact ⟨hf.contDiffOn f.open_source, hf'.contDiffOn f.open_target⟩
  exact ⟨key _ h₂ (by simpa using h₁), key _ h₁ h₂⟩

/-- The hole `t = z⁻¹ = id` at `Q = 0` of the plane: the cap is the closed unit disc and the
boundary circle is `|t| = 1`. -/
def planeBoundary : BoundaryCoordinates ℂ 1 where
  point _ := 0
  coord _ := OpenPartialHomeomorph.refl ℂ
  coord_mem _ := IsManifold.subset_maximalAtlas (chartedSpaceSelf_atlas.2 rfl)
  point_mem _ := Set.mem_univ _
  coord_point _ := rfl
  closedBall_subset _ _ _ := Set.mem_univ _
  pairwise_disjoint i j h := (h (Subsingleton.elim i j)).elim

/-- The coordinate `t = z - 3` centred at `3` of the plane. -/
def shiftChart : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.addRight (-3 : ℂ)).toOpenPartialHomeomorph

lemma shiftChart_apply (x : ℂ) : shiftChart x = x - 3 := by
  simp [shiftChart, sub_eq_add_neg]

lemma shiftChart_symm_apply (x : ℂ) : shiftChart.symm x = x + 3 := by
  rw [shiftChart, Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.addRight_symm]
  simp

lemma shiftChart_source : shiftChart.source = Set.univ := by simp [shiftChart]

lemma shiftChart_target : shiftChart.target = Set.univ := by simp [shiftChart]

/-- The coordinates of `twoCaps`: `t` at `0` and `t - 3` at `3`. -/
def twoCapsCoord : Fin 2 → OpenPartialHomeomorph ℂ ℂ :=
  ![OpenPartialHomeomorph.refl ℂ, shiftChart]

lemma twoCapsCoord_image (i : Fin 2) :
    (twoCapsCoord i).symm '' Metric.closedBall 0 1 = Metric.closedBall (![0, 3] i) 1 := by
  fin_cases i
  · simp [twoCapsCoord]
  · ext x
    simp only [twoCapsCoord, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      shiftChart_symm_apply, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
      Complex.dist_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x - 3, hx, by ring⟩

/-- Two disjoint holes of the plane, the caps `|z| ≤ 1` and `|z - 3| ≤ 1`. -/
def twoCaps : BoundaryCoordinates ℂ 2 where
  point := ![0, 3]
  coord := twoCapsCoord
  coord_mem i := by
    fin_cases i
    · exact IsManifold.subset_maximalAtlas (chartedSpaceSelf_atlas.2 rfl)
    · refine mem_maximalAtlas_plane _ ?_ ?_
      · exact (differentiable_id.sub_const 3).differentiableOn.congr
          fun x _ => by simp [twoCapsCoord, shiftChart_apply]
      · exact (differentiable_id.add_const 3).differentiableOn.congr
          fun x _ => by simp [twoCapsCoord, shiftChart_symm_apply]
  point_mem i := by
    fin_cases i <;> simp [twoCapsCoord, shiftChart_source]
  coord_point i := by
    fin_cases i <;> simp [twoCapsCoord, shiftChart_apply]
  closedBall_subset i := by
    fin_cases i <;> simp [twoCapsCoord, shiftChart_target]
  pairwise_disjoint i j hij := by
    show Disjoint _ _
    rw [twoCapsCoord_image, twoCapsCoord_image]
    refine Metric.closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [Complex.dist_eq]
    · norm_num [Complex.dist_eq]
    · exact absurd rfl hij

/-- One configuration of weight `c`; every vertex operator takes the value `i`. -/
def constModel (c : NNReal) : PathIntegral Unit ℂ where
  Config := Unit
  measure := (c : ENNReal) • Measure.dirac ()
  vertex _ _ _ := I

/-- Every local operator acts on `H = ℂ` by `i`. -/
def constOp : Unit → ℂ → Module.End ℂ ℂ := fun _ _ => algebraMap ℂ (Module.End ℂ ℂ) I

/-- In `constModel c` the `n`-point function is `c · iⁿ`. -/
lemma nPointFunction_constModel (c : NNReal) {n : ℕ} (q : Fin n → Unit) (x : Fin n → ℂ) :
    nPointFunction (constModel c) q x = ((c : ℝ) : ℂ) * I ^ n := by
  show ∫ _ : Unit, ∏ _i : Fin n, I ∂((c : ENNReal) • Measure.dirac ()) = _
  rw [integral_smul_measure, integral_dirac, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.coe_toReal, Complex.real_smul]

/-- The radially ordered product of `n` operators of the model acts by `iⁿ`. -/
lemma constOp_prod_apply {n : ℕ} (q : Fin n → Unit) (z : Fin n → ℂ) (ψ : ℂ) :
    (List.ofFn fun i => constOp (q i) (z i)).prod ψ = I ^ n * ψ := by
  simp only [constOp, List.ofFn_const, List.prod_replicate, ← map_pow,
    Module.algebraMap_end_apply, smul_eq_mul]

/-- The radial quantization of `constModel 1`: `H = ℂ`, vacuum `1`, every operator `i`, and the
correlator of `n` insertions `iⁿ`. -/
def constRQ : RadialQuantization Unit ℂ where
  vacuum := 1
  norm_vacuum := norm_one
  op := constOp
  corr l := I ^ l.length
  corr_eq l _ _ := by
    simp only [constOp, List.map_const', List.length_mergeSort, List.prod_replicate, ← map_pow,
      Module.algebraMap_end_apply, smul_eq_mul, mul_one]
    simp

/-- Two configurations of weight `1`; every vertex operator takes the value `1` on one and `-1`
on the other. -/
def signModel : PathIntegral Unit ℂ where
  Config := Bool
  measure := Measure.count
  vertex _ _ b := if b then 1 else -1

/-- In `signModel` the `n`-point function is `1 + (-1)ⁿ`. -/
lemma nPointFunction_signModel {n : ℕ} (q : Fin n → Unit) (x : Fin n → ℂ) :
    nPointFunction signModel q x = 1 + (-1) ^ n := by
  show ∫ b : Bool, ∏ _i : Fin n, (if b then (1 : ℂ) else -1) ∂Measure.count = _
  rw [integral_fintype]
  · simp [Finset.prod_const]
  · exact Integrable.of_finite

/-- The plane `ℂ²`. -/
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)

/-- The basis vector `e_k` of `ℂ²`. -/
def basisVec (k : Fin 2) : E2 := EuclideanSpace.single k 1

/-- The swap `e₀ ↔ e₁` of `ℂ²`. -/
def swapOp : Module.End ℂ E2 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)).toLinearEquiv.toLinearMap

lemma swapOp_apply (ψ : E2) (k : Fin 2) : swapOp ψ k = ψ (Equiv.swap (0 : Fin 2) 1 k) := by
  simp [swapOp, LinearIsometryEquiv.piLpCongrLeft_apply]

lemma swapOp_mul_self : swapOp * swapOp = 1 := by
  ext ψ k
  simp [swapOp_apply]

lemma swapOp_pow (m : ℕ) : swapOp ^ m = if Even m then 1 else swapOp := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    by_cases h : Even m
    · simp [h, Nat.even_add_one]
    · simp [h, Nat.even_add_one, swapOp_mul_self]

/-- The radial quantization realising `signModel`: `H = ℂ²`, vacuum `e₀`, every operator the
swap, and the correlator of `n` insertions `⟨e₀, swapⁿ e₀⟩`. -/
def swapRQ : RadialQuantization Unit E2 where
  vacuum := basisVec 0
  norm_vacuum := by simp [basisVec]
  op _ _ := swapOp
  corr l := inner ℂ (basisVec 0) ((swapOp ^ l.length) (basisVec 0))
  corr_eq l _ _ := by
    simp only [List.map_const', List.length_mergeSort, List.prod_replicate]

/-- The bra `⟨e₀| swapᵐ` on the basis vectors: `1` on `e_k` when `m ≡ k (mod 2)`, else `0`. -/
lemma swapBra_apply (m : ℕ) (k : Fin 2) :
    (innerₛₗ ℂ (basisVec 0) ∘ₗ swapOp ^ m) (basisVec k) =
      if Even m then (if k = 0 then 1 else 0) else (if k = 1 then 1 else 0) := by
  rw [LinearMap.comp_apply, innerₛₗ_apply_apply, basisVec, EuclideanSpace.inner_single_left,
    swapOp_pow]
  fin_cases k <;> by_cases h : Even m <;> simp [h, swapOp_apply, basisVec]

/-- The pure density `a ⊗ b`, as the bilinear form `(⟨φ|, ⟨ψ|) ↦ φ a · ψ b` on bras. -/
def pureDensity {H : Type*} [AddCommGroup H] [Module ℂ H] (a b : H) :
    Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (Module.Dual.eval ℂ H a) (Module.Dual.eval ℂ H b)

@[simp]
lemma pureDensity_apply {H : Type*} [AddCommGroup H] [Module ℂ H] (a b : H)
    (φ ψ : Module.Dual ℂ H) : pureDensity a b φ ψ = φ a * ψ b := rfl

/-- The pairing element `2 (e₀ ⊗ e₀ + e₁ ⊗ e₁)` of `ℂ²`. -/
def pairingDensity : Module.Dual ℂ E2 →ₗ[ℂ] Module.Dual ℂ E2 →ₗ[ℂ] ℂ :=
  (2 : ℂ) • (pureDensity (basisVec 0) (basisVec 0) + pureDensity (basisVec 1) (basisVec 1))

/-- On the `id`/`exp` atlas, `v_id(w) = v_exp(e^w) e^{2w} + 1/4`: the Schwarzian of `exp` is
`-1/2` and enters with coefficient `-1/2`. -/
theorem projectiveConnection_coeff_refl_eq (P : ProjectiveConnection ExpLine) (w : ℂ)
    (hw : w.im ∈ Set.Ioo (-Real.pi) Real.pi) :
    P.coeff reflChart w = P.coeff expChart (exp w) * exp w ^ 2 + 1 / 4 := by
  have h := P.transform expChart reflChart w ⟨Set.mem_univ _, hw⟩
  have hφ : (expChart.1 ∘ reflChart.1.symm : ℂ → ℂ) = Complex.exp := rfl
  have h3 : iteratedDeriv 3 Complex.exp = Complex.exp := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  have h2 : iteratedDeriv 2 Complex.exp = Complex.exp := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
  rw [hφ, schwarzian, h3, h2, Complex.deriv_exp, div_self (exp_ne_zero w)] at h
  rw [h]
  ring

/-- A projective connection is not a quadratic differential: on the `id`/`exp` atlas the zero
family is not one. -/
theorem projectiveConnection_coeff_ne_zero (P : ProjectiveConnection ExpLine) :
    P.coeff ≠ fun _ _ => 0 := by
  intro h
  have := projectiveConnection_coeff_refl_eq P 0 (by simp [Real.pi_pos])
  rw [h] at this
  norm_num at this

/-- On the plane with its single chart, every entire function `v` is a projective connection
(the operator `∂² - v`). -/
theorem projectiveConnection_exists_plane (v : ℂ → ℂ) (hv : Differentiable ℂ v) :
    ∃ P : ProjectiveConnection ℂ, ∀ e, P.coeff e = v := by
  refine ⟨⟨fun _ => v, ?_, fun _ => hv.differentiableOn, ?_⟩, fun _ => rfl⟩
  · rintro ⟨e, he⟩ z hz
    rw [chartedSpaceSelf_atlas] at he
    subst he
    exact (hz (Set.mem_univ z)).elim
  rintro ⟨e, he⟩ ⟨e', he'⟩ w _
  rw [chartedSpaceSelf_atlas] at he he'
  subst he he'
  have hφ : (⇑(OpenPartialHomeomorph.refl ℂ) ∘ ⇑(OpenPartialHomeomorph.refl ℂ).symm) = id := rfl
  have h1 : deriv (id : ℂ → ℂ) = fun _ => 1 := deriv_id'
  have h2 : iteratedDeriv 2 (id : ℂ → ℂ) = fun _ => 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]; exact deriv_const' 1
  have h3 : iteratedDeriv 3 (id : ℂ → ℂ) = fun _ => 0 := by
    rw [iteratedDeriv_succ, h2]; exact deriv_const' 0
  simp only [hφ, schwarzian, h1, h2, h3, id]
  ring

/-- The `exp` chart is not the identity chart (`exp 0 = 1`). -/
lemma expChart_ne_refl :
    Complex.expOpenPartialHomeomorph ≠ OpenPartialHomeomorph.refl ℂ := by
  intro h
  have := congrArg (fun e : OpenPartialHomeomorph ℂ ℂ => e 0) h
  simp [Complex.expOpenPartialHomeomorph] at this

/-- The coefficients of `∂_x²` on the `id`/`exp` atlas: `0` in `x`, `-1/(4u²)` in `u = e^x` on the
slit plane (the image of the `exp` chart) and `0` off it. -/
def flatCoeffExpLine (e : atlas ℂ ExpLine) : ℂ → ℂ := by
  classical
  exact if e.1 = OpenPartialHomeomorph.refl ℂ then fun _ => 0
    else fun w => if w ∈ slitPlane then -(1 / 4) * (w ^ 2)⁻¹ else 0

lemma flatCoeffExpLine_refl : flatCoeffExpLine reflChart = fun _ => 0 := if_pos rfl

open Classical in
lemma flatCoeffExpLine_exp :
    flatCoeffExpLine expChart = fun w => if w ∈ slitPlane then -(1 / 4) * (w ^ 2)⁻¹ else 0 :=
  if_neg expChart_ne_refl

lemma flatCoeffExpLine_exp_of_mem {w : ℂ} (hw : w ∈ slitPlane) :
    flatCoeffExpLine expChart w = -(1 / 4) * (w ^ 2)⁻¹ := by
  rw [flatCoeffExpLine_exp]
  exact if_pos hw

lemma flatCoeffExpLine_exp_of_notMem {w : ℂ} (hw : w ∉ slitPlane) :
    flatCoeffExpLine expChart w = 0 := by
  rw [flatCoeffExpLine_exp]
  exact if_neg hw

/-- `iteratedDeriv 2` as a double derivative. -/
lemma iteratedDeriv_two_apply (f : ℂ → ℂ) (w : ℂ) :
    iteratedDeriv 2 f w = deriv (deriv f) w := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- `iteratedDeriv 3` as a triple derivative. -/
lemma iteratedDeriv_three_apply (f : ℂ → ℂ) (w : ℂ) :
    iteratedDeriv 3 f w = deriv (deriv (deriv f)) w := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

/-- On the slit plane `log' = 1/w`, `log'' = -1/w²`, `log''' = 2/w³`. -/
lemma log_derivs {w : ℂ} (hw : w ∈ slitPlane) :
    deriv log w = w⁻¹ ∧ iteratedDeriv 2 log w = -(w ^ 2)⁻¹ ∧
      iteratedDeriv 3 log w = 2 * (w ^ 3)⁻¹ := by
  have hev : deriv log =ᶠ[𝓝 w] fun z => z⁻¹ := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw] with z hz using deriv_log hz
  have hev2 : deriv (deriv log) =ᶠ[𝓝 w] fun z => -(z ^ 2)⁻¹ := by
    filter_upwards [hev.deriv] with z hz
    rw [hz, deriv_inv]
  have hw0 := slitPlane_ne_zero hw
  refine ⟨deriv_log hw, by rw [iteratedDeriv_two_apply, hev.deriv_eq, deriv_inv], ?_⟩
  rw [iteratedDeriv_three_apply, hev2.deriv_eq]
  have h : HasDerivAt (fun z : ℂ => (z ^ 2)⁻¹) (-(2 * w) / (w ^ 2) ^ 2) w := by
    simpa using (hasDerivAt_pow 2 w).fun_inv (pow_ne_zero 2 hw0)
  rw [h.fun_neg.deriv]
  field_simp

/-- On the slit plane `exp ∘ log` is the identity near every point. -/
lemma expLog_derivs {w : ℂ} (hw : w ∈ slitPlane) :
    deriv (exp ∘ log) w = 1 ∧ iteratedDeriv 2 (exp ∘ log) w = 0 ∧
      iteratedDeriv 3 (exp ∘ log) w = 0 := by
  have hev : (exp ∘ log) =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw] with z hz
    exact exp_log (slitPlane_ne_zero hz)
  have h1 : deriv (id : ℂ → ℂ) = fun _ => 1 := deriv_id'
  have h2 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := deriv_const' 1
  have h3 : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := deriv_const' 0
  refine ⟨by rw [hev.deriv_eq, h1], ?_, ?_⟩
  · rw [iteratedDeriv_two_apply, hev.deriv.deriv_eq, h1, h2]
  · rw [iteratedDeriv_three_apply, hev.deriv.deriv.deriv_eq, h1, h2, h3]

/-- The atlas of `ExpLine` has exactly the two charts `id` and `exp`. -/
lemma atlas_cases (e : atlas ℂ ExpLine) : e = reflChart ∨ e = expChart := by
  obtain ⟨e, h | h⟩ := e
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The canonical projective connection `∂_x²` of the plane (Frenkel, *Langlands correspondence for
loop groups*, §3.5.7: `∂_z² - v` with `v = 0` in a global coordinate), on the `id`/`exp` atlas:
`v = 0` in `x` and `v(u) = -1/(4u²)` in `u = e^x` (on the slit plane, `0` off it), the Schwarzian
of `log` making up the difference. -/
def flatProjectiveConnection : ProjectiveConnection ExpLine where
  coeff := flatCoeffExpLine
  coeff_eq_zero e z hz := by
    obtain rfl | rfl := atlas_cases e
    · exact (hz (Set.mem_univ z)).elim
    · exact flatCoeffExpLine_exp_of_notMem hz
  differentiableOn e := by
    obtain rfl | rfl := atlas_cases e
    · rw [flatCoeffExpLine_refl]
      exact differentiableOn_const 0
    · intro z hz
      have hz' : z ∈ slitPlane := hz
      have hz0 := slitPlane_ne_zero hz'
      refine ((((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hz0)).const_mul (-(1 / 4) : ℂ)
        ).differentiableWithinAt).congr (fun y hy => flatCoeffExpLine_exp_of_mem hy)
        (flatCoeffExpLine_exp_of_mem hz')
  transform e e' w hw := by
    obtain rfl | rfl := atlas_cases e <;> obtain rfl | rfl := atlas_cases e'
    · have hφ : (reflChart.1 ∘ reflChart.1.symm : ℂ → ℂ) = id := rfl
      have e1 : deriv (id : ℂ → ℂ) w = 1 := deriv_id w
      have e2 : iteratedDeriv 2 (id : ℂ → ℂ) w = 0 := by
        rw [iteratedDeriv_two_apply, deriv_id', deriv_const']
      have e3 : iteratedDeriv 3 (id : ℂ → ℂ) w = 0 := by
        rw [iteratedDeriv_three_apply, deriv_id', deriv_const', deriv_const']
      rw [hφ, schwarzian, flatCoeffExpLine_refl, e1, e2, e3]
      ring
    · have hφ : (reflChart.1 ∘ expChart.1.symm : ℂ → ℂ) = log := rfl
      have hw' : w ∈ slitPlane := hw.1
      obtain ⟨h1, h2, h3⟩ := log_derivs hw'
      have hw0 := slitPlane_ne_zero hw'
      rw [hφ, schwarzian, flatCoeffExpLine_refl, flatCoeffExpLine_exp_of_mem hw', h1, h2, h3]
      field_simp
      ring
    · have hφ : (expChart.1 ∘ reflChart.1.symm : ℂ → ℂ) = exp := rfl
      have hexp : exp w ∈ slitPlane := Complex.expOpenPartialHomeomorph.map_source hw.2
      have h3 : iteratedDeriv 3 exp = exp := by
        rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
      have h2 : iteratedDeriv 2 exp = exp := by
        rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
      have hw0 := exp_ne_zero w
      rw [hφ, schwarzian, flatCoeffExpLine_refl, flatCoeffExpLine_exp_of_mem hexp, h3, h2,
        Complex.deriv_exp]
      field_simp
      ring
    · have hφ : (expChart.1 ∘ expChart.1.symm : ℂ → ℂ) = exp ∘ log := rfl
      have hw' : w ∈ slitPlane := hw.1
      obtain ⟨h1, h2, h3⟩ := expLog_derivs hw'
      rw [hφ, schwarzian, h1, h2, h3, Function.comp_apply, exp_log (slitPlane_ne_zero hw')]
      ring

section Virasoro

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- General form: for `ξ = c t^a`, `L[ξ] = -c T_{(a)}`, minus the residue of `c t^a T(t)` at
`t = 0` (the contour runs clockwise around `Q`). -/
lemma virasoroGenerator_single_apply (T : VertexOperator ℂ V) (a : ℤ) (c : ℂ) (v : V) :
    T.virasoroGenerator (HahnSeries.single a c) v = -(c • VertexOperator.ncoeff T a v) := by
  have key := HahnModule.coeff_single_smul_vadd (r := c) (x := T v) (a := -a - 1) (b := a)
  rw [show a +ᵥ (-a - 1) = -1 by rw [vadd_eq_add]; ring] at key
  change -((HahnModule.of ℂ).symm ((HahnSeries.single a c • T) v)).coeff (-1) =
    -(c • ((HahnModule.of ℂ).symm (T v)).coeff (-a - 1))
  rw [LinearMap.smul_apply]
  exact congrArg Neg.neg key

/-- Test (Dijkgraaf (7.86) on the plane, `Q = ∞`): the vector field `z^{n+1} ∂_z` is
`-t^{1-n} ∂_t` in `t = 1/z`, and if the modes of the field `T(t) = t^{-4} T_z(1/t)` at `∞` are the
plane Virasoro modes, `T_{(1-m)} = L_m` (a quadratic differential under `z = 1/t`, whose
Schwarzian is `0`), then `L[z^{n+1} ∂_z] = L_n`. The plane modes are a family `L` of
endomorphisms of `V`, not a second field on `V`: on a `V` where `T(t)` is lower-truncated (the
restricted dual of the source's `H`) the plane field `T_z` is upper-truncated. -/
theorem virasoroGenerator_plane_eq_virasoroMode (T : VertexOperator ℂ V)
    (L : ℤ → Module.End ℂ V) (hT : ∀ m : ℤ, VertexOperator.ncoeff T (1 - m) = L m) (n : ℤ) :
    T.virasoroGenerator (HahnSeries.single (1 - n) (-1)) = L n := by
  ext v
  have key := HahnModule.coeff_single_smul_vadd (r := (-1 : ℂ)) (x := T v) (a := -(1 - n) - 1)
    (b := 1 - n)
  rw [show (1 - n) +ᵥ (-(1 - n) - 1) = -1 by rw [vadd_eq_add]; ring] at key
  rw [← hT]
  change -((HahnModule.of ℂ).symm ((HahnSeries.single (1 - n) (-1 : ℂ) • T) v)).coeff (-1) =
    ((HahnModule.of ℂ).symm (T v)).coeff (-(1 - n) - 1)
  rw [LinearMap.smul_apply, key, neg_one_smul, neg_neg]

/-- `L[c t^a + d t^b] = -(c T_{(a)} + d T_{(b)})`: the residue pairs every coefficient of `ξ`. -/
theorem virasoroGenerator_single_add_single (T : VertexOperator ℂ V) (a b : ℤ) (c d : ℂ) :
    T.virasoroGenerator (HahnSeries.single a c + HahnSeries.single b d) =
      -(c • VertexOperator.ncoeff T a + d • VertexOperator.ncoeff T b) := by
  ext v
  have hadd : T.virasoroGenerator (HahnSeries.single a c + HahnSeries.single b d) =
      T.virasoroGenerator (HahnSeries.single a c) +
        T.virasoroGenerator (HahnSeries.single b d) := by
    simp only [VertexOperator.virasoroGenerator, add_smul, map_add, Pi.add_apply, neg_add]
  rw [hadd, LinearMap.add_apply, virasoroGenerator_single_apply, virasoroGenerator_single_apply,
    LinearMap.neg_apply, LinearMap.add_apply, neg_add]
  rfl

end Virasoro

/-- The plane with `t = id` carries a hole. -/
theorem boundaryCoordinates_exists_plane :
    ∃ c : BoundaryCoordinates ℂ 1, c.coord 0 = OpenPartialHomeomorph.refl ℂ :=
  ⟨planeBoundary, rfl⟩

/-- The boundary circle `|t| = 1` lies in the coordinate patch: no hole's coordinate is defined
only on the open unit disc. -/
theorem boundaryCoordinates_not_target_subset_ball (c : BoundaryCoordinates ℂ 1) :
    ¬ (c.coord 0).target ⊆ Metric.ball 0 1 := by
  intro h
  have h1 := h (c.closedBall_subset 0 (by simp : (1 : ℂ) ∈ Metric.closedBall 0 1))
  simp at h1

section Unique

variable {ι : Type} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {P : PathIntegral ι X} {R : RadialQuantization ι H}

/-- The vacuum bra `⟨0|` (no insertions) is a cap bra. -/
lemma vacuumBra_mem_capBras (R : RadialQuantization ι H) : innerₛₗ ℂ R.vacuum ∈ R.capBras :=
  Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by
    simp [Module.End.one_eq_id]⟩

/-- Two linear maps on `R.capBras` that agree on every cap bra `⟨0| ∏ O` are equal. -/
lemma capBras_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : R.capBras →ₗ[ℂ] M}
    (h : ∀ (n : ℕ) (q : Fin n → ι) (z : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖)
      (hz' : StrictAnti (fun i => ‖z i‖)),
      f ⟨_, Submodule.subset_span ⟨n, q, z, hz, hz', rfl⟩⟩ =
        g ⟨_, Submodule.subset_span ⟨n, q, z, hz, hz', rfl⟩⟩) : f = g := by
  refine LinearMap.ext_on Submodule.span_span_coe_preimage ?_
  rintro ⟨φ, hφ⟩ ⟨n, q, z, hz, hz', rfl⟩
  exact h n q z hz hz'

/-- The law (7.83) determines the state: any two states of the surface for the same theory `P`,
hole `c` and radial quantization `R` agree on the carrier's whole domain `R.capBras`. -/
theorem surfaceState_state_unique {c : BoundaryCoordinates X 1} (S S' : SurfaceState P c R) :
    S.state = S'.state :=
  capBras_ext fun n q z hz hz' =>
    (S.nPointFunction_eq n q z hz hz').symm.trans (S'.nPointFunction_eq n q z hz hz')

/-- The law determines the density matrix: any two density matrices for the same theory `P`,
holes `c` and radial quantization `R` agree on the carrier's whole domain
`R.capBras × R.capBras`. -/
theorem densityMatrix_density_unique {c : BoundaryCoordinates X 2}
    (D D' : DensityMatrix P c R) : D.density = D'.density :=
  capBras_ext fun m q z hz hz' => capBras_ext fun n q' z' hw hw' =>
    (D.nPointFunction_eq m n q z q' z' hz hz' hw hw').symm.trans
      (D'.nPointFunction_eq m n q z q' z' hz hz' hw hw')

end Unique

/-- Degenerate state: in the one-configuration theory `constModel 1` on `H = ℂ` the vacuum is the
state of the surface. -/
def vacuumSurfaceState : SurfaceState (constModel 1) planeBoundary constRQ where
  state := (Module.Dual.eval ℂ ℂ 1).domRestrict constRQ.capBras
  nPointFunction_eq n q z _ _ := by
    change _ = (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun i => constOp (q i) (z i)).prod) 1
    rw [nPointFunction_constModel, LinearMap.comp_apply, constOp_prod_apply]
    simp

/-- Degenerate-model check: in the one-configuration theory with partition function `1`, every
operator acting by `i` on `H = ℂ`, the vacuum is a state of the surface. The structure is built
here, so the proof checks the law for every `n`. -/
theorem surfaceState_exists_vacuum :
    ∃ S : SurfaceState (constModel 1) planeBoundary constRQ,
      S.state = (Module.Dual.eval ℂ ℂ 1).domRestrict constRQ.capBras :=
  ⟨⟨(Module.Dual.eval ℂ ℂ 1).domRestrict constRQ.capBras, fun n q z _ _ => by
    change _ = (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun i => constOp (q i) (z i)).prod) 1
    rw [nPointFunction_constModel, LinearMap.comp_apply, constOp_prod_apply]
    simp⟩, rfl⟩

/-- A functional on the bras of `H = ℂ` is its value at `⟨1|` times evaluation at `1`. -/
lemma dual_dual_complex_eq (S : Module.Dual ℂ ℂ →ₗ[ℂ] ℂ) :
    S = S LinearMap.id • Module.Dual.eval ℂ ℂ 1 := by
  refine LinearMap.ext fun f => ?_
  have hf : f = f 1 • LinearMap.id := LinearMap.ext_ring (by simp)
  conv_lhs => rw [hf]
  simp [mul_comm]

/-- In the one-dimensional model every state is `Z · |0⟩`. -/
theorem surfaceState_state_eq (c : NNReal)
    (S : SurfaceState (constModel c) planeBoundary constRQ) :
    S.state = ((c : ℝ) : ℂ) • (Module.Dual.eval ℂ ℂ 1).domRestrict constRQ.capBras := by
  refine capBras_ext fun n q z hz hz' => ?_
  rw [← S.nPointFunction_eq n q z hz hz', nPointFunction_constModel, LinearMap.smul_apply,
    LinearMap.domRestrict_apply]
  change _ = ((c : ℝ) : ℂ) •
    (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun i => constOp (q i) (z i)).prod) 1
  rw [LinearMap.comp_apply, constOp_prod_apply]
  simp

/-- `Z(Σ) = ⟨0|Σ⟩`: the `n = 0` case of the law, for every theory, hole and radial
quantization. -/
theorem surfaceState_partitionFunction_eq {ι : Type} {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : PathIntegral ι X} {c : BoundaryCoordinates X 1} {R : RadialQuantization ι H}
    (S : SurfaceState P c R) :
    S.state ⟨innerₛₗ ℂ R.vacuum, vacuumBra_mem_capBras R⟩ =
      nPointFunction P (Fin.elim0 : Fin 0 → ι) Fin.elim0 := by
  have h := S.nPointFunction_eq 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
  rw [show (fun i : Fin 0 => (c.coord 0).symm (Fin.elim0 i : ℂ)⁻¹) = Fin.elim0 from
    funext fun i => i.elim0] at h
  rw [h]
  exact congrArg S.state (Subtype.ext (by simp [Module.End.one_eq_id]))

/-- Test (hypothesis form of `|S²⟩ = |0⟩`, Dijkgraaf (7.83) on the sphere): if the theory's
correlators at radially ordered points of the cap are the vacuum correlators `R.corr` of the
radial quantization, then the vacuum `|0⟩` (evaluation at `R.vacuum`) is a state of the
surface. This checks the ordering convention (`|z_1| > ⋯ > |z_n|`, outermost leftmost) and the
bra/ket placement against `RadialQuantization.corr_eq`. -/
theorem surfaceState_exists_of_corr {ι : Type} {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : PathIntegral ι X) (c : BoundaryCoordinates X 1) (R : RadialQuantization ι H)
    (hP : ∀ (n : ℕ) (q : Fin n → ι) (z : Fin n → ℂ), (∀ i, 1 < ‖z i‖) →
      StrictAnti (fun i => ‖z i‖) →
      nPointFunction P q (fun i => (c.coord 0).symm (z i)⁻¹) =
        R.corr (List.ofFn fun i => (q i, z i))) :
    ∃ S : SurfaceState P c R, S.state = (Module.Dual.eval ℂ H R.vacuum).domRestrict R.capBras := by
  refine ⟨⟨(Module.Dual.eval ℂ H R.vacuum).domRestrict R.capBras, fun n q z hz hz' => ?_⟩, rfl⟩
  have hpos : ∀ i, 0 < ‖z i‖ := fun i => one_pos.trans (hz i)
  have h0 : ∀ p ∈ List.ofFn (fun i => (q i, z i)), p.2 ≠ 0 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact norm_pos_iff.1 (hpos i)
  have hne : (List.ofFn fun i => (q i, z i)).Pairwise
      (fun p p' => radialTime p.2 ≠ radialTime p'.2) := by
    refine List.pairwise_ofFn.2 fun i j hij => ?_
    exact (Real.log_lt_log (hpos j) (hz' hij)).ne'
  have hsort : (List.ofFn fun i => (q i, z i)).Pairwise
      (fun p p' => decide (radialTime p'.2 ≤ radialTime p.2) = true) := by
    refine List.pairwise_ofFn.2 fun i j hij => ?_
    exact decide_eq_true (Real.log_le_log (hpos j) (hz' hij).le)
  rw [hP n q z hz hz', R.corr_eq _ h0 hne, List.mergeSort_of_pairwise hsort, List.map_ofFn]
  rfl

/-- Degenerate density matrix: in `constModel 1` on `H = ℂ`, with the disjoint caps at `0` and
`3`, `|0⟩ ⊗ |0⟩`. -/
def vacuumDensityMatrix : DensityMatrix (constModel 1) twoCaps constRQ where
  density := (pureDensity 1 1).domRestrict₁₂ constRQ.capBras constRQ.capBras
  nPointFunction_eq m n q z q' z' _ _ _ _ := by
    change _ = pureDensity (1 : ℂ) 1
      (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun i => constOp (q i) (z i)).prod)
      (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun j => constOp (q' j) (z' j)).prod)
    rw [nPointFunction_constModel, pureDensity_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      constOp_prod_apply, constOp_prod_apply]
    simp [pow_add]

/-- Degenerate-model check (two disjoint holes): with partition function `1`, `|0⟩ ⊗ |0⟩` is a
density matrix. The structure is built here, so the proof checks the law for every `(m, n)`. -/
theorem densityMatrix_exists_vacuum :
    ∃ D : DensityMatrix (constModel 1) twoCaps constRQ,
      D.density = (pureDensity (1 : ℂ) 1).domRestrict₁₂ constRQ.capBras constRQ.capBras :=
  ⟨⟨(pureDensity 1 1).domRestrict₁₂ constRQ.capBras constRQ.capBras,
    fun m n q z q' z' _ _ _ _ => by
    change _ = pureDensity (1 : ℂ) 1
      (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun i => constOp (q i) (z i)).prod)
      (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun j => constOp (q' j) (z' j)).prod)
    rw [nPointFunction_constModel, pureDensity_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      constOp_prod_apply, constOp_prod_apply]
    simp [pow_add]⟩, rfl⟩

/-- In the one-dimensional model every density matrix is `Z · |0⟩ ⊗ |0⟩`. -/
theorem densityMatrix_density_eq (c : NNReal)
    (D : DensityMatrix (constModel c) twoCaps constRQ) :
    D.density = ((c : ℝ) : ℂ) •
      (pureDensity (1 : ℂ) 1).domRestrict₁₂ constRQ.capBras constRQ.capBras := by
  refine capBras_ext fun m q z hz hz' => capBras_ext fun n q' z' hw hw' => ?_
  rw [← D.nPointFunction_eq m n q z q' z' hz hz' hw hw', nPointFunction_constModel,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.domRestrict₁₂_apply]
  change _ = ((c : ℝ) : ℂ) • pureDensity (1 : ℂ) 1
    (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun i => constOp (q i) (z i)).prod)
    (innerₛₗ ℂ (1 : ℂ) ∘ₗ (List.ofFn fun j => constOp (q' j) (z' j)).prod)
  rw [pureDensity_apply, LinearMap.comp_apply, LinearMap.comp_apply, constOp_prod_apply,
    constOp_prod_apply]
  simp [pow_add]

/-- The sign model with the two caps at `0` and `3`: its density matrix is the pairing element
`2 (e₀ ⊗ e₀ + e₁ ⊗ e₁)` of `ℂ²` (the shape `∑_i |i⟩ ⊗ |i⟩` of a handle), which is no single
`a ⊗ b`. -/
def pairingDensityMatrix : DensityMatrix signModel twoCaps swapRQ where
  density := pairingDensity.domRestrict₁₂ swapRQ.capBras swapRQ.capBras
  nPointFunction_eq m n q z q' z' _ _ _ _ := by
    change _ = pairingDensity
      (innerₛₗ ℂ (basisVec 0) ∘ₗ (List.ofFn fun i => swapOp).prod)
      (innerₛₗ ℂ (basisVec 0) ∘ₗ (List.ofFn fun j => swapOp).prod)
    rw [nPointFunction_signModel, List.ofFn_const, List.ofFn_const, List.prod_replicate,
      List.prod_replicate]
    simp only [pairingDensity, LinearMap.smul_apply, LinearMap.add_apply, pureDensity_apply,
      swapBra_apply, smul_eq_mul]
    rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn <;>
      simp [hm, hn, Nat.not_even_iff_odd.2, pow_add, Odd.neg_one_pow] <;>
      norm_num

/-- Non-factorised model: in `signModel` with the caps at `0` and `3`, the pairing element
`2 (e₀ ⊗ e₀ + e₁ ⊗ e₁)` is a density matrix. The structure is built here, so the proof checks
the law for every `(m, n)`, in particular `(0, 1)`, where the correlator is `0`. -/
theorem densityMatrix_exists_pairing :
    ∃ D : DensityMatrix signModel twoCaps swapRQ,
      D.density = pairingDensity.domRestrict₁₂ swapRQ.capBras swapRQ.capBras :=
  ⟨⟨pairingDensity.domRestrict₁₂ swapRQ.capBras swapRQ.capBras, fun m n q z q' z' _ _ _ _ => by
    change _ = pairingDensity
      (innerₛₗ ℂ (basisVec 0) ∘ₗ (List.ofFn fun i => swapOp).prod)
      (innerₛₗ ℂ (basisVec 0) ∘ₗ (List.ofFn fun j => swapOp).prod)
    rw [nPointFunction_signModel, List.ofFn_const, List.ofFn_const, List.prod_replicate,
      List.prod_replicate]
    simp only [pairingDensity, LinearMap.smul_apply, LinearMap.add_apply, pureDensity_apply,
      swapBra_apply, smul_eq_mul]
    rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn <;>
      simp [hm, hn, Nat.not_even_iff_odd.2, pow_add, Odd.neg_one_pow] <;>
      norm_num⟩, rfl⟩

/-- The cross-cap correlators of `signModel` do not factorise: there are no `f`, `g` with
`⟨∏_{i<m} O(z_i) ∏_{j<n} O(z'_j)⟩ = f m · g n` (the kernel `1 + (-1)^{m+n}` has rank `2`), so
its density matrices are not of the form `a ⊗ b`. -/
theorem signModel_not_factorised :
    ¬ ∃ f g : ℕ → ℂ, ∀ (m n : ℕ) (z : Fin m → ℂ) (z' : Fin n → ℂ),
      nPointFunction signModel (Fin.append (fun _ => ()) (fun _ => ())) (Fin.append z z') =
        f m * g n := by
  rintro ⟨f, g, h⟩
  have h00 := h 0 0 Fin.elim0 Fin.elim0
  have h11 := h 1 1 ![0] ![0]
  have h01 := h 0 1 Fin.elim0 ![0]
  simp only [nPointFunction_signModel] at h00 h11 h01
  norm_num at h00 h11 h01
  rcases h01 with h0 | h0 <;> simp [h0] at h00 h11

end OperatorFormalismSanity
