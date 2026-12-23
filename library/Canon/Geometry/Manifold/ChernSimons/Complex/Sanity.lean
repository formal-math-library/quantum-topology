import Canon.Geometry.Manifold.ChernSimons.Complex
import Canon.Lemmas.ComplementaryLemmas.HalfDensityL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

open Set Bundle Filter Complex LaurentPolynomial MulOpposite
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace ChernSimons.ComplexSanity

section Liouville

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Characterisation (tautological property): the pullback of `θ` by a differentiable 1-form
`α`, viewed as a section `M → T*M`, is `α` itself: `α*θ = α`. -/
theorem liouvilleForm_section (α : (x : M) → TangentSpace I x →L[ℝ] Trivial M ℝ x) (x : M)
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x) (v : TangentSpace I x) :
    Manifold.liouvilleForm I (TotalSpace.mk' (E →L[ℝ] ℝ) x (α x))
      (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) x v) =
      α x v := by
  have hc := mfderiv_comp x (Bundle.mdifferentiableAt_proj
    (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) hα
  have hid : (π (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)) ∘
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)) = id := rfl
  rw [hid, mfderiv_id] at hc
  have hv := congrArg (fun f ↦ f v) hc
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hv
  simp only [Manifold.liouvilleForm, ContinuousLinearMap.comp_apply]
  rw [← hv]

/-- Degenerate case: `θ` vanishes at every point of the zero section. -/
theorem liouvilleForm_zero (x : M) :
    Manifold.liouvilleForm I (TotalSpace.mk' (E →L[ℝ] ℝ) x 0) = 0 :=
  ContinuousLinearMap.zero_comp _

end Liouville

/-- `(l, m) = (e^r, i)` sits over `(arg l, arg m) = (0, π/2)` with covector
`log|m| d arg l − log|l| d arg m = −r d arg m`. -/
theorem torusCotangentEquiv_exp_I (r : ℝ) :
    torusCotangentEquiv (Units.mk0 (Real.exp r : ℂ) (by exact_mod_cast (Real.exp_pos r).ne'),
      Units.mk0 I I_ne_zero) = ((1, Circle.exp (π / 2)), (0, -r)) := by
  simp only [torusCotangentEquiv, Equiv.coe_fn_mk, Units.val_mk0, arg_I,
    arg_ofReal_of_nonneg (Real.exp_pos r).le, Circle.exp_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos r), Real.log_exp, Complex.norm_I, Real.log_one]

/-- Characterisation: the compact torus `|l| = |m| = 1` (the `SU(2)` representations) is the
zero section of `T*(S¹ × S¹)`. -/
theorem torusCotangentEquiv_zeroSection (l m : ℂˣ) (hl : ‖(l : ℂ)‖ = 1) (hm : ‖(m : ℂ)‖ = 1) :
    (torusCotangentEquiv (l, m)).2 = 0 := by
  simp only [torusCotangentEquiv, ofReal_exp, ofReal_neg, Units.mk0_mul, Equiv.coe_fn_mk, hm,
    Real.log_one, hl, neg_zero, Prod.mk_eq_zero, and_self]

section HalfDensities

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (P : Type*)
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [SigmaCompactSpace P]
  {n : ℕ} (h : Module.finrank ℝ E = n)

/-- The space of square-integrable half-densities is complete. -/
theorem quantumHilbertSpace_completeSpace : CompleteSpace (quantumHilbertSpace I P h) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (ComplementaryLemmas.CompactHalfDensity I P h)))

variable {I P h} in
/-- A continuous half-density of compact support, as a vector of the quantum Hilbert space. -/
def ofHalfDensity (ψ : ComplementaryLemmas.CompactHalfDensity I P h) : quantumHilbertSpace I P h :=
  (ψ : UniformSpace.Completion (ComplementaryLemmas.CompactHalfDensity I P h))

/-- The continuous half-densities of compact support are dense. -/
theorem denseRange_ofHalfDensity :
    DenseRange (ofHalfDensity (I := I) (P := P) (h := h)) :=
  UniformSpace.Completion.denseRange_coe

/-- The inner product of two continuous half-densities of compact support is the integral over `P`
of the density `conj ψ · φ`. -/
theorem quantumHilbertSpace_inner (ψ φ : ComplementaryLemmas.CompactHalfDensity I P h) :
    inner ℂ (ofHalfDensity ψ) (ofHalfDensity φ) =
      ComplementaryLemmas.densityIntegral I h fun p ↦ starRingEnd ℂ (ψ.1 p) * φ.1 p :=
  UniformSpace.Completion.inner_coe ψ φ

/-- The inner product does not depend on choices: every partition of unity subordinate to domains of
charts computes the integral. -/
theorem quantumHilbertSpace_inner_eq_finsum {ι : Type*} (ρ : PartitionOfUnity ι P) (c : ι → P)
    (hρ : ρ.IsSubordinate fun i ↦ (extChartAt I (c i)).source)
    (ψ φ : ComplementaryLemmas.CompactHalfDensity I P h) :
    inner ℂ (ofHalfDensity ψ) (ofHalfDensity φ) = ∑ᶠ i, ∫ y in (extChartAt I (c i)).target,
      let p : (frameBundle E (TangentSpace I : P → Type _) h).E :=
        ⟨(extChartAt I (c i)).symm y, Manifold.coordFrame I h (c i) ((extChartAt I (c i)).symm y)⟩
      (ρ i p.1 : ℂ) * (starRingEnd ℂ (ψ.1 p) * φ.1 p)
        ∂(Module.finBasisOfFinrankEq ℝ E h).addHaar := by
  obtain ⟨K, hK, hK0⟩ := φ.2.2
  exact (quantumHilbertSpace_inner I P h ψ φ).trans <|
    ComplementaryLemmas.densityIntegral_eq_of_partition I h
      (δ := fun p ↦ starRingEnd ℂ (ψ.1 p) * φ.1 p)
      (ComplementaryLemmas.CompactHalfDensity.conj_mul_smul ψ φ)
      ((Complex.continuous_conj.comp ψ.1.continuous).mul φ.1.continuous) hK
      (fun p hp ↦ by rw [hK0 p hp, mul_zero]) ρ c hρ

end HalfDensities

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} (h : Module.finrank ℝ V = n)

/-- On a vector space `V` a half-density is a function times the half-density of the coordinates,
and the quantum Hilbert space is `L²(V)`. -/
theorem exists_quantumHilbertSpace_equiv_Lp :
    ∃ Φ : quantumHilbertSpace 𝓘(ℝ, V) V h ≃ₗᵢ[ℂ]
        MeasureTheory.Lp ℂ 2 (Module.finBasisOfFinrankEq ℝ V h).addHaar,
      ∀ ψ : ComplementaryLemmas.CompactHalfDensity 𝓘(ℝ, V) V h,
        Φ (ofHalfDensity ψ) =ᵐ[(Module.finBasisOfFinrankEq ℝ V h).addHaar]
          fun x ↦ ψ.1 ⟨x, Manifold.coordFrame 𝓘(ℝ, V) h x x⟩ := by
  obtain ⟨Φ, hΦ⟩ := ComplementaryLemmas.CompactHalfDensity.exists_completion_equiv_Lp h
  refine ⟨Φ, fun ψ ↦ ?_⟩
  have hψ := (ComplementaryLemmas.CompactHalfDensity.memLp_coeff ψ).coeFn_toLp
  rw [← hΦ] at hψ
  exact hψ

/-- The quantum Hilbert space of a point is `ℂ`: the norm of a half-density is its absolute value at
the frame of the point. -/
theorem norm_quantumHilbertSpace_point (h₀ : Module.finrank ℝ V = 0)
    (ψ : ComplementaryLemmas.CompactHalfDensity 𝓘(ℝ, V) V h₀) :
    ‖ofHalfDensity ψ‖ =
      ‖ψ.1 ⟨0, Manifold.coordFrame 𝓘(ℝ, V) h₀ 0 0⟩‖ := by
  refine (UniformSpace.Completion.norm_coe ψ).trans ?_
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ComplementaryLemmas.CompactHalfDensity.inner_of_finrank_eq_zero,
    ← Complex.normSq_eq_conj_mul_self]
  rfl

end VectorSpace

/-- The theta graph: three edges join two vertices, and the end `k` of the edge `e` is the half-edge
`e` of the vertex `k`. -/
abbrev thetaGraph : HalfEdgeTrivalentGraph where
  Vertex := Fin 2
  Edge := Fin 3
  ends := Equiv.prodComm _ _

/-- The empty trivalent graph. -/
abbrev emptyGraph : HalfEdgeTrivalentGraph where
  Vertex := Empty
  Edge := Empty
  ends := Equiv.equivOfIsEmpty _ _

/-- The one-dimensional model: the basis `1` of `ℝ`. -/
def lineBasis : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ

/-- The quadratic part `Q(x, y) = 2xy`. -/
def lineQ : LinearMap.BilinForm ℝ ℝ := (2 : ℝ) • LinearMap.mul ℝ ℝ

/-- The cubic part `T(x, y, z) = 3xyz`. -/
def lineT : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := (3 : ℝ) • (LinearMap.mul ℝ ℝ).compr₂ (LinearMap.mul ℝ ℝ)

/-- Characterisation (handshake): a trivalent graph has `2|E| = 3|V|`, so `|V| = 2l`, `|E| = 3l`
and its Euler number is `−l`. -/
theorem HalfEdgeTrivalentGraph.two_mul_card_edge (Γ : HalfEdgeTrivalentGraph) :
    2 * Fintype.card Γ.Edge = 3 * Fintype.card Γ.Vertex := by
  have := Fintype.card_congr Γ.ends
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  omega

/-- Agreement with `ht-def-trivalent-graph`: in the underlying `TrivalentGraph`, edge `e` joins the
vertices carrying its two ends. -/
theorem HalfEdgeTrivalentGraph.toTrivalentGraph_ends (Γ : HalfEdgeTrivalentGraph)
    [DecidableEq Γ.Vertex] (e : Γ.Edge) :
    Γ.toTrivalentGraph.ends e = s((Γ.ends (e, 0)).1, (Γ.ends (e, 1)).1) := by
  rfl

/-- Agreement with `ht-def-trivalent-graph`: the image of `Γ` is trivalent, every vertex having
valence three (a self-loop counted twice), the three slots of `Fin 3`. -/
theorem HalfEdgeTrivalentGraph.toTrivalentGraph_valence (Γ : HalfEdgeTrivalentGraph)
    [DecidableEq Γ.Vertex] (v : Γ.Vertex) :
    ∑ e, (Γ.toTrivalentGraph.ends e).toMultiset.count v = 3 :=
  Γ.toTrivalentGraph.valence_eq_three v

/-- The underlying graph of the theta graph joins `0` and `1` by each of its three edges. -/
theorem thetaGraph_toTrivalentGraph_ends (e : Fin 3) :
    thetaGraph.toTrivalentGraph.ends e = s((0 : Fin 2), 1) := by
  fin_cases e <;> rfl

/-- On `ℝ` with `Q = 2xy`, `T = 3xyz`, the theta graph gives
`L³ T² = (1/2)³ · 3² = 9/8` (the propagator is `Q⁻¹`, not `Q`). -/
theorem contraction_theta : thetaGraph.contraction lineBasis lineQ lineT = 9 / 8 := by
  have hL : (LinearMap.BilinForm.toMatrix lineBasis lineQ)⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i; fin_cases j
    simp only [lineBasis, lineQ, map_smul, Fin.zero_eta, Fin.isValue, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.of_apply, Matrix.smul_apply,
      LinearMap.BilinForm.toMatrix_apply, Module.Basis.singleton_apply, LinearMap.mul_apply_apply,
      mul_one, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀,
      Finset.sum_const, Finset.card_singleton, one_smul, Matrix.one_apply_eq]
  rw [HalfEdgeTrivalentGraph.contraction, hL, Fintype.sum_unique]
  simp only [Matrix.of_apply, lineT, lineBasis, Module.Basis.singleton_apply,
    LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.mul_apply', smul_eq_mul]
  norm_num [Finset.card_univ, Fintype.card_fin]

/-- Degenerate case: the empty graph contracts to `1` (empty products), for any data. -/
theorem contraction_empty {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (Q : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    emptyGraph.contraction b Q T = 1 := by
  rw [HalfEdgeTrivalentGraph.contraction, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Fin.isValue, Finset.prod_empty, mul_one]

/-- At the Kashaev point `q = A⁴ = e^{2πi/N}`. -/
theorem evalKashaev_T_four (N : ℕ) : evalKashaev N (T 4) = exp (2 * π * I / N) := by
  rw [evalKashaev, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Test (`N = 1`): `A = e^{πi/2} = i`. -/
theorem evalKashaev_one_T_one : evalKashaev 1 (T 1) = I := by
  rw [evalKashaev, eval₂_T, zpow_one, Units.val_mk0]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

section Normalized

variable (K : FramedLink (ℝ × ℝ × ℝ))
  (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) // euclideanChart ∈ SkeinCube.orientedCharts o})
  (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)}) (N : ℕ)

/-- Characterisation: `J_N(U) · J_N(K) = J_{K,N}` (the normalised polynomial times the unknot's
is the unnormalised one) whenever `J_{U,N} ≠ 0` divides `J_{K,N}`. -/
theorem unknot_mul_normalizedColoredJones
    (h0 : FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) ≠ 0)
    (h : FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) ∣ K.coloredJonesUniform o fr N) :
    FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) *
        K.normalizedColoredJonesLaurent o fr N =
      K.coloredJonesUniform o fr N := by
  rw [FramedLink.normalizedColoredJonesLaurent, dif_pos ⟨h0, h⟩]
  exact h.choose_spec.symm

/-- Characterisation: the normalised polynomial is the exact quotient by `J_{U,N} ≠ 0`. -/
theorem normalizedColoredJones_eq_of_mul_eq (p : ℤ[T;T⁻¹])
    (h0 : FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) ≠ 0)
    (hp : FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) * p =
      K.coloredJonesUniform o fr N) :
    K.normalizedColoredJonesLaurent o fr N = p :=
  mul_left_cancel₀ h0
    ((unknot_mul_normalizedColoredJones K o fr N h0 ⟨p, hp.symm⟩).trans hp.symm)

end Normalized

/-- Characterisation: a sequence with constant ratio `J_{N+1}/J_N = e^w`, `Im w ∈ (−π, π]`, has
`CS = 2π Im w`. -/
theorem chernSimonsOfAsymptotics_of_ratio (J : ℕ → ℂ) (w : ℂ) (hw₁ : -π < w.im) (hw₂ : w.im ≤ π)
    (h : ∀ N, J (N + 1) / J N = exp w) :
    chernSimonsOfAsymptotics J = ((2 * π * w.im : ℝ) : AddCircle (π ^ 2)) := by
  have ht : Tendsto (fun N ↦ J (N + 1) / J N) atTop (𝓝 (exp w)) := by
    simp only [h]; exact tendsto_const_nhds
  have hr : HasRatioLimit J := ⟨_, ht⟩
  rw [chernSimonsOfAsymptotics, dif_pos hr, tendsto_nhds_unique hr.choose_spec ht,
    log_exp hw₁ hw₂]

/-- `J_N = exp(N (Vol + i CS)/2π)` with `CS ∈ (−2π², 2π²]` gives back `CS`. -/
theorem chernSimonsOfAsymptotics_exp (vol cs : ℝ) (h₁ : -(2 * π ^ 2) < cs)
    (h₂ : cs ≤ 2 * π ^ 2) :
    chernSimonsOfAsymptotics (fun N ↦ exp (N * ((vol + cs * I) / (2 * π)))) =
      (cs : AddCircle (π ^ 2)) := by
  have hw : ((vol + cs * I) / (2 * π) : ℂ) =
      ((vol / (2 * π) : ℝ) : ℂ) + ((cs / (2 * π) : ℝ) : ℂ) * I := by
    push_cast; ring
  have hpi : 0 < 2 * π := by positivity
  have him : ((vol + cs * I) / (2 * π) : ℂ).im = cs / (2 * π) := by
    rw [hw]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
    ring
  rw [chernSimonsOfAsymptotics_of_ratio _ ((vol + cs * I) / (2 * π))]
  · rw [him]; congr 1; field_simp
  · rw [him, lt_div_iff₀ hpi]; nlinarith [Real.pi_pos]
  · rw [him, div_le_iff₀ hpi]; nlinarith [Real.pi_pos]
  · intro N
    rw [← exp_sub]; congr 1; push_cast; ring

/-- Degenerate case (the unknot): if the normalised `J_N(K)` is `1` for all large `N` (for the
unknot, every `N ≥ 1`; the value at `N = 0` is the junk `0`), then `CS = 0`. -/
theorem chernSimonsViaColoredJones_of_normalized_eq_one (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)})
    (h : ∀ᶠ N in atTop, K.normalizedColoredJonesLaurent o fr N = 1) :
    K.chernSimonsViaColoredJones o fr = 0 := by
  have ht : Tendsto (fun N ↦ evalKashaev (N + 1) (K.normalizedColoredJonesLaurent o fr (N + 1)) /
      evalKashaev N (K.normalizedColoredJonesLaurent o fr N)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with N hN hN1
    rw [hN, hN1, map_one, map_one, div_one]
  have hr : HasRatioLimit fun N ↦ evalKashaev N (K.normalizedColoredJonesLaurent o fr N) :=
    ⟨_, ht⟩
  rw [FramedLink.chernSimonsViaColoredJones, chernSimonsOfAsymptotics, dif_pos hr,
    tendsto_nhds_unique hr.choose_spec ht, log_one, zero_im, mul_zero, QuotientAddGroup.mk_zero]

/-- Degenerate case (junk value): if `J_{U,N}` never divides `J_{K,N}`, every normalised value is
the junk `0` and `CS = 0`. -/
theorem chernSimonsViaColoredJones_of_not_dvd (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)})
    (h : ∀ N,
      ¬ FramedLink.unknot.framedColoredJones o.1 (fun _ ↦ N) ∣ K.coloredJonesUniform o fr N) :
    K.chernSimonsViaColoredJones o fr = 0 := by
  have hJ : ∀ N, K.normalizedColoredJonesLaurent o fr N = 0 := fun N ↦ by
    rw [FramedLink.normalizedColoredJonesLaurent, dif_neg fun h' ↦ h N h'.2]
  have ht : Tendsto (fun N ↦ evalKashaev (N + 1) (K.normalizedColoredJonesLaurent o fr (N + 1)) /
      evalKashaev N (K.normalizedColoredJonesLaurent o fr N)) atTop (𝓝 0) := by
    simp only [hJ, map_zero, div_zero]; exact tendsto_const_nhds
  have hr : HasRatioLimit fun N ↦ evalKashaev N (K.normalizedColoredJonesLaurent o fr N) :=
    ⟨_, ht⟩
  rw [FramedLink.chernSimonsViaColoredJones, chernSimonsOfAsymptotics, dif_pos hr,
    tendsto_nhds_unique hr.choose_spec ht, log_zero, zero_im, mul_zero, QuotientAddGroup.mk_zero]

/-- A sequence whose ratios `J_{N+1}/J_N` take the value `a` at even and `b ≠ a` at odd `N` has no
ratio limit. -/
theorem not_tendsto_ratio_of_alternating (J : ℕ → ℂ) (a b : ℂ) (hab : a ≠ b)
    (he : ∀ n : ℕ, J (2 * n + 1) / J (2 * n) = a)
    (ho : ∀ n : ℕ, J (2 * n + 1 + 1) / J (2 * n + 1) = b) (r : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ J (N + 1) / J N) atTop (𝓝 r) := by
  intro h
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ _ by omega) tendsto_id
  have h3 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ _ by omega) tendsto_id
  have hev := h.comp h2
  have hod := h.comp h3
  simp only [Function.comp_def, he, ho] at hev hod
  exact hab ((tendsto_nhds_unique hev tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique hod tendsto_const_nhds))

/-- The ratios of `J_N = e^N (2 + (-1)^N)` at even `N`: `e/3`. -/
theorem Josc_ratio_even (n : ℕ) :
    (fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N)) (2 * n + 1) /
      (fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N)) (2 * n) = exp 1 / 3 := by
  simp only [pow_succ, pow_mul]
  push_cast
  rw [exp_add]
  field_simp [exp_ne_zero]
  ring

/-- The ratios of `J_N = e^N (2 + (-1)^N)` at odd `N`: `3e`. -/
theorem Josc_ratio_odd (n : ℕ) :
    (fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N)) (2 * n + 1 + 1) /
      (fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N)) (2 * n + 1) = 3 * exp 1 := by
  simp only [pow_succ, pow_mul]
  push_cast
  rw [exp_add, exp_add]
  field_simp [exp_ne_zero]
  ring

/-- `e/3 ≠ 3e`. -/
theorem exp_one_div_three_ne : exp 1 / 3 ≠ 3 * exp 1 := by
  intro h
  exact exp_ne_zero 1 (by linear_combination (-3 / 8 : ℂ) * h)

/-- The ratios of `J_N = e^{cN} (2 + (-1)^N)` at even `N`: `e^c / 3`. -/
theorem oscSeq_ratio_even (c : ℂ) (n : ℕ) :
    (fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N)) (2 * n + 1) /
      (fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N)) (2 * n) = exp c / 3 := by
  simp only [pow_succ, pow_mul]
  push_cast
  rw [show c * (2 * n + 1) = c * (2 * n) + c by ring, exp_add]
  field_simp [exp_ne_zero]
  ring

/-- The ratios of `J_N = e^{cN} (2 + (-1)^N)` at odd `N`: `3 e^c`. -/
theorem oscSeq_ratio_odd (c : ℂ) (n : ℕ) :
    (fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N)) (2 * n + 1 + 1) /
      (fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N)) (2 * n + 1) = 3 * exp c := by
  simp only [pow_succ, pow_mul]
  push_cast
  rw [show c * (2 * n + 1 + 1) = c * (2 * n + 1) + c by ring, exp_add]
  field_simp [exp_ne_zero]
  ring

/-- `e^c / 3 ≠ 3 e^c`. -/
theorem exp_div_three_ne (c : ℂ) : exp c / 3 ≠ 3 * exp c := by
  intro h
  exact exp_ne_zero c (by linear_combination (-3 / 8 : ℂ) * h)

/-- `2 + (-1)^N` lies in `[1, 3]`. -/
theorem two_add_neg_one_pow_mem (N : ℕ) : 1 ≤ (2 + (-1 : ℝ) ^ N) ∧ (2 + (-1 : ℝ) ^ N) ≤ 3 := by
  rcases neg_one_pow_eq_or ℝ N with h | h <;> rw [h] <;> norm_num

/-- `log (2 + (-1)^N) / N → 0`. -/
theorem tendsto_log_two_add_neg_one_pow_div :
    Tendsto (fun N : ℕ ↦ Real.log (2 + (-1 : ℝ) ^ N) / N) atTop (𝓝 0) :=
  squeeze_zero (fun N ↦ div_nonneg (Real.log_nonneg (two_add_neg_one_pow_mem N).1) N.cast_nonneg)
    (fun N ↦ div_le_div_of_nonneg_right (Real.log_le_log
      (by linarith [(two_add_neg_one_pow_mem N).1]) (two_add_neg_one_pow_mem N).2) N.cast_nonneg)
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))

/-- The ratio regime is strict: `J_N = e^N (2 + (-1)^N)` (ratios alternating `e/3` and `3e`) is
not in it, though `log J_N / N → 1` (`tendsto_log_Josc`).
Catalogue: qt-def-chern-simons-invariant-of-a-possibly-non-hyperbolic-knot-via. -/
theorem not_hasRatioLimit_Josc : ¬ HasRatioLimit fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N) :=
  fun ⟨r, hr⟩ ↦ not_tendsto_ratio_of_alternating (fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N))
    (exp 1 / 3) (3 * exp 1) exp_one_div_three_ne Josc_ratio_even Josc_ratio_odd r hr

/-- The source's limit exists at `J_N = e^N (2 + (-1)^N)`: `log J_N / N → 1` (principal branch;
`J_N` is a positive real). -/
theorem tendsto_log_Josc :
    Tendsto (fun N : ℕ ↦ log (exp (N : ℂ) * (2 + (-1) ^ N)) / N) atTop (𝓝 1) := by
  have hc : ∀ N : ℕ, 1 ≤ (2 + (-1 : ℝ) ^ N) ∧ (2 + (-1 : ℝ) ^ N) ≤ 3 := fun N ↦ by
    rcases neg_one_pow_eq_or ℝ N with h | h <;> rw [h] <;> norm_num
  have hlog : ∀ N : ℕ, log (exp (N : ℂ) * (2 + (-1) ^ N)) / N =
      (((N + Real.log (2 + (-1 : ℝ) ^ N)) / N : ℝ) : ℂ) := fun N ↦ by
    have hpos : 0 < 2 + (-1 : ℝ) ^ N := by linarith [(hc N).1]
    have he : exp (N : ℂ) * (2 + (-1) ^ N) = ((Real.exp N * (2 + (-1 : ℝ) ^ N) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [he, ← ofReal_log (by positivity), Real.log_mul (Real.exp_pos _).ne' hpos.ne',
      Real.log_exp]
    push_cast; rfl
  simp only [hlog]
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num]
  refine (continuous_ofReal.tendsto _).comp ?_
  have h0 : Tendsto (fun N : ℕ ↦ Real.log (2 + (-1 : ℝ) ^ N) / N) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ div_nonneg (Real.log_nonneg (hc N).1) N.cast_nonneg)
      (fun N ↦ div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith [(hc N).1]) (hc N).2) N.cast_nonneg)
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 3))
  have h1 := h0.const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  field_simp

/-- Off the ratio regime the value is the declared junk `0`: at `J_N = e^N (2 + (-1)^N)`, whose
ratios diverge. This example tells the deterministic junk from an unspecified choice.
Catalogue: qt-def-chern-simons-invariant-of-a-possibly-non-hyperbolic-knot-via. -/
theorem chernSimonsOfAsymptotics_junk_at_Josc :
    chernSimonsOfAsymptotics (fun N : ℕ ↦ exp (N : ℂ) * (2 + (-1) ^ N)) = 0 := by
  rw [chernSimonsOfAsymptotics, dif_neg not_hasRatioLimit_Josc]

/-- Characterisation on the regime: whenever the ratios `J_{N+1}/J_N` tend to `r`, the value is
`2π Im log r mod π²` (principal branch; `r = 0` gives `0`).
Catalogue: qt-def-chern-simons-invariant-of-a-possibly-non-hyperbolic-knot-via. -/
theorem chernSimonsOfAsymptotics_of_tendsto (J : ℕ → ℂ) (r : ℂ)
    (h : Tendsto (fun N : ℕ ↦ J (N + 1) / J N) atTop (𝓝 r)) :
    chernSimonsOfAsymptotics J = ((2 * π * (log r).im : ℝ) : AddCircle (π ^ 2)) := by
  have hr : HasRatioLimit J := ⟨r, h⟩
  rw [chernSimonsOfAsymptotics, dif_pos hr, tendsto_nhds_unique hr.choose_spec h]

/-- A sound, non-degenerate object in the regime: `J_N = e^{N(1+i)}` has ratio limit `e^{1+i}`,
and the value is `2π mod π²` (not the junk `0`, as `0 < 2π < π²`).
Catalogue: qt-def-chern-simons-invariant-of-a-possibly-non-hyperbolic-knot-via. -/
theorem hasRatioLimit_exp_one_add_I :
    HasRatioLimit (fun N : ℕ ↦ exp (N * (1 + I))) ∧
      chernSimonsOfAsymptotics (fun N : ℕ ↦ exp (N * (1 + I))) =
        ((2 * π : ℝ) : AddCircle (π ^ 2)) := by
  have hq : ∀ N : ℕ, exp (((N + 1 : ℕ) : ℂ) * (1 + I)) / exp ((N : ℂ) * (1 + I)) =
      exp (1 + I) := fun N ↦ by
    rw [← exp_sub]
    congr 1
    push_cast
    ring
  have ht : Tendsto (fun N : ℕ ↦ exp (((N + 1 : ℕ) : ℂ) * (1 + I)) / exp ((N : ℂ) * (1 + I)))
      atTop (𝓝 (exp (1 + I))) := by
    simp only [hq]
    exact tendsto_const_nhds
  have him : (1 + I).im = 1 := by
    simp only [add_im, one_im, I_im, zero_add]
  refine ⟨⟨_, ht⟩, ?_⟩
  rw [chernSimonsOfAsymptotics_of_tendsto _ _ ht,
    log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.two_le_pi]), him,
    mul_one]

/-- The continued-logarithm reading of the source
(`exp ℓ_N = J_N`, `ℓ_{N+1} − ℓ_N = log (J_{N+1}/J_N)` eventually, `ℓ_N / N → L`, value
`2π Im L`) is NOT what the definition computes: at `J_N = e^{(1+i/4)N} (2 + (-1)^N)`,
`ℓ_N = (1+i/4)N + log (2 + (-1)^N)`, that reading gives `π/2` and the definition the
junk `0`.
Catalogue: qt-def-chern-simons-invariant-of-a-possibly-non-hyperbolic-knot-via. -/
theorem not_chernSimonsOfAsymptotics_eq_of_continuedLog :
    ¬ ∀ (J ℓ : ℕ → ℂ) (L : ℂ), (∀ N, exp (ℓ N) = J N) →
      (∀ᶠ N in atTop, ℓ (N + 1) - ℓ N = log (J (N + 1) / J N)) →
      Tendsto (fun N : ℕ ↦ ℓ N / N) atTop (𝓝 L) →
      chernSimonsOfAsymptotics J = ((2 * π * L.im : ℝ) : AddCircle (π ^ 2)) := by
  intro hall
  set c : ℂ := ⟨1, 1 / 4⟩ with hcdef
  have hcim : c.im = 1 / 4 := rfl
  set ℓ : ℕ → ℂ := fun N ↦ c * N + (Real.log (2 + (-1 : ℝ) ^ N) : ℂ) with hℓ
  have hexp : ∀ N, exp (ℓ N) = exp (c * N) * (2 + (-1) ^ N) := fun N ↦ by
    have hpos : 0 < 2 + (-1 : ℝ) ^ N := by linarith [(two_add_neg_one_pow_mem N).1]
    rw [hℓ, exp_add, ← ofReal_exp, Real.exp_log hpos]
    push_cast
    rfl
  have hstep : ∀ N : ℕ, ℓ (N + 1) - ℓ N =
      log (exp (c * ((N + 1 : ℕ) : ℂ)) * (2 + (-1) ^ (N + 1)) /
        (exp (c * (N : ℂ)) * (2 + (-1) ^ N))) := fun N ↦ by
    rw [← hexp, ← hexp, ← exp_sub]
    have hw : ℓ (N + 1) - ℓ N =
        c + ((Real.log (2 + (-1 : ℝ) ^ (N + 1)) - Real.log (2 + (-1 : ℝ) ^ N) : ℝ) : ℂ) := by
      rw [hℓ]
      push_cast
      ring
    have him : (ℓ (N + 1) - ℓ N).im = 1 / 4 := by
      rw [hw, add_im, ofReal_im, add_zero, hcim]
    rw [log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.two_le_pi])]
  have hlim : Tendsto (fun N : ℕ ↦ ℓ N / N) atTop (𝓝 c) := by
    have h1 := ((continuous_ofReal.tendsto 0).comp tendsto_log_two_add_neg_one_pow_div).const_add c
    rw [ofReal_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [Function.comp_apply, hℓ]
    push_cast
    field_simp
  have hval := hall (fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N)) ℓ c hexp
    (Eventually.of_forall hstep) hlim
  have hn : ¬ HasRatioLimit fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N) :=
    fun ⟨r, hr⟩ ↦ not_tendsto_ratio_of_alternating (fun N : ℕ ↦ exp (c * N) * (2 + (-1) ^ N))
      (exp c / 3) (3 * exp c) (exp_div_three_ne c) (oscSeq_ratio_even c) (oscSeq_ratio_odd c) r hr
  rw [chernSimonsOfAsymptotics, dif_neg hn, hcim, eq_comm, AddCircle.coe_eq_zero_iff] at hval
  obtain ⟨n, hn'⟩ := hval
  rw [zsmul_eq_mul] at hn'
  have h3 : 2 ≤ π := Real.two_le_pi
  rcases le_or_gt n 0 with hle | hlt
  · have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith [sq_nonneg π]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hlt
    nlinarith [sq_nonneg π]

end ChernSimons.ComplexSanity
