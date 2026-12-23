import Canon.Geometry.Manifold.MorseTheory.FramedFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FramedFunctionSanity

/-- `−x²` as a smooth map. -/
def negSqR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => -x ^ 2, contMDiff_iff_contDiff.2 (contDiff_id.pow 2).neg⟩

/-- `x³` as a smooth map. -/
def cubeR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x => x ^ 3, contMDiff_iff_contDiff.2 (contDiff_id.pow 3)⟩

/-- The zero function as a smooth map. -/
def zeroR : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ => 0, contMDiff_const⟩

theorem clm_real_apply (L : ℝ →L[ℝ] ℝ) (t : ℝ) : L t = t * L 1 := by
  rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

theorem fderiv_fderiv_apply_one (f : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ (fderiv ℝ f) x 1 1 = deriv (deriv f) x := by
  have e : iteratedDeriv 2 f x = deriv (deriv f) x := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [← e, iteratedDeriv_eq_iteratedFDeriv]
  exact (iteratedFDeriv_two_apply (𝕜 := ℝ) f x fun _ => 1).symm

theorem hessian_real_apply (f : ℝ → ℝ) (x v w : ℝ) :
    hessian 𝓘(ℝ, ℝ) f x v w = v * w * deriv (deriv f) x := by
  have h : hessian 𝓘(ℝ, ℝ) f x = fderiv ℝ (fderiv ℝ f) x := by
    simp only [hessian, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, PartialEquiv.refl_coe, PartialEquiv.refl_symm, CompTriple.comp_eq,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, id]
  have h2 : fderiv ℝ (fderiv ℝ f) x v = v • fderiv ℝ (fderiv ℝ f) x 1 := by
    rw [← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  rw [h, h2]
  change v • (fderiv ℝ (fderiv ℝ f) x 1 w) = _
  rw [clm_real_apply (fderiv ℝ (fderiv ℝ f) x 1) w, fderiv_fderiv_apply_one, smul_eq_mul]
  ring

theorem deriv_negSq (y : ℝ) : deriv (fun x : ℝ => -x ^ 2) y = -2 * y :=
  (hasDerivAt_pow 2 y).neg.deriv.trans (by norm_num)

theorem deriv_cube (y : ℝ) : deriv (fun x : ℝ => x ^ 3) y = 3 * y ^ 2 :=
  (hasDerivAt_pow 3 y).deriv.trans (by norm_num)

theorem deriv2_negSq (x : ℝ) : deriv (deriv fun x : ℝ => -x ^ 2) x = -2 := by
  rw [show (deriv fun x : ℝ => -x ^ 2) = fun y => -2 * y from funext deriv_negSq]
  exact (HasDerivAt.const_mul (-2) (hasDerivAt_id' x)).deriv.trans (by ring)

theorem deriv2_sq (x : ℝ) : deriv (deriv fun x : ℝ => x ^ 2) x = 2 := by
  rw [show (deriv fun x : ℝ => x ^ 2) = fun y => 2 * y from
    funext fun y => (hasDerivAt_pow 2 y).deriv.trans (by norm_num)]
  exact (HasDerivAt.const_mul 2 (hasDerivAt_id' x)).deriv.trans (by ring)

theorem deriv2_cube_zero : deriv (deriv fun x : ℝ => x ^ 3) 0 = 0 := by
  rw [show (deriv fun x : ℝ => x ^ 3) = fun y => 3 * y ^ 2 from funext deriv_cube]
  exact (HasDerivAt.const_mul 3 (hasDerivAt_pow 2 (0 : ℝ))).deriv.trans (by norm_num)

theorem isRegularPoint_real (f : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x)
    (h : deriv f x ≠ 0) : IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x := by
  refine ⟨mdifferentiableAt_iff_differentiableAt.2 hf, fun r => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, fderiv ℝ f x s = (show ℝ from r) :=
    ⟨(show ℝ from r) / deriv f x, by rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ _ h]⟩
  exact ⟨s, by rw [mfderiv_eq_fderiv]; exact hs⟩

theorem not_isRegularPoint_real (f : ℝ → ℝ) (x : ℝ) (h : deriv f x = 0) :
    ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x := by
  rintro ⟨-, hs⟩
  obtain ⟨v, hv⟩ := hs (1 : ℝ)
  have hv' : fderiv ℝ f x v = 1 := by rw [← mfderiv_eq_fderiv]; exact hv
  have e := fderiv_eq_smul_deriv (f := f) (x := x) (show ℝ from v)
  rw [h] at e
  exact zero_ne_one ((e.trans (smul_zero (show ℝ from v))).symm.trans hv')

theorem finrank_clm_real : Module.finrank ℝ (ℝ →L[ℝ] ℝ) = 1 :=
  (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ).finrank_eq.symm.trans (Module.finrank_self ℝ)

theorem isNondegenerate_real (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ) (h1 : deriv f x = 0)
    (h2 : deriv (deriv f) x ≠ 0) : IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) f x := by
  have hd : JetSpace.differential one_le_two (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f x) = fderiv ℝ f x :=
    mfderiv_eq_fderiv
  have hS : jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f x ∈ JetSpace.corankStratum 𝓘(ℝ, ℝ) ℝ one_le_two 1 := by
    show Module.finrank ℝ (LinearMap.range (JetSpace.differential one_le_two
      (jet 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f x) : ℝ →ₗ[ℝ] ℝ)) + 1 = 1
    have h0 : fderiv ℝ f x = 0 :=
      ContinuousLinearMap.ext_ring (by rw [fderiv_eq_smul_deriv, h1, smul_zero]; rfl)
    rw [hd, h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]
  refine Exists.intro hS ?_
  show Module.finrank ℝ (LinearMap.range (JetSpace.hessian ⟨_, hS⟩ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ)) + 0 =
    min (Module.finrank ℝ ℝ) (Module.finrank ℝ (ℝ →L[ℝ] ℝ))
  rw [finrank_clm_real, Module.finrank_self, min_self, add_zero]
  refine le_antisymm ((LinearMap.finrank_range_le _).trans (Module.finrank_self ℝ).le) ?_
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  have e : JetSpace.hessian ⟨_, hS⟩ 1 1 = deriv (deriv f) x := by
    show hessian 𝓘(ℝ, ℝ) f x 1 1 = _
    rw [hessian_real_apply]; ring
  have e2 : (JetSpace.hessian ⟨_, hS⟩ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ) 1 1 = 0 := by rw [h0]; rfl
  exact h2 (e.symm.trans e2)

theorem not_isNondegenerate_real (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (x : ℝ)
    (h2 : deriv (deriv f) x = 0) : ¬ IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) f x := by
  rintro ⟨h, hmem⟩
  have h0 : JetSpace.hessian ⟨_, h⟩ = 0 := by
    refine ContinuousLinearMap.ext_ring (ContinuousLinearMap.ext_ring ?_)
    show hessian 𝓘(ℝ, ℝ) f x 1 1 = 0
    rw [hessian_real_apply, h2, mul_zero]
  change Module.finrank ℝ (LinearMap.range (JetSpace.hessian ⟨_, h⟩ : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ)) + 0 =
    min (Module.finrank ℝ ℝ) (Module.finrank ℝ (ℝ →L[ℝ] ℝ)) at hmem
  rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot,
    finrank_clm_real, Module.finrank_self] at hmem
  simp only [add_zero, min_self, zero_ne_one] at hmem

/-- At an interior point the chart Hessian of `Manifold.morseIndex` (derivatives in `E`) is the
Hessian `Manifold.hessian` of the framing (derivatives within `range I`), so the frame length and
`hessian_frame` refer to the same form. -/
theorem chartHessian_eq_hessian {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) {x : M} (hx : I.IsInteriorPoint x) : secondDerivInChart I f x = hessian I f x := by
  have hw : writtenInExtChartAt I 𝓘(ℝ) x f = f ∘ (extChartAt I x).symm := by
    ext y
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq]
  have hn : ∀ᶠ y in nhds (extChartAt I x x), range I ∈ nhds y :=
    (isOpen_interior.eventually_mem hx).mono fun y hy => mem_interior_iff_mem_nhds.1 hy
  rw [secondDerivInChart, hessian, hw, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]
  exact Filter.EventuallyEq.fderiv_eq (hn.mono fun y hy => (fderivWithin_of_mem_nhds hy).symm)

/-- Reuse: for finite-dimensional `E`, `Manifold.morseIndex` is Mathlib's negative inertia index
`sigNeg` of the quadratic form of the chart Hessian (both are the largest dimension of a subspace
on which it is negative definite). Through `QuadraticForm.sigNeg_of_equiv_weightedSumSquares`
(Sylvester) the index of the normal form `Q_m` is its number `m` of negative squares. -/
theorem morseIndex_eq_sigNeg {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] (f : M → ℝ) (b : M) :
    morseIndex I f b =
      sigNeg (LinearMap.BilinMap.toQuadraticMap (secondDerivInChart I f b).toLinearMap₁₂) := by
  refine ((sigNeg_isGreatest _).csSup_eq.symm.trans (congrArg sSup ?_)).symm
  ext d
  refine exists_congr fun V => and_congr_right fun _ => ?_
  refine ⟨fun h v hvV hv0 => ?_, fun h v hv => ?_⟩
  · exact neg_pos.1 (h ⟨v, hvV⟩ fun h0 => hv0 (congrArg Subtype.val h0))
  · exact neg_pos.2 (h v v.2 fun h0 => hv (Subtype.ext h0))

/-- On `ℝ` the Morse index at `x` is `1` if `f''(x) < 0` and `0` otherwise. -/
theorem morseIndex_real (f : ℝ → ℝ) (x : ℝ) :
    morseIndex 𝓘(ℝ, ℝ) f x = if deriv (deriv f) x < 0 then 1 else 0 := by
  rw [morseIndex, chartHessian_eq_hessian _ f BoundarylessManifold.isInteriorPoint]
  have hle : ∀ V : Submodule ℝ ℝ, Module.finrank ℝ V ≤ 1 := fun V =>
    (Submodule.finrank_le V).trans (Module.finrank_self ℝ).le
  split_ifs with hc
  · have h1 : (1 : ℕ) ∈ {d | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = d ∧
        ∀ v ∈ V, v ≠ 0 → hessian 𝓘(ℝ, ℝ) f x v v < 0} := by
      refine ⟨⊤, by rw [finrank_top, Module.finrank_self], fun v _ hv => ?_⟩
      rw [hessian_real_apply]
      exact mul_neg_of_pos_of_neg (mul_self_pos.2 hv) hc
    have hb : ∀ d ∈ {d | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = d ∧
        ∀ v ∈ V, v ≠ 0 → hessian 𝓘(ℝ, ℝ) f x v v < 0}, d ≤ 1 := by
      rintro d ⟨V, rfl, -⟩; exact hle V
    exact le_antisymm (csSup_le ⟨1, h1⟩ hb) (le_csSup ⟨1, hb⟩ h1)
  · have h0 : (0 : ℕ) ∈ {d | ∃ V : Submodule ℝ ℝ, Module.finrank ℝ V = d ∧
        ∀ v ∈ V, v ≠ 0 → hessian 𝓘(ℝ, ℝ) f x v v < 0} :=
      ⟨⊥, finrank_bot ℝ ℝ, fun v hv hv0 => (hv0 ((Submodule.mem_bot ℝ).1 hv)).elim⟩
    refine Nat.le_zero.1 (csSup_le ⟨0, h0⟩ ?_)
    rintro d ⟨V, rfl, hV⟩
    have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
      by_contra hv0
      have := hV v hv hv0
      rw [hessian_real_apply] at this
      exact (mul_nonneg (mul_self_nonneg v) (not_lt.1 hc)).not_gt this
    rw [this, finrank_bot ℝ ℝ]

/-- `0` is a nondegenerate critical point of index `1` of `−x²` (a local maximum of the
`1`-manifold `ℝ`: index `n`). -/
theorem morseIndex_negSq : morseIndex 𝓘(ℝ, ℝ) (fun x : ℝ => -x ^ 2) 0 = 1 := by
  rw [morseIndex_real, deriv2_negSq, if_pos (by norm_num)]

/-- `0` is a critical point of index `0` of `x²` (a local minimum). -/
theorem morseIndex_sq : morseIndex 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2) 0 = 0 := by
  rw [morseIndex_real, deriv2_sq, if_neg (by norm_num)]

/-- Characterisation (birth-death index): the index of `x³` at its birth-death point `0` is the
`m = 0` of its normal form: the Hessian vanishes, so it has no negative-definite line. -/
theorem morseIndex_cube : morseIndex 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 = 0 := by
  rw [morseIndex_real, deriv2_cube_zero, if_neg (lt_irrefl 0)]

/-- `x³` (the family `x³ − t x` at `t = 0`) has a birth-death singularity of index `0`
at `0`. -/
theorem cube_isBirthDeathPoint : IsBirthDeathPoint 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3) 0 0 :=
  ⟨0, Module.Basis.singleton (Fin 1) ℝ, (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).toPartialDiffeomorph,
    mem_univ _, rfl, le_rfl, fun y _ => by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, birthDeathNormalForm,
        morseNormalForm, Finset.univ_eq_empty, not_lt_zero,
        ↓reduceIte, Diffeomorph.toPartialDiffeomorph, Diffeomorph.toHomeomorph_toEquiv,
        Diffeomorph.refl_toEquiv, Equiv.refl_toPartialEquiv, PartialEquiv.refl_coe, id_eq,
        Module.Basis.singleton_repr, Finset.sum_const, Finset.card_empty, zero_nsmul, Fin.last_zero,
        Fin.isValue, zero_add]⟩

/-- The birth-death point `0` of `x³` is neither a regular point nor a nondegenerate
critical point. -/
theorem cube_not_regular_not_nondegenerate :
    ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cubeR 0 ∧ ¬ IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ) cubeR 0 :=
  ⟨not_isRegularPoint_real _ _ (by
      show deriv (fun x : ℝ => x ^ 3) 0 = 0
      simp only [deriv_cube, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]),
    not_isNondegenerate_real _ _ deriv2_cube_zero⟩

/-- A locally constant function has no birth-death singularity (the cubic term is never constant
near the centre). -/
theorem not_isBirthDeathPoint_const (c b : ℝ) (m : ℕ) :
    ¬ IsBirthDeathPoint 𝓘(ℝ, ℝ) (fun _ : ℝ => c) b m := by
  rintro ⟨n, e, φ, hb, hφb, -, heq⟩
  have htgt : φ.target ∈ nhds (0 : ℝ) := by
    rw [← hφb]; exact φ.open_target.mem_nhds (φ.toPartialEquiv.map_source hb)
  have hc : Filter.Tendsto (fun t : ℝ => t • e (Fin.last n)) (nhds 0) (nhds 0) :=
    (show Continuous fun t : ℝ => t • e (Fin.last n) from
      continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _)
  have h1 : ∀ᶠ t in nhds (0 : ℝ), t • e (Fin.last n) ∈ φ.target := hc htgt
  have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, t • e (Fin.last n) ∈ φ.target :=
    nhdsWithin_le_nhds h1
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, t • e (Fin.last n) ∈ φ.target ∧ t ≠ 0 :=
    h3.and self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := h2.exists
  have hy := heq _ (φ.toPartialEquiv.map_target ht)
  have hr : φ (φ.toPartialEquiv.symm (t • e (Fin.last n))) = t • e (Fin.last n) :=
    φ.toPartialEquiv.right_inv ht
  rw [hr, map_smul, Module.Basis.repr_self] at hy
  simp only [birthDeathNormalForm, morseNormalForm, Finsupp.smul_single, smul_eq_mul, mul_one,
    ne_eq, Fin.castSucc_ne_last, not_false_eq_true, Finsupp.single_eq_of_ne, OfNat.ofNat_ne_zero,
    zero_pow, neg_zero, ite_self, Finset.sum_const_zero, Finsupp.single_eq_same, zero_add,
    left_eq_add, pow_eq_zero_iff] at hy
  exact ht0 (by simpa only using hy)

/-- `x³` is a generalized Morse function on `ℝ`. -/
theorem cube_isGeneralizedMorseFunction : IsGeneralizedMorseFunction 𝓘(ℝ, ℝ) cubeR := by
  intro b
  by_cases hb : b = 0
  · subst hb
    exact Or.inr ⟨BoundarylessManifold.isInteriorPoint, Or.inr ⟨0, cube_isBirthDeathPoint⟩⟩
  · refine Or.inl (isRegularPoint_real _ _
      (by show DifferentiableAt ℝ (fun x : ℝ => x ^ 3) b; fun_prop) ?_)
    show deriv (fun x : ℝ => x ^ 3) b ≠ 0
    rw [deriv_cube]; exact mul_ne_zero three_ne_zero (pow_ne_zero 2 ‹_›)

/-- Non-instance: the zero function is not a generalized Morse function (`0` is a critical point
that is neither nondegenerate nor a birth-death singularity). -/
theorem not_isGeneralizedMorseFunction_zero : ¬ IsGeneralizedMorseFunction 𝓘(ℝ, ℝ) zeroR := by
  intro h
  rcases h 0 with hr | ⟨-, hn | ⟨m, hbd⟩⟩
  · exact not_isRegularPoint_real _ _
      (by show deriv (fun _ : ℝ => (0 : ℝ)) 0 = 0; simp only [deriv_const']) hr
  · exact not_isNondegenerate_real _ _
      (by show deriv (deriv fun _ : ℝ => (0 : ℝ)) 0 = 0; simp only [deriv_const']) hn
  · exact not_isBirthDeathPoint_const 0 0 m hbd

theorem negSq_regular {b : ℝ} (hb : b ≠ 0) : IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) negSqR b :=
  isRegularPoint_real _ _ (by show DifferentiableAt ℝ (fun x : ℝ => -x ^ 2) b; fun_prop)
    (by
      show deriv (fun x : ℝ => -x ^ 2) b ≠ 0
      rw [deriv_negSq]
      simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, hb, or_self,
        not_false_eq_true])

/-- `−x²` is a generalized Morse function on `ℝ`. -/
theorem negSq_isGeneralizedMorseFunction : IsGeneralizedMorseFunction 𝓘(ℝ, ℝ) negSqR := by
  intro b
  by_cases hb : b = 0
  · subst hb
    exact Or.inr ⟨BoundarylessManifold.isInteriorPoint, Or.inl (isNondegenerate_real _ _
      (by show deriv (fun x : ℝ => -x ^ 2) 0 = 0; simp only [deriv_negSq, mul_zero])
      (by show deriv (deriv fun x : ℝ => -x ^ 2) 0 ≠ 0; rw [deriv2_negSq]; norm_num))⟩
  · exact Or.inl (negSq_regular hb)

theorem morseIndex_negSqR : morseIndex 𝓘(ℝ, ℝ) negSqR 0 = 1 := morseIndex_negSq

theorem hessian_negSqR (v w : ℝ) : hessian 𝓘(ℝ, ℝ) negSqR 0 v w = -2 * v * w := by
  rw [show (negSqR : ℝ → ℝ) = fun x => -x ^ 2 from rfl, hessian_real_apply, deriv2_negSq]; ring

/-- Test (existence): `−x²` carries a framing: one vector `v = 1` at its index-`1` critical
point, with `H(v, v) = −2`. -/
theorem exists_framedFunction_negSq : ∃ F : FramedFunction 𝓘(ℝ, ℝ) ℝ, F.toFun = negSqR :=
  ⟨{ toFun := negSqR
     isGeneralizedMorse := negSq_isGeneralizedMorseFunction
     frame := fun _ _ _ => 1
     hessian_frame := fun b hb i j => by
       obtain rfl : b = 0 := by_contra fun h => hb (negSq_regular h)
       have hi : (i : ℕ) < 1 := lt_of_lt_of_eq i.isLt morseIndex_negSqR
       have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt morseIndex_negSqR
       rw [if_pos (Fin.ext (by omega))]
       exact (hessian_negSqR 1 1).trans (by norm_num) }, rfl⟩

/-- A framed function whose function is `−x²` has exactly one framing vector at `0`
(`m = 1`), and it is `±1`: the normalisation `H(v, v) = −2` fixes it up to sign. -/
theorem frame_negSq (F : FramedFunction 𝓘(ℝ, ℝ) ℝ) (hF : F.toFun = negSqR)
    (h : ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F.toFun 0) :
    morseIndex 𝓘(ℝ, ℝ) F.toFun 0 = 1 ∧ ∀ i, F.frame 0 h i = 1 ∨ F.frame 0 h i = -1 := by
  refine ⟨by rw [hF]; exact morseIndex_negSq, fun i => ?_⟩
  have := F.hessian_frame 0 h i i
  rw [if_pos rfl] at this
  generalize F.frame 0 h i = v at this ⊢
  rw [hF] at this
  rw [hessian_negSqR] at this
  exact mul_self_eq_one_iff.1 (by linarith)

theorem cube_regular {b : ℝ} (hb : b ≠ 0) : IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cubeR b :=
  isRegularPoint_real _ _ (by show DifferentiableAt ℝ (fun x : ℝ => x ^ 3) b; fun_prop)
    (by
      show deriv (fun x : ℝ => x ^ 3) b ≠ 0
      rw [deriv_cube]; exact mul_ne_zero three_ne_zero (pow_ne_zero 2 ‹_›))

/-- Existence of a framed function with function `x³` (no framing vectors: index `0`). -/
theorem exists_framedFunction_cube : ∃ F : FramedFunction 𝓘(ℝ, ℝ) ℝ, F.toFun = cubeR :=
  ⟨{ toFun := cubeR
     isGeneralizedMorse := cube_isGeneralizedMorseFunction
     frame := fun _ _ _ => 0
     hessian_frame := fun b hb i j => by
       obtain rfl : b = 0 := by_contra fun h0 => hb (cube_regular h0)
       exact absurd (lt_of_lt_of_eq i.isLt (morseIndex_cube : morseIndex 𝓘(ℝ, ℝ) cubeR 0 = 0))
         (Nat.not_lt_zero _) }, rfl⟩

theorem critical_eq_zero_of_negSq (F : FramedFunction 𝓘(ℝ, ℝ) ℝ) (hF : F.toFun = negSqR) (b : ℝ)
    (hb : ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F.toFun b) : b = 0 :=
  by_contra fun h => hb (hF ▸ negSq_regular h)

/-- A framed `−x²` (a nondegenerate critical point of index `1`) is `1`-typical. -/
theorem isKTypical_one_negSq (F : FramedFunction 𝓘(ℝ, ℝ) ℝ) (hF : F.toFun = negSqR) :
    F.IsKTypical 1 := by
  intro b hb
  obtain rfl := critical_eq_zero_of_negSq F hF b hb
  rw [hF]
  have := negSq_isGeneralizedMorseFunction 0
  refine Or.inl ⟨?_, ?_⟩
  · rcases this with hr | ⟨-, hn | ⟨m, hbd⟩⟩
    · exact (hb (hF ▸ hr)).elim
    · exact hn
    · exact isNondegenerate_real _ _
        (by show deriv (fun x : ℝ => -x ^ 2) 0 = 0; simp only [deriv_negSq, mul_zero])
        (by show deriv (deriv fun x : ℝ => -x ^ 2) 0 ≠ 0; rw [deriv2_negSq]; norm_num)
  · change ((morseIndex 𝓘(ℝ, ℝ) (fun x : ℝ => -x ^ 2) 0 : ℕ) : ℤ) ≤ 1
    rw [morseIndex_negSq]; norm_num

/-- Non-instance: a framed `−x²` is not `0`-typical (its critical point has index `1 > 0`). -/
theorem not_isKTypical_zero_negSq (F : FramedFunction 𝓘(ℝ, ℝ) ℝ) (hF : F.toFun = negSqR) :
    ¬ F.IsKTypical 0 := by
  intro h
  have hb : ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F.toFun 0 := by
    rw [hF]
    exact not_isRegularPoint_real _ _
      (by show deriv (fun x : ℝ => -x ^ 2) 0 = 0; simp only [deriv_negSq, mul_zero])
  rcases h 0 hb with ⟨-, hle⟩ | ⟨m, hm, -⟩
  · rw [hF] at hle
    change ((morseIndex 𝓘(ℝ, ℝ) (fun x : ℝ => -x ^ 2) 0 : ℕ) : ℤ) ≤ 0 at hle
    rw [morseIndex_negSq] at hle; norm_num at hle
  · omega

/-- A framed `x³` (a birth-death point of index `0`) is `1`-typical but not `0`-typical: the
birth-death index must be strictly below `k`. -/
theorem isKTypical_cube (F : FramedFunction 𝓘(ℝ, ℝ) ℝ) (hF : F.toFun = cubeR) :
    F.IsKTypical 1 ∧ ¬ F.IsKTypical 0 := by
  refine ⟨fun b hb => ?_, fun h => ?_⟩
  · have hb0 : b = 0 := by_contra fun h0 => hb (hF ▸ cube_regular h0)
    subst hb0; rw [hF]
    exact Or.inr ⟨0, by norm_num, cube_isBirthDeathPoint⟩
  · rcases h 0 (hF ▸ cube_not_regular_not_nondegenerate.1) with ⟨hn, -⟩ | ⟨m, hm, -⟩
    · exact cube_not_regular_not_nondegenerate.2 (hF ▸ hn)
    · omega

theorem morseNormalForm_one_one (x : Fin 1 → ℝ) : morseNormalForm 1 1 x = -x 0 ^ 2 := by
  simp only [morseNormalForm, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_eq_zero,
    Order.lt_one_iff, ↓reduceIte, Finset.sum_neg_distrib, Finset.sum_singleton]

/-- Test (`n = 1`, `m = 1`): the target `D^1 × S^{-1}` of `γ_1` is empty. -/
theorem gammaHandle_outgoing : (gammaHandle 1 1 le_rfl 1 one_pos).outgoing = ∅ := by
  ext x
  simp only [HandleBordism.outgoing, gammaHandle, mem_inter_iff, mem_preimage, mem_singleton_iff,
    morseNormalForm_one_one, mem_empty_iff_false, iff_false, not_and]
  intro _ h
  nlinarith [sq_nonneg (x 0)]

/-- Test (`n = 1`, `m = 1`): the source `S^0 × D^0` of `γ_1` is the two points `x₀ = ±1`. -/
theorem gammaHandle_incoming : (gammaHandle 1 1 le_rfl 1 one_pos).incoming = {x | x 0 ^ 2 = 1} := by
  ext x
  simp only [HandleBordism.incoming, gammaHandle, mem_inter_iff, mem_preimage, mem_singleton_iff,
    morseNormalForm_one_one, mem_ofPred_eq, Fin.sum_univ_one]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩

/-- The framing vector of `α_1` in `ℝ²` points down the negative direction with unit speed:
`f₀(t v₁) = 1/2 − t²` (so `H(v₁, v₁) = −2`). -/
theorem alphaHandle_height_frame (t : ℝ) :
    (alphaHandle 2 1 (by norm_num)).height (t • (alphaHandle 2 1 (by norm_num)).frame 0) =
      1 / 2 - t ^ 2 := by
  simp only [alphaHandle, Fin.sum_univ_two, Fin.isValue, one_div, morseNormalForm, Order.lt_one_iff,
    Fin.val_eq_zero_iff, ↓reduceIte, one_ne_zero, le_neg_add_iff_add_le, add_neg_le_iff_le_add,
    neg_add_le_iff_le_add, Fin.castLE_zero, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    ne_eq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, OfNat.ofNat_ne_zero, zero_pow, add_zero]
  ring

/-- Notation 3.4.16 (`k = 0`): `α_0` has empty source, it is the disc `∅ → S^{n−1}`. -/
theorem alphaHandle_zero_incoming (n : ℕ) : (alphaHandle n 0 (Nat.zero_le n)).incoming = ∅ := by
  ext x
  simp only [HandleBordism.incoming, alphaHandle, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_empty_iff_false, iff_false, not_and]
  intro _ h
  have : 0 ≤ morseNormalForm n 0 x :=
    Finset.sum_nonneg fun i _ => by simp only [Nat.not_lt_zero, if_false]; positivity
  linarith

/-- `α_1` in `ℝ¹`: its target `D^1 × S^{-1}` is empty. -/
theorem alphaHandle_one_outgoing : (alphaHandle 1 1 le_rfl).outgoing = ∅ := by
  ext x
  simp only [HandleBordism.outgoing, alphaHandle, mem_inter_iff, mem_preimage, mem_singleton_iff,
    morseNormalForm_one_one, mem_empty_iff_false, iff_false, not_and]
  intro _ h
  nlinarith [sq_nonneg (x 0)]

/-- `j` forgets the decoration: it is not injective, since `ℝ` framed by `−x²` and `ℝ` framed by
`x³` have the same image. -/
theorem forget_not_injective :
    ¬ Function.Injective (FramedModelManifold.forget.{0} (I := 𝓘(ℝ, ℝ))) := by
  intro h
  obtain ⟨F₁, hF₁⟩ := exists_framedFunction_negSq
  obtain ⟨F₂, hF₂⟩ := exists_framedFunction_cube
  have e := h (a₁ := ⟨⟨ℝ⟩, F₁⟩) (a₂ := ⟨⟨ℝ⟩, F₂⟩) rfl
  rw [FramedModelManifold.mk.injEq] at e
  have e1 := congrArg (fun F : FramedFunction 𝓘(ℝ, ℝ) ℝ => F.toFun 1) (eq_of_heq e.2)
  simp only [hF₁, hF₂] at e1
  change -(1 : ℝ) ^ 2 = 1 ^ 3 at e1
  norm_num at e1

/-- The fibre of `j` over `ℝ` is the type of framed functions on `ℝ`. -/
theorem forget_fiber_equiv :
    Nonempty ({X : FramedModelManifold 𝓘(ℝ, ℝ) // X.forget = ⟨ℝ⟩} ≃
      FramedFunction 𝓘(ℝ, ℝ) ℝ) :=
  ⟨{ toFun := fun X => by
       obtain ⟨⟨M, F⟩, h⟩ := X
       change M = _ at h
       subst h
       exact F
     invFun := fun F => ⟨⟨⟨ℝ⟩, F⟩, rfl⟩
     left_inv := by
       rintro ⟨⟨M, F⟩, h⟩
       change M = _ at h
       subst h
       rfl
     right_inv := fun _ => rfl }⟩

/-- `−x²` as a framed function on `ℝ`: its only critical point `0` is nondegenerate of index `1`
and is framed by the single vector `v₁ = 1 = ∂/∂x₁`, with `H(v₁, v₁) = −2`. This is Lurie's local
model (1) of p. 74 for `n = k = 1` (`f = f(b) − x₁²`, `v₁ = ∂/∂x₁`), taken on the whole line. -/
def negSqFramed : FramedFunction 𝓘(ℝ, ℝ) ℝ where
  toFun := negSqR
  isGeneralizedMorse := negSq_isGeneralizedMorseFunction
  frame := fun _ _ _ => 1
  hessian_frame := fun b hb i j => by
    obtain rfl : b = 0 := by_contra fun h => hb (negSq_regular h)
    have hi : (i : ℕ) < 1 := lt_of_lt_of_eq i.isLt morseIndex_negSqR
    have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt morseIndex_negSqR
    rw [if_pos (Fin.ext (by omega))]
    exact (hessian_negSqR 1 1).trans (by norm_num)

theorem negSqFramed_toFun : negSqFramed.toFun = negSqR := rfl

/-- Test (Definition 3.4.9, Example 3.4.10 with `k = n = 1`): the framed `−x²` is `1`-typical
(its critical point has index `1 ≤ 1`) but not `0`-typical. -/
theorem negSqFramed_isKTypical : negSqFramed.IsKTypical 1 ∧ ¬ negSqFramed.IsKTypical 0 :=
  ⟨isKTypical_one_negSq _ rfl, not_isKTypical_zero_negSq _ rfl⟩

/-- The framing vector of `negSqFramed` at `0` is `±1` (here `1`), and its index is `1`:
the frame spans the negative eigenspace of the Hessian `H = −2 dx²`. -/
theorem negSqFramed_frame (h : ¬ IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) negSqFramed.toFun 0) :
    morseIndex 𝓘(ℝ, ℝ) negSqFramed.toFun 0 = 1 ∧
      ∀ i, negSqFramed.frame 0 h i = 1 ∨ negSqFramed.frame 0 h i = -1 :=
  frame_negSq _ rfl h

/-- `x³` as a framed function on `ℝ`: its only critical point `0` is a birth-death singularity of
index `0` (Lurie's local model (2) of p. 74 for `n = k = 1`, `f = x₁³`), so the framing is the
empty family (`k − 1 = 0` vectors). A second, framing-free instance of the structure. -/
def cubeFramed : FramedFunction 𝓘(ℝ, ℝ) ℝ where
  toFun := cubeR
  isGeneralizedMorse := cube_isGeneralizedMorseFunction
  frame := fun _ _ _ => 0
  hessian_frame := fun b hb i j => by
    obtain rfl : b = 0 := by_contra fun h0 => hb (cube_regular h0)
    exact absurd (lt_of_lt_of_eq i.isLt (morseIndex_cube : morseIndex 𝓘(ℝ, ℝ) cubeR 0 = 0))
      (Nat.not_lt_zero _)

theorem cubeFramed_toFun : cubeFramed.toFun = cubeR := rfl

/-- The framed `x³` is `1`-typical but not `0`-typical (birth-death index `0 < 1`). -/
theorem cubeFramed_isKTypical : cubeFramed.IsKTypical 1 ∧ ¬ cubeFramed.IsKTypical 0 :=
  isKTypical_cube _ rfl

/-- The two framed functions are different (as framed functions): `−x² ≠ x³`. -/
theorem negSqFramed_ne_cubeFramed : negSqFramed ≠ cubeFramed := by
  intro h
  have e := congrArg (fun F : FramedFunction 𝓘(ℝ, ℝ) ℝ => F.toFun 1) h
  change -(1 : ℝ) ^ 2 = 1 ^ 3 at e
  norm_num at e

theorem morseNormalForm_two_one (x : Fin 2 → ℝ) :
    morseNormalForm 2 1 x = -x 0 ^ 2 + x 1 ^ 2 := by
  simp [morseNormalForm, Fin.sum_univ_two]

/-- The saddle handle `γ_1` of `ℝ²` (`n = 2`, `m = 1`, size `ε = 1`): the region
`{|x|² ≤ 2, −1 ≤ −x₁² + x₂² ≤ 1}` with height `−x₁² + x₂²`, from the level `−1`
(`S⁰ × D¹`, two arcs) to the level `1` (`D¹ × S⁰`, two arcs), with the saddle point `0` inside. -/
def saddleHandle : HandleBordism 2 := gammaHandle 2 1 one_le_two 1 one_pos

/-- The saddle point `0` lies in the region of `γ_1`, at the critical level `0`, strictly
between the source level `−1` and the target level `1`. -/
theorem saddleHandle_zero_mem :
    (0 : Fin 2 → ℝ) ∈ saddleHandle.region ∧ saddleHandle.height 0 = 0 ∧
      saddleHandle.lower < saddleHandle.height 0 ∧ saddleHandle.height 0 < saddleHandle.upper := by
  simp only [saddleHandle, gammaHandle, mem_ofPred_eq, morseNormalForm_two_one, Fin.sum_univ_two]
  norm_num

/-- `(1, 0)` is on the source `S⁰ × D¹` of `γ_1` (level `−1`). -/
theorem saddleHandle_incoming_mem : (![1, 0] : Fin 2 → ℝ) ∈ saddleHandle.incoming := by
  simp only [saddleHandle, HandleBordism.incoming, gammaHandle, mem_inter_iff, mem_ofPred_eq,
    mem_preimage, mem_singleton_iff, morseNormalForm_two_one, Fin.sum_univ_two]
  norm_num

/-- `(0, 1)` is on the target `D¹ × S⁰` of `γ_1` (level `1`): unlike `γ_1` in `ℝ¹`
(`gammaHandle_outgoing`), the target of the saddle is non-empty. -/
theorem saddleHandle_outgoing_mem : (![0, 1] : Fin 2 → ℝ) ∈ saddleHandle.outgoing := by
  simp only [saddleHandle, HandleBordism.outgoing, gammaHandle, mem_inter_iff, mem_ofPred_eq,
    mem_preimage, mem_singleton_iff, morseNormalForm_two_one, Fin.sum_univ_two]
  norm_num

/-- The framed saddle handle `α_1` of `ℝ²` (`n = 2`, `k = 1`): `U = {|x|² ≤ 1, −1/2 ≤ Q_1 ≤ 1/2}`
with `f₀ = 1/2 − x₁² + x₂²` from the level `0` to the level `1`, framed by `v₁ = ∂/∂x₁`, the
framing described in Lurie, p. 74. -/
def saddleFramedHandle : FramedHandleBordism 2 1 := alphaHandle 2 1 one_le_two

/-- The framing vector of `α_1` is `∂/∂x₁ = (1, 0)`. -/
theorem saddleFramedHandle_frame :
    saddleFramedHandle.frame 0 0 = 1 ∧ saddleFramedHandle.frame 0 1 = 0 := by
  simp [saddleFramedHandle, alphaHandle]

/-- Along the framing vector the height is `1/2 − t²`, so `H(v₁, v₁) = −2`: the frame
spans the negative eigenspace of the saddle. -/
theorem saddleFramedHandle_height_frame (t : ℝ) :
    saddleFramedHandle.height (t • saddleFramedHandle.frame 0) = 1 / 2 - t ^ 2 :=
  alphaHandle_height_frame t

/-- The saddle point `0` is in `U`, at the critical level `1/2`. -/
theorem saddleFramedHandle_zero_mem :
    (0 : Fin 2 → ℝ) ∈ saddleFramedHandle.region ∧ saddleFramedHandle.height 0 = 1 / 2 := by
  simp only [saddleFramedHandle, alphaHandle, mem_ofPred_eq, morseNormalForm_two_one,
    Fin.sum_univ_two]
  norm_num

/-- The real line `ℝ` as a bundled manifold on its own model `𝓘(ℝ, ℝ)`. -/
abbrev realLine : ModelManifold.{0} 𝓘(ℝ, ℝ) := ⟨ℝ⟩

theorem realLine_carrier : realLine.carrier = ℝ := rfl

/-- The line decorated with the framed `−x²`: an `n`-morphism of `Bord^ff_1` (`n = 1`) lying over
the line under `j`. -/
def negSqFramedLine : FramedModelManifold.{0} 𝓘(ℝ, ℝ) := ⟨realLine, negSqFramed⟩

/-- The line decorated with the framed `x³`. -/
def cubeFramedLine : FramedModelManifold.{0} 𝓘(ℝ, ℝ) := ⟨realLine, cubeFramed⟩

/-- Test (p. 73, the forgetful functor `j`): both decorated lines forget to the line, although
they are different decorated manifolds. -/
theorem forget_negSqFramedLine_eq_forget_cubeFramedLine :
    negSqFramedLine.forget = cubeFramedLine.forget ∧ negSqFramedLine ≠ cubeFramedLine := by
  refine ⟨rfl, fun h => ?_⟩
  exact negSqFramed_ne_cubeFramed (eq_of_heq (FramedModelManifold.mk.inj h).2)

/-- The unit sphere `S² = {x ∈ ℝ³ : |x| = 1}`, carrier of `twoSphere_prepWitness`. -/
abbrev twoSphereCarrier_prepWitness : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The closed surface `S²` as a bundled manifold on the model `𝓡 2` (Mathlib's manifold
structure on the sphere): a compact, non-empty carrier needing more than one chart, unlike the
line `realLine`.
Catalogue: qt-con-the-forgetful-functor-j-bord-ff-n-bordn. -/
def twoSphere_prepWitness : ModelManifold.{0} (𝓡 2) := ⟨twoSphereCarrier_prepWitness⟩

theorem twoSphere_prepWitness_carrier :
    twoSphere_prepWitness.carrier = twoSphereCarrier_prepWitness := rfl

/-- The carrier of `twoSphere_prepWitness` is compact and non-empty (the north pole), so
it is a closed surface. Catalogue: qt-con-the-forgetful-functor-j-bord-ff-n-bordn. -/
theorem twoSphere_prepWitness_compact :
    CompactSpace twoSphere_prepWitness.carrier ∧ Nonempty twoSphere_prepWitness.carrier :=
  ⟨inferInstanceAs (CompactSpace twoSphereCarrier_prepWitness), ⟨⟨EuclideanSpace.single 0 1,
    by simp⟩⟩⟩

end FramedFunctionSanity

namespace FramedFunctionSanity

/-- The birth-death normal form takes its true values: for `n = 0` it is the cubic `x³` (the
family `x³ − t x` at `t = 0`), and at `(1, 2) ∈ ℝ²` it is `−1 + 8 = 7` for index `1` and
`1 + 8 = 9` for index `0`. This rules out the fallback `0` (and a dropped cubic term or a wrong
sign of the squares). Catalogue: qt-def-generalized-morse-function. -/
theorem birthDeathNormalForm_test :
    (∀ x : Fin 1 → ℝ, birthDeathNormalForm 0 0 x = x 0 ^ 3) ∧
      birthDeathNormalForm 1 1 ![1, 2] = 7 ∧ birthDeathNormalForm 1 0 ![1, 2] = 9 := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp [birthDeathNormalForm, morseNormalForm]
  · norm_num [birthDeathNormalForm, morseNormalForm, Fin.sum_univ_one, Fin.last]
  · norm_num [birthDeathNormalForm, morseNormalForm, Fin.sum_univ_one, Fin.last]

end FramedFunctionSanity
