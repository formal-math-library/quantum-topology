/-
The orientation of a Heegaard surface along a tube of the binding of an open book.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold3.OrientedSurgery
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The orientation of the surface along the binding

Let the handlebodies of a splitting of `(M, -o)` be, in a tube of `(M, o)` with disc coordinate
`w`, the half-spaces `im w ≤ 0` and `im w ≥ 0`, as for the splitting by two pages of an open
book. The surface is then `im w = 0` in the tube, and the coordinates `re w`, `t`, in this order,
are positive for its complex orientation.

## Main definitions

* `FloerAnalysis.Contact.tubeCoord ι T i t₀`: the surface in the tube, read in these coordinates.

## Main results

* `FloerAnalysis.Contact.contMDiff_tubeCoord`
* `FloerAnalysis.Contact.exists_hasFDerivAt_tubeCoord`: the derivative in a chart has positive
  determinant.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.Contact

/-- The affine parametrisation `ρ + i τ ↦ (t₀ + τ, ρ)` of the plane `im w = 0` of a tube. -/
def planeMap (t₀ : ℝ) (ζ : ℂ) : ℝ × ℂ := (t₀ + ζ.im, (ζ.re : ℂ))

/-- The linear part of `planeMap`. -/
def planeLinear : ℂ →L[ℝ] ℝ × ℂ := Complex.imCLM.prod (Complex.ofRealCLM.comp Complex.reCLM)

/-- The linear part of `planeMap` at a vector. -/
theorem planeLinear_apply (v : ℂ) : planeLinear v = (v.im, (v.re : ℂ)) := rfl

/-- The derivative of `planeMap` is its linear part. -/
theorem hasFDerivAt_planeMap (t₀ : ℝ) (ζ : ℂ) : HasFDerivAt (planeMap t₀) planeLinear ζ := by
  have h1 : HasFDerivAt (fun z : ℂ => ((t₀, (0 : ℂ)) : ℝ × ℂ) + planeLinear z) planeLinear ζ :=
    planeLinear.hasFDerivAt.const_add _
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [planeMap, planeLinear_apply]

/-- The map `planeMap` is smooth. -/
theorem contDiff_planeMap (t₀ : ℝ) : ContDiff ℝ ∞ (planeMap t₀) :=
  (contDiff_const.add Complex.imCLM.contDiff).prodMk
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The surface `S`, included by `ι`, near the point of parameter `t₀` of the core of the `i`-th
tube, in the coordinates `ρ + i τ` of the points `T i (t₀ + τ, ρ)`. -/
def tubeCoord (ι : S → M) (T : Knot.Tube L) (i : Fin n) (t₀ : ℝ) (ζ : ℂ) : S :=
  invFun ι (T i (planeMap t₀ ζ))

/-- The closed curve of `S` which near `1` runs along the image of the real axis under `γ ∘ v` and
is closed up by that of the lower half of the unit circle. -/
def axisCurve (γ : ℂ → S) (v : ℂ → ℂ) (u : Circle) : S :=
  γ (v (((u : ℂ).im : ℂ) + ((min (u : ℂ).re 0 : ℝ) : ℂ) * Complex.I))

/-- A bounded increasing coordinate of the line with values of modulus less than one. -/
def sinArctan (x : ℝ) : ℝ := Real.sin (Real.arctan x)

/-- The derivative of the bounded coordinate is positive. -/
theorem exists_hasDerivAt_sinArctan (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt sinArctan d x := by
  refine ⟨Real.cos (Real.arctan x) * (1 / (1 + x ^ 2)), ?_,
    (Real.hasDerivAt_sin _).comp x (Real.hasDerivAt_arctan x)⟩
  exact mul_pos (Real.cos_arctan_pos x) (by positivity)

/-- The bounded coordinate is injective. -/
theorem sinArctan_injective : Injective sinArctan := fun x y h =>
  Real.arctan_injective (Real.injOn_sin
    ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
    ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩ h)

/-- The bounded coordinate lies between `-1` and `1`. -/
theorem abs_sinArctan_le (x : ℝ) : |sinArctan x| ≤ 1 := Real.abs_sin_le_one _

/-- The map from three-space to the coordinates of a tube about its point `(t₀, 0)` whose first
axis runs along `re w`, whose second runs along the core and whose third along `im w`. -/
def crossingMap (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (t₀ + sinArctan (v 1), (sinArctan (v 0) : ℂ) + (sinArctan (v 2) : ℂ) * Complex.I)

/-- The differential of `crossingMap` has negative determinant. -/
theorem exists_hasFDerivAt_crossingMap (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, HasFDerivAt (crossingMap t₀) A v ∧
      (Manifold3.realComplexBasis.det fun j => A (EuclideanSpace.single j 1)) < 0 := by
  choose d hd hdd using fun j : Fin 3 => exists_hasDerivAt_sinArctan (v j)
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => sinArctan (y j))
      (d j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v := fun j =>
    HasDerivAt.comp_hasFDerivAt (h₂ := sinArctan) (h₂' := d j) v (hdd j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  refine ⟨_, ((hp 1).const_add t₀).prodMk ((Complex.ofRealCLM.hasFDerivAt.comp v (hp 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp v (hp 2)).mul_const Complex.I)), ?_⟩
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  exact mul_pos (mul_pos (hd _) (hd _)) (hd _)

variable {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L}

omit [T2Space M] in
/-- In a positively oriented tube of `(M, o)` the map `crossingMap` preserves orientation into
`(M, -o)`. -/
theorem preserves_neg_tube_crossingMap (hT : T.PreservesOrientation o) (i : Fin n) (t₀ : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves (-o) fun v => T i (crossingMap t₀ v) := by
  intro v
  obtain ⟨A, hA, hdet⟩ := exists_hasFDerivAt_crossingMap t₀ v
  obtain ⟨L', hL, hLo⟩ := hT i (crossingMap t₀ v)
  have hn : finrank ℝ (ℝ × ℂ) = 3 := Manifold3.finrank_real_prod_complex
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let b : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) (crossingMap t₀ v)) :=
    Manifold3.realComplexBasis
  let b' := b.map L'
  have hb' : o.toFun (T i (crossingMap t₀ v)) = (b'.reindex (finCongr hn'.symm)).orientation := by
    rw [← hLo]
    have h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).toFun (crossingMap t₀ v) =
        (b.reindex (finCongr hn.symm)).orientation := Manifold3.stdOrientationRealComplex_eq
    rw [h0]
    refine (Manifold.reindex_map_orientation_eq_iff hn hn' L'.finrank_eq b b' L').2 ?_
    have : (fun j => L' (b j)) = ⇑b' := funext fun j => (b.map_apply L' j).symm
    rw [this, b'.det_self]
    exact one_pos
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn' hn'
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis b' (Basis.orientation_reindex _ _).symm hb' ?_
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (crossingMap t₀ v) :=
    (T.contMDiff_self i).mdifferentiableAt (by simp)
  have hd := hTd.hasMFDerivAt.comp v (hasMFDerivAt_iff_hasFDerivAt.2 hA)
  have e : (fun j => mfderiv (𝓡 3) (𝓡 3) (fun v => T i (crossingMap t₀ v)) v
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j)) =
      fun j => L' (A (EuclideanSpace.single j 1)) := by
    funext j
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have h1 := hd.mfderiv
    have h2 := congrArg (fun f => f (EuclideanSpace.single j (1 : ℝ))) h1
    exact h2.trans (hL _).symm
  refine lt_of_eq_of_lt ((congrArg (fun f => b'.det f) e).trans ((Basis.det_map b L' _).trans ?_))
    hdet
  exact congrArg (fun f => b.det f) (funext fun j => L'.symm_apply_apply _)

/-- A linear map of the plane which carries `1, i` to a positive frame has positive
determinant. -/
theorem det_pos_of_frame {D : ℂ →L[ℝ] ℂ}
    (h : 0 < ((starRingEnd ℂ) (D 1) * D Complex.I).im) : 0 < D.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.mul_im] at h ⊢
  linarith

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The surface in the tube lies in the Heegaard surface. -/
theorem comp_tubeCoord {ι : S → M} {H₁ H₂ : Set M} (hr : range ι = H₁ ∩ H₂) {i : Fin n}
    (h₁ : ∀ t w, T i (t, w) ∈ H₁ ↔ w.im ≤ 0) (h₂ : ∀ t w, T i (t, w) ∈ H₂ ↔ 0 ≤ w.im)
    (t₀ : ℝ) (ζ : ℂ) : ι (tubeCoord ι T i t₀ ζ) = T i (planeMap t₀ ζ) :=
  invFun_eq (mem_range.1 (hr ▸ ⟨(h₁ _ _).2 (by simp),
    (h₂ _ _).2 (by simp)⟩ : T i (planeMap t₀ ζ) ∈ range ι))

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The coordinates of the surface in a tube are injective for `|τ| ≤ 1`. -/
theorem injOn_tubeCoord {ι : S → M} {H₁ H₂ : Set M} (hr : range ι = H₁ ∩ H₂) {i : Fin n}
    (h₁ : ∀ t w, T i (t, w) ∈ H₁ ↔ w.im ≤ 0) (h₂ : ∀ t w, T i (t, w) ∈ H₂ ↔ 0 ≤ w.im)
    (t₀ : ℝ) : InjOn (tubeCoord ι T i t₀) {ζ : ℂ | |ζ.im| ≤ 1} := by
  intro ζ hζ ζ' hζ' he
  have he' := congrArg ι he
  rw [comp_tubeCoord hr h₁ h₂, comp_tubeCoord hr h₁ h₂] at he'
  obtain ⟨-, hw, k, hk⟩ := T.injective he'
  have hk0 : k = 0 := by
    have h3 : |(k : ℝ) * (2 * π)| ≤ 2 := by
      rw [← hk, show t₀ + ζ.im - (t₀ + ζ'.im) = ζ.im - ζ'.im by ring]
      exact (abs_sub _ _).trans (by linarith [hζ.out, hζ'.out])
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
    by_contra hk'
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
    nlinarith [Real.two_le_pi]
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact Complex.ext (by exact_mod_cast hw) (by linarith)

variable [RiemannSurface S] {g : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- The coordinates of the surface in a tube of the binding are smooth. -/
theorem contMDiff_tubeCoord
    (hS : HeegaardFloer.IsSurfaceComplexStructure (-o) g H₁ H₂ ι) {i : Fin n}
    (h₁ : ∀ t w, T i (t, w) ∈ H₁ ↔ w.im ≤ 0) (h₂ : ∀ t w, T i (t, w) ∈ H₂ ↔ 0 ≤ w.im)
    (t₀ : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (tubeCoord ι T i t₀) := by
  have he : ι ∘ tubeCoord ι T i t₀ = T i ∘ planeMap t₀ :=
    funext (comp_tubeCoord hS.range_eq h₁ h₂ t₀)
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (ι ∘ tubeCoord ι T i t₀) :=
    he ▸ (T.contMDiff_self i).comp (contDiff_planeMap t₀).contMDiff
  exact (ContMDiff.iff_comp_isImmersion (Manifold.isImmersion_of_injective_mfderiv (by simp)
    hS.contMDiff hS.injective_mfderiv)).2 ⟨hS.isEmbedding.continuous_iff.2 hs.continuous, hs⟩

/-- **Along the binding `re w`, `t` is a positive frame of the surface.** -/
theorem exists_hasFDerivAt_tubeCoord (hT : T.PreservesOrientation o)
    (hS : HeegaardFloer.IsSurfaceComplexStructure (-o) g H₁ H₂ ι) {i : Fin n}
    (h₁ : ∀ t w, T i (t, w) ∈ H₁ ↔ w.im ≤ 0) (h₂ : ∀ t w, T i (t, w) ∈ H₂ ↔ 0 ≤ w.im)
    (t₀ : ℝ) : ∃ D : ℂ →L[ℝ] ℂ, 0 < D.det ∧
      HasFDerivAt (fun ζ => chartAt ℂ (tubeCoord ι T i t₀ 0) (tubeCoord ι T i t₀ ζ)) D 0 := by
  set γ := tubeCoord ι T i t₀ with hγdef
  have hγι : ∀ ζ, ι (γ ζ) = T i (planeMap t₀ ζ) := comp_tubeCoord hS.range_eq h₁ h₂ t₀
  have hγs := contMDiff_tubeCoord hS h₁ h₂ t₀
  -- the derivative in the chart
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) γ 0 with hDdef
  have hγd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) γ 0 D :=
    (hγs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : HasFDerivAt (fun ζ => chartAt ℂ (γ 0) (γ ζ)) D 0 := by
    have h := hγd.2
    simp only [writtenInExtChartAt, chartAt_self_eq, comp_def, mfld_simps] at h
    exact h.hasFDerivAt univ_mem
  have hne : ∀ v : ℂ, D v = 0 → v = 0 := by
    intro v hv
    have ha : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ => T i (planeMap t₀ ζ)) 0
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (planeMap t₀ 0)).comp planeLinear) :=
      ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℂ)
        (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_planeMap t₀ 0))
    have hb : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ => ι (γ ζ)) 0
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (γ 0)).comp D) :=
      (hS.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℂ) hγd
    rw [show (fun ζ => ι (γ ζ)) = fun ζ => T i (planeMap t₀ ζ) from funext hγι] at hb
    have h := DFunLike.congr_fun (hasMFDerivAt_unique ha hb) v
    obtain ⟨L', hL, -⟩ := hT i (planeMap t₀ 0)
    have h0 : planeLinear v = 0 := by
      refine L'.injective (((hL _).trans (h.trans ?_)).trans L'.map_zero.symm)
      exact (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (γ 0)) hv).trans (map_zero _)
    simp [planeLinear_apply, Prod.ext_iff] at h0
    exact Complex.ext h0.2 h0.1
  refine ⟨D, det_pos_of_frame ?_, hD⟩
  -- two curves that cross at the origin along the axes
  set c : Circle → S := axisCurve γ id with hcdef
  set c' : Circle → S := axisCurve γ (fun z => ⟨z.im, z.re⟩) with hc'def
  have hinj : InjOn γ {ζ : ℂ | |ζ.im| ≤ 1} := injOn_tubeCoord hS.range_eq h₁ h₂ t₀
  have hemb : ∀ v : ℂ → ℂ, Continuous v → Injective v →
      (∀ u : Circle, |(v (((u : ℂ).im : ℂ) + ((min (u : ℂ).re 0 : ℝ) : ℂ) * Complex.I)).im| ≤ 1) →
      Topology.IsEmbedding (ι ∘ axisCurve γ v) := by
    intro v hvc hvi hv
    refine ((hS.isEmbedding.continuous.comp (hγs.continuous.comp (hvc.comp ?_))).isClosedEmbedding
      (hS.isEmbedding.injective.comp ?_)).isEmbedding
    · fun_prop
    · intro u u' h
      have h1 := hvi (hinj (hv u) (hv u') h)
      simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h1
      obtain ⟨him, hre⟩ := h1
      have hsq : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
        have := Circle.normSq_coe w
        rw [Complex.normSq_apply] at this
        linarith [sq (w : ℂ).re, sq (w : ℂ).im]
      refine Circle.ext (Complex.ext ?_ him)
      have h2 := hsq u
      have h3 := hsq u'
      rw [him] at h2
      rcases min_cases (u : ℂ).re 0 with ⟨e, hu⟩ | ⟨e, hu⟩ <;>
        rcases min_cases (u' : ℂ).re 0 with ⟨e', hu'⟩ | ⟨e', hu'⟩ <;> rw [e, e'] at hre
      · exact hre
      · nlinarith
      · nlinarith
      · nlinarith
  have hbound : ∀ u : Circle, |(u : ℂ).im| ≤ 1 ∧ |min (u : ℂ).re 0| ≤ 1 := fun u => by
    have h1 := (Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u)
    refine ⟨(Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u), ?_⟩
    rcases min_cases (u : ℂ).re 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact h1
    · simp
  -- near `1` the curves run along the axes
  have hval : ∀ θ : ℝ, 0 ≤ Real.cos θ → c (1 * Circle.exp θ) = γ (Real.sin θ) ∧
      c' (1 * Circle.exp θ) = γ ((Real.sin θ : ℂ) * Complex.I) := fun θ hθ => by
    simp only [hcdef, hc'def, axisCurve, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, min_eq_right hθ, id]
    constructor
    · simp
    · congr 1
      apply Complex.ext <;> simp
  have hc1 : c 1 = γ 0 ∧ c' 1 = γ 0 := by
    simpa using hval 0 (by simp)
  have hvel : HeegaardFloer.velocity c 1 = D 1 ∧ HeegaardFloer.velocity c' 1 = D Complex.I := by
    have hev : ∀ᶠ θ : ℝ in 𝓝 0, 0 ≤ Real.cos θ := by
      filter_upwards [(Real.continuous_cos.tendsto 0).eventually_mem
        (Ioi_mem_nhds (show (0 : ℝ) < Real.cos 0 by simp))] with θ hθ
      exact (mem_Ioi.1 hθ).le
    have key : ∀ (f : ℝ → ℂ) (v : ℂ), HasDerivAt f v 0 → f 0 = 0 →
        HasDerivAt (fun θ => chartAt ℂ (γ 0) (γ (f θ))) (D v) 0 := fun f v hf hf0 => by
      have hD' : HasFDerivAt (fun ζ => chartAt ℂ (γ 0) (γ ζ)) D (f 0) := by rwa [hf0]
      exact hD'.comp_hasDerivAt (0 : ℝ) hf
    have hsin : HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ)) 1 0 := by
      simpa using (Real.hasDerivAt_sin 0).ofReal_comp
    refine ⟨?_, ?_⟩ <;> unfold HeegaardFloer.velocity
    · rw [hc1.1]
      exact ((key _ _ hsin (by simp)).congr_of_eventuallyEq
        (hev.mono fun θ hθ => by simp only [(hval θ hθ).1])).deriv
    · rw [hc1.2]
      exact ((key _ _ (by simpa using hsin.mul_const Complex.I) (by simp)).congr_of_eventuallyEq
        (hev.mono fun θ hθ => by simp only [(hval θ hθ).2, Complex.ofReal_sin])).deriv
  have hcross : Manifold3.IsHeegaardCrossing (-o) H₁ H₂ (ι ∘ c) (ι ∘ c') 1 1 1 := by
    refine ⟨⟨inferInstance, g, hS.isHeegaardSplitting⟩,
      hemb id continuous_id injective_id (fun u => by simpa using (hbound u).2),
      hemb _ ?_ (fun a b h => Complex.ext (congrArg Complex.im h) (congrArg Complex.re h))
        (fun u => by simpa using (hbound u).1),
      (range_comp_subset_range c ι).trans hS.range_eq.subset,
      (range_comp_subset_range c' ι).trans hS.range_eq.subset,
      fun v => T i (crossingMap t₀ v), ?_, ?_, preserves_neg_tube_crossingMap hT i t₀, ?_, ?_,
      fun v => ?_, fun v => ?_, fun x => ?_, fun y => ?_⟩
    · have : (fun z : ℂ => (⟨z.im, z.re⟩ : ℂ)) =
          fun z : ℂ => (z.im : ℂ) + (z.re : ℂ) * Complex.I :=
        funext fun z => by apply Complex.ext <;> simp
      rw [this]
      fun_prop
    · refine (T.contMDiff_self i).comp (ContDiff.contMDiff ?_)
      have hs : ContDiff ℝ ∞ sinArctan := Real.contDiff_sin.comp Real.contDiff_arctan
      have hp : ∀ j : Fin 3,
          ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => sinArctan (v j) := fun j =>
        hs.comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      exact (contDiff_const.add (hp 1)).prodMk ((Complex.ofRealCLM.contDiff.comp (hp 0)).add
        ((Complex.ofRealCLM.contDiff.comp (hp 2)).mul contDiff_const))
    · intro v w h
      obtain ⟨-, hw, k, hk⟩ := T.injective h
      simp [Complex.ext_iff] at hw
      have hk0 : k = 0 := by
        have h3 : |(k : ℝ) * (2 * π)| ≤ 2 := by
          rw [← hk]
          simp only [add_sub_add_left_eq_sub]
          exact (abs_sub _ _).trans (by linarith [abs_sinArctan_le (v 1), abs_sinArctan_le (w 1)])
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
        by_contra hk'
        have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
        nlinarith [Real.two_le_pi]
      subst hk0
      simp [sub_eq_zero] at hk
      ext j
      fin_cases j
      exacts [sinArctan_injective hw.1, sinArctan_injective hk, sinArctan_injective hw.2]
    · simp [hc1.1, hγι, crossingMap, planeMap, sinArctan]
    · simp [hc1.2, hγι, crossingMap, planeMap, sinArctan]
    · rw [h₁]
      simp only [crossingMap, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, sinArctan, Real.sin_arctan]
      rw [div_nonpos_iff]
      simp [Real.sqrt_nonneg, (Real.sqrt_pos.2 (show 0 < 1 + v 2 ^ 2 by positivity)).not_ge]
    · rw [h₂]
      simp only [crossingMap, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, sinArctan, Real.sin_arctan]
      rw [le_div_iff₀ (Real.sqrt_pos.2 (show 0 < 1 + v 2 ^ 2 by positivity)), zero_mul]
    · refine ⟨Real.arctan x, ?_, ?_, ?_⟩
      · exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_pos],
          by linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos]⟩
      · rcases le_total 0 x with h | h
        · exact mul_nonneg h (by simpa using Real.arctan_strictMono.monotone h)
        · exact mul_nonneg_of_nonpos_of_nonpos h
            (by simpa using Real.arctan_strictMono.monotone h)
      · simp only [comp_apply, (hval _ (Real.cos_arctan_pos x).le).1, hγι]
        simp [crossingMap, planeMap, sinArctan]
    · refine ⟨Real.arctan y, ?_, ?_, ?_⟩
      · exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan y, Real.pi_pos],
          by linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos]⟩
      · simp only [Units.val_one, Int.cast_one, one_mul]
        rcases le_total 0 y with h | h
        · exact mul_nonneg h (by simpa using Real.arctan_strictMono.monotone h)
        · exact mul_nonneg_of_nonpos_of_nonpos h
            (by simpa using Real.arctan_strictMono.monotone h)
      · simp only [comp_apply, (hval _ (Real.cos_arctan_pos y).le).2, hγι]
        simp [crossingMap, planeMap, sinArctan, Complex.sin_ofReal_re]
  have h := hS.frame c c' 1 1 1
    (hvel.1 ▸ fun h => one_ne_zero (hne 1 h)) (hvel.2 ▸ fun h => Complex.I_ne_zero (hne _ h))
    hcross
  rw [hvel.1, hvel.2] at h
  simpa using h

end FloerAnalysis.Contact
