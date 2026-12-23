/-
Complex coordinates along a holomorphic curve with boundary on a totally real threefold.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Prolongation
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Target
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinates along a holomorphic curve

Near a point `u p` of an immersed holomorphic curve `u` with boundary on a totally real threefold,
there are coordinates in `ℂ × ℂ²` in which `u` is `t ↦ (t, 0)` for the complex coordinate `t` of
the surface, the almost complex structure at `u p` is the multiplication by `i`, and the threefold
is the real part, or missing if `p` is inside.  In a chart in which the threefold is a linear
subspace they are the inverse of `(t, w) ↦ u t + T w`, where `T` is a linear map, real along the
subspace.

## Main result

* `BareCurves.exists_adapted_chart`
-/

open Complex EuclideanHalfSpace Filter Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space `E` with the complex structure `J` has complex coordinates in which a given vector is
the first basis vector. -/
private theorem exists_complexCoordinates (hE : finrank ℝ E = 6) {J : E →L[ℝ] E}
    (hJ : ∀ v, J (J v) = -v) {v : E} (hv : v ≠ 0) :
    ∃ T : (ℂ × (Fin 2 → ℂ)) ≃L[ℝ] E, (∀ z, T (I • z) = J (T z)) ∧ T (1, 0) = v := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨d, e, he⟩ := FloerAnalysis.GLUA.exists_complexFrame J hJ
  have hd : finrank ℂ (ℂ × (Fin 2 → ℂ)) = finrank ℂ (Fin d → ℂ) := by
    have h1 := e.toLinearEquiv.finrank_eq
    rw [hE, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex] at h1
    rw [finrank_prod, finrank_self, finrank_fin_fun, finrank_fin_fun]
    grind
  let B : (ℂ × (Fin 2 → ℂ)) ≃L[ℂ] (Fin d → ℂ) := .ofFinrankEq hd
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℂ) (x := B (1, 0))
    (y := e v) (by simp) (by simpa using hv)
  refine ⟨((B.trans A).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv.trans e.symm,
    fun z => ?_, ?_⟩
  · apply e.injective
    simp [he]
  · apply e.injective
    simpa using hA

/-- A totally real subspace is the real part of complex coordinates in which a given vector is the
first basis vector. -/
private theorem exists_realCoordinates (hE : finrank ℝ E = 6) {J : E →L[ℝ] E}
    (hJ : ∀ v, J (J v) = -v) {L : Submodule ℝ E} (hL : finrank ℝ L = 3)
    (ht : ∀ v ∈ L, J v ∈ L → v = 0) {v : E} (hv : v ∈ L) (hv0 : v ≠ 0) :
    ∃ T : (ℂ × (Fin 2 → ℂ)) ≃L[ℝ] E, (∀ z, T (I • z) = J (T z)) ∧ T (1, 0) = v ∧
      ∀ z, T z ∈ L ↔ star z = z := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let B : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] L := .ofFinrankEq (by simp [hL])
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) (x := B (1, 0))
    (y := ⟨v, hv⟩) (by simp) (by simpa using hv0)
  let C : (ℝ × (Fin 2 → ℝ)) →L[ℝ] E := L.subtypeL ∘L (B.trans A : (ℝ × (Fin 2 → ℝ)) →L[ℝ] L)
  have hC (x) : C x ∈ L := (B.trans A x).2
  have hC0 (x) (h : C x = 0) : x = 0 := by simpa [C] using h
  let r : ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ × (Fin 2 → ℝ) := reCLM.prodMap (.piMap fun _ => reCLM)
  let s : ℂ × (Fin 2 → ℂ) →L[ℝ] ℝ × (Fin 2 → ℝ) := imCLM.prodMap (.piMap fun _ => imCLM)
  let T : ℂ × (Fin 2 → ℂ) →L[ℝ] E := C ∘L r + J ∘L C ∘L s
  have hT (z) : T z ∈ L ↔ s z = 0 := by
    refine ⟨fun h => hC0 _ (ht _ (hC _) ((L.add_mem_iff_right (hC (r z))).1 h)), fun h => ?_⟩
    have h1 : T z = C (r z) := by simp [T, h]
    exact h1 ▸ hC _
  have hs (z) : s z = 0 ↔ star z = z := by
    simp [s, Prod.ext_iff, funext_iff, conj_eq_iff_im]
  have hT0 : Function.Injective (T : ℂ × (Fin 2 → ℂ) →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h1 : s z = 0 := (hT z).1 (by rw [show T z = 0 from hz]; exact L.zero_mem)
    have h2 : r z = 0 := hC0 _ (by simpa [T, h1] using hz)
    simp only [r, s, Prod.ext_iff, funext_iff] at h1 h2
    exact Prod.ext (Complex.ext h2.1 h1.1) (funext fun j => Complex.ext (h2.2 j) (h1.2 j))
  refine ⟨(LinearMap.linearEquivOfInjective _ hT0 (by
    simp [hE, finrank_real_complex, finrank_pi_fintype])).toContinuousLinearEquiv, fun z => ?_, ?_,
      fun z => ?_⟩
  · have h1 : r (I • z) = -s z := Prod.ext (by simp [r, s]) (funext fun j => by simp [r, s])
    have h2 : s (I • z) = r z := Prod.ext (by simp [r, s]) (funext fun j => by simp [r, s])
    show C (r (I • z)) + J (C (s (I • z))) = J (C (r z) + J (C (s z)))
    rw [h1, h2, map_neg, map_add, hJ, add_comm]
  · have h1 : r (1, 0) = (1, 0) := Prod.ext (by simp [r]) (funext fun j => by simp [r])
    have h2 : s (1, 0) = 0 := Prod.ext (by simp [s]) (funext fun j => by simp [s])
    show C (r (1, 0)) + J (C (s (1, 0))) = v
    rw [h1, h2, map_zero, map_zero, add_zero]
    exact congrArg Subtype.val hA
  · exact (hT z).trans (hs z)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The derivatives of a map into a linear subspace. -/
private theorem mfderiv_mem [FiniteDimensional ℝ E] {F H N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {K : ModelWithCorners ℝ F H} [TopologicalSpace N]
    [ChartedSpace H N] {f : N → E} {x : N} {L : Submodule ℝ E}
    (hf : MDifferentiableAt K 𝓘(ℝ, E) f x) (h : ∀ᶠ y in 𝓝 x, f y ∈ L) (v : TangentSpace K x) :
    mfderiv K 𝓘(ℝ, E) f x v ∈ L := by
  have : IsClosed (L : Set E) := L.closed_of_finiteDimensional
  have h1 := (L.mkQL.hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt
  have h2 : L.mkQL ∘ f =ᶠ[𝓝 x] fun _ => 0 := h.mono fun y hy =>
    (L.mkQ_apply _).trans ((Submodule.Quotient.mk_eq_zero L).2 hy)
  have h3 := h1.mfderiv.symm.trans (h2.mfderiv_eq.trans mfderiv_const)
  exact (Submodule.Quotient.mk_eq_zero L).1 (DFunLike.congr_fun h3 v)

/-- Near a point a smooth map on a surface is a smooth function of the complex coordinate. -/
private theorem exists_coordinateFunction [CompleteSpace E] {f : S → E} {p : S} {O : Set S}
    (hO : IsOpen O) (hp : p ∈ O) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ f O) :
    ∃ c : ℂ → E, (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) ∧
      (∀ᶠ q in 𝓝 p, f q = c (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
        toComplex (chartAt (EuclideanHalfSpace 2) p p))) ∧
      fderiv ℝ c 0 1 = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 1 (1 : ℝ)) ∧
      fderiv ℝ c 0 I = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ)) := by
  set x₀ := extChartAt (𝓡∂ 2) p p
  have h1 : ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡∂ 2) p).symm)
      ((extChartAt (𝓡∂ 2) p).target ∩ (extChartAt (𝓡∂ 2) p).symm ⁻¹' O) :=
    (hf.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left)
      fun y hy => hy.2).contDiffOn
  have h2 : (extChartAt (𝓡∂ 2) p).target ∩ (extChartAt (𝓡∂ 2) p).symm ⁻¹' O ∈
      𝓝[range (𝓡∂ 2)] x₀ := inter_mem (extChartAt_target_mem_nhdsWithin p)
    ((continuousAt_extChartAt_symm p).continuousWithinAt.preimage_mem_nhdsWithin (hO.mem_nhds (by
      rwa [extChartAt_to_inv])))
  rw [mem_nhdsWithin] at h2
  obtain ⟨U, hU, hxU, hU2⟩ := h2
  rw [range_modelWithCornersEuclideanHalfSpace] at hU2
  obtain ⟨g, O', hO', hx, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (h1.mono hU2) (hU.mem_nhds hxU)
  let M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := imCLM.smulRight (EuclideanSpace.single 0 1) +
    reCLM.smulRight (EuclideanSpace.single 1 1)
  have hM : HasFDerivAt (fun t => x₀ + M t) M 0 := M.hasFDerivAt.const_add x₀
  have hg0 : DifferentiableAt ℝ g x₀ := (hg.contDiffAt (hO'.mem_nhds hx)).differentiableAt (by simp)
  have h3 : fderiv ℝ (fun t => g (x₀ + M t)) 0 = (fderiv ℝ g x₀).comp M := by
    refine (HasFDerivAt.comp (0 : ℂ) ?_ hM).fderiv
    rw [map_zero, add_zero]
    exact hg0.hasFDerivAt
  have hx0 : x₀ ∈ range (𝓡∂ 2) := extChartAt_target_subset_range p (mem_extChartAt_target p)
  have hR {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) (hyO : y ∈ O') :
      g y = f ((extChartAt (𝓡∂ 2) p).symm y) :=
    hgf y hyO (by rw [range_modelWithCornersEuclideanHalfSpace] at hy; exact hy)
  have h4 (v : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p v = fderiv ℝ g x₀ v := by
    have h5 : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, E) p f =ᶠ[𝓝[range (𝓡∂ 2)] x₀] g := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO'.mem_nhds hx)] with y hy hyO
      exact (hR hy hyO).symm
    rw [((hf.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)).mfderiv,
      h5.fderivWithin_eq (h5.self_of_nhdsWithin hx0),
      hg0.fderivWithin ((𝓡∂ 2).uniqueDiffOn x₀ hx0)]
    rfl
  refine ⟨fun t => g (x₀ + M t), ?_, ?_, ?_, ?_⟩
  · have h5 : Tendsto (fun t => x₀ + M t) (𝓝 0) (𝓝 x₀) := by
      simpa using hM.continuousAt.tendsto
    filter_upwards [h5.eventually (hO'.mem_nhds hx)] with t ht
    exact (hg.contDiffAt (hO'.mem_nhds ht)).comp t (contDiff_const.add M.contDiff).contDiffAt
  · filter_upwards [(chartAt (EuclideanHalfSpace 2) p).open_source.mem_nhds (mem_chart_source _ p),
      (continuousAt_extChartAt (I := 𝓡∂ 2) p).preimage_mem_nhds (hO'.mem_nhds hx)] with q hq hqO
    have h5 : x₀ + M (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
        toComplex (chartAt (EuclideanHalfSpace 2) p p)) = extChartAt (𝓡∂ 2) p q := by
      ext i
      fin_cases i <;> simp [M, toComplex, x₀, extChartAt]
    rw [h5, hR (by simp [extChartAt]) hqO, (extChartAt (𝓡∂ 2) p).left_inv (by
      rwa [extChartAt_source])]
  · rw [h3, h4]
    simp [M]
  · rw [h3, h4]
    simp [M]

/-- Near a boundary point the real numbers are coordinates of boundary points. -/
private theorem eventually_exists_boundary {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {O : Set S}
    (hO : O ∈ 𝓝 p) : ∀ᶠ x : ℝ in 𝓝 0, ∃ q ∈ O, q ∈ (𝓡∂ 2).boundary S ∧
      toComplex (chartAt (EuclideanHalfSpace 2) p q) -
        toComplex (chartAt (EuclideanHalfSpace 2) p p) = x := by
  set e := chartAt (EuclideanHalfSpace 2) p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hI {q : S} (hq : q ∈ e.source) : (𝓡∂ 2).IsInteriorPoint q ↔ 0 < (toComplex (e q)).im :=
    BorderedRiemannSurface.isInteriorPoint_iff (chart_mem_atlas _ p) hq
  have h1 : (toComplex (e p)).im = 0 := le_antisymm (not_lt.1 fun h =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).1 hp ((hI hpe).2 h)) (e p).2
  have h2 : Tendsto (fun x : ℝ => ofComplex (x + toComplex (e p))) (𝓝 0) (𝓝 (e p)) := by
    have h3 : Continuous fun x : ℝ => ofComplex (x + toComplex (e p)) :=
      continuous_ofComplex.comp (continuous_ofReal.add continuous_const)
    simpa [ofComplex_toComplex] using h3.tendsto 0
  have h3 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa [e.left_inv hpe] using (e.continuousAt_symm (e.map_source hpe)).tendsto
  filter_upwards [h2.eventually (e.open_target.mem_nhds (e.map_source hpe)),
    (h3.comp h2).eventually hO] with x hx hxO
  have h4 : toComplex (e (e.symm (ofComplex (x + toComplex (e p))))) = x + toComplex (e p) := by
    rw [e.right_inv hx, toComplex_ofComplex (by simp [h1])]
  refine ⟨_, hxO, ?_, ?_⟩
  · refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h => ?_
    have h5 := (hI (e.map_target hx)).1 h
    simp [h4, h1] at h5
  · rw [Function.comp_apply, h4, add_sub_cancel_right]

/-- The curve `c` and linear coordinates transverse to it. -/
private def thicken (c : ℂ → E) (T : (ℂ × (Fin 2 → ℂ)) ≃L[ℝ] E) (z : ℂ × (Fin 2 → ℂ)) : E :=
  c z.1 + T (0, z.2)

variable {c : ℂ → E} {T : (ℂ × (Fin 2 → ℂ)) ≃L[ℝ] E}

/-- The derivative of the coordinates. -/
private theorem hasStrictFDerivAt_thicken (hc : ContDiffAt ℝ ∞ c 0)
    (hT : ∀ t, fderiv ℝ c 0 t = T (t, 0)) :
    HasStrictFDerivAt (thicken c T) (T : ℂ × (Fin 2 → ℂ) →L[ℝ] E) 0 := by
  have h1 : HasStrictFDerivAt (fun z : ℂ × (Fin 2 → ℂ) => c z.1)
      ((fderiv ℝ c 0).comp (.fst ℝ ℂ (Fin 2 → ℂ))) 0 :=
    (hc.hasStrictFDerivAt (by simp)).comp (0 : ℂ × (Fin 2 → ℂ)) hasStrictFDerivAt_fst
  refine (h1.add ((T : ℂ × (Fin 2 → ℂ) →L[ℝ] E) ∘L (.inr ℝ ℂ (Fin 2 → ℂ)) ∘L
    (.snd ℝ ℂ (Fin 2 → ℂ))).hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  simp [hT, ← map_add]

/-- If the real axis of the curve is in the subspace `L`, which is the real part for `T`, then `L`
is the real part for the new coordinates. -/
private theorem eventually_thicken_mem_iff (hc : ContDiffAt ℝ ∞ c 0)
    (hT : ∀ t, fderiv ℝ c 0 t = T (t, 0)) {L : Submodule ℝ E} (hL : ∀ z, T z ∈ L ↔ star z = z)
    (hcL : ∀ᶠ x : ℝ in 𝓝 0, c x ∈ L) : ∀ᶠ z in 𝓝 0, thicken c T z ∈ L ↔ star z = z := by
  let b (z : ℂ × (Fin 2 → ℂ)) : ℂ × (Fin 2 → ℂ) := (2 : ℝ)⁻¹ • (z + star z)
  have hb : Continuous b := (continuous_id.add continuous_star).const_smul (2 : ℝ)⁻¹
  have hbs (z) : star (b z) = b z := by simp [b, add_comm]
  have h1 : ∀ᶠ z : ℂ × (Fin 2 → ℂ) in 𝓝 0, star z = z → thicken c T z ∈ L := by
    have h2 : Tendsto (fun z : ℂ × (Fin 2 → ℂ) => z.1.re) (𝓝 0) (𝓝 0) :=
      (continuous_re.comp continuous_fst).tendsto 0
    filter_upwards [h2.eventually hcL] with z hz hzs
    have h3 : star z.1 = z.1 := congrArg Prod.fst hzs
    rw [conj_eq_iff_re.1 h3] at hz
    have h4 : star z.2 = z.2 := congrArg Prod.snd hzs
    exact L.add_mem hz ((hL _).2 (Prod.ext (star_zero ℂ) h4))
  have h2 : HasStrictFDerivAt (fun z => T.symm (thicken c T z))
      (ContinuousLinearMap.id ℝ (ℂ × (Fin 2 → ℂ))) 0 := by
    refine (T.symm.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (hasStrictFDerivAt_thicken hc hT)).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp
  have h3 : Tendsto (fun z => (z, b z)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [b] using (continuous_id.prodMk hb).tendsto (0 : ℂ × (Fin 2 → ℂ))
  have h4 := h3.eventually (h2.isLittleO.def one_half_pos)
  have h5 : Tendsto b (𝓝 0) (𝓝 0) := by simpa [b] using hb.tendsto 0
  filter_upwards [h1, h5.eventually h1, h4] with z hz hbz hzb
  refine ⟨fun h => ?_, hz⟩
  have h6 {y} (hy : thicken c T y ∈ L) : star (T.symm (thicken c T y)) = T.symm (thicken c T y) :=
    (hL _).1 (by rwa [T.apply_symm_apply])
  have h7 := h6 h
  have h8 := h6 (hbz (hbs z))
  set r := T.symm (thicken c T z) - T.symm (thicken c T (b z))
  have h9 : star r = r := by rw [star_sub, h7, h8]
  have h10 : star (z - b z) = -(z - b z) := by
    have h11 : z + star z = b z + b z := by simp only [b]; module
    rw [star_sub, hbs, neg_sub, sub_eq_sub_iff_add_eq_add, ← h11, add_comm]
  have h11 : ‖r - (z - b z)‖ ≤ 1 / 2 * ‖z - b z‖ := hzb
  have h12 : ‖r + (z - b z)‖ = ‖r - (z - b z)‖ := by
    rw [← norm_star (r - (z - b z)), star_sub, h9, h10, sub_neg_eq_add]
  have h13 : ‖(2 : ℝ) • (z - b z)‖ ≤ ‖r + (z - b z)‖ + ‖r - (z - b z)‖ :=
    (congrArg norm (by module)).trans_le (norm_sub_le _ _)
  rw [norm_smul, Real.norm_ofNat] at h13
  have h14 : z = b z := sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  rw [h14, hbs]

/-- The inverse function theorem for the coordinates. -/
private theorem exists_inverse_thicken [CompleteSpace E] (hc : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t)
    (hT : ∀ t, fderiv ℝ c 0 t = T (t, 0)) {N : Set (ℂ × (Fin 2 → ℂ))} (hN : N ∈ 𝓝 0) :
    ∃ ψ : OpenPartialHomeomorph E (ℂ × (Fin 2 → ℂ)), 0 ∈ ψ.target ∧ ψ.target ⊆ N ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) 𝓘(ℝ, E) ∞ ψ.symm ψ.target ∧
      EqOn ψ.symm (thicken c T) ψ.target := by
  have h1 : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (thicken c T) z := by
    have h2 : Tendsto (Prod.fst : ℂ × (Fin 2 → ℂ) → ℂ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    filter_upwards [h2.eventually hc] with z hz
    exact (hz.comp z contDiffAt_fst).add (T.contDiff.comp
      (contDiff_const.prodMk contDiff_snd)).contDiffAt
  obtain ⟨P, hP, hPe⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective h1
    (hasStrictFDerivAt_thicken hc.self_of_nhds hT).hasFDerivAt T.bijective
  refine ⟨(P.toOpenPartialHomeomorph.restrOpen (interior N) isOpen_interior).symm,
    ⟨hP, mem_interior_iff_mem_nhds.2 hN⟩, fun z hz => interior_subset hz.2,
    P.contMDiffOn_invFun.mono ?_, P.contMDiffOn_toFun.mono inter_subset_left,
    fun z hz => (hPe hz.1).symm⟩
  exact fun x hx => hx.1

variable {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [BorderedRiemannSurface S] in
/-- The chart `φ` of `X`, changed to the new coordinates. -/
private theorem exists_chart_of_thicken [CompleteSpace E] {u : S → X} {p : S}
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hp : u p ∈ φ.source)
    (hc : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) (hT : ∀ t, fderiv ℝ c 0 t = T (t, 0))
    (hcu : ∀ᶠ q in 𝓝 p, φ (u q) = c (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
      toComplex (chartAt (EuclideanHalfSpace 2) p p))) {N : Set (ℂ × (Fin 2 → ℂ))} (hN : N ∈ 𝓝 0) :
    ∃ e : OpenPartialHomeomorph X (ℂ × (Fin 2 → ℂ)), u p ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      (∀ᶠ q in 𝓝 p, e (u q) = (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
        toComplex (chartAt (EuclideanHalfSpace 2) p p), 0)) ∧
      (∀ v, T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) e (u p) v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u p) v) ∧
      ∀ x ∈ e.source, x ∈ φ.source ∧ e x ∈ N ∧ φ x = thicken c T (e x) := by
  obtain ⟨ψ, h0, hψN, hψ, hψs, hψe⟩ := exists_inverse_thicken hc hT hN
  have hT0 (t) : thicken c T (t, 0) = c t := by
    simp [thicken, show ((0 : ℂ), (0 : Fin 2 → ℂ)) = 0 from rfl]
  have h1 {t : ℂ} (ht : (t, 0) ∈ ψ.target) : c t ∈ ψ.source ∧ ψ (c t) = (t, 0) := by
    rw [← hT0, ← hψe ht]
    exact ⟨ψ.map_target ht, ψ.right_inv ht⟩
  have h2 : φ (u p) = c 0 := by simpa using hcu.self_of_nhds
  have h3 : u p ∈ (φ ≫ₕ ψ).source := ⟨hp, (h2.symm ▸ (h1 h0).1 : φ (u p) ∈ ψ.source)⟩
  have h4 : ∀ x ∈ (φ ≫ₕ ψ).source, x ∈ φ.source ∧ (φ ≫ₕ ψ) x ∈ ψ.target ∧
      φ x = thicken c T ((φ ≫ₕ ψ) x) := fun x hx => by
    have h5 : ψ (φ x) ∈ ψ.target := ψ.map_source hx.2
    exact ⟨hx.1, h5, ((ψ.left_inv hx.2).symm.trans (hψe h5))⟩
  have h5 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ (φ ≫ₕ ψ) (φ ≫ₕ ψ).source :=
    hψ.comp ((contMDiffOn_of_mem_maximalAtlas hφ).mono inter_subset_left) fun x hx => hx.2
  refine ⟨φ ≫ₕ ψ, h3, h5, ?_, ?_, fun v => ?_, fun x hx => ⟨hx.1, hψN (h4 x hx).2.1, (h4 x hx).2.2⟩⟩
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp (hψs.mono inter_subset_left)
      fun x hx => hx.2
  · have h6 : Tendsto (fun q => toComplex (chartAt (EuclideanHalfSpace 2) p q) -
        toComplex (chartAt (EuclideanHalfSpace 2) p p)) (𝓝 p) (𝓝 0) := by
      rw [← sub_self (toComplex (chartAt (EuclideanHalfSpace 2) p p))]
      exact (continuous_toComplex.continuousAt.comp ((chartAt (EuclideanHalfSpace 2) p).continuousAt
        (mem_chart_source _ p))).tendsto.sub_const _
    have h7 : Tendsto (fun t : ℂ => (t, (0 : Fin 2 → ℂ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [hcu, (h7.comp h6).eventually (ψ.open_target.mem_nhds h0)] with q hq hqt
    exact (congrArg ψ hq).trans (h1 hqt).2
  · have h6 : (φ ≫ₕ ψ) (u p) = 0 := (congrArg ψ h2).trans (h1 h0).2
    have h7 : HasMFDerivAt 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) 𝓘(ℝ, E) (thicken c T) ((φ ≫ₕ ψ) (u p))
        (T : ℂ × (Fin 2 → ℂ) →L[ℝ] E) := by
      rw [h6]
      exact (hasStrictFDerivAt_thicken hc.self_of_nhds hT).hasFDerivAt.hasMFDerivAt
    have h8 := ((h5.contMDiffAt ((φ ≫ₕ ψ).open_source.mem_nhds h3)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h9 : φ =ᶠ[𝓝 (u p)] thicken c T ∘ (φ ≫ₕ ψ) := by
      filter_upwards [(φ ≫ₕ ψ).open_source.mem_nhds h3] with x hx using (h4 x hx).2.2
    exact (DFunLike.congr_fun ((h7.comp (u p) h8).congr_of_eventuallyEq h9).mfderiv v).symm

variable [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J : EndoField E X}

/-- Near a point of a totally real threefold there is a chart in which it is a linear subspace. -/
private theorem exists_realChart [FiniteDimensional ℝ E]
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {m : M}
    (hJ : (J (i m)).comp (J (i m)) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (i m)))
    (ht : ∀ v w, mfderiv (𝓡 3) 𝓘(ℝ, E) i m v = J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) → v = 0) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, i m ∈ φ.source ∧ ∃ L : Submodule ℝ E,
      finrank ℝ L = 3 ∧ (∀ x ∈ φ.source, x ∈ range i ↔ φ x ∈ L) ∧
        ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i m) v ∈ L →
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i m) (J (i m) v) ∈ L → v = 0 := by
  have hi1 (m) := (hi.isImmersion.isImmersionAt m).injective_mfderiv (by simp)
  obtain ⟨φ, L, hm, -, ⟨hφ, hφL⟩, htan⟩ :=
    Symplectic.GromovCompactness.exists_isStraightened_range ⟨hi.isEmbedding, hi.contMDiff, hi1⟩ m
  have hA := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hφ).mfderiv_injective hm
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m := hi.contMDiff.mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) (φ ∘ i) m
  have hD (w) : D w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) := by
    exact mfderiv_comp_apply m (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hφ
      |>.mdifferentiableAt hm) him w
  have hDi : Function.Injective D := fun v w h => hi1 m (hA ((hD v).symm.trans (h.trans (hD w))))
  have hDL : LinearMap.range (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E) = L := by
    refine le_antisymm ?_ fun v hv => ?_
    · rintro _ ⟨w, rfl⟩
      refine mfderiv_mem ((FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hφ
        |>.mdifferentiableAt hm).comp m him) ?_ w
      filter_upwards [him.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hm)] with y hy
      exact (hφL _ hy).1 ⟨y, rfl⟩
    · obtain ⟨w, hw⟩ := htan v hv
      exact ⟨w, (hD w).trans hw⟩
  refine ⟨φ, hφ, hm, L, ?_, hφL, fun v hv hJv => ?_⟩
  · rw [← hDL, LinearMap.finrank_range_of_inj hDi, finrank_euclideanSpace_fin]
  · obtain ⟨w, hw⟩ := htan _ hv
    obtain ⟨w', hw'⟩ := htan _ hJv
    have h1 : J (i m) v = 0 := by
      rw [← hA hw', ht w' w ((hA hw').trans (congrArg _ (hA hw).symm)), map_zero]
    have h2 := DFunLike.congr_fun hJ v
    rw [ContinuousLinearMap.comp_apply, h1, map_zero] at h2
    exact neg_eq_zero.1 h2.symm

variable {u : S → X} {p : S}

/-- **Coordinates along a curve.**  Near a point `u p` of a holomorphic curve `u` with boundary on a
totally real threefold, there are complex coordinates in which the curve is the first axis, with the
coordinate of the surface, and the threefold is the real part. -/
theorem exists_adapted_chart (hE : finrank ℝ E = 6)
    (hJ : (J (u p)).comp (J (u p)) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u p)))
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i))
    (ht : ∀ m, i m = u p → ∀ v w,
      mfderiv (𝓡 3) 𝓘(ℝ, E) i m v = J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) → v = 0)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hh : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (u p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))))
    (hui : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p))
    (hb : MapsTo u ((𝓡∂ 2).boundary S) (range i)) (hp : u p ∈ range i → p ∈ (𝓡∂ 2).boundary S) :
    ∃ e : OpenPartialHomeomorph X (ℂ × (Fin 2 → ℂ)), u p ∈ e.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      (∀ᶠ q in 𝓝 p, e (u q) = (toComplex (chartAt (EuclideanHalfSpace 2) p q) -
        toComplex (chartAt (EuclideanHalfSpace 2) p p), 0)) ∧
      (∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) e (u p) (J (u p) v) =
        I • (show ℂ × (Fin 2 → ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) e (u p) v)) ∧
      ∀ x ∈ e.source, x ∈ range i ↔ p ∈ (𝓡∂ 2).boundary S ∧ star (e x) = e x := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨φ, hφ, hpφ, L, hL⟩ : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, u p ∈ φ.source ∧
      ∃ L : Submodule ℝ E, (∀ x ∈ φ.source, x ∈ range i ↔ p ∈ (𝓡∂ 2).boundary S ∧ φ x ∈ L) ∧
        (p ∈ (𝓡∂ 2).boundary S → finrank ℝ L = 3 ∧
          ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u p) v ∈ L →
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u p) (J (u p) v) ∈ L → v = 0) := by
    by_cases hpb : p ∈ (𝓡∂ 2).boundary S
    · obtain ⟨m, hm⟩ := hb hpb
      rw [← hm] at hJ ⊢
      obtain ⟨φ, hφ, hmφ, L, h3, hφL, htr⟩ := exists_realChart hi hJ (ht m hm)
      exact ⟨φ, hφ, hmφ, L, fun x hx => by simp [hφL x hx, hpb], fun _ => ⟨h3, htr⟩⟩
    · have h1 : u p ∈ ((chartAt E (u p)).restr (range i)ᶜ).source := by
        rw [OpenPartialHomeomorph.restr_source' _ _ hc.isOpen_compl]
        exact ⟨mem_chart_source E (u p), fun h => hpb (hp h)⟩
      refine ⟨_, restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas (u p))
        hc.isOpen_compl, h1, ⊥, fun x hx => ?_, fun h => absurd h hpb⟩
      rw [OpenPartialHomeomorph.restr_source' _ _ hc.isOpen_compl] at hx
      exact iff_of_false hx.2 fun h => hpb h.1
  have hφd := FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hφ
  let A : E ≃L[ℝ] E := hφd.mfderiv hpφ
  let j : E →L[ℝ] E := J (u p)
  let J₀ : E →L[ℝ] E := (A : E →L[ℝ] E) ∘L j ∘L (A.symm : E →L[ℝ] E)
  have hj (v : E) : j (j v) = -v := DFunLike.congr_fun hJ v
  have hJA (v : E) : J₀ (A v) = A (j v) := congrArg (fun w => A (j w)) (A.symm_apply_apply v)
  have hJ₀ (v : E) : J₀ (J₀ v) = -v := by
    obtain ⟨w, rfl⟩ := A.surjective v
    rw [hJA, hJA, hj, map_neg]
  obtain ⟨c, hcs, hcu, hc1, hcI⟩ := exists_coordinateFunction
    (φ.open_source.preimage hu.continuous) hpφ
    ((contMDiffOn_of_mem_maximalAtlas hφ).comp hu.contMDiffOn fun q hq => hq)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p
  have hD (v : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (φ ∘ u) p v = A (D v) :=
    mfderiv_comp_apply p (hφd.mdifferentiableAt hpφ) (hu.mdifferentiableAt (by simp)) v
  have hcI' : fderiv ℝ c 0 I = J₀ (fderiv ℝ c 0 1) :=
    (hcI.trans (hD _)).trans ((congrArg A hh).trans ((hJA _).symm.trans
      (congrArg J₀ (hc1.trans (hD _)).symm)))
  have hc0 : fderiv ℝ c 0 1 ≠ 0 := fun h => by
    have h1 : D (EuclideanSpace.single 1 1) = 0 :=
      A.map_eq_zero_iff.1 ((hc1.trans (hD _)).symm.trans h)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
      (hui (h1.trans (map_zero D).symm))
  have key {T : (ℂ × (Fin 2 → ℂ)) ≃L[ℝ] E} (hT : ∀ z, T (I • z) = J₀ (T z))
      (hT1 : T (1, 0) = fderiv ℝ c 0 1) (t : ℂ) : fderiv ℝ c 0 t = T (t, 0) := by
    have h1 : ((t, 0) : ℂ × (Fin 2 → ℂ)) = t.re • (1, 0) + t.im • I • (1, 0) := by
      refine Prod.ext ?_ (by simp)
      simp
    have h2 : t = t.re • (1 : ℂ) + t.im • I := by simp
    rw [h1, map_add, map_smul, map_smul, hT, hT1, ← hcI', ← map_smul, ← map_smul, ← map_add, ← h2]
  obtain ⟨T, hT, hT1, hTL⟩ : ∃ T : (ℂ × (Fin 2 → ℂ)) ≃L[ℝ] E, (∀ z, T (I • z) = J₀ (T z)) ∧
      T (1, 0) = fderiv ℝ c 0 1 ∧ (p ∈ (𝓡∂ 2).boundary S →
        (∀ᶠ z in 𝓝 0, thicken c T z ∈ L ↔ star z = z)) := by
    by_cases hpb : p ∈ (𝓡∂ 2).boundary S
    · have h1 : ∀ᶠ x : ℝ in 𝓝 0, c x ∈ L := by
        filter_upwards [eventually_exists_boundary hpb (inter_mem hcu
          (hu.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hpφ)))]
        rintro x ⟨q, ⟨hq, hqφ⟩, hqb, hqx⟩
        rw [← hqx, ← hq]
        exact ((hL.1 _ hqφ).1 (hb hqb)).2
      have h2 : fderiv ℝ c 0 1 ∈ L := by
        have h3 : HasFDerivAt c (fderiv ℝ c 0) (0 : ℝ) := by
          rw [ofReal_zero]
          exact (hcs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
        have h4 := (h3.comp (0 : ℝ) ofRealCLM.hasFDerivAt).hasMFDerivAt
        have h5 := mfderiv_mem h4.mdifferentiableAt h1 (1 : ℝ)
        rw [h4.mfderiv] at h5
        have h6 : fderiv ℝ c 0 (1 : ℝ) ∈ L := h5
        rwa [ofReal_one] at h6
      have h3 (v : E) (hv : v ∈ L) (hJv : J₀ v ∈ L) : v = 0 := by
        obtain ⟨w, rfl⟩ := A.surjective v
        rw [hJA] at hJv
        have h3 : w = 0 := (hL.2 hpb).2 w hv hJv
        rw [h3, map_zero]
      obtain ⟨T, hT, hT1, hTL⟩ := exists_realCoordinates hE hJ₀ (hL.2 hpb).1 h3 h2 hc0
      exact ⟨T, hT, hT1, fun _ => eventually_thicken_mem_iff hcs.self_of_nhds (key hT hT1) hTL h1⟩
    · obtain ⟨T, hT, hT1⟩ := exists_complexCoordinates hE hJ₀ hc0
      exact ⟨T, hT, hT1, fun h => absurd h hpb⟩
  obtain ⟨e, he, hes, hes', heu, heA, hex⟩ := exists_chart_of_thicken hφ hpφ hcs (key hT hT1) hcu
    (eventually_imp_distrib_left.2 hTL)
  refine ⟨e, he, hes, hes', heu, fun v => T.injective ?_, fun x hx => ?_⟩
  · exact (heA _).trans ((hJA v).symm.trans ((congrArg J₀ (heA v).symm).trans (hT _).symm))
  · obtain ⟨hxφ, h1, h2⟩ := hex x hx
    exact (hL.1 x hxφ).trans (and_congr_right fun h => h2 ▸ h1 h)

end BareCurves
