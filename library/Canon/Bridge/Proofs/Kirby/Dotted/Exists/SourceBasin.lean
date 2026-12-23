/-
Handle orders with a prescribed basin of the source.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Handle orders with a prescribed basin of the source

Let `G` embed space about the source of a handle order so that outside the unit ball it turns the
radial field into the field of the order, and so that the ball of radius three goes below the lower
level.  Then the field that is radial in these coordinates, with the flow `G` exhibits, is again
the field of a handle order, for a function changed on that ball only.

## Main results

* `Canon.IsHandleOrder.exists_radialBasin`
-/

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [CompactSpace M] {G : E4 → M}

/-- The field that is radial in the coordinates `G` and is `X` elsewhere. -/
private def radialField (G : E4 → M) (X : M → E4) : M → E4 := fun x =>
  haveI := Classical.propDecidable (x ∈ range G)
  if x ∈ range G then differential (𝓡 4) (𝓡 4) G (invFun G x) (invFun G x) else X x

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 4) ∞ M] in
private theorem radialField_apply (hinj : Injective G) (X : M → E4) (u : E4) :
    radialField G X (G u) = differential (𝓡 4) (𝓡 4) G u u := by
  rw [radialField, if_pos (mem_range_self u), leftInverse_invFun hinj u]

/-- The interpolation between the function read in the coordinates and a round bowl. -/
private def bowlGlue (F : E4 → ℝ) (m : ℝ) (u : E4) : ℝ :=
  smoothTransition ((‖u‖ ^ 2 - 4) / 4) * F u +
    (1 - smoothTransition ((‖u‖ ^ 2 - 4) / 4)) * (m + ‖u‖ ^ 2 / 9)

private theorem bowlGlue_of_le (F : E4 → ℝ) (m : ℝ) {u : E4} (hu : ‖u‖ ≤ 2) :
    bowlGlue F m u = m + ‖u‖ ^ 2 / 9 := by
  rw [bowlGlue, smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg u])]
  ring

private theorem bowlGlue_of_ge (F : E4 → ℝ) (m : ℝ) {u : E4} (hu : 3 ≤ ‖u‖) :
    bowlGlue F m u = F u := by
  rw [bowlGlue, smoothTransition.one_of_one_le (by nlinarith [norm_nonneg u])]
  ring

private theorem contDiff_bowlGlue {F : E4 → ℝ} (hF : ContDiff ℝ ∞ F) (m : ℝ) :
    ContDiff ℝ ∞ (bowlGlue F m) := by
  have hn : ContDiff ℝ ∞ fun u : E4 => ‖u‖ ^ 2 := contDiff_norm_sq ℝ
  have ha : ContDiff ℝ ∞ fun u : E4 => smoothTransition ((‖u‖ ^ 2 - 4) / 4) :=
    smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const 4)
  exact (ha.mul hF).add ((contDiff_const.sub ha).mul (contDiff_const.add (hn.div_const 9)))

/-- The interpolation increases along the rays. -/
private theorem fderiv_bowlGlue_pos {F : E4 → ℝ} (hF : ContDiff ℝ ∞ F) {m : ℝ}
    (hm : ∀ u, m + 1 ≤ F u) (hpos : ∀ u, 1 < ‖u‖ → 0 < fderiv ℝ F u u) {u : E4} (hu : u ≠ 0) :
    0 < fderiv ℝ (bowlGlue F m) u u := by
  set r : E4 → ℝ := fun v => ‖v‖ ^ 2
  set s : ℝ → ℝ := fun t => smoothTransition ((t - 4) / 4)
  have hs : Differentiable ℝ s :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp
      ((differentiable_id.sub_const 4).div_const 4)
  have hr : HasFDerivAt r (2 • innerSL ℝ u) u := (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hd : HasFDerivAt (bowlGlue F m) _ u :=
    (((hs (r u)).hasDerivAt.comp_hasFDerivAt u hr).mul
        ((hF.differentiable (by simp)) u).hasFDerivAt).add
      ((((hs (r u)).hasDerivAt.comp_hasFDerivAt u hr).const_sub 1).mul
        ((hr.mul_const (9⁻¹ : ℝ)).const_add m))
  have hval : fderiv ℝ (bowlGlue F m) u u = s (r u) * fderiv ℝ F u u +
      (1 - s (r u)) * (2 * r u / 9) + deriv s (r u) * (2 * r u) * (F u - (m + r u / 9)) := by
    rw [hd.fderiv]
    simp [r]
    ring
  rw [hval]
  have hr0 : 0 < r u := by positivity
  have hmono : Monotone s := fun x y hxy => smoothTransition.monotone (by linarith)
  have h1 : 0 ≤ deriv s (r u) * (2 * r u) * (F u - (m + r u / 9)) := by
    rcases le_or_gt (r u) 9 with h | h
    · exact mul_nonneg (mul_nonneg hmono.deriv_nonneg (by linarith)) (by linarith [hm u])
    · have he : s =ᶠ[𝓝 (r u)] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds h] with t ht
        exact smoothTransition.one_of_one_le (by linarith)
      simp [he.deriv_eq]
  have hs01 : 0 ≤ s (r u) ∧ s (r u) ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  rcases hs01.1.eq_or_lt with hz | hz
  · rw [← hz]
    linarith
  · have hu1 : 1 < ‖u‖ := by
      by_contra hle
      push Not at hle
      have : s (r u) = 0 :=
        smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg u])
      linarith
    have := mul_pos hz (hpos u hu1)
    have := mul_nonneg (sub_nonneg.2 hs01.2) (by positivity : (0 : ℝ) ≤ 2 * r u / 9)
    linarith

/-- A handle order has one with the given radial basin of the source: function and field change
only on the image of the ball of radius three, which stays below the lower level. -/
theorem IsHandleOrder.exists_radialBasin {f : M → ℝ} {X : M → E4} {φ : ℝ → M → M} {a b : ℝ}
    (h : IsHandleOrder f X φ a b) (hG : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G) (hinj : Injective G)
    (hp : IsLinearZero X (G 0) 0) (hlow : ∀ u, ‖u‖ ≤ 3 → f (G u) < a)
    (hrad : ∀ u, 1 < ‖u‖ → X (G u) = differential (𝓡 4) (𝓡 4) G u u)
    (hcrit : ∀ u, IsCriticalPoint (𝓡 4) f (G u) → u = 0) :
    ∃ (f' : M → ℝ) (X' : M → E4) (φ' : ℝ → M → M), IsHandleOrder f' X' φ' a b ∧
      (∀ x ∉ G '' closedBall 0 3, f' x = f x ∧ X' x = X x) ∧
      (∀ x ∈ G '' closedBall 0 3, f' x < a) ∧ ∀ t u, φ' t (G u) = G (exp t • u) := by
  classical
  have hGc : Continuous G := hG.contMDiff.continuous
  have hR : IsOpen (range G) := hG.isOpen_range
  set B : Set M := G '' closedBall 0 3
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image hGc).isClosed
  have hBr : B ⊆ range G := image_subset_range _ _
  have hinv : ∀ u, invFun G (G u) = u := leftInverse_invFun hinj
  have hinvd : ∀ u, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (invFun G) (G u) := fun u =>
    ⟨(hG.toPartialDiffeomorphOfInjective hinj).symm, mem_range_self u, fun _ _ => rfl⟩
  have hnotB : ∀ u, G u ∉ B → 3 < ‖u‖ := fun u hu => by
    by_contra hle
    exact hu ⟨u, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩
  -- the function
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_univ (X := M)).exists_isMinOn ⟨G 0, mem_univ _⟩
    h.isMorse.1.continuous.continuousOn
  set m := f z₀ - 1
  have hm : ∀ x, m + 1 ≤ f x := fun x => by
    have : f z₀ ≤ f x := hz₀ (mem_univ x)
    linarith
  have hma : m + 1 < a := (hm (G 0)).trans_lt (hlow 0 (by norm_num))
  set F : E4 → ℝ := f ∘ G
  have hFs : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (h.isMorse.1.comp hG.contMDiff)
  set f' : M → ℝ := fun x => if x ∈ range G then bowlGlue F m (invFun G x) else f x
  have hf'G : ∀ u, f' (G u) = bowlGlue F m u := fun u => by
    simp only [f', if_pos (mem_range_self u), hinv]
  have hf'out : ∀ x ∉ B, f' x = f x := fun x hx => by
    by_cases hr : x ∈ range G
    · obtain ⟨u, rfl⟩ := hr
      rw [hf'G, bowlGlue_of_ge _ _ (hnotB u hx).le]
      rfl
    · exact if_neg hr
  have hf'ev : ∀ x ∉ B, f' =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hBc.isOpen_compl.mem_nhds hx) hf'out
  have hf'B : ∀ x ∈ B, f' x < a := by
    rintro _ ⟨u, hu, rfl⟩
    have hu3 := mem_closedBall_zero_iff.1 hu
    rw [hf'G, bowlGlue]
    have h1 : m + ‖u‖ ^ 2 / 9 < a := by nlinarith [norm_nonneg u]
    have h2 : F u < a := hlow u hu3
    set s := smoothTransition ((‖u‖ ^ 2 - 4) / 4)
    have hs0 : 0 ≤ s := smoothTransition.nonneg _
    have hs1 : s ≤ 1 := smoothTransition.le_one _
    rcases hs0.eq_or_lt with hz | hz
    · rw [← hz]; linarith
    · have := mul_lt_mul_of_pos_left h2 hz
      have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hs1)
      linarith
  have hf's : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hr : x ∈ range G
    · obtain ⟨u, rfl⟩ := hr
      refine ((contDiff_bowlGlue hFs m).contMDiff.contMDiffAt.comp _
        (hinvd u).contMDiffAt).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hR.mem_nhds (mem_range_self u)) fun y hy => if_pos hy
    · exact (h.isMorse.1 x).congr_of_eventuallyEq (hf'ev x fun hx => hr (hBr hx))
  -- the field
  set X' : M → E4 := radialField G X
  have hX'G : ∀ u, X' (G u) = differential (𝓡 4) (𝓡 4) G u u := radialField_apply hinj X
  have hX'out : ∀ x ∉ B, X' x = X x := fun x hx => by
    by_cases hr : x ∈ range G
    · obtain ⟨u, rfl⟩ := hr
      rw [hX'G, hrad u (by linarith [hnotB u hx])]
    · simp only [X', radialField, if_neg hr]
  have hX'ev : ∀ x ∉ B, ∀ᶠ y in 𝓝 x, X' y = X y := fun x hx =>
    eventually_of_mem (hBc.isOpen_compl.mem_nhds hx) hX'out
  have hX's : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 4) M) := fun x => by
    by_cases hr : x ∈ range G
    · obtain ⟨u, rfl⟩ := hr
      have hdiag : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          fun v : E4 => (⟨v, v⟩ : TangentBundle (𝓡 4) E4) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_id
      refine (((hG.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hdiag).contMDiffAt.comp _
        (hinvd u).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hR.mem_nhds (mem_range_self u)] with y hy
      obtain ⟨v, rfl⟩ := hy
      simp only [comp_apply, hinv, hX'G]
      rfl
    · exact (h.isGradientLike.1 x).congr_of_eventuallyEq
        (eventually_of_mem (hBc.isOpen_compl.mem_nhds fun hx => hr (hBr hx)) fun y hy => by
          simp only [hX'out y hy])
  have hdpos : ∀ u, u ≠ 0 → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) f' (G u) (X' (G u)) := fun u hu => by
    have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) (f' ∘ G) u =
        (differential (𝓡 4) 𝓘(ℝ, ℝ) f' (G u)).comp (differential (𝓡 4) (𝓡 4) G u) :=
      differential_comp ((hf's _).mdifferentiableAt (by simp))
        ((hG u).mdifferentiableAt (by simp))
    have hdF : ∀ v : E4, 1 < ‖v‖ → 0 < fderiv ℝ F v v := fun v hv => by
      have hdf : differential (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ G) v =
          (differential (𝓡 4) 𝓘(ℝ, ℝ) f (G v)).comp (differential (𝓡 4) (𝓡 4) G v) :=
        differential_comp ((h.isMorse.1 _).mdifferentiableAt (by simp))
          ((hG v).mdifferentiableAt (by simp))
      have := h.isGradientLike.2.1 (G v) fun hc => by
        rw [hcrit v hc, norm_zero] at hv
        linarith
      rw [hrad v hv, ← ContinuousLinearMap.comp_apply, ← hdf, differential, mfderiv_eq_fderiv]
        at this
      exact this
    rw [hX'G, ← ContinuousLinearMap.comp_apply, ← hd, show f' ∘ G = bowlGlue F m from funext hf'G,
      differential, mfderiv_eq_fderiv]
    exact fderiv_bowlGlue_pos hFs (fun v => hm (G v)) hdF hu
  -- the chart at the source
  have hp' : G 0 ∈ range G := mem_range_self 0
  obtain ⟨χ, hχat, hp0, hχ0, hχsrc⟩ : ∃ χ : OpenPartialHomeomorph M E4,
      χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ G 0 ∈ χ.source ∧ χ (G 0) = 0 ∧
      ∀ x ∈ χ.source, ∃ u : E4, ‖u‖ ≤ 2 ∧ G u = x ∧ χ =ᶠ[𝓝 x] fun y => (3 : ℝ)⁻¹ • invFun G y := by
    set L : E4 ≃L[ℝ] E4 :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (3 : ℝ)⁻¹ (by norm_num))
    set P := (hG.toPartialDiffeomorphOfInjective hinj).symm.toOpenPartialHomeomorph
    set χ : OpenPartialHomeomorph M E4 :=
      (P.transHomeomorph L.toHomeomorph).restr (G '' ball 0 2)
    have hop : IsOpen (G '' ball 0 2) := hG.isLocalHomeomorph.isOpenMap _ isOpen_ball
    have hsrc : χ.source = G '' ball 0 2 := by
      rw [OpenPartialHomeomorph.restr_source' _ _ hop]
      exact inter_eq_right.2 fun x hx => image_subset_range _ _ hx
    have happ : ∀ y, χ y = (3 : ℝ)⁻¹ • invFun G y := fun y => rfl
    refine ⟨χ, χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hsrc ▸ ⟨0, mem_ball_self two_pos, rfl⟩,
      by rw [happ, hinv, smul_zero], fun x hx => ?_⟩
    · intro x hx
      obtain ⟨u, -, rfl⟩ := hsrc ▸ hx
      exact (L.contDiff.contMDiff.contMDiffAt.comp _ (hinvd u).contMDiffAt).contMDiffWithinAt
    · intro y _
      exact (hG.contMDiff.comp L.symm.contDiff.contMDiff).contMDiffAt.contMDiffWithinAt
    · obtain ⟨u, hu, rfl⟩ := hsrc ▸ hx
      exact ⟨u, (mem_ball_zero_iff.1 hu).le, rfl, .of_forall happ⟩
  have hMC : IsMorseChart f' (G 0) 0 χ := ⟨hχat, hp0, hχ0, fun x hx => by
    obtain ⟨u, hu, rfl, hev⟩ := hχsrc x hx
    rw [hev.self_of_nhds, hf'G, hf'G, bowlGlue_of_le _ _ hu, bowlGlue_of_le _ _ (by norm_num)]
    simp only [hinv, norm_zero, morseSign, Nat.not_lt_zero, if_false, one_mul]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring⟩
  have hlin : ∀ x ∈ χ.source, ∀ l,
      differential (𝓡 4) (𝓡 4) χ x (X' x) l = morseSign 0 l * χ x l := fun x hx l => by
    obtain ⟨u, -, rfl, hev⟩ := hχsrc x hx
    have he : (χ : M → E4) ∘ G =ᶠ[𝓝 u] fun v => (3 : ℝ)⁻¹ • v := by
      filter_upwards [hGc.continuousAt.eventually hev] with v hv
      simp only [comp_apply, hv, hinv]
    have hd : differential (𝓡 4) (𝓡 4) ((χ : M → E4) ∘ G) u =
        (differential (𝓡 4) (𝓡 4) χ (G u)).comp (differential (𝓡 4) (𝓡 4) G u) :=
      differential_comp ((contMDiffOn_of_mem_maximalAtlas hχat).contMDiffAt
        (χ.open_source.mem_nhds hx) |>.mdifferentiableAt (by simp))
        ((hG u).mdifferentiableAt (by simp))
    rw [hX'G, ← ContinuousLinearMap.comp_apply, ← hd]
    have hfd : HasFDerivAt (fun v : E4 => (3 : ℝ)⁻¹ • v)
        ((3 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E4) u :=
      ((3 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E4).hasFDerivAt
    rw [differential, he.mfderiv_eq, mfderiv_eq_fderiv, hfd.fderiv, hev.self_of_nhds]
    simp [hinv, morseSign]
  -- critical points
  have hcrit' : ∀ x, IsCriticalPoint (𝓡 4) f' x → x = G 0 ∨ x ∉ B := fun x hx => by
    by_cases hxB : x ∈ B
    · obtain ⟨u, -, rfl⟩ := hxB
      refine .inl (congrArg G ?_)
      by_contra hu
      have := hdpos u hu
      rw [differential, hx.2] at this
      exact lt_irrefl _ this
    · exact .inr hxB
  have hgrad : IsGradientLike f' X' := by
    refine ⟨hX's, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hr : x ∈ range G
      · obtain ⟨u, rfl⟩ := hr
        refine hdpos u fun hu => hx ?_
        rw [hu]
        exact (hMC.isNondegenerateCriticalPoint ((hf's _).of_le (WithTop.coe_le_coe.2 le_top)
          )).2.2.1
      · have hxB : x ∉ B := fun hxB => hr (hBr hxB)
        rw [hX'out x hxB, differential, (hf'ev x hxB).mfderiv_eq]
        exact h.isGradientLike.2.1 x fun hc =>
          hx ((isCriticalPoint_iff_of_eventuallyEq (hf'ev x hxB)).2 hc)
    · rcases hcrit' x hx with rfl | hxB
      · exact ⟨0, χ, hMC, hlin⟩
      · obtain ⟨i, ψ, hψ, hψl⟩ :=
          h.isGradientLike.2.2 x ((isCriticalPoint_iff_of_eventuallyEq (hf'ev x hxB)).1 hx)
        refine ⟨i, _, hψ.restr hBc.isOpen_compl hxB hf'out, fun y hy l => ?_⟩
        rw [ψ.restr_source' _ hBc.isOpen_compl] at hy
        rw [hX'out y hy.2]
        exact hψl y hy.1 l
  have hmorse : IsMorseFunction (𝓡 4) f' := ⟨hf's, fun x hx => by
    rcases hcrit' x hx with rfl | hxB
    · exact hMC.isNondegenerateCriticalPoint ((hf's _).of_le (WithTop.coe_le_coe.2 le_top))
    · exact (h.isMorse.2 x ((isCriticalPoint_iff_of_eventuallyEq (hf'ev x hxB)).1 hx))
        |>.congr_of_eventuallyEq (hf'ev x hxB)⟩
  obtain ⟨φ', hφ'⟩ := exists_isFlowOf hX's
  -- the orbits in the coordinates
  have hray : ∀ u, IsMIntegralCurve (I := 𝓡 4) (fun t => G (exp t • u)) fun y => X' y := by
    intro u t
    have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s : ℝ => exp s • u) t
        (ContinuousLinearMap.toSpanSingleton ℝ (exp t • u)) :=
      ((hasDerivAt_exp t).smul_const u).hasFDerivAt.hasMFDerivAt
    refine (((hG _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hγ).congr_mfderiv
      (ContinuousLinearMap.ext fun c : ℝ => ?_)
    change differential (𝓡 4) (𝓡 4) G (exp t • u) (c • (exp t • u)) = c • X' (G (exp t • u))
    rw [map_smul, hX'G]
  have hflow : ∀ t u, φ' t (G u) = G (exp t • u) := fun t u =>
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX's.of_le (by simp))
      (hφ'.isIntegralCurve (G u)) (hray u) (by simp [hφ'.map_zero])) t
  have hback : ∀ u, Tendsto (fun t => φ' t (G u)) atBot (𝓝 (G 0)) := fun u => by
    simp only [hflow]
    refine (hGc.tendsto 0).comp ?_
    simpa using tendsto_exp_atBot.smul_const u
  -- the zeros
  have hsrc0 : IsLinearZero X' (G 0) 0 :=
    ⟨Nat.zero_le _, χ, hχat, hp0, hχ0, hlin⟩
  have hiff : ∀ {q i}, IsLinearZero X' q i ↔ IsLinearZero X q i := fun {q i} => by
    constructor <;> intro hq
    · rcases hcrit' q (hgrad.isCriticalPoint_of_field_eq_zero hq.field_eq_zero) with rfl | hqB
      · exact hq.unique hsrc0 ▸ hp
      · exact hq.congr ((hX'ev q hqB).mono fun _ he => he.symm)
    · by_cases hqB : q ∈ B
      · obtain ⟨u, -, rfl⟩ := hqB
        obtain rfl := hcrit u (h.isGradientLike.isCriticalPoint_of_field_eq_zero hq.field_eq_zero)
        exact hq.unique hp ▸ hsrc0
      · exact hq.congr (hX'ev q hqB)
  have hval : ∀ {q i}, IsLinearZero X q i → q ∉ B → f' q = f q := fun _ hqB => hf'out _ hqB
  have hzero : ∀ {q i}, IsLinearZero X q i → q = G 0 ∨ q ∉ B := fun {q i} hq =>
    hcrit' q (hgrad.isCriticalPoint_of_field_eq_zero (hiff.2 hq).field_eq_zero)
  have hpB : f' (G 0) < a := hf'B _ ⟨0, mem_closedBall_self (by norm_num), rfl⟩
  have hhigh : ∀ {q i}, IsLinearZero X q i → a < f q → q ∉ B := fun {q i} hq hlt hqB => by
    obtain ⟨u, hu, rfl⟩ := hqB
    exact (hlow u (mem_closedBall_zero_iff.1 hu)).not_gt hlt
  refine ⟨f', X', φ',
    { isMorse := hmorse
      isGradientLike := hgrad
      isFlow := hφ'
      lt := h.lt
      injOn_criticalPoints := ?_
      index_low := fun q i hq hi => ?_
      index_middle := fun q hq => ?_
      index_high := fun q i hq hi => ?_
      existsUnique_source := by simpa only [hiff] using h.existsUnique_source
      existsUnique_sink := by simpa only [hiff] using h.existsUnique_sink
      branch_low := fun x q hq hne hlim => ?_
      branch_high := fun x q hq hne hlim => ?_ },
    fun x hx => ⟨hf'out x hx, hX'out x hx⟩, hf'B, hflow⟩
  · have hlt : ∀ x, x ∉ B → f' (G 0) < f' x := fun x hx => by
      rw [hf'G, bowlGlue_of_le _ _ (by norm_num), hf'out x hx, norm_zero]
      linarith [hm x]
    intro x hx y hy e
    rcases hcrit' x hx with rfl | hxB <;> rcases hcrit' y hy with rfl | hyB
    · rfl
    · exact absurd e (hlt y hyB).ne
    · exact absurd e (hlt x hxB).ne'
    · rw [hf'out x hxB, hf'out y hyB] at e
      exact h.injOn_criticalPoints ((isCriticalPoint_iff_of_eventuallyEq (hf'ev x hxB)).1 hx)
        ((isCriticalPoint_iff_of_eventuallyEq (hf'ev y hyB)).1 hy) e
  · rcases hzero (hiff.1 hq) with rfl | hqB
    · exact hpB
    · rw [hf'out q hqB]
      exact h.index_low q i (hiff.1 hq) hi
  · have := h.index_middle q (hiff.1 hq)
    rwa [hf'out q (hhigh (hiff.1 hq) this.1)]
  · have := h.index_high q i (hiff.1 hq) hi
    rwa [hf'out q (hhigh (hiff.1 hq) (h.lt.trans this))]
  · by_cases hmeet : ∃ t, φ' t x ∈ range G
    · obtain ⟨t, u, hu⟩ := hmeet
      refine ⟨G 0, hsrc0, ?_⟩
      rw [show x = φ' (-t) (G u) by rw [hu, hφ'.neg_apply]]
      refine ((hback u).comp (tendsto_atBot_add_const_right _ (-t) tendsto_id)).congr fun s => ?_
      exact hφ'.map_add s (-t) (G u)
    · push Not at hmeet
      have he := hφ'.eq_of_forall_eq h.isFlow h.isGradientLike.1
        fun t => (hX'out _ fun hB => hmeet t (hBr hB)).symm
      obtain ⟨p, hp₁, hlim'⟩ :=
        h.branch_low x q (hiff.1 hq) hne (hlim.congr fun t => (he t).symm)
      rw [h.existsUnique_source.unique hp₁ hp] at hlim'
      obtain ⟨t, ht⟩ := (hlim'.eventually (hR.eventually_mem hp')).exists
      exact absurd (he t ▸ ht) (hmeet t)
  · have hq' := hiff.1 hq
    have hqv := h.index_high q 3 hq' le_rfl
    have hge : ∀ t, f' q ≤ f' (φ' t x) := fun t =>
      (hgrad.monotone_height hφ' hf's x).le_of_tendsto ((hf's.continuous.tendsto q).comp hlim) t
    have hout : ∀ t, φ' t x ∉ B := fun t hB => by
      have := (hge t).trans_lt (hf'B _ hB)
      rw [hf'out q (hhigh hq' (h.lt.trans hqv))] at this
      linarith [h.lt]
    have he := hφ'.eq_of_forall_eq h.isFlow h.isGradientLike.1 fun t => (hX'out _ (hout t)).symm
    obtain ⟨p, hp₁, hp₂⟩ := h.branch_high x q hq' hne (hlim.congr fun t => (he t).symm)
    exact ⟨p, hiff.2 hp₁, hp₂.congr he⟩

end Canon

end
