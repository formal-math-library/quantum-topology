/-
Holomorphic forms with logarithmic poles along coordinate hyperplanes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Logarithmic forms along coordinate hyperplanes

Let `T` be a set of coordinates of `ℂ^d`.  Off the hyperplanes `z_i = 0` with `i ∈ T` a holomorphic
form with logarithmic poles along them is a combination of products of the forms `dz_i / z_i` for
`i ∈ T` and `dz_i` for the other `i`, with holomorphic coefficients.  In other words, its values on
the vector fields `z_i ∂/∂z_i` for `i ∈ T` and `∂/∂z_i` for the other `i` are holomorphic also at
the points of the hyperplanes.  There some of these vector fields vanish, and the form has at most
`m` poles when it vanishes on each `m + 1` vectors in their directions.

## Main definitions

* `FurtherNotions.DeligneWeight.anchor T z`: the map that takes the coordinates with respect to these
  vector fields to the vector.
* `FurtherNotions.DeligneWeight.IsLogAt T m ω x`: near `x` the form `ω` is holomorphic with logarithmic
  poles, at most `m` at a time.
* `FurtherNotions.DeligneWeight.IsLogMapAt T T' g x`: near `x` the map `g` takes the vector fields of
  the hyperplanes `T` to holomorphic combinations of those of the hyperplanes `T'`.

## Main results

* `FurtherNotions.DeligneWeight.IsLogAt.extDeriv`: the exterior derivative of such a form.
* `FurtherNotions.DeligneWeight.IsLogAt.pullback`: the pull-back along such a map.
-/

open Topology Filter

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d d' n : ℕ}

/-! ### The vector fields -/

/-- The vector at `z` with the coordinates `v` with respect to the vector fields `z_i ∂/∂z_i` for
`i ∈ T` and `∂/∂z_i` for the other `i`. -/
def anchor (T : Finset (Fin d)) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℂ (Fin d → ℂ) fun i => if i ∈ T then z i else 1

theorem anchor_apply (T : Finset (Fin d)) (z v : Fin d → ℂ) (i : Fin d) :
    anchor T z v i = (if i ∈ T then z i else 1) * v i := rfl

@[simp] theorem anchor_empty (z v : Fin d → ℂ) : anchor ∅ z v = v := by
  ext i
  simp [anchor_apply]

theorem differentiable_anchor (T : Finset (Fin d)) : Differentiable ℂ (anchor T) := by
  refine (ContinuousLinearMap.mul ℂ (Fin d → ℂ)).differentiable.comp
    (differentiable_pi.2 fun i => ?_)
  split_ifs
  exacts [differentiable_apply i, differentiable_const _]

/-- The coordinates with respect to the vector fields of a vector at `z`, off the hyperplanes. -/
def frame (T : Finset (Fin d)) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℂ (Fin d → ℂ) fun i => if i ∈ T then (z i)⁻¹ else 1

theorem frame_apply (T : Finset (Fin d)) (z v : Fin d → ℂ) (i : Fin d) :
    frame T z v i = (if i ∈ T then (z i)⁻¹ else 1) * v i := rfl

section

variable {T : Finset (Fin d)} {z : Fin d → ℂ} (hz : ∀ i ∈ T, z i ≠ 0)

include hz

theorem anchor_frame (w : Fin d → ℂ) : anchor T z (frame T z w) = w := by
  ext i
  rw [anchor_apply, frame_apply]
  split_ifs with hi
  · rw [mul_inv_cancel_left₀ (hz i hi)]
  · rw [one_mul, one_mul]

theorem differentiableAt_frame : DifferentiableAt ℂ (frame T) z := by
  refine (ContinuousLinearMap.mul ℂ (Fin d → ℂ)).differentiableAt.comp z
    (differentiableAt_pi.2 fun i => ?_)
  split_ifs with h
  exacts [(differentiableAt_apply i z).inv (hz i h), differentiableAt_const _]

theorem eventually_ne_zero : ∀ᶠ w in 𝓝 z, ∀ i ∈ T, w i ≠ 0 :=
  (Finset.eventually_all T).2 fun i hi => (continuous_apply i).continuousAt.eventually_ne (hz i hi)

end

/-- Exponential coordinates, in which the vector fields are constant. -/
private def logExp (T : Finset (Fin d)) (ζ : Fin d → ℂ) : Fin d → ℂ :=
  fun i => if i ∈ T then Complex.exp (ζ i) else ζ i

private theorem hasFDerivAt_logExp (T : Finset (Fin d)) (ζ : Fin d → ℂ) :
    HasFDerivAt (logExp T) (anchor T (logExp T ζ)) ζ := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  have h := hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin d => ℂ) i ζ
  have h1 : ContinuousLinearMap.proj i ∘L anchor T (logExp T ζ) =
      (if i ∈ T then Complex.exp (ζ i) else 1) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i := by
    ext v
    by_cases hi : i ∈ T <;> simp [anchor_apply, logExp, hi]
  rw [h1]
  by_cases hi : i ∈ T
  · simpa only [logExp, hi, if_true] using h.cexp
  · simpa only [logExp, hi, if_false, one_smul] using h

private theorem exists_logExp_eq {T : Finset (Fin d)} {z : Fin d → ℂ} (hz : ∀ i ∈ T, z i ≠ 0) :
    ∃ ζ, logExp T ζ = z := by
  refine ⟨fun i => if i ∈ T then Complex.log (z i) else z i, funext fun i => ?_⟩
  by_cases hi : i ∈ T
  · simp [logExp, hi, Complex.exp_log (hz i hi)]
  · simp [logExp, hi]

/-! ### The exterior derivative -/

/-- A complex alternating map as a real one. -/
def restrictForm (d n : ℕ) :
    ((Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) →L[ℝ] (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.restrictScalarsCLM ℝ

/-- The exterior derivative of a form given by its values on the vector fields. -/
def frameDeriv (T : Finset (Fin d)) (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ)
    (z : Fin d → ℂ) : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ :=
  .alternatizeUncurryFin ((fderiv ℂ f z).comp (anchor T z))

section

variable {T : Finset (Fin d)} {z : Fin d → ℂ} {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ}
  {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ} (hz : ∀ i ∈ T, z i ≠ 0)
  (hf : DifferentiableAt ℂ f z) (h : ∀ᶠ w in 𝓝 z, ∀ v : Fin n → Fin d → ℂ,
    ω w (fun j => anchor T w (v j)) = f w v)

include hz hf h

/-- A form with differentiable values on the vector fields is differentiable off the hyperplanes. -/
theorem differentiableAt_of_anchor : DifferentiableAt ℝ ω z := by
  have h1 : DifferentiableAt ℂ (fun w => (f w).compContinuousLinearMap (frame T w)) z :=
    hf.continuousAlternatingMapCompContinuousLinearMap (differentiableAt_frame hz)
  have h2 : DifferentiableAt ℝ
      (fun w => ((f w).compContinuousLinearMap (frame T w)).restrictScalars ℝ) z :=
    (restrictForm d n).differentiableAt.comp z (h1.restrictScalars ℝ)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h, eventually_ne_zero hz] with w hw hw0
  ext v
  have := hw fun j => frame T w (v j)
  simp only [anchor_frame hw0] at this
  exact this

/-- The values of the exterior derivative on the vector fields. -/
theorem extDeriv_anchor (v : Fin (n + 1) → Fin d → ℂ) :
    _root_.extDeriv ω z (fun j => anchor T z (v j)) = frameDeriv T f z v := by
  have hω := differentiableAt_of_anchor hz hf h
  obtain ⟨ζ, rfl⟩ := exists_logExp_eq hz
  have hΦ : ∀ ζ, fderiv ℝ (logExp T) ζ = (anchor T (logExp T ζ)).restrictScalars ℝ := fun ζ =>
    ((hasFDerivAt_logExp T ζ).restrictScalars ℝ).fderiv
  have hΦd : ContDiff ℝ 2 (logExp T) := by
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i ∈ T
    · simpa only [logExp, hi, if_true] using (contDiff_apply ℝ ℂ i).cexp
    · simpa only [logExp, hi, if_false] using contDiff_apply ℝ ℂ i
  have key := extDeriv_pullback (𝕜 := ℝ) hω hΦd.contDiffAt (by simp)
  have h1 : (fun ζ => (ω (logExp T ζ)).compContinuousLinearMap (fderiv ℝ (logExp T) ζ)) =ᶠ[𝓝 ζ]
      fun ζ => (f (logExp T ζ)).restrictScalars ℝ := by
    filter_upwards [hΦd.continuous.continuousAt.eventually h] with ζ' h'
    rw [hΦ]
    ext v
    exact h' v
  rw [h1.extDeriv_eq, hΦ] at key
  refine (DFunLike.congr_fun key v).symm.trans ?_
  have h2 : HasFDerivAt (fun ζ => (f (logExp T ζ)).restrictScalars ℝ)
      ((restrictForm d n).comp
        (((fderiv ℂ f (logExp T ζ)).comp (anchor T (logExp T ζ))).restrictScalars ℝ)) ζ :=
    (restrictForm d n).hasFDerivAt.comp ζ
      ((hf.hasFDerivAt.comp ζ (hasFDerivAt_logExp T ζ)).restrictScalars ℝ)
  rw [_root_.extDeriv, h2.fderiv, frameDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

end

instance : FiniteDimensional ℂ ((Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) := by
  have : FiniteDimensional ℂ (ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :=
    FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ →ₗ[ℂ]
        MultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact FiniteDimensional.of_injective (ContinuousAlternatingMap.toContinuousMultilinearMapLI
    (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ) (ι := Fin n)).toLinearMap
      ContinuousAlternatingMap.toContinuousMultilinearMap_injective

/-- The derivative with respect to the vector fields of a holomorphic family is holomorphic. -/
theorem eventually_differentiableAt_frameDeriv (T : Finset (Fin d)) {x : Fin d → ℂ}
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (frameDeriv T f) z := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 hf
  have h := StableMappingClass.Moduli.differentiableOn_fderiv hUo fun z hz =>
    (hU z hz).differentiableWithinAt
  filter_upwards [hUo.mem_nhds hx] with z hz
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Fin d → ℂ) ℂ).differentiableAt.comp z
    ((h.differentiableAt (hUo.mem_nhds hz)).clm_comp (differentiable_anchor T z))

/-! ### Logarithmic forms -/

/-- Near `x` the form `ω` is **holomorphic with logarithmic poles** along the hyperplanes `z_i = 0`
for `i ∈ T`, at most `m` at a time: off the hyperplanes its values on the vector fields `z_i ∂/∂z_i`
for `i ∈ T` and `∂/∂z_i` for the other `i` are given by a holomorphic family `f` of alternating
maps, which vanish on each `m + 1` vectors in directions of vanishing vector fields. -/
def IsLogAt (T : Finset (Fin d)) (m : ℤ) (ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ)
    (x : Fin d → ℂ) : Prop :=
  ∃ f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z ∧
    ((∀ i ∈ T, z i ≠ 0) → ∀ v : Fin n → Fin d → ℂ, ω z (fun j => anchor T z (v j)) = f z v) ∧
    ∀ (v : Fin n → Fin d → ℂ) (S : Finset (Fin n)), m < S.card →
      (∀ j ∈ S, anchor T z (v j) = 0) → f z v = 0

namespace IsLogAt

variable {T : Finset (Fin d)} {m m' : ℤ} {x : Fin d → ℂ}
  {ω ω' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ}

theorem zero : IsLogAt T m (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) x :=
  ⟨0, Eventually.of_forall fun _ => ⟨differentiableAt_const _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩⟩

theorem add (h : IsLogAt T m ω x) (h' : IsLogAt T m ω' x) : IsLogAt T m (ω + ω') x := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  refine ⟨f + f', (hf.and hf').mono fun z hz =>
    ⟨hz.1.1.add hz.2.1, fun h v => ?_, fun v S hS h => ?_⟩⟩
  · exact congrArg₂ (· + ·) (hz.1.2.1 h v) (hz.2.2.1 h v)
  · exact (congrArg₂ (· + ·) (hz.1.2.2 v S hS h) (hz.2.2.2 v S hS h)).trans (add_zero 0)

theorem smul (c : ℂ) (h : IsLogAt T m ω x) : IsLogAt T m (c • ω) x := by
  obtain ⟨f, hf⟩ := h
  refine ⟨c • f, hf.mono fun z hz => ⟨hz.1.const_smul c, fun h v => ?_, fun v S hS h => ?_⟩⟩
  · exact congrArg (c • ·) (hz.2.1 h v)
  · exact (congrArg (c • ·) (hz.2.2 v S hS h)).trans (smul_zero c)

theorem mono (hm : m ≤ m') (h : IsLogAt T m ω x) : IsLogAt T m' ω x := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.mono fun z hz => ⟨hz.1, hz.2.1, fun v S hS => hz.2.2 v S (hm.trans_lt hS)⟩⟩

/-- The condition is the same for forms that agree off the hyperplanes. -/
theorem congr (h : IsLogAt T m ω x) (hω : ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → ω z = ω' z) :
    IsLogAt T m ω' x := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, (hf.and hω).mono fun z hz =>
    ⟨hz.1.1, fun h v => by rw [← hz.2 h, hz.1.2.1 h], hz.1.2.2⟩⟩

/-- A form of degree `n` has at most `n` poles at a time. -/
theorem of_le (h : IsLogAt T m ω x) (hn : n ≤ m') : IsLogAt T m' ω x := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, hf.mono fun z hz => ⟨hz.1, hz.2.1, fun v S hS => ?_⟩⟩
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- A form with a negative number of poles is zero. -/
theorem eventually_eq_zero (h : IsLogAt T m ω x) (hm : m < 0) :
    ∀ᶠ z in 𝓝 x, (∀ i ∈ T, z i ≠ 0) → ω z = 0 := by
  obtain ⟨f, hf⟩ := h
  filter_upwards [hf] with z ⟨_, hz, h0⟩ hzT
  ext v
  have h1 := hz hzT fun j => frame T z (v j)
  simp only [anchor_frame hzT] at h1
  exact h1.trans (h0 _ ∅ (by simpa using hm) (by simp))

theorem eventually (h : IsLogAt T m ω x) : ∀ᶠ y in 𝓝 x, IsLogAt T m ω y := by
  obtain ⟨f, hf⟩ := h
  exact hf.eventually_nhds.mono fun y hy => ⟨f, hy⟩

/-- **The exterior derivative of a logarithmic form** is logarithmic, with as many poles. -/
protected theorem extDeriv (h : IsLogAt T m ω x) : IsLogAt T m (_root_.extDeriv ω) x := by
  obtain ⟨f, hf⟩ := h
  refine ⟨frameDeriv T f, (eventually_differentiableAt_frameDeriv T (hf.mono fun _ h => h.1)).and
    (hf.eventually_nhds.mono fun z hz => ⟨fun h0 v => extDeriv_anchor h0 hz.self_of_nhds.1 ?_ v,
      fun v S hS h => ?_⟩)⟩
  · exact (hz.and (eventually_ne_zero h0)).mono fun w hw => hw.1.2.1 hw.2
  · rw [frameDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_eq_zero fun i _ => (congrArg _ ?_).trans (smul_zero _)
    show fderiv ℂ f z (anchor T z (v i)) (i.removeNth v) = 0
    by_cases hi : i ∈ S
    · rw [h i hi, map_zero]
      rfl
    -- along this direction the vectors remain in the directions of vanishing vector fields
    have hl : HasDerivAt (fun t : ℂ => z + t • anchor T z (v i)) (anchor T z (v i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (anchor T z (v i))).const_add z
    have hfz : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • anchor T z (v i)) := by
      simpa using hz.self_of_nhds.1.hasFDerivAt
    have hc : Tendsto (fun t : ℂ => z + t • anchor T z (v i)) (𝓝 0) (𝓝 z) := by
      simpa using hl.continuousAt.tendsto
    refine ((ContinuousAlternatingMap.apply ℂ (Fin d → ℂ) ℂ (i.removeNth v)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℂ) (hfz.comp_hasDerivAt (0 : ℂ) hl)).unique
        ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hc.eventually hz] with t ht
    refine ht.2.2 _ (Finset.univ.filter fun j => i.succAbove j ∈ S) (hS.trans_eq ?_) fun j hj => ?_
    · have h1 : S = (Finset.univ.filter fun j => i.succAbove j ∈ S).map i.succAboveEmb := by
        ext k
        rcases i.eq_self_or_eq_succAbove k with rfl | ⟨k, rfl⟩
        · simp [hi]
        · simp
      conv_lhs => rw [h1, Finset.card_map]
    · have h1 := h _ (Finset.mem_filter.1 hj).2
      ext k
      have h2 := congrFun h1 k
      rw [anchor_apply] at h2 ⊢
      by_cases hk : k ∈ T
      · simp only [hk, if_true, Pi.zero_apply, mul_eq_zero] at h2 ⊢
        refine h2.imp (fun h2 => ?_) id
        simp [anchor_apply, hk, h2]
      · simpa [hk, Fin.removeNth] using h2

end IsLogAt

/-! ### Pull-backs -/

/-- Near `x` the holomorphic map `g` takes points off the hyperplanes `T` to points off the
hyperplanes `T'`, and the vector fields of the first ones to combinations of those of the others
with holomorphic coefficients, given by the linear maps `A z`. -/
def IsLogMapAt (T : Finset (Fin d)) (T' : Finset (Fin d')) (g : (Fin d → ℂ) → Fin d' → ℂ)
    (x : Fin d → ℂ) : Prop :=
  ∃ A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] Fin d' → ℂ, ∀ᶠ z in 𝓝 x,
    DifferentiableAt ℂ g z ∧ DifferentiableAt ℂ A z ∧
      (∀ v, anchor T' (g z) (A z v) = fderiv ℂ g z (anchor T z v)) ∧
        ((∀ i ∈ T, z i ≠ 0) → ∀ i ∈ T', g z i ≠ 0)

/-- **The pull-back of a logarithmic form** is logarithmic, with as many poles. -/
theorem IsLogAt.pullback {T : Finset (Fin d)} {T' : Finset (Fin d')} {m : ℤ}
    {g : (Fin d → ℂ) → Fin d' → ℂ} {x : Fin d → ℂ}
    {ω : (Fin d' → ℂ) → (Fin d' → ℂ) [⋀^Fin n]→L[ℝ] ℂ} (hg : IsLogMapAt T T' g x)
    (h : IsLogAt T' m ω (g x)) :
    IsLogAt T m (fun z => (ω (g z)).compContinuousLinearMap (fderiv ℝ g z)) x := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨A, hA⟩ := hg
  refine ⟨fun z => (f (g z)).compContinuousLinearMap (A z),
    (hA.and (hA.self_of_nhds.1.continuousAt.eventually hf)).mono fun z ⟨⟨hg, hAd, hgA, h0⟩, hz⟩ =>
      ⟨(hz.1.comp z hg).continuousAlternatingMapCompContinuousLinearMap hAd, fun h v => ?_,
        fun v S hS h => hz.2.2 _ S hS fun j hj =>
          (hgA (v j)).trans ((congrArg _ (h j hj)).trans (map_zero _))⟩⟩
  refine Eq.trans ?_ (hz.2.1 (h0 h) fun j => A z (v j))
  simp only [hgA]
  rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end FurtherNotions.DeligneWeight

end
