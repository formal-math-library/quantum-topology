/-
Normalising an adapted Morse function along the collars of a bordism.
-/
import Canon.Bordism.Morse
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.MorseFunction
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CutMorse
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Normalising a Morse function along the collars

A Morse function adapted to a two-dimensional bordism in the sense of
`BordismB.AdaptedMorseFunction` vanishes exactly on the incoming end and takes the value `1`
exactly on the outgoing end, but it need not be the collar coordinate near the ends.  Here such a
function is replaced by one which is normalised along the two collars (`BordismB.IsMorseOn`),
without changing its critical points, its critical values, or its sublevel and superlevel sets at
prescribed levels.  Consequently the operator of a Morse decomposition can always be computed
with a normalised Morse function.

The function is changed in a thin strip of each collar only.  Near the incoming end the function
increases along the half lines of the collar; it is interpolated there, by a smooth step, with a
small multiple of the collar coordinate, and the result is composed with an increasing
reparametrisation of the values which turns this multiple into the coordinate itself.

## Main results

* `BordismB.exists_normalised_inCollar`: normalisation along the in-collar of a nonnegative
  function which vanishes exactly on the incoming end and is regular there.
* `BordismB.AdaptedMorseFunction.exists_isMorseOn`: an adapted Morse function can be normalised
  along both collars, keeping its critical points and its values where `τ₀ ≤ f ≤ τ₁`.
* `BordismB.AdaptedMorseFunction.Slicing.exists_isMorseOn_morseIndex`: the function of a slicing
  can be normalised keeping its critical points, their values and indices, and the sublevel and
  superlevel sets at the levels of the slicing.
* `BordismB.AdaptedMorseFunction.Slicing.transfer`: a slicing carried to a function with the same
  critical points and the same sublevel and superlevel sets at its levels, and
  `BordismB.AdaptedMorseFunction.Slicing.morseOperator_transfer`: it has the same operator.
* `BordismB.AdaptedMorseFunction.Slicing.exists_isMorseOn`: every slicing has the operator of a
  slicing of a normalised adapted Morse function.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Filter Function Manifold PiTensorProduct

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The Hessian in the preferred chart only depends on the germ of the function at the point. -/
theorem chartHessian_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    chartHessianB I f x = chartHessianB I g x := by
  have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  have h2 : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (extChartAt I x).symm := h1.eventually h
  exact h2.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)

/-- The index only depends on the germ of the function at the point. -/
theorem morseIndex_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    morseIndexB I f x = morseIndexB I g x := by
  rw [morseIndexB, morseIndexB, chartHessian_congr_of_eventuallyEq h]

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1} (W : BordismB M N)

/-- A smooth nonnegative function on a bordism which vanishes on the incoming end and has no
critical point there increases strictly along the half lines of the in-collar, near the end. -/
theorem exists_strip_deriv_inCollar_pos {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hnn : ∀ x, 0 ≤ f x)
    (h0 : ∀ y : M.carrier, f (W.inCollar (halfLineMk 0, y)) = 0)
    (hcrit : ∀ y : M.carrier,
      ¬ IsCriticalPoint (𝓡∂ 2) f (W.inCollar (halfLineMk 0, y))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y : M.carrier), ∀ s ∈ Ioo (0 : ℝ) δ,
      0 < deriv (fun s' : ℝ => f (W.inCollar (halfLineMk s', y))) s := by
  set φ : EuclideanHalfSpace 1 × M.carrier → ℝ := fun q => f (W.inCollar q) with hφ
  have hφs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ φ :=
    hf.comp W.isLocalDiffeomorph_inCollar.contMDiff
  set Ψ : EuclideanHalfSpace 1 × M.carrier → EuclideanHalfSpace 1 × M.carrier :=
    fun q => (halfLineMk (φ q), q.2) with hΨ
  have hΨs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ Ψ :=
    (contMDiff_halfLineMk_comp hφs (fun q => hnn _)).prodMk contMDiff_snd
  have hcoord : ∀ q, halfLineCoord (Ψ q).1 = φ q := fun q =>
    halfLineCoord_mk_of_nonneg (hnn _)
  -- at the end the differential is bijective
  have hend : ∀ y : M.carrier, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ
      (halfLineMk 0, y)) := by
    intro y
    refine bijective_mfderiv_of_injective ?_
    set q₀ : EuclideanHalfSpace 1 × M.carrier := (halfLineMk 0, y) with hq₀
    set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ q₀ with hD
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
      with hL
    have hL1 : L 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := equivOfUnique_symm_eq_single 1
    set P : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin 1))) with hP
    have hΨd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ q₀ :=
      (hΨs q₀).mdifferentiableAt (by simp)
    have hsnd' : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), (D v).2 = v.2 :=
      fun v => mfderiv_apply_snd_of_snd_eq hΨd (fun _ => rfl) v
    have hco : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) (fun q => halfLineCoord (Ψ q).1) q₀
        (P.comp D) :=
      ((hasMFDerivAt_halfLineCoord (Ψ q₀).1).comp _ (hasMFDerivAt_fst (Ψ q₀))).comp _
        hΨd.hasMFDerivAt
    have hco' : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ) φ q₀ (P.comp D) := by
      have : (fun q => halfLineCoord (Ψ q).1) = φ := funext hcoord
      rwa [this] at hco
    -- tangential directions
    have htan : ∀ u : EuclideanSpace ℝ (Fin 1), P (D (0, u)) = 0 := by
      intro u
      have hι : HasMFDerivAt (𝓡 1) ((𝓡∂ 1).prod (𝓡 1))
          (fun y' : M.carrier => ((halfLineMk 0, y') : EuclideanHalfSpace 1 × M.carrier)) y
          ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) :=
        (hasMFDerivAt_const (halfLineMk 0) y).prodMk (hasMFDerivAt_id y)
      have hcomp := HasMFDerivAt.comp (g := φ) y hco' hι
      have hzero : (φ ∘ fun y' : M.carrier => ((halfLineMk 0, y') :
          EuclideanHalfSpace 1 × M.carrier)) = fun _ => (0 : ℝ) := funext fun y' => h0 y'
      rw [hzero] at hcomp
      have h2 := hcomp.mfderiv
      rw [mfderiv_const] at h2
      exact (DFunLike.congr_fun h2.symm u :)
    -- the differential of `φ` does not vanish
    have hne : P.comp D ≠ 0 := by
      intro hzero
      apply hcrit y
      have hcd := W.isLocalDiffeomorph_inCollar q₀
      have hfd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f (W.inCollar q₀) :=
        (hf _).mdifferentiableAt (by simp)
      refine ⟨hfd, ?_⟩
      have hchain : mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) φ q₀ =
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (W.inCollar q₀)).comp
            (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar q₀) :=
        mfderiv_comp q₀ hfd (hcd.contMDiffAt.mdifferentiableAt (by simp))
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := (hcd.mfderivToContinuousLinearEquiv (by simp)).surjective w
      have h5 : (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) φ q₀) v = (P.comp D) v :=
        DFunLike.congr_fun hco'.mfderiv v
      have h6 : (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) φ q₀) v =
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (W.inCollar q₀)
            (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar q₀ v) := by
        rw [hchain]
        rfl
      exact h6.symm.trans (h5.trans (DFunLike.congr_fun hzero v))
    have hzero1 : ∀ u : EuclideanSpace ℝ (Fin 1), u 0 = 0 → u = 0 := by
      intro u hu
      ext i
      rw [Subsingleton.elim i 0, hu]
      rfl
    have hdecomp : ∀ v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        v = (v.1 0) • ((L 1, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) +
          (0, v.2) := by
      intro v
      refine Prod.ext ?_ (by simp)
      ext i
      rw [Subsingleton.elim i 0, hL1]
      simp
    have hnormal : P (D (L 1, 0)) ≠ 0 := by
      intro hz
      apply hne
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hdecomp v, ContinuousLinearMap.comp_apply, map_add, map_add, map_smul, map_smul, hz,
        htan v.2]
      simp
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv2 : v.2 = 0 := by rw [← hsnd' v, hv]; rfl
    have h1 : P (D v) = 0 := by rw [hv]; simp
    rw [hdecomp v, map_add, map_add, map_smul, map_smul, htan v.2, add_zero, smul_eq_mul] at h1
    have h3 : v.1 0 = 0 := (mul_eq_zero.1 h1).resolve_right hnormal
    exact Prod.ext (hzero1 _ h3) hv2
  -- hence on a strip
  obtain ⟨δ, hδ, hstrip⟩ := exists_forall_halfLineCoord_lt_mem
    (O := interior {q | Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ q)})
    isOpen_interior (fun y => mem_interior_iff_mem_nhds.2
      (eventually_bijective_mfderiv ((hΨs _).of_le (by simp)) (hend y)))
  refine ⟨δ, hδ, fun y s hs => ?_⟩
  have hαc : Continuous fun s' : ℝ => f (W.inCollar (halfLineMk s', y)) :=
    hf.continuous.comp (W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const))
  refine deriv_pos_of_deriv_ne_zero_of_nonneg (δ := δ) hαc.continuousOn ?_ (fun _ => hnn _)
    ?_ hs
  · exact h0 y
  · intro s' hs'
    have hq : halfLineCoord ((halfLineMk s', y) : EuclideanHalfSpace 1 × M.carrier).1 < δ := by
      rw [halfLineCoord_mk]
      exact max_lt hs'.2 hδ
    have hmem : ((halfLineMk s', y) : EuclideanHalfSpace 1 × M.carrier) ∈
        {q | Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ q)} :=
      interior_subset (hstrip _ hq)
    have hbij : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Ψ
        (halfLineMk s', y)) := hmem
    have h1 := (injective_mfderiv_iff_deriv_ne_zero (J := 𝓡 1) (Ψ := Ψ) hs'.1 y
      ((hΨs _).mdifferentiableAt (by simp)) (fun _ => rfl)).1 hbij.1
    have h2 : (fun s'' : ℝ => halfLineCoord (Ψ (halfLineMk s'', y)).1) =
        fun s'' : ℝ => f (W.inCollar (halfLineMk s'', y)) := funext fun s'' => hcoord _
    rwa [h2] at h1

/-- At a critical point in the open part of the in-collar, the derivative of the function along
the half line through the point vanishes. -/
theorem hasDerivAt_inCollar_of_isCriticalPoint {h : W.carrier → ℝ} {s : ℝ} (hs : 0 < s)
    {y : M.carrier} (hcrit : IsCriticalPoint (𝓡∂ 2) h (W.inCollar (halfLineMk s, y))) :
    HasDerivAt (fun s' : ℝ => h (W.inCollar (halfLineMk s', y))) 0 s := by
  obtain ⟨hd, h0⟩ := hcrit
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
    with hL
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 1))
      (fun s' : ℝ => ((halfLineMk s', y) : EuclideanHalfSpace 1 × M.carrier)) s
      (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) :=
    (hasMFDerivAt_halfLineMk hs).prodMk (hasMFDerivAt_const y s)
  set Dc : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar (halfLineMk s, y) with hDc
  set Dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h (W.inCollar (halfLineMk s, y)) with hDh
  have hc : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.inCollar (halfLineMk s, y) Dc :=
    ((W.isLocalDiffeomorph_inCollar _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) h (W.inCollar (halfLineMk s, y)) Dh := hd.hasMFDerivAt
  have hcγ : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2)
      (fun s' : ℝ => W.inCollar ((halfLineMk s', y) : EuclideanHalfSpace 1 × M.carrier)) s
      (Dc.comp (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)))) :=
    HasMFDerivAt.comp (g := W.inCollar) s hc hγ
  have h1 : HasFDerivAt (fun s' : ℝ => h (W.inCollar (halfLineMk s', y)))
      (Dh.comp (Dc.comp (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))))) s :=
    (HasMFDerivAt.comp (g := h) s hh hcγ).hasFDerivAt
  have h2 := h1.hasDerivAt
  have h3 : Dh = 0 := h0
  rw [h3] at h2
  simpa using h2

/-- Interpolating from a small linear function to an increasing function `α` which dominates
it, by a smooth step: the result has positive derivative. -/
theorem deriv_step_interpolation_pos {α : ℝ → ℝ} {δ s₃ s₂ c : ℝ} (h32 : s₃ < s₂) (hc : 0 < c)
    (hα : ∀ s ∈ Ioo 0 δ, 0 < deriv α s) (hαc : ∀ s ∈ Icc s₃ s₂, c * s ≤ α s) {s : ℝ}
    (hs : s ∈ Ioo 0 δ) :
    HasDerivAt (fun s' => (1 - SmoothReparam.step s₃ s₂ s') * (c * s') +
        SmoothReparam.step s₃ s₂ s' * α s')
      ((1 - SmoothReparam.step s₃ s₂ s) * c + SmoothReparam.step s₃ s₂ s * deriv α s +
        deriv (SmoothReparam.step s₃ s₂) s * (α s - c * s)) s ∧
      0 < (1 - SmoothReparam.step s₃ s₂ s) * c + SmoothReparam.step s₃ s₂ s * deriv α s +
        deriv (SmoothReparam.step s₃ s₂) s * (α s - c * s) := by
  have hαd : HasDerivAt α (deriv α s) s :=
    (differentiableAt_of_deriv_ne_zero (hα s hs).ne').hasDerivAt
  have hσd := SmoothReparam.hasDerivAt_step s₃ s₂ s
  have hσ0 := SmoothReparam.step_nonneg s₃ s₂ s
  have hσ1 := SmoothReparam.step_le_one s₃ s₂ s
  have hσ' := SmoothReparam.deriv_step_nonneg h32 s
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun s' : ℝ => c * s') c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h := ((hσd.const_sub 1).mul hlin).add (hσd.mul hαd)
    refine h.congr_deriv ?_
    ring
  · have h1 : 0 < (1 - SmoothReparam.step s₃ s₂ s) * c +
        SmoothReparam.step s₃ s₂ s * deriv α s := by
      rcases eq_or_lt_of_le hσ0 with h | h
      · rw [← h]
        simpa using hc
      · have h2 : 0 ≤ (1 - SmoothReparam.step s₃ s₂ s) * c :=
          mul_nonneg (by linarith) hc.le
        have h3 : 0 < SmoothReparam.step s₃ s₂ s * deriv α s := mul_pos h (hα s hs)
        linarith
    have h2 : 0 ≤ deriv (SmoothReparam.step s₃ s₂) s * (α s - c * s) := by
      by_cases hmem : s ∈ Icc s₃ s₂
      · exact mul_nonneg hσ' (by linarith [hαc s hmem])
      · rcases not_and_or.1 hmem with h | h
        · rw [SmoothReparam.deriv_step_of_le h32 (not_le.1 h).le, zero_mul]
        · rw [SmoothReparam.deriv_step_of_ge h32 (not_le.1 h).le, zero_mul]
    linarith

/-- **Normalising a function along the in-collar.**  Let `f` be a smooth nonnegative function
on a bordism whose zero set is the incoming end and which has no critical point there, and let
`τ > 0`.  Then there are a smooth nonnegative function `g` and an open set `U` such that `g` is
the collar coordinate near the incoming end and vanishes only there, `g = f` on `U`, the set `U`
contains the critical points of `f` and the points where `f ≥ τ`, and outside `U` the function
`g` is smaller than `τ` and has no critical point. -/
theorem exists_normalised_inCollar {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hnn : ∀ x, 0 ≤ f x)
    (hzero : ∀ x, f x = 0 ↔ x ∈ W.inCollar '' {p | p.1.1 0 = 0})
    (hcrit : ∀ y : M.carrier,
      ¬ IsCriticalPoint (𝓡∂ 2) f (W.inCollar (halfLineMk 0, y)))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (g : W.carrier → ℝ) (U : Set W.carrier), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧ IsOpen U ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
        g (W.inCollar p) = p.1.1 0) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x = 0 → x ∈ W.inCollar '' {p | p.1.1 0 = 0}) ∧
      (∀ x, τ ≤ f x → x ∈ U) ∧ (∀ x, IsCriticalPoint (𝓡∂ 2) f x → x ∈ U) ∧
      (∀ x ∈ U, g x = f x) ∧ ∀ x, x ∉ U → g x < τ ∧ ¬ IsCriticalPoint (𝓡∂ 2) g x := by
  have hcld := W.isLocalDiffeomorph_inCollar
  have hcinj := W.injective_inCollar
  have hccont : Continuous W.inCollar := hcld.contMDiff.continuous
  set φ : EuclideanHalfSpace 1 × M.carrier → ℝ := fun q => f (W.inCollar q) with hφ
  have hφc : Continuous φ := hf.continuous.comp hccont
  have hcoordc : Continuous fun q : EuclideanHalfSpace 1 × M.carrier => halfLineCoord q.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hmk0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0 : ∀ y : M.carrier, f (W.inCollar (halfLineMk 0, y)) = 0 := fun y =>
    (hzero _).2 ⟨(halfLineMk 0, y), hmk0, rfl⟩
  have hφpos : ∀ q : EuclideanHalfSpace 1 × M.carrier, 0 < halfLineCoord q.1 → 0 < φ q := by
    intro q hq
    refine lt_of_le_of_ne (hnn _) fun h => ?_
    obtain ⟨p, hp, hpq⟩ := (hzero _).1 h.symm
    have hpq' : p = q := hcinj hpq
    rw [hpq'] at hp
    exact hq.ne' hp
  obtain ⟨δ, hδ, hderiv⟩ := exists_strip_deriv_inCollar_pos W hf hnn h0 hcrit
  obtain ⟨δτ, hδτ, hsmall⟩ := exists_forall_halfLineCoord_lt_mem (O := {q | φ q < τ})
    (isOpen_lt hφc continuous_const) (fun y => by
      change f (W.inCollar (halfLineMk 0, y)) < τ
      rw [h0]
      exact hτ)
  set s₂ : ℝ := min δ δτ / 2 with hs₂
  set s₃ : ℝ := s₂ / 2 with hs₃
  have hmin : 0 < min δ δτ := lt_min hδ hδτ
  have hs₂pos : 0 < s₂ := by positivity
  have hs₃pos : 0 < s₃ := by positivity
  have h32 : s₃ < s₂ := by linarith
  have hs₂δ : s₂ < δ := by
    have := min_le_left δ δτ
    linarith
  have hs₂δτ : s₂ < δτ := by
    have := min_le_right δ δτ
    linarith
  -- a positive lower bound of `f` away from the incoming end
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ x : W.carrier,
      x ∉ W.inCollar '' {q | halfLineCoord q.1 < s₃} → μ ≤ f x := by
    have hopen : IsOpen (W.inCollar '' {q | halfLineCoord q.1 < s₃}) :=
      W.isOpenEmbedding_inCollar.isOpenMap _ (isOpen_lt hcoordc continuous_const)
    have hK : IsCompact (W.inCollar '' {q | halfLineCoord q.1 < s₃})ᶜ :=
      hopen.isClosed_compl.isCompact
    rcases (W.inCollar '' {q | halfLineCoord q.1 < s₃})ᶜ.eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hx' : x ∈ (W.inCollar '' {q | halfLineCoord q.1 < s₃})ᶜ := hx
      rw [hem] at hx'
      exact absurd hx' (notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuous.continuousOn
      refine ⟨f x₀, lt_of_le_of_ne (hnn _) fun h => hx₀ ?_, fun x hx => hmin hx⟩
      obtain ⟨p, hp, hpx⟩ := (hzero _).1 h.symm
      refine ⟨p, ?_, hpx⟩
      change halfLineCoord p.1 < s₃
      have hp' : halfLineCoord p.1 = 0 := hp
      rw [hp']
      exact hs₃pos
  have hφμ : ∀ q : EuclideanHalfSpace 1 × M.carrier, s₃ ≤ halfLineCoord q.1 → μ ≤ φ q := by
    intro q hq
    refine hμle _ ?_
    rintro ⟨p, hp, hpq⟩
    have hpq' : p = q := hcinj hpq
    rw [hpq'] at hp
    exact absurd hp (not_lt.2 hq)
  -- the slope of the linear model and the threshold of the reparametrisation
  set c₀ : ℝ := min (μ / s₂) (τ / (2 * s₂)) with hc₀
  have hc₀pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀μ : ∀ s : ℝ, 0 ≤ s → s ≤ s₂ → c₀ * s ≤ μ := by
    intro s hs0 hs
    have h1 : c₀ ≤ μ / s₂ := min_le_left _ _
    calc c₀ * s ≤ μ / s₂ * s₂ := mul_le_mul h1 hs hs0 (by positivity)
      _ = μ := by field_simp
  have hc₀τ : ∀ s : ℝ, 0 ≤ s → s ≤ s₂ → c₀ * s < τ := by
    intro s hs0 hs
    have h1 : c₀ ≤ τ / (2 * s₂) := min_le_right _ _
    calc c₀ * s ≤ τ / (2 * s₂) * s₂ := mul_le_mul h1 hs hs0 (by positivity)
      _ = τ / 2 := by field_simp
      _ < τ := by linarith
  set u₁ : ℝ := min μ (τ / 2) with hu₁
  have hu₁pos : 0 < u₁ := lt_min hμ (by positivity)
  have hu₁μ : u₁ ≤ μ := min_le_left _ _
  have hu₁τ : u₁ < τ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set a : ℝ := min u₁ (c₀ * u₁) / 2 with ha
  have hapos : 0 < a := by
    have : 0 < min u₁ (c₀ * u₁) := lt_min hu₁pos (by positivity)
    positivity
  have hau₁ : a < u₁ := by
    have := min_le_left u₁ (c₀ * u₁)
    linarith
  have hac₀ : 1 / c₀ * a + 0 < 1 * u₁ + 0 := by
    have h1 : a ≤ c₀ * u₁ / 2 := by
      have := min_le_right u₁ (c₀ * u₁)
      linarith
    have h2 : 1 / c₀ * a ≤ u₁ / 2 := by
      rw [one_div, inv_mul_le_iff₀ hc₀pos]
      linarith
    linarith
  obtain ⟨θ, hθs, hθd, hθlow, hθhigh⟩ :=
    SmoothReparam.exists_contDiff_deriv_pos_eq_affine hau₁ (one_div_pos.2 hc₀pos) one_pos hac₀
  have hθmono : StrictMono θ := strictMono_of_deriv_pos hθd
  have hθ0 : θ 0 = 0 := by
    rw [hθlow 0 hapos.le]
    ring
  have hθid : ∀ t, u₁ ≤ t → θ t = t := fun t ht => by
    rw [hθhigh t ht]
    ring
  have hθτ : ∀ t, t < τ → θ t < τ := by
    intro t ht
    rcases le_or_gt u₁ t with h | h
    · rw [hθid t h]
      exact ht
    · calc θ t < θ u₁ := hθmono h
        _ = u₁ := hθid u₁ le_rfl
        _ < τ := hu₁τ
  -- the two collar functions
  set σ : ℝ → ℝ := SmoothReparam.step s₃ s₂ with hσ
  have hσs : ContDiff ℝ ∞ σ := SmoothReparam.contDiff_step s₃ s₂
  have hσ0 : ∀ t, 0 ≤ σ t := SmoothReparam.step_nonneg s₃ s₂
  have hσ1 : ∀ t, σ t ≤ 1 := SmoothReparam.step_le_one s₃ s₂
  set A : W.carrier → ℝ := collarFun W.inCollar (fun s => (1 - σ s) * (c₀ * s)) with hA
  set B : W.carrier → ℝ := collarFun W.inCollar (fun s => 1 - σ s) with hB
  have hAs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiff_collarFun hcld hcinj (by fun_prop) (R := s₂) fun t ht => by
      change (1 - SmoothReparam.step s₃ s₂ t) * (c₀ * t) = 0
      rw [SmoothReparam.step_of_ge h32 ht]
      ring
  have hBs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ B :=
    contMDiff_collarFun hcld hcinj (by fun_prop) (R := s₂) fun t ht => by
      change 1 - SmoothReparam.step s₃ s₂ t = 0
      rw [SmoothReparam.step_of_ge h32 ht]
      ring
  set g₀ : W.carrier → ℝ := fun x => A x + (1 - B x) * f x with hg₀
  have hg₀s : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g₀ :=
    hAs.add ((contMDiff_const.sub hBs).mul hf)
  have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => θ (g₀ x)) :=
    hθs.contMDiff.comp hg₀s
  have hF1 : ∀ q : EuclideanHalfSpace 1 × M.carrier, g₀ (W.inCollar q) =
      (1 - σ (halfLineCoord q.1)) * (c₀ * halfLineCoord q.1) + σ (halfLineCoord q.1) * φ q := by
    intro q
    change collarFun W.inCollar (fun s => (1 - σ s) * (c₀ * s)) (W.inCollar q) +
      (1 - collarFun W.inCollar (fun s => 1 - σ s) (W.inCollar q)) * f (W.inCollar q) = _
    rw [collarFun_apply hcinj, collarFun_apply hcinj]
    ring
  have hF2 : ∀ x : W.carrier, x ∉ range W.inCollar → g₀ x = f x := by
    intro x hx
    change collarFun W.inCollar (fun s => (1 - σ s) * (c₀ * s)) x +
      (1 - collarFun W.inCollar (fun s => 1 - σ s) x) * f x = _
    rw [collarFun_of_notMem_range hx, collarFun_of_notMem_range hx]
    ring
  have hF3 : ∀ x : W.carrier, x ∉ W.inCollar '' {q | halfLineCoord q.1 ≤ s₂} → g₀ x = f x := by
    intro x hx
    by_cases hr : x ∈ range W.inCollar
    · obtain ⟨q, rfl⟩ := hr
      have hq : s₂ ≤ halfLineCoord q.1 := by
        by_contra hq
        exact hx ⟨q, (not_le.1 hq).le, rfl⟩
      rw [hF1, show σ (halfLineCoord q.1) = 1 from SmoothReparam.step_of_ge h32 hq]
      ring
    · exact hF2 x hr
  have hg₀nn : ∀ x, 0 ≤ g₀ x := by
    intro x
    by_cases hr : x ∈ range W.inCollar
    · obtain ⟨q, rfl⟩ := hr
      rw [hF1]
      have h1 : 0 ≤ (1 - σ (halfLineCoord q.1)) * (c₀ * halfLineCoord q.1) :=
        mul_nonneg (by linarith [hσ1 (halfLineCoord q.1)])
          (mul_nonneg hc₀pos.le (halfLineCoord_nonneg _))
      have h2 : 0 ≤ σ (halfLineCoord q.1) * φ q := mul_nonneg (hσ0 _) (hnn _)
      linarith
    · rw [hF2 x hr]
      exact hnn x
  have hε : ∀ p : EuclideanHalfSpace 1 × M.carrier, halfLineCoord p.1 < min s₃ (a / c₀) →
      θ (g₀ (W.inCollar p)) = halfLineCoord p.1 := by
    intro p hp
    have h1 : halfLineCoord p.1 < s₃ := lt_of_lt_of_le hp (min_le_left _ _)
    have h2 : halfLineCoord p.1 < a / c₀ := lt_of_lt_of_le hp (min_le_right _ _)
    have h3 : c₀ * halfLineCoord p.1 ≤ a := by
      rw [lt_div_iff₀ hc₀pos] at h2
      linarith
    rw [hF1, show σ (halfLineCoord p.1) = 0 from SmoothReparam.step_of_le h32 h1.le,
      show (1 - 0) * (c₀ * halfLineCoord p.1) + 0 * φ p = c₀ * halfLineCoord p.1 by ring,
      hθlow _ h3]
    field_simp
    ring
  refine ⟨fun x => θ (g₀ x), (W.inCollar '' {q | halfLineCoord q.1 ≤ s₂})ᶜ, hgs,
    (isClosed_image_halfLineCoord_le hccont s₂).isOpen_compl,
    ⟨min s₃ (a / c₀), lt_min hs₃pos (by positivity), hε⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ θ (g₀ x)
    rw [← hθ0]
    exact hθmono.monotone (hg₀nn x)
  · intro x hx
    have hx' : θ (g₀ x) = θ 0 := by
      rw [hθ0]
      exact hx
    have hx0 : g₀ x = 0 := hθmono.injective hx'
    by_cases hr : x ∈ range W.inCollar
    · obtain ⟨q, rfl⟩ := hr
      rw [hF1] at hx0
      rcases (halfLineCoord_nonneg q.1).eq_or_lt with hq | hq
      · exact ⟨q, hq.symm, rfl⟩
      · exfalso
        have h1 : 0 ≤ (1 - σ (halfLineCoord q.1)) * (c₀ * halfLineCoord q.1) :=
          mul_nonneg (by linarith [hσ1 (halfLineCoord q.1)])
            (mul_nonneg hc₀pos.le (halfLineCoord_nonneg _))
        have h2 : 0 ≤ σ (halfLineCoord q.1) * φ q := mul_nonneg (hσ0 _) (hnn _)
        have h3 : (1 - σ (halfLineCoord q.1)) * (c₀ * halfLineCoord q.1) = 0 := by linarith
        have h4 : σ (halfLineCoord q.1) * φ q = 0 := by linarith
        have h5 : σ (halfLineCoord q.1) = 0 :=
          (mul_eq_zero.1 h4).resolve_right (hφpos q hq).ne'
        rw [h5] at h3
        have h6 : 0 < c₀ * halfLineCoord q.1 := mul_pos hc₀pos hq
        linarith
    · rw [hF2 x hr] at hx0
      exact (hzero x).1 hx0
  · rintro x hx ⟨q, hq, rfl⟩
    have hq' : halfLineCoord q.1 ≤ s₂ := hq
    have h1 : φ q < τ := hsmall q (lt_of_le_of_lt hq' hs₂δτ)
    exact absurd hx (not_le.2 h1)
  · rintro x hx ⟨q, hq, rfl⟩
    have hq' : halfLineCoord q.1 ≤ s₂ := hq
    have hqeq : q = (halfLineMk (halfLineCoord q.1), q.2) := by rw [halfLineMk_coord]
    rw [hqeq] at hx
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h | h
    · rw [← h] at hx
      exact hcrit q.2 hx
    · have h1 := hasDerivAt_inCollar_of_isCriticalPoint W h hx
      have h2 := hderiv q.2 (halfLineCoord q.1) ⟨h, lt_of_le_of_lt hq' hs₂δ⟩
      rw [h1.deriv] at h2
      exact lt_irrefl _ h2
  · intro x hx
    have hx' : x ∉ W.inCollar '' {q | halfLineCoord q.1 ≤ s₂} := hx
    change θ (g₀ x) = f x
    rw [hF3 x hx']
    refine hθid _ (le_trans hu₁μ (hμle x ?_))
    rintro ⟨q, hq, rfl⟩
    exact hx' ⟨q, (show halfLineCoord q.1 < s₃ from hq).le.trans h32.le, rfl⟩
  · intro x hx
    have hx' : x ∈ W.inCollar '' {q | halfLineCoord q.1 ≤ s₂} := not_not.1 hx
    obtain ⟨q, hq, rfl⟩ := hx'
    have hq' : halfLineCoord q.1 ≤ s₂ := hq
    have hs0 : 0 ≤ halfLineCoord q.1 := halfLineCoord_nonneg _
    constructor
    · change θ (g₀ (W.inCollar q)) < τ
      apply hθτ
      rw [hF1]
      have h1 : c₀ * halfLineCoord q.1 < τ := hc₀τ _ hs0 hq'
      have h2 : φ q < τ := hsmall q (lt_of_le_of_lt hq' hs₂δτ)
      have h3 := hσ0 (halfLineCoord q.1)
      have h4 := hσ1 (halfLineCoord q.1)
      have h5 : (1 - σ (halfLineCoord q.1)) * (c₀ * halfLineCoord q.1) ≤
          (1 - σ (halfLineCoord q.1)) * τ := mul_le_mul_of_nonneg_left h1.le (by linarith)
      rcases h3.eq_or_lt with h6 | h6
      · rw [← h6] at h5 ⊢
        linarith
      · have h7 : σ (halfLineCoord q.1) * φ q < σ (halfLineCoord q.1) * τ :=
          mul_lt_mul_of_pos_left h2 h6
        linarith
    · rcases hs0.eq_or_lt with h | h
      · -- on the end the function is the collar coordinate
        refine not_isCriticalPoint_of_comp_eventuallyEq (a := 0) (σ := 1) one_ne_zero
          ((hcld q).contMDiffAt.mdifferentiableAt (by simp)) ?_
        have hopen : IsOpen {q' : EuclideanHalfSpace 1 × M.carrier |
            halfLineCoord q'.1 < min s₃ (a / c₀)} := isOpen_lt hcoordc continuous_const
        have hmem : q ∈ {q' : EuclideanHalfSpace 1 × M.carrier |
            halfLineCoord q'.1 < min s₃ (a / c₀)} := by
          change halfLineCoord q.1 < min s₃ (a / c₀)
          rw [← h]
          exact lt_min hs₃pos (by positivity)
        filter_upwards [hopen.mem_nhds hmem] with q' hq''
        change θ (g₀ (W.inCollar q')) = 0 + 1 * halfLineCoord q'.1
        rw [hε q' hq'']
        ring
      · -- in the open part the function increases along the half lines
        intro hcr
        have hqeq : q = (halfLineMk (halfLineCoord q.1), q.2) := by rw [halfLineMk_coord]
        rw [hqeq] at hcr
        have h1 := hasDerivAt_inCollar_of_isCriticalPoint W h hcr
        set α : ℝ → ℝ := fun s' => f (W.inCollar (halfLineMk s', q.2)) with hα
        have hαc : ∀ s' ∈ Icc s₃ s₂, c₀ * s' ≤ α s' := by
          intro s' hs'
          have h0' : 0 ≤ s' := hs₃pos.le.trans hs'.1
          refine (hc₀μ s' h0' hs'.2).trans (hφμ (halfLineMk s', q.2) ?_)
          rw [halfLineCoord_mk_of_nonneg h0']
          exact hs'.1
        obtain ⟨h2, h3⟩ := deriv_step_interpolation_pos (α := α) (δ := δ) h32 hc₀pos
          (fun s' hs' => hderiv q.2 s' hs') hαc (s := halfLineCoord q.1)
          ⟨h, lt_of_le_of_lt hq' hs₂δ⟩
        have h4 := ((hθs.differentiable (by simp)).differentiableAt.hasDerivAt
          (x := (1 - SmoothReparam.step s₃ s₂ (halfLineCoord q.1)) * (c₀ * halfLineCoord q.1) +
            SmoothReparam.step s₃ s₂ (halfLineCoord q.1) * α (halfLineCoord q.1))).comp
          (halfLineCoord q.1) h2
        have h5 : (fun s' : ℝ => θ (g₀ (W.inCollar (halfLineMk s', q.2)))) =ᶠ[𝓝 (halfLineCoord q.1)]
            θ ∘ fun s' => (1 - SmoothReparam.step s₃ s₂ s') * (c₀ * s') +
              SmoothReparam.step s₃ s₂ s' * α s' := by
          filter_upwards [lt_mem_nhds h] with s' hs'
          change θ (g₀ (W.inCollar (halfLineMk s', q.2))) = θ _
          rw [hF1]
          change θ ((1 - σ (halfLineCoord (halfLineMk s'))) * (c₀ * halfLineCoord (halfLineMk s'))
            + σ (halfLineCoord (halfLineMk s')) * α s') = _
          rw [halfLineCoord_mk_of_nonneg hs'.le]
        have h6 := (h1.congr_of_eventuallyEq h5.symm).unique h4
        have h7 := mul_pos (hθd ((1 - SmoothReparam.step s₃ s₂ (halfLineCoord q.1)) *
            (c₀ * halfLineCoord q.1) +
          SmoothReparam.step s₃ s₂ (halfLineCoord q.1) * α (halfLineCoord q.1))) h3
        rw [← h6] at h7
        exact lt_irrefl _ h7

namespace AdaptedMorseFunction

variable {W}

/-- An adapted Morse function has no critical point on the boundary of the bordism. -/
theorem not_isCriticalPoint_of_mem_boundary (f : AdaptedMorseFunction W) {x : W.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary W.carrier) : ¬ IsCriticalPoint (𝓡∂ 2) f.toFun x := fun hc =>
  Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := W.carrier))
    (f.isInteriorPoint x hc) hx

/-- **Normalising an adapted Morse function along the collars, keeping the germs at the critical
points.**  Let `f` be a Morse function adapted to a two-dimensional bordism and let
`0 < τ₀ ≤ τ₁ < 1`.  Then there is a Morse function `g` with values in `[0, 1]` which is
normalised along the two collars, has the same critical points as `f`, agrees with `f` near
each of them and where `τ₀ ≤ f ≤ τ₁`, and is smaller than `τ₀`, respectively larger than `τ₁`,
where `f` is. -/
theorem exists_isMorseOn_eventuallyEq (f : AdaptedMorseFunction W) {τ₀ τ₁ : ℝ} (h₀ : 0 < τ₀)
    (h₀₁ : τ₀ ≤ τ₁) (h₁ : τ₁ < 1) :
    ∃ g : W.carrier → ℝ, IsMorseOn W g 0 1 ∧
      (∀ x, τ₀ ≤ f.toFun x → f.toFun x ≤ τ₁ → g x = f.toFun x) ∧
      (∀ x, f.toFun x < τ₀ → g x < τ₀) ∧ (∀ x, τ₁ < f.toFun x → τ₁ < g x) ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) g x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧
      ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g =ᶠ[𝓝 x] f.toFun := by
  have hmk0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hinb : ∀ x, x ∈ W.inCollar '' {p | p.1.1 0 = 0} → x ∈ (𝓡∂ 2).boundary W.carrier := by
    intro x hx
    rw [W.boundary_eq]
    exact Or.inl hx
  have houtb : ∀ x, x ∈ W.outCollar '' {p | p.1.1 0 = 0} → x ∈ (𝓡∂ 2).boundary W.carrier := by
    intro x hx
    rw [W.boundary_eq]
    exact Or.inr hx
  have hF0 : ∀ x, f.toFun x = 0 ↔ x ∈ W.inCollar '' {p | p.1.1 0 = 0} := fun x => by
    rw [← f.preimage_zero]
    rfl
  have hF1 : ∀ x, f.toFun x = 1 ↔ x ∈ W.outCollar '' {p | p.1.1 0 = 0} := fun x => by
    rw [← f.preimage_one]
    rfl
  -- the incoming end
  obtain ⟨g₁, U₁, hg₁s, hU₁, ⟨ε₁, hε₁, hin₁⟩, hnn₁, hz₁, hτU₁, hcrU₁, heq₁, hoff₁⟩ :=
    exists_normalised_inCollar W f.contMDiff_toFun (fun x => (f.mem_Icc x).1) hF0
      (fun y => f.not_isCriticalPoint_of_mem_boundary
        (hinb _ ⟨(halfLineMk 0, y), hmk0, rfl⟩)) h₀
  have hg₁le : ∀ x, g₁ x ≤ 1 := by
    intro x
    by_cases hx : x ∈ U₁
    · rw [heq₁ x hx]
      exact (f.mem_Icc x).2
    · exact ((hoff₁ x hx).1.trans_le (h₀₁.trans h₁.le)).le
  have hcong₁ : ∀ x ∈ U₁, ∀ᶠ y in 𝓝 x, g₁ y = f.toFun y + 0 := by
    intro x hx
    filter_upwards [hU₁.mem_nhds hx] with y hy
    rw [heq₁ y hy, add_zero]
  have hcr₁ : ∀ x ∈ U₁, (IsCriticalPoint (𝓡∂ 2) g₁ x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) :=
    fun x hx => isCriticalPoint_congr_add_const (hcong₁ x hx)
  -- the outgoing end, as the incoming end of the reversed bordism
  obtain ⟨g₂, U₂, hg₂s, hU₂, ⟨ε₂, hε₂, hin₂⟩, hnn₂, hz₂, hτU₂, hcrU₂, heq₂, hoff₂⟩ :=
    exists_normalised_inCollar W.reverse (f := fun x : W.carrier => 1 - g₁ x)
      (contMDiff_const.sub hg₁s) (fun x : W.carrier => sub_nonneg.2 (hg₁le x))
      (fun x : W.carrier => by
        change 1 - g₁ x = 0 ↔ x ∈ W.outCollar '' {p | p.1.1 0 = 0}
        rw [← hF1, sub_eq_zero]
        constructor
        · intro hx
          have hxU : x ∈ U₁ := by
            by_contra hxU
            have := (hoff₁ x hxU).1
            linarith
          rw [← heq₁ x hxU, ← hx]
        · intro hx
          have hxU : x ∈ U₁ := hτU₁ x (by rw [hx]; exact h₀₁.trans h₁.le)
          rw [heq₁ x hxU, hx])
      (fun y : N.carrier => by
        change ¬ IsCriticalPoint (𝓡∂ 2) (fun x : W.carrier => 1 - g₁ x)
          (W.outCollar (halfLineMk 0, y))
        rw [isCriticalPoint_const_sub_iff]
        have hmem : W.outCollar (halfLineMk 0, y) ∈ W.outCollar '' {p | p.1.1 0 = 0} :=
          ⟨(halfLineMk 0, y), hmk0, rfl⟩
        have hxU : W.outCollar (halfLineMk 0, y) ∈ U₁ :=
          hτU₁ _ (by rw [(hF1 _).2 hmem]; exact h₀₁.trans h₁.le)
        rw [hcr₁ _ hxU]
        exact f.not_isCriticalPoint_of_mem_boundary (houtb _ hmem))
      (τ := 1 - τ₁) (by linarith)
  -- the conclusions for the reversed bordism, read on `W`
  have hin₂' : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε₂ →
      g₂ (W.outCollar p) = p.1.1 0 := hin₂
  have hz₂' : ∀ x : W.carrier, g₂ x = 0 → x ∈ W.outCollar '' {p | p.1.1 0 = 0} := hz₂
  have hτU₂' : ∀ x : W.carrier, g₁ x ≤ τ₁ → x ∈ U₂ := fun x hx =>
    hτU₂ x (by linarith)
  have hcrU₂' : ∀ x : W.carrier, IsCriticalPoint (𝓡∂ 2) g₁ x → x ∈ U₂ := fun x hx =>
    hcrU₂ x ((isCriticalPoint_const_sub_iff (I := 𝓡∂ 2) (f := g₁) (x := x) 1).2 hx)
  have heq₂' : ∀ x : W.carrier, x ∈ U₂ → g₂ x = 1 - g₁ x := heq₂
  have hoff₂' : ∀ x : W.carrier, x ∉ U₂ →
      g₂ x < 1 - τ₁ ∧ ¬ IsCriticalPoint (𝓡∂ 2) (fun y : W.carrier => g₂ y) x := hoff₂
  have hg₂s' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y : W.carrier => g₂ y) := hg₂s
  have hU₂' : IsOpen (U₂ : Set W.carrier) := hU₂
  have hnn₂' : ∀ x : W.carrier, 0 ≤ g₂ x := hnn₂
  have hK2 : ∀ x : W.carrier, x ∈ U₂ → 1 - g₂ x = g₁ x := fun x hx => by
    rw [heq₂' x hx]
    ring
  have hcong₂ : ∀ x : W.carrier, x ∈ U₂ → ∀ᶠ y in 𝓝 x, 1 - g₂ y = g₁ y + 0 := by
    intro x hx
    filter_upwards [hU₂'.mem_nhds hx] with y hy
    rw [hK2 y hy, add_zero]
  have hcr₂ : ∀ x : W.carrier, x ∈ U₂ →
      (IsCriticalPoint (𝓡∂ 2) (fun y : W.carrier => 1 - g₂ y) x ↔
        IsCriticalPoint (𝓡∂ 2) g₁ x) :=
    fun x hx => isCriticalPoint_congr_add_const (hcong₂ x hx)
  have hcrmem₂ : ∀ x : W.carrier,
      IsCriticalPoint (𝓡∂ 2) (fun y : W.carrier => 1 - g₂ y) x → x ∈ U₂ := by
    intro x hx
    by_contra hxU
    exact (hoff₂' x hxU).2 ((isCriticalPoint_const_sub_iff 1).1 hx)
  have hcrmem₁ : ∀ x : W.carrier, IsCriticalPoint (𝓡∂ 2) g₁ x → x ∈ U₁ := by
    intro x hx
    by_contra hxU
    exact (hoff₁ x hxU).2 hx
  have hcrit : ∀ x : W.carrier, IsCriticalPoint (𝓡∂ 2) (fun y : W.carrier => 1 - g₂ y) x ↔
      IsCriticalPoint (𝓡∂ 2) f.toFun x := by
    intro x
    constructor
    · intro hx
      have hx₁' := (hcr₂ x (hcrmem₂ x hx)).1 hx
      exact (hcr₁ x (hcrmem₁ x hx₁')).1 hx₁'
    · intro hx
      have hx₁' := (hcr₁ x (hcrU₁ x hx)).2 hx
      exact (hcr₂ x (hcrU₂' x hx₁')).2 hx₁'
  refine ⟨fun x => 1 - g₂ x, ⟨contMDiff_const.sub hg₂s', one_pos, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    hcrit, ?_⟩
  · refine ⟨min ε₁ τ₁, lt_min hε₁ (h₀.trans_le h₀₁), fun p hp => ?_⟩
    have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp (min_le_left _ _)
    have hp₂ : p.1.1 0 < τ₁ := lt_of_lt_of_le hp (min_le_right _ _)
    have hxU : W.inCollar p ∈ U₂ := hτU₂' _ (by rw [hin₁ p hp₁]; exact hp₂.le)
    change 1 - g₂ (W.inCollar p) = 0 + p.1.1 0
    rw [hK2 _ hxU, hin₁ p hp₁, zero_add]
  · refine ⟨ε₂, hε₂, fun p hp => ?_⟩
    rw [hin₂' p hp]
  · intro x hx
    constructor
    · change 0 < 1 - g₂ x
      by_cases hxU : x ∈ U₂
      · rw [hK2 x hxU]
        exact lt_of_le_of_ne (hnn₁ x) fun h => hx (hinb x (hz₁ x h.symm))
      · have := (hoff₂' x hxU).1
        linarith
    · change 1 - g₂ x < 1
      have h2 : 0 < g₂ x := lt_of_le_of_ne (hnn₂' x) fun h => hx (houtb x (hz₂' x h.symm))
      linarith
  · intro x hx
    have hx₂ := hcrmem₂ x hx
    have hx₁' := (hcr₂ x hx₂).1 hx
    have hx₁ := hcrmem₁ x hx₁'
    have hxF := (hcr₁ x hx₁).1 hx₁'
    have hint := f.isInteriorPoint x hxF
    have hnd₁ : IsNondegenerateCriticalPointB (𝓡∂ 2) g₁ x :=
      (isNondegenerateCriticalPoint_congr_add_const hint
        ((f.contMDiff_toFun x).of_le (by decide)) (hcong₁ x hx₁)).2
        (f.nondegenerate x hxF)
    exact (isNondegenerateCriticalPoint_congr_add_const hint
      ((hg₁s x).of_le (by decide)) (hcong₂ x hx₂)).2 hnd₁
  · intro x h1 h2
    have hx₁ := hτU₁ x h1
    have hx₂ := hτU₂' x (by rw [heq₁ x hx₁]; exact h2)
    change 1 - g₂ x = f.toFun x
    rw [hK2 x hx₂, heq₁ x hx₁]
  · intro x h1
    have hlt : g₁ x < τ₀ := by
      by_cases hx₁ : x ∈ U₁
      · rw [heq₁ x hx₁]
        exact h1
      · exact (hoff₁ x hx₁).1
    have hx₂ := hτU₂' x (hlt.le.trans h₀₁)
    change 1 - g₂ x < τ₀
    rw [hK2 x hx₂]
    exact hlt
  · intro x h1
    have hx₁ := hτU₁ x (h₀₁.trans h1.le)
    change τ₁ < 1 - g₂ x
    by_cases hx₂ : x ∈ U₂
    · rw [hK2 x hx₂, heq₁ x hx₁]
      exact h1
    · have := (hoff₂' x hx₂).1
      linarith
  · intro x hx
    have hx₁ := hcrU₁ x hx
    have hx₁' := (hcr₁ x hx₁).2 hx
    have hx₂ := hcrU₂' x hx₁'
    filter_upwards [hU₁.mem_nhds hx₁, hU₂'.mem_nhds hx₂] with y hy₁ hy₂
    rw [hK2 y hy₂, heq₁ y hy₁]

/-- **Normalising an adapted Morse function along the collars.**  Let `f` be a Morse function
adapted to a two-dimensional bordism and let `0 < τ₀ ≤ τ₁ < 1`.  Then there is a Morse function
`g` with values in `[0, 1]` which is normalised along the two collars, has the same critical
points as `f` with the same values, agrees with `f` where `τ₀ ≤ f ≤ τ₁`, and is smaller than
`τ₀`, respectively larger than `τ₁`, where `f` is. -/
theorem exists_isMorseOn (f : AdaptedMorseFunction W) {τ₀ τ₁ : ℝ} (h₀ : 0 < τ₀)
    (h₀₁ : τ₀ ≤ τ₁) (h₁ : τ₁ < 1) :
    ∃ g : W.carrier → ℝ, IsMorseOn W g 0 1 ∧
      (∀ x, τ₀ ≤ f.toFun x → f.toFun x ≤ τ₁ → g x = f.toFun x) ∧
      (∀ x, f.toFun x < τ₀ → g x < τ₀) ∧ (∀ x, τ₁ < f.toFun x → τ₁ < g x) ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) g x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧
      ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g x = f.toFun x := by
  obtain ⟨g, hg, hV1, hV2, hV3, hcrit, hev⟩ := f.exists_isMorseOn_eventuallyEq h₀ h₀₁ h₁
  exact ⟨g, hg, hV1, hV2, hV3, hcrit, fun x hx => (hev x hx).self_of_nhds⟩

/-- **Normalising an adapted Morse function, as an adapted Morse function, with the indices.**
Let `f` be a Morse function adapted to a two-dimensional bordism and let `0 < τ₀ ≤ τ₁ < 1`.
Then there is an adapted Morse function `g` which is normalised along the two collars, has the
same critical points as `f` with the same values and the same indices, and has the same sublevel
and superlevel sets as `f` at every level `t` which is `0`, `1` or lies in `[τ₀, τ₁]`. -/
theorem exists_isMorseOn_morseIndex (f : AdaptedMorseFunction W) {τ₀ τ₁ : ℝ} (h₀ : 0 < τ₀)
    (h₀₁ : τ₀ ≤ τ₁) (h₁ : τ₁ < 1) :
    ∃ g : AdaptedMorseFunction W, IsMorseOn W g.toFun 0 1 ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g.toFun x = f.toFun x) ∧
      (∀ t : ℝ, (t = 0 ∨ t = 1 ∨ t ∈ Icc τ₀ τ₁) → ∀ x,
        (g.toFun x ≤ t ↔ f.toFun x ≤ t) ∧ (t ≤ g.toFun x ↔ t ≤ f.toFun x)) ∧
      ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x →
        morseIndexB (𝓡∂ 2) g.toFun x = morseIndexB (𝓡∂ 2) f.toFun x := by
  obtain ⟨g, hg, hV1, hV2, hV3, hcrit, hev⟩ := f.exists_isMorseOn_eventuallyEq h₀ h₀₁ h₁
  have hval : ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g x = f.toFun x :=
    fun x hx => (hev x hx).self_of_nhds
  have hinj : InjOn g (criticalSet W g) := by
    intro x hx y hy hxy
    have hx' := (hcrit x).1 hx
    have hy' := (hcrit y).1 hy
    exact f.injOn hx' hy' (by rw [← hval x hx', ← hval y hy', hxy])
  obtain ⟨g', hg'⟩ := hg.exists_adaptedMorseFunction hinj
  refine ⟨g', by rw [hg']; exact hg, by rw [hg']; exact hcrit, by rw [hg']; exact hval, ?_,
    fun x hx => by rw [hg']; exact morseIndex_congr_of_eventuallyEq (hev x hx)⟩
  intro t ht x
  rcases ht with rfl | rfl | ht
  · have h1 : g'.toFun x = 0 ↔ f.toFun x = 0 := by
      have h2 : g'.toFun ⁻¹' {0} = f.toFun ⁻¹' {0} := by
        rw [g'.preimage_zero, f.preimage_zero]
      exact Set.ext_iff.1 h2 x
    have hg0 := (g'.mem_Icc x).1
    have hf0 := (f.mem_Icc x).1
    exact ⟨⟨fun h => (h1.1 (le_antisymm h hg0)).le, fun h => (h1.2 (le_antisymm h hf0)).le⟩,
      ⟨fun _ => hf0, fun _ => hg0⟩⟩
  · have h1 : g'.toFun x = 1 ↔ f.toFun x = 1 := by
      have h2 : g'.toFun ⁻¹' {1} = f.toFun ⁻¹' {1} := by
        rw [g'.preimage_one, f.preimage_one]
      exact Set.ext_iff.1 h2 x
    have hg1 := (g'.mem_Icc x).2
    have hf1 := (f.mem_Icc x).2
    exact ⟨⟨fun _ => hf1, fun _ => hg1⟩,
      ⟨fun h => (h1.1 (le_antisymm hg1 h)).ge, fun h => (h1.2 (le_antisymm hf1 h)).ge⟩⟩
  · rw [hg']
    rcases lt_or_ge (f.toFun x) τ₀ with hlt | hge
    · have hglt := hV2 x hlt
      exact ⟨⟨fun _ => (hlt.trans_le ht.1).le, fun _ => (hglt.trans_le ht.1).le⟩,
        ⟨fun h => absurd h (not_le.2 (hglt.trans_le ht.1)),
          fun h => absurd h (not_le.2 (hlt.trans_le ht.1))⟩⟩
    · rcases le_or_gt (f.toFun x) τ₁ with hle | hgt
      · rw [hV1 x hge hle]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have hggt := hV3 x hgt
        exact ⟨⟨fun h => absurd h (not_le.2 (ht.2.trans_lt hggt)),
            fun h => absurd h (not_le.2 (ht.2.trans_lt hgt))⟩,
          ⟨fun _ => (ht.2.trans_lt hgt).le, fun _ => (ht.2.trans_lt hggt).le⟩⟩

/-- **Normalising an adapted Morse function, as an adapted Morse function.**  Let `f` be a
Morse function adapted to a two-dimensional bordism and let `0 < τ₀ ≤ τ₁ < 1`.  Then there is an
adapted Morse function `g` which is normalised along the two collars, has the same critical
points as `f` with the same values, and has the same sublevel and superlevel sets as `f` at
every level `t` which is `0`, `1` or lies in `[τ₀, τ₁]`. -/
theorem exists_isMorseOn_le_iff (f : AdaptedMorseFunction W) {τ₀ τ₁ : ℝ} (h₀ : 0 < τ₀)
    (h₀₁ : τ₀ ≤ τ₁) (h₁ : τ₁ < 1) :
    ∃ g : AdaptedMorseFunction W, IsMorseOn W g.toFun 0 1 ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g.toFun x = f.toFun x) ∧
      ∀ t : ℝ, (t = 0 ∨ t = 1 ∨ t ∈ Icc τ₀ τ₁) → ∀ x,
        (g.toFun x ≤ t ↔ f.toFun x ≤ t) ∧ (t ≤ g.toFun x ↔ t ≤ f.toFun x) := by
  obtain ⟨g, hg, hcrit, hval, hle, -⟩ := f.exists_isMorseOn_morseIndex h₀ h₀₁ h₁
  exact ⟨g, hg, hcrit, hval, hle⟩

namespace Slicing

variable {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- **Normalising the function of a slicing, with the indices.**  For a slicing of an adapted
Morse function `f` there is an adapted Morse function `g` which is normalised along the two
collars, has the same critical points as `f` with the same values and the same indices, and has
the same sublevel and superlevel sets as `f` at every level of the slicing. -/
theorem exists_isMorseOn_morseIndex :
    ∃ g : AdaptedMorseFunction W, IsMorseOn W g.toFun 0 1 ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g.toFun x = f.toFun x) ∧
      (∀ i x, (g.toFun x ≤ s.level i ↔ f.toFun x ≤ s.level i) ∧
        (s.level i ≤ g.toFun x ↔ s.level i ≤ f.toFun x)) ∧
      ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x →
        morseIndexB (𝓡∂ 2) g.toFun x = morseIndexB (𝓡∂ 2) f.toFun x := by
  have hn0 : s.slabs ≠ 0 := by
    intro h0
    have h2 := s.level_last
    have h3 : Fin.last s.slabs = 0 := Fin.ext (by simp [h0])
    rw [h3, s.level_zero] at h2
    exact zero_ne_one h2
  obtain ⟨τ₀, τ₁, h₀, h₀₁, h₁, hlev⟩ : ∃ τ₀ τ₁ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ₁ ∧ τ₁ < 1 ∧
      ∀ i, s.level i = 0 ∨ s.level i = 1 ∨ s.level i ∈ Icc τ₀ τ₁ := by
    by_cases hn : s.slabs = 1
    · refine ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, fun i => ?_⟩
      rcases Nat.eq_zero_or_pos i.val with h | h
      · left
        rw [show i = 0 from Fin.ext h]
        exact s.level_zero
      · right
        left
        have hi := i.isLt
        rw [show i = Fin.last s.slabs from Fin.ext (by rw [Fin.val_last]; omega)]
        exact s.level_last
    · have h2 : 2 ≤ s.slabs := by omega
      refine ⟨s.level ⟨1, by omega⟩, s.level ⟨s.slabs - 1, by omega⟩, ?_, ?_, ?_, fun i => ?_⟩
      · rw [← s.level_zero]
        exact s.strictMono_level (Fin.lt_def.2 (by simp))
      · exact s.strictMono_level.monotone (Fin.le_def.2 (by simp; omega))
      · rw [← s.level_last]
        exact s.strictMono_level (Fin.lt_def.2 (by simp; omega))
      · rcases Nat.eq_zero_or_pos i.val with h | h
        · left
          rw [show i = 0 from Fin.ext h]
          exact s.level_zero
        · by_cases hl : i.val = s.slabs
          · right
            left
            rw [show i = Fin.last s.slabs from Fin.ext hl]
            exact s.level_last
          · right
            right
            have hi := i.isLt
            exact ⟨s.strictMono_level.monotone (Fin.le_def.2 (by simp; omega)),
              s.strictMono_level.monotone (Fin.le_def.2 (by simp; omega))⟩
  obtain ⟨g, hg, hcrit, hval, hP, hind⟩ := f.exists_isMorseOn_morseIndex h₀ h₀₁ h₁
  exact ⟨g, hg, hcrit, hval, fun i x => hP _ (hlev i) x, hind⟩

/-- **Normalising the function of a slicing.**  For a slicing of an adapted Morse function `f`
there is an adapted Morse function `g` which is normalised along the two collars, has the same
critical points as `f` with the same values, and has the same sublevel and superlevel sets as
`f` at every level of the slicing. -/
theorem exists_isMorseOn_le_iff :
    ∃ g : AdaptedMorseFunction W, IsMorseOn W g.toFun 0 1 ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧
      (∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g.toFun x = f.toFun x) ∧
      ∀ i x, (g.toFun x ≤ s.level i ↔ f.toFun x ≤ s.level i) ∧
        (s.level i ≤ g.toFun x ↔ s.level i ≤ f.toFun x) := by
  obtain ⟨g, hg, hcrit, hval, hle, -⟩ := s.exists_isMorseOn_morseIndex
  exact ⟨g, hg, hcrit, hval, hle⟩

/-- The slicing of `g` with the levels and the circles of the slicing `s` of `f`, for an
adapted Morse function `g` which has the same critical points as `f` with the same values, and
the same sublevel and superlevel sets as `f` at the levels of `s`. -/
def transfer (g : AdaptedMorseFunction W)
    (hcrit : ∀ x, IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x)
    (hval : ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g.toFun x = f.toFun x)
    (hle : ∀ i x, (g.toFun x ≤ s.level i ↔ f.toFun x ≤ s.level i) ∧
      (s.level i ≤ g.toFun x ↔ s.level i ≤ f.toFun x)) : g.Slicing oin oout where
  slabs := s.slabs
  level := s.level
  strictMono_level := s.strictMono_level
  level_zero := s.level_zero
  level_last := s.level_last
  regular := fun x hx i => by
    rw [hval x ((hcrit x).1 hx)]
    exact s.regular x ((hcrit x).1 hx) i
  existsUnique_critical := fun i => by
    rcases s.existsUnique_critical i with h | h
    · left
      obtain ⟨x, ⟨hx, hxi⟩, huniq⟩ := h
      refine ⟨x, ⟨(hcrit x).2 hx, ?_⟩, fun y hy => huniq y ⟨(hcrit y).1 hy.1, ?_⟩⟩
      · rw [hval x hx]
        exact hxi
      · rw [← hval y ((hcrit y).1 hy.1)]
        exact hy.2
    · right
      exact ⟨h.1, fun x hx => h.2 x ((hcrit x).1 hx)⟩
  count := s.count
  circle := s.circle
  injective_circle := s.injective_circle
  range_circle := fun i => by
    have hpre : ∀ x, g.toFun x = s.level i ↔ f.toFun x = s.level i := fun x =>
      ⟨fun h => le_antisymm ((hle i x).1.1 h.le) ((hle i x).2.1 h.ge),
        fun h => le_antisymm ((hle i x).1.2 h.le) ((hle i x).2.2 h.ge)⟩
    have hset : g.toFun ⁻¹' {s.level i} = f.toFun ⁻¹' {s.level i} := Set.ext hpre
    rw [s.range_circle i, hset]
    ext S
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hpre x).2 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hpre x).1 hx, rfl⟩
  count_zero := s.count_zero
  count_last := s.count_last
  circle_zero := s.circle_zero
  circle_last := s.circle_last

variable (g : AdaptedMorseFunction W)
  (hcrit : ∀ x, IsCriticalPoint (𝓡∂ 2) g.toFun x ↔ IsCriticalPoint (𝓡∂ 2) f.toFun x)
  (hval : ∀ x, IsCriticalPoint (𝓡∂ 2) f.toFun x → g.toFun x = f.toFun x)
  (hle : ∀ i x, (g.toFun x ≤ s.level i ↔ f.toFun x ≤ s.level i) ∧
    (s.level i ≤ g.toFun x ↔ s.level i ≤ f.toFun x))

/-- The transferred slicing has the same number of slabs. -/
theorem transfer_slabs : (s.transfer g hcrit hval hle).slabs = s.slabs := rfl

/-- The transferred slicing has the same levels. -/
theorem transfer_level : (s.transfer g hcrit hval hle).level = s.level := rfl

/-- The transferred slicing has the same numbers of circles. -/
theorem transfer_count : (s.transfer g hcrit hval hle).count = s.count := rfl

/-- The transferred slicing has the same circles. -/
theorem transfer_circle : (s.transfer g hcrit hval hle).circle = s.circle := rfl

/-- The transferred slicing has the same slabs. -/
theorem transfer_slab (i : Fin s.slabs) : (s.transfer g hcrit hval hle).slab i = s.slab i := by
  ext x
  exact and_congr (hle i.castSucc x).2 (hle i.succ x).1

/-- The circles of the lower level of a slab lie in the same components of the slab for the
transferred slicing. -/
theorem transfer_incoming (i : Fin s.slabs) :
    (s.transfer g hcrit hval hle).incoming i = s.incoming i := by
  funext a
  change morseOperator.componentsMeeting ((s.transfer g hcrit hval hle).slab i)
    (s.circle i.castSucc a) = morseOperator.componentsMeeting (s.slab i) (s.circle i.castSucc a)
  rw [transfer_slab]

/-- The circles of the upper level of a slab lie in the same components of the slab for the
transferred slicing. -/
theorem transfer_outgoing (i : Fin s.slabs) :
    (s.transfer g hcrit hval hle).outgoing i = s.outgoing i := by
  funext b
  change morseOperator.componentsMeeting ((s.transfer g hcrit hval hle).slab i)
    (s.circle i.succ b) = morseOperator.componentsMeeting (s.slab i) (s.circle i.succ b)
  rw [transfer_slab]

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]

/-- The transferred slicing has the same operators of the first slabs. -/
theorem transfer_partialOperator (j : Fin (s.slabs + 1)) :
    (s.transfer g hcrit hval hle).partialOperator k C j = s.partialOperator k C j := by
  have key : ∀ (inc inc' : ∀ i : Fin s.slabs, Fin (s.count i.castSucc) → Set W.carrier)
      (out out' : ∀ i : Fin s.slabs, Fin (s.count i.succ) → Set W.carrier), inc = inc' →
      out = out' →
      Fin.induction (motive := fun j => ⨂[k]^(s.count 0) C →ₗ[k] ⨂[k]^(s.count j) C)
        LinearMap.id (fun i V => (morseOperator.cospan k C (inc i) (out i)).comp V) j =
      Fin.induction (motive := fun j => ⨂[k]^(s.count 0) C →ₗ[k] ⨂[k]^(s.count j) C)
        LinearMap.id (fun i V => (morseOperator.cospan k C (inc' i) (out' i)).comp V) j := by
    rintro inc _ out _ rfl rfl
    rfl
  exact key (s.transfer g hcrit hval hle).incoming s.incoming
    (s.transfer g hcrit hval hle).outgoing s.outgoing
    (funext (transfer_incoming s g hcrit hval hle))
    (funext (transfer_outgoing s g hcrit hval hle))

variable [FrobeniusAlgebra k C]

/-- The transferred slicing has the same operator. -/
theorem morseOperator_transfer :
    morseOperator (s.transfer g hcrit hval hle) k C = morseOperator s k C := by
  exact congrArg (fun V : ⨂[k]^(s.count 0) C →ₗ[k] ⨂[k]^(s.count (Fin.last s.slabs)) C =>
    (reindex k (fun _ => C) (finCongr s.count_last)).toLinearMap ∘ₗ V ∘ₗ
      (reindex k (fun _ => C) (finCongr s.count_zero)).symm.toLinearMap)
    (transfer_partialOperator s g hcrit hval hle k C (Fin.last s.slabs))

/-- **The operator of a Morse decomposition can be computed with a normalised Morse function.**
For every slicing `s` of an adapted Morse function there are an adapted Morse function `g`
which is normalised along the two collars, and a slicing of `g` with the same number of slabs
and the same operator as `s`. -/
theorem exists_isMorseOn :
    ∃ (g : AdaptedMorseFunction W) (s' : g.Slicing oin oout), IsMorseOn W g.toFun 0 1 ∧
      s'.slabs = s.slabs ∧ morseOperator s' k C = morseOperator s k C := by
  obtain ⟨g, hg, hcrit, hval, hle⟩ := s.exists_isMorseOn_le_iff
  exact ⟨g, s.transfer g hcrit hval hle, hg, rfl, s.morseOperator_transfer g hcrit hval hle k C⟩

end Slicing

end AdaptedMorseFunction

end BordismB
