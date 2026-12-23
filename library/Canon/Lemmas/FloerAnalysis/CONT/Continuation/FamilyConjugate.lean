/-
Conjugates of a field of almost complex structures by `1 + Σ β_i Y_i`.
-/
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Conjugated fields of structures

For finitely many fields `Y i` of endomorphisms of the tangent spaces and a vector `β` the
conjugate `(1 + Σ β_i Y_i) J (1 + Σ β_i Y_i)⁻¹` of a field `J`.  Written out, it can be moved at
every value of `β`, which a generic family needs, and not only at `β = 0`.

## Main definitions and results

* `FloerAnalysis.Continuation.perturbed Y β J`: the conjugate.
* `FloerAnalysis.Continuation.coefficients_perturbed`: its coefficients.
* `FloerAnalysis.Continuation.contDiffOn_coefficients_perturbed`: they are smooth in `β` and in
  a parameter of `J`.
* `FloerAnalysis.Continuation.hasDerivAt_coefficients_perturbed`: their derivative in `β`.
-/

open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {ι : Type*} [Fintype ι]

/-- The automorphisms `1 + Σ β_i Y_i` of the tangent spaces, the fields being read at the
parameter `0`. -/
def conjugator (Y : ι → EndomorphismPath 𝓘(ℝ, E) X) (β : ι → ℝ) (x : X) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  ContinuousLinearMap.id ℝ _ + ∑ i, β i • Y i 0 x

/-- The conjugate of the field `J` by `1 + Σ β_i Y_i`. -/
def perturbed (Y : ι → EndomorphismPath 𝓘(ℝ, E) X) (β : ι → ℝ)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x : X) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (conjugator Y β x).comp ((J x).comp (conjugator Y β x).inverse)

variable {Y : ι → EndomorphismPath 𝓘(ℝ, E) X} {β : ι → ℝ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- Where `β` or all the fields vanish the conjugate is `J`. -/
theorem perturbed_eq_self {x : X} (h : ∀ i, β i = 0 ∨ Y i 0 x = 0) : perturbed Y β J x = J x := by
  have h0 : ∀ i, β i • Y i 0 x = 0 := fun i => by
    rcases h i with h | h <;> simp [h]
  simp [perturbed, conjugator, h0]

/-- The conjugate squares to `-1` with `J`. -/
theorem perturbed_sq {x : X} (h : (conjugator Y β x).IsInvertible)
    (hJ : ∀ v, J x (J x v) = -v) (v : TangentSpace 𝓘(ℝ, E) x) :
    perturbed Y β J x (perturbed Y β J x v) = -v := by
  show conjugator Y β x (J x ((conjugator Y β x).inverse (conjugator Y β x
    (J x ((conjugator Y β x).inverse v))))) = -v
  rw [h.inverse_apply_self, hJ, map_neg, h.self_apply_inverse]

variable [IsManifold 𝓘(ℝ, E) ∞ X] {x₀ : X} {y : E}

/-- The coefficients of the automorphism. -/
theorem coefficients_conjugator (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (s : ℝ) :
    coefficients (fun _ => conjugator Y β) x₀ (s, y) =
      ContinuousLinearMap.id ℝ E + ∑ i, β i • coefficients (Y i) x₀ (0, y) :=
  coefficients_id_add_sum Y β x₀ (p := (0, y)) hy

/-- The coefficients of an invertible automorphism are invertible. -/
theorem isInvertible_coefficients_conjugator (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (s : ℝ)
    (h : (conjugator Y β ((extChartAt 𝓘(ℝ, E) x₀).symm y)).IsInvertible) :
    (coefficients (fun _ => conjugator Y β) x₀ (s, y)).IsInvertible := by
  have hxs : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
    have := (extChartAt 𝓘(ℝ, E) x₀).map_target hy
    rwa [extChartAt_source] at this
  have h1 := mfderiv_extChartAt_comp_symm hxs
  have h2 := mfderiv_extChartAt_symm_comp hxs
  rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h1 h2
  exact (ContinuousLinearMap.IsInvertible.of_inverse h1 h2).comp
    (h.comp (ContinuousLinearMap.IsInvertible.of_inverse h2 h1))

/-- The coefficients of the conjugate. -/
theorem coefficients_perturbed (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (s : ℝ)
    (h : (conjugator Y β ((extChartAt 𝓘(ℝ, E) x₀).symm y)).IsInvertible) :
    coefficients (fun _ => perturbed Y β J) x₀ (s, y) =
      (coefficients (fun _ => conjugator Y β) x₀ (s, y)).comp
        ((coefficients (fun _ => J) x₀ (s, y)).comp
          (coefficients (fun _ => conjugator Y β) x₀ (s, y)).inverse) := by
  unfold perturbed
  rw [coefficients_comp (fun _ => conjugator Y β)
      (fun _ x => (J x).comp (conjugator Y β x).inverse) x₀ (p := (s, y)) hy,
    coefficients_comp (fun _ => J) (fun _ x => (conjugator Y β x).inverse) x₀ (p := (s, y)) hy,
    coefficients_inverse (A := fun _ => conjugator Y β) (p := (s, y)) hy h]

/-- The coefficients of the conjugates are smooth in `β`, a parameter of `J` and the point
together, where the automorphisms are invertible. -/
theorem contDiffOn_coefficients_perturbed [FiniteDimensional ℝ E] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hY : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hJ : ContDiffOn ℝ ∞ (fun q : P × E => coefficients (fun _ => J q.1) x₀ (0, q.2))
      (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    {U : Set (ι → ℝ)} (hU : ∀ β ∈ U, ∀ x, (conjugator Y β x).IsInvertible) :
    ContDiffOn ℝ ∞
      (fun b : (ι → ℝ) × (P × E) => coefficients (fun _ => perturbed Y b.1 (J b.2.1)) x₀ (0, b.2.2))
      (U ×ˢ (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set W := U ×ˢ (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) with hW
  have hM : ContDiffOn ℝ ∞
      (fun b : (ι → ℝ) × (P × E) => coefficients (fun _ => conjugator Y b.1) x₀ (0, b.2.2)) W := by
    refine (contDiffOn_const.add (ContDiffOn.sum (s := Finset.univ) fun i _ => ?_)).congr
      fun b hb => coefficients_conjugator hb.2.2 0
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffOn.smul ((hY i x₀).comp
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun b hb => ⟨left_mem_Icc.2 zero_le_one, hb.2.2⟩)
  have hMi : ContDiffOn ℝ ∞ (fun b : (ι → ℝ) × (P × E) =>
      (coefficients (fun _ => conjugator Y b.1) x₀ (0, b.2.2)).inverse) W := fun b hb => by
    obtain ⟨e, he⟩ := isInvertible_coefficients_conjugator hb.2.2 0 (hU b.1 hb.1 _)
    have hd : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
        (coefficients (fun _ => conjugator Y b.1) x₀ (0, b.2.2)) := he ▸ contDiffAt_map_inverse e
    exact hd.comp_contDiffWithinAt b (hM b hb)
  exact (hM.clm_comp ((hJ.comp contDiff_snd.contDiffOn fun b hb => hb.2).clm_comp hMi)).congr
    fun b hb => coefficients_perturbed hb.2.2 0 (hU b.1 hb.1 _)

/-- Along a curve `β` the coefficients of the conjugate change by the commutator with
`(Σ β'_i Y_i) (1 + Σ β_i Y_i)⁻¹`. -/
theorem hasDerivAt_coefficients_perturbed [FiniteDimensional ℝ E] {β : ℝ → ι → ℝ} {β' : ι → ℝ}
    (hβ : HasDerivAt β β' 0) (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hinv : ∀ᶠ r in 𝓝 (0 : ℝ),
      (conjugator Y (β r) ((extChartAt 𝓘(ℝ, E) x₀).symm y)).IsInvertible) :
    HasDerivAt (fun r => coefficients (fun _ => perturbed Y (β r) J) x₀ (0, y))
      (((∑ i, β' i • coefficients (Y i) x₀ (0, y)).comp
          (coefficients (fun _ => conjugator Y (β 0)) x₀ (0, y)).inverse).comp
          (coefficients (fun _ => perturbed Y (β 0) J) x₀ (0, y)) -
        (coefficients (fun _ => perturbed Y (β 0) J) x₀ (0, y)).comp
          ((∑ i, β' i • coefficients (Y i) x₀ (0, y)).comp
            (coefficients (fun _ => conjugator Y (β 0)) x₀ (0, y)).inverse)) 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := coefficients (fun _ => J) x₀ (0, y) with hc
  set M : ℝ → E →L[ℝ] E := fun r => coefficients (fun _ => conjugator Y (β r)) x₀ (0, y) with hM
  set L : E →L[ℝ] E := ∑ i, β' i • coefficients (Y i) x₀ (0, y) with hL
  have hM' : HasDerivAt M L 0 := by
    have h : M = fun r => ContinuousLinearMap.id ℝ E + ∑ i, β r i • coefficients (Y i) x₀ (0, y) :=
      funext fun r => coefficients_conjugator hy 0
    rw [h]
    exact (HasDerivAt.fun_sum fun i _ =>
      ((hasDerivAt_pi.1 hβ) i).smul_const (coefficients (Y i) x₀ (0, y))).const_add _
  obtain ⟨e, he⟩ := isInvertible_coefficients_conjugator hy 0 hinv.self_of_nhds
  have hinvM : (M 0).inverse = (e.symm : E →L[ℝ] E) := by
    rw [show M 0 = e from he.symm, ContinuousLinearMap.inverse_equiv]
  set u : (E →L[ℝ] E)ˣ := ContinuousLinearEquiv.toUnit e with hu
  have hMi : HasDerivAt (fun r => (M r).inverse)
      (-((e.symm : E →L[ℝ] E).comp (L.comp (e.symm : E →L[ℝ] E)))) 0 := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq 0 hM'
      (show (u : E →L[ℝ] E) = M 0 from he)
    simp only [Function.comp_def, ContinuousLinearMap.ringInverse_eq_inverse] at h
    refine h.congr_deriv ?_
    ext v
    simp [hu]
    rfl
  have h := hM'.clm_comp ((hasDerivAt_const (0 : ℝ) c).clm_comp hMi)
  refine (h.congr_of_eventuallyEq
    (hinv.mono fun r hr => coefficients_perturbed hy 0 hr)).congr_deriv ?_
  rw [coefficients_perturbed hy 0 hinv.self_of_nhds]
  simp only [← hc, show coefficients (fun _ => conjugator Y (β 0)) x₀ (0, y) = M 0 from rfl,
    hinvM]
  rw [show M 0 = (e : E →L[ℝ] E) from he.symm]
  ext v
  simp [sub_eq_add_neg]

end FloerAnalysis.Continuation
