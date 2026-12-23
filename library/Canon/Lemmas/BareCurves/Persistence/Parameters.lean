/-
Finitely many parameters that make the linearised equation of a curve onto.
-/
import Canon.Lemmas.BareCurves.Persistence.SurfaceForms
import Canon.Lemmas.BareCurves.Persistence.TangentPart
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Supplement

/-!
# Parameters for the linearised equation

## Main results

* `BareCurves.IsSummand.exists_linearTerm`: the linearised equation of a curve is an equation for
  functions.
* `BareCurves.IsSummand.exists_parameters`: finitely many changes of the complex structure of the
  surface, in a given open set, make it onto.
-/

open SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}

omit [CompactSpace S] in
/-- **The linearised equation** of a curve is an equation for functions. -/
theorem IsSummand.exists_linearTerm (h : IsSummand J i u (fun _ => .id ℝ E) a b)
    (hu : IsBorderedCurve J i u) : ∃ A ∈ potentials S n,
      (∀ p c v, A p c v = a p (linearisedEquation J u (fun q => b q c) p v)) ∧
      ∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → ∀ p v,
        b p (dbar z p v + A p (z p) v) = linearisedEquation J u (fun q => b q (z q)) p v := by
  have hD (c : Fin n → ℂ) : IsSmoothAlong u fun p => b p c := h.isSmoothAlong _ contMDiff_const
  let L (p : S) := (isLinearMap_linearisedEquation (J := J) hD p).mk'
  refine ⟨fun p => ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E (Fin n → ℂ)
    (a p)).comp (L p).toContinuousLinearMap),
    fun c => (h.toForm hu ⟨_, linearisedEquation_mem hu (hD c)⟩).2, fun p c v => rfl,
    fun z hz p v => ?_⟩
  have hd : dbar z p v = mvfderiv (𝓡∂ 2) z p v + Complex.I • mvfderiv (𝓡∂ 2) z p (turn v) := rfl
  rw [hd, linearisedEquation_clm_apply hD (hz.mdifferentiable (by simp) p), map_add, map_add,
    (h.proj_apply p _).2]
  exact congrArg _ (h.apply_apply p _).1

/-- **Finitely many parameters** make the linearised equation onto: small changes of the complex
structure of the surface, in a given open set only, and terms in the complement of the summand. -/
theorem IsSummand.exists_parameters {I : S → E →L[ℝ] E} (h : IsSummand J i u (fun _ => .id ℝ E) a b)
    (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    (hn : ∀ f ∈ normalForms J u I, ∃ w ∈ normalSections u i I, normalOperator J u I 0 w = f)
    {O : Set S} (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ (m : ℕ) (μ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (τ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)),
      (∀ k, ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
        (⟨v.1, μ k v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S)) ∧
        (∀ p v, μ k p (turn v) = -turn (μ k p v)) ∧ (∀ p ∉ O, μ k p = 0) ∧
        τ k ∈ antilinearForms S n) ∧
      let D (y : Fin m → ℝ) (z : S → Fin n → ℂ) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
          Fin n → ℂ := dbar z p v + a p (linearisedEquation J u (fun q => b q (z p)) p v) +
        ∑ k, y k • (a p (structureAt J (u p) (curveDeriv u p (μ k p v))) +
          (2 : ℝ) • (τ k p v - a p (b p (τ k p v))))
      (∀ f ∈ antilinearForms S n, ∃ y, ∃ z ∈ realFunctions S n, ∀ p v, D y z p v = f p v) ∧
      ∃ (d : ℕ) (y₀ : Fin d → Fin m → ℝ) (z₀ : Fin d → S → Fin n → ℂ),
        (∀ k, z₀ k ∈ realFunctions S n) ∧ ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n,
          (∀ p v, D y z p v = 0) ↔
            ∃! c : Fin d → ℝ, y = ∑ k, c k • y₀ k ∧ z = ∑ k, c k • z₀ k := by
  obtain ⟨A, hA, hAa, hAb⟩ := h.exists_linearTerm hu
  let Z : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) := {ζ |
    ∃ (μ : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (τ : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)),
      (ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
        (⟨v.1, μ v.1 v.2⟩ : TangentBundle (𝓡∂ 2) S)) ∧
        (∀ p v, μ p (turn v) = -turn (μ p v)) ∧ (∀ p ∉ O, μ p = 0) ∧ τ ∈ antilinearForms S n) ∧
      ζ ∈ antilinearForms S n ∧ ∀ p v, ζ p v = a p (structureAt J (u p) (curveDeriv u p (μ p v))) +
        (2 : ℝ) • (τ p v - a p (b p (τ p v)))}
  have hR := realises_operator (⟨A, hA⟩ : potentials S n)
  have hL := isFredholm_operator (⟨A, hA⟩ : potentials S n)
  obtain ⟨m, ζ, hζ, hs⟩ := (realisation S n).exists_supplement hR hL (Z := Z) fun f ε hε => by
    obtain ⟨-, g, -, hg0, hgf⟩ := exists_form_cutoff f hε
    obtain ⟨w, hw, h', hh', hO', hr, hwh⟩ := exists_linearisedEquation_add_eq hu hI hn hO hne
      (h.toBundleForm hu g).2 (hg0.mono fun p hp => (congrArg (b p).comp hp).trans
        (ContinuousLinearMap.comp_zero _))
    obtain ⟨μ, hμ, hμ', hμ0, hμh⟩ := exists_eq_structureAt_curveDeriv hu hh' hr
    have hz := (h.toFunction hu ⟨w, hw⟩).2
    have hζ := (antilinearForms S n).sub_mem g.2 (hR.mapsTo ⟨_, hz⟩)
    refine ⟨g, hgf, _, hz, _, ⟨μ, _, ⟨hμ, hμ', fun p hp => hμ0 p ?_,
      (antilinearForms S n).smul_mem (1 / 2) hζ⟩, hζ, fun p v => ?_⟩, add_sub_cancel _ _⟩
    · exact image_eq_zero_of_notMem_tsupport fun h => hp (hO' h)
    · have h1 : (fun q => b q (a q (w q))) = w := funext fun q => (h.apply_apply q (w q)).1
      have h2 := hAb _ hz.1 p v
      have h3 : linearisedEquation J u w p v + h' p v = b p (g.1 p v) :=
        congrArg (fun f => f v) (hwh p)
      set ζ : Fin n → ℂ := g.1 p v - (dbar (fun q => a q (w q)) p v + A p (a p (w p)) v)
      have h4 : b p ζ = h' p v := by
        rw [map_sub, ← h3, sub_eq_iff_eq_add']
        exact congrArg (· + h' p v)
          ((congrArg (linearisedEquation J u · p v) h1).symm.trans h2.symm)
      change ζ = a p (structureAt J (u p) (curveDeriv u p (μ p v))) +
        (2 : ℝ) • ((1 / 2 : ℝ) • ζ - a p (b p ((1 / 2 : ℝ) • ζ)))
      rw [hμh, ← h4, map_smul, map_smul]
      module
  choose μ τ hμ hζ' hζμ using hζ
  obtain ⟨d, y₀, z₀, hz₀, hk⟩ := (realisation S n).exists_kernelBasis hR hL hζ'
  have key (y : Fin m → ℝ) (z : S → Fin n → ℂ) (p v) :
      ((fun p => dbar z p + A p (z p)) + ∑ k, y k • ζ k) p v =
        dbar z p v + a p (linearisedEquation J u (fun q => b q (z p)) p v) +
          ∑ k, y k • (a p (structureAt J (u p) (curveDeriv u p (μ k p v))) +
            (2 : ℝ) • (τ k p v - a p (b p (τ k p v)))) := by
    simp [hAa, hζμ]
  refine ⟨m, μ, τ, hμ, fun f hf => ?_, d, y₀, z₀, hz₀, fun y z hz => ?_⟩
  · obtain ⟨y, z, hz, hf⟩ := hs f hf
    exact ⟨y, z, hz, fun p v => (key y z p v).symm.trans (congrArg (fun f => f p v) hf)⟩
  · rw [← hk y z hz]
    refine ⟨fun h => funext fun p => ContinuousLinearMap.ext fun v => (key y z p v).trans (h p v),
      fun h p v => (key y z p v).symm.trans (congrArg (fun f => f p v) h)⟩

end BareCurves
