/-
Cauchy-Riemann operators on a compact surface with boundary as realised Fredholm operators.
-/
import Canon.Lemmas.BareCurves.Linear.Fredholm
import Canon.Lemmas.BareCurves.Linear.Regularity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Cauchy-Riemann operators are realised by Fredholm operators

The operators `w ↦ dw + i dw ∘ i + A w` on the smooth functions on a compact Riemann surface that
are real on the boundary are realised by Fredholm operators of two Banach spaces.

## Main definitions

* `BareCurves.realisation`: the Banach spaces of functions and of forms.

## Main results

* `BareCurves.realises_operator`: the operators of Banach spaces realise the operators on functions.
* `BareCurves.exists_dbarRealisation`: the operators are realised by Fredholm operators.
-/

open FloerAnalysis.Orientation Set SkeinCount Topology
open ContinuousLinearMap (IsFredholm)
open scoped Manifold

noncomputable section

namespace BareCurves

variable (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] (n : ℕ)

/-- The Banach spaces of functions and of forms, in which the smooth ones lie. -/
def realisation : Realisation (realFunctions S n) (antilinearForms S n) (pointForms S (Fin n → ℂ))
    (MapSpace S n) (FormSpace S n) where
  emb := ofMap S n
  tgt := ofForm S n
  emb_injective w u h := Subtype.ext (funext fun p => congrArg (fun v => inclusion S n v p) h)
  tgt_injective := ofForm_injective
  denseRange_tgt := denseRange_ofForm S n
  exists_form := by
    rintro _ ⟨p, a, rfl⟩
    exact ⟨a.comp ((ContinuousMap.evalCLM ℝ p).comp (inclusion S n)), fun _ => rfl⟩
  forms_separate u hu := Subtype.ext (funext fun p =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun a => hu _ ⟨p, a, rfl⟩)

variable {S n} in
/-- The operators of Banach spaces realise the operators on smooth functions. -/
theorem realises_operator (A : potentials S n) :
    (realisation S n).Realises (fun w p => dbar w p + A.1 p (w p)) (operator A) where
  isLinearMap := ((antilinearForms S n).subtype ∘ₗ (dbarForm + termForm A)).isLinear
  mapsTo w := (dbarForm w + termForm A w).2
  comm w := operator_ofMap A w
  regular _ _ h := mem_range_ofMap h

/-- **Cauchy-Riemann operators are realised by Fredholm operators.** The operators with smooth terms
of order zero on the functions on a compact Riemann surface that are real on the boundary are
realised by Fredholm operators between two Banach spaces, which depend continuously on the term of
order zero.  Every form is near its products with functions that vanish near the boundary. -/
theorem exists_dbarRealisation :
    ∃ (W E : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (R : Realisation (realFunctions S n) (antilinearForms S n) (pointForms S (Fin n → ℂ)) W E)
      (L : potentials S n → W →L[ℝ] E),
      (∀ A, R.Realises (fun w p => dbar w p + A.1 p (w p)) (L A) ∧ IsFredholm (L A)) ∧
        (∀ {Θ : Type} [TopologicalSpace Θ] (A : Θ → potentials S n),
          (∀ z, Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (A q.1).1 q.2.1 z q.2.2) →
            Continuous fun τ => L (A τ)) ∧
        ∀ f : antilinearForms S n, ∀ ε > 0, ∃ (χ : S → ℝ) (g : antilinearForms S n),
          (∀ p, g.1 p = χ p • f.1 p) ∧ (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), g.1 p = 0) ∧
            ‖R.tgt g - R.tgt f‖ < ε :=
  ⟨MapSpace S n, FormSpace S n, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, realisation S n, operator,
    fun A => ⟨realises_operator A, isFredholm_operator A⟩, fun _ hA => continuous_operator hA,
    fun f _ hε => exists_form_cutoff f hε⟩

end BareCurves

end
