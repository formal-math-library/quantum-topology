import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Direction

/-!
# Sprays

A spray on a manifold `W` is a smooth map `F` from the product of `W` with a vector space to `W`
with `F (x, 0) = x`.

## Main result

* `AdditionalLemmas.NormalDiscs.IsSpray.velocity_comp`: the velocities of two sprays applied one after
  the other add up.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

variable {W P P₁ P₂ : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup P₁] [InnerProductSpace ℝ P₁]
  [NormedAddCommGroup P₂] [InnerProductSpace ℝ P₂]

/-- The velocity of the parameter zero is zero. -/
theorem velocity_zero (F : W × P → W) (x : W) : velocity F x 0 = 0 :=
  map_zero (mfderiv 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0)

/-- A smooth family of self-maps of `W`, with parameters in a vector space, that is the identity for
the parameter zero. -/
structure IsSpray (F : W × P → W) : Prop where
  contMDiff : ContMDiff ((𝓡∂ (3 + 1)).prod 𝓘(ℝ, P)) (𝓡∂ (3 + 1)) ∞ F
  apply_zero : ∀ x, F (x, 0) = x

/-- A spray is differentiable in its parameter. -/
theorem IsSpray.mdifferentiableAt {F : W × P → W} (hF : IsSpray F) (x : W) :
    MDifferentiableAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0 :=
  (hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)

/-- The composite of two sprays. -/
theorem IsSpray.comp {F₁ : W × P₁ → W} {F₂ : W × P₂ → W} (h₁ : IsSpray F₁) (h₂ : IsSpray F₂)
    (A₁ : P →L[ℝ] P₁) (A₂ : P →L[ℝ] P₂) :
    IsSpray fun p : W × P => F₁ (F₂ (p.1, A₂ p.2), A₁ p.2) where
  contMDiff := h₁.contMDiff.comp ((h₂.contMDiff.comp (contMDiff_fst.prodMk
    (A₂.contDiff.contMDiff.comp contMDiff_snd))).prodMk (A₁.contDiff.contMDiff.comp contMDiff_snd))
  apply_zero x := by rw [map_zero, map_zero, h₂.apply_zero, h₁.apply_zero]

/-- **The velocities of the composite of two sprays add up.** -/
theorem IsSpray.velocity_comp {F₁ : W × P₁ → W} {F₂ : W × P₂ → W} (h₁ : IsSpray F₁)
    (h₂ : IsSpray F₂) (A₁ : P →L[ℝ] P₁) (A₂ : P →L[ℝ] P₂) (x : W) (c : P) :
    velocity (fun p : W × P => F₁ (F₂ (p.1, A₂ p.2), A₁ p.2)) x c =
      velocity F₁ x (A₁ c) + velocity F₂ x (A₂ c) := by
  let I := 𝓡∂ (3 + 1)
  let V₂ : P₂ →L[ℝ] E₄ := mfderiv 𝓘(ℝ, P₂) I (fun c => F₂ (x, c)) 0
  let T₁ : E₄ × P₁ →L[ℝ] E₄ := mfderiv (I.prod 𝓘(ℝ, P₁)) I F₁ (x, 0)
  have k₂ : ∀ c₀, c₀ = 0 → HasMFDerivAt 𝓘(ℝ, P₂) I (fun c => F₂ (x, c)) c₀ V₂ := by
    rintro _ rfl
    exact (h₂.mdifferentiableAt x).hasMFDerivAt
  have k₁ : ∀ q, q = (x, 0) → HasMFDerivAt (I.prod 𝓘(ℝ, P₁)) I F₁ q T₁ := by
    rintro _ rfl
    exact (h₁.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have e₂ : HasMFDerivAt 𝓘(ℝ, P) I (fun c => F₂ (x, A₂ c)) 0 (V₂.comp A₂) :=
    (k₂ _ (map_zero A₂)).comp 0 A₂.hasMFDerivAt
  have e₁ : HasMFDerivAt 𝓘(ℝ, P) (I.prod 𝓘(ℝ, P₁)) (fun c => (F₂ (x, A₂ c), A₁ c)) 0
      ((V₂.comp A₂).prod A₁) := e₂.prodMk A₁.hasMFDerivAt
  have e : HasMFDerivAt 𝓘(ℝ, P) I (fun c => F₁ (F₂ (x, A₂ c), A₁ c)) 0
      (T₁.comp ((V₂.comp A₂).prod A₁)) :=
    (k₁ _ (by rw [map_zero, map_zero, h₂.apply_zero])).comp 0 e₁
  have h := mfderiv_prod_eq_add_apply (f := F₁) (p := (x, 0)) (v := (V₂ (A₂ c), A₁ c))
    (h₁.contMDiff.mdifferentiableAt (by simp))
  have hid : HasMFDerivAt I I (fun z => F₁ (z, 0)) x (ContinuousLinearMap.id ℝ E₄) :=
    (hasMFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall h₁.apply_zero)
  have h3 : velocity (fun p : W × P => F₁ (F₂ (p.1, A₂ p.2), A₁ p.2)) x c =
      T₁ (V₂ (A₂ c), A₁ c) := by
    show (mfderiv 𝓘(ℝ, P) I (fun c => F₁ (F₂ (x, A₂ c), A₁ c)) 0 c : E₄) = _
    rw [e.mfderiv]
    rfl
  have h4 : (mfderiv I I (fun z => F₁ (z, 0)) x (V₂ (A₂ c)) : E₄) = V₂ (A₂ c) := by
    rw [hid.mfderiv]
    rfl
  let v₁ : E₄ := velocity F₁ x (A₁ c)
  exact h3.trans (h.trans ((congrArg (fun v : E₄ => v + v₁) h4).trans (add_comm _ v₁)))

end AdditionalLemmas.NormalDiscs
