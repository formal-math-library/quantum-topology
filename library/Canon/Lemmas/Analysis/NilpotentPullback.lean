/-
Pullbacks of nilpotent connections and of their primitives.
-/
import Canon.Lemmas.Analysis.NilpotentPoincare

/-!
# Pullbacks of nilpotent connections

For a connection form `θ` in word coefficients (see `Canon.Lemmas.Analysis.NilpotentPoincare`) and
a map `φ` with derivative `φ'`, the pullback of `θ` is the family of forms
`x ↦ θ w (φ x) ∘ φ' x`.

* `NilpotentConnection.IsPrimitiveOn.comp`: if `g` solves `dg = g θ`, then `g ∘ φ` solves the
  equation of the pullback.
* `NilpotentConnection.hasFDerivAt_pullback`, `NilpotentConnection.pullbackDeriv_flat`: the
  pullback of a flat connection along a twice differentiable map is differentiable and flat.
-/

namespace NilpotentConnection

open Finset

variable {𝕜 E E' X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The pullback of the connection form `θ` along a map `φ` with derivative `φ'`. -/
noncomputable def pullback (θ : List X → E → E →L[ℝ] 𝕜) (φ : E' → E)
    (φ' : E' → E' →L[ℝ] E) (w : List X) (x : E') : E' →L[ℝ] 𝕜 :=
  (θ w (φ x)).comp (φ' x)

variable {θ : List X → E → E →L[ℝ] 𝕜} {φ : E' → E} {φ' : E' → E' →L[ℝ] E}

/-- The value of the pullback on a vector. -/
@[simp]
theorem pullback_apply (w : List X) (x u : E') :
    pullback θ φ φ' w x u = θ w (φ x) (φ' x u) :=
  rfl

/-- A primitive of a connection form, composed with a map, is a primitive of the pullback of the
form. -/
theorem IsPrimitiveOn.comp {g : List X → E → 𝕜} {s : Set E} {t : Set E'}
    (hg : IsPrimitiveOn θ g s) (hφ : ∀ x ∈ t, HasFDerivWithinAt φ (φ' x) t x)
    (hts : Set.MapsTo φ t s) :
    IsPrimitiveOn (pullback θ φ φ') (fun w x => g w (φ x)) t := by
  intro w x hx
  refine ((hg w (φ x) (hts hx)).comp x (hφ x hx) hts).congr_fderiv ?_
  ext u
  simp

/-- The derivative of the pullback of a form with value `θw` and derivative `dθw` at the image
point, along a map with first derivative `L` and second derivative `B` at the point. -/
noncomputable def pullbackDeriv (θw : E →L[ℝ] 𝕜) (dθw : E →L[ℝ] E →L[ℝ] 𝕜) (L : E' →L[ℝ] E)
    (B : E' →L[ℝ] E' →L[ℝ] E) : E' →L[ℝ] E' →L[ℝ] 𝕜 :=
  (ContinuousLinearMap.compL ℝ E' E 𝕜 θw).comp B +
    ((ContinuousLinearMap.compL ℝ E' E 𝕜).flip L).comp (dθw.comp L)

/-- The value of the derivative of the pullback on two vectors. -/
@[simp]
theorem pullbackDeriv_apply (θw : E →L[ℝ] 𝕜) (dθw : E →L[ℝ] E →L[ℝ] 𝕜) (L : E' →L[ℝ] E)
    (B : E' →L[ℝ] E' →L[ℝ] E) (u v : E') :
    pullbackDeriv θw dθw L B u v = θw (B u v) + dθw (L u) (L v) :=
  rfl

/-- The derivative of the pullback of a differentiable form along a twice differentiable map. -/
theorem hasFDerivAt_pullback {w : List X} {x : E'} {dθw : E →L[ℝ] E →L[ℝ] 𝕜}
    {B : E' →L[ℝ] E' →L[ℝ] E} (hθ : HasFDerivAt (θ w) dθw (φ x))
    (hφ : HasFDerivAt φ (φ' x) x) (hφ' : HasFDerivAt φ' B x) :
    HasFDerivAt (pullback θ φ φ' w) (pullbackDeriv (θ w (φ x)) dθw (φ' x) B) x :=
  (hθ.comp x hφ).clm_comp hφ'

/-- The pullback of a flat connection along a map with symmetric second derivative is flat. -/
theorem pullbackDeriv_flat {x u v : E'} {dθ : List X → E →L[ℝ] E →L[ℝ] 𝕜}
    {B : E' →L[ℝ] E' →L[ℝ] E} (hB : B u v = B v u)
    (hflat : ∀ w : List X, dθ w (φ' x u) (φ' x v) - dθ w (φ' x v) (φ' x u) +
      ∑ i ∈ range (w.length + 1), (θ (w.take i) (φ x) (φ' x u) * θ (w.drop i) (φ x) (φ' x v) -
        θ (w.take i) (φ x) (φ' x v) * θ (w.drop i) (φ x) (φ' x u)) = 0) (w : List X) :
    pullbackDeriv (θ w (φ x)) (dθ w) (φ' x) B u v -
        pullbackDeriv (θ w (φ x)) (dθ w) (φ' x) B v u +
      ∑ i ∈ range (w.length + 1),
        (pullback θ φ φ' (w.take i) x u * pullback θ φ φ' (w.drop i) x v -
          pullback θ φ φ' (w.take i) x v * pullback θ φ φ' (w.drop i) x u) = 0 := by
  simp only [pullbackDeriv_apply, pullback_apply, hB]
  linear_combination hflat w

end NilpotentConnection
