/-
Products of forms with smooth functions.
-/
import Canon.Lemmas.DeligneWeight.Forms.Open

/-!
# Products of forms with smooth functions

## Main definitions

* `FurtherNotions.DeligneWeight.openForms.funSMul U hf`: the product with the smooth function `f`.
-/

open TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight.openForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {U : Opens M} {f : M → ℝ}

variable (U) in
/-- The **product with the smooth function** `f`. -/
def funSMul (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : openForms I U →ₗ[ℂ] openForms I U where
  toFun α := ⟨fun k x => f x • α.1 k x, fun k x =>
    ⟨fun hx => ((α.2 k x).1 hx).fun_smul hf.contMDiffAt, fun hx =>
      (congrArg (f x • ·) ((α.2 k x).2 hx)).trans (smul_zero (f x))⟩⟩
  map_add' α β := Subtype.ext <| funext fun k => funext fun x => smul_add (f x) (α.1 k x) (β.1 k x)
  map_smul' c α := Subtype.ext <| funext fun k => funext fun x => smul_comm (f x) c (α.1 k x)

theorem funSMul_apply (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : openForms I U) (k : ℕ) (x : M) :
    (funSMul U hf α).1 k x = f x • α.1 k x := rfl

theorem funSMul_mem_ofDegree (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {α : openForms I U} {n : ℤ}
    (h : α ∈ ofDegree I U n) : funSMul U hf α ∈ ofDegree I U n := fun k hk => funext fun x => by
  rw [funSMul_apply, h k hk]
  exact smul_zero (f x)

end FurtherNotions.DeligneWeight.openForms
