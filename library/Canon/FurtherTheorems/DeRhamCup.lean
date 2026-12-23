/-
The cup product on the de Rham cohomology of a smooth manifold.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.WedgeClasses
import Canon.Manifold.Dolbeault
import Mathlib.Algebra.DirectSum.Module

/-!
# The cup product on de Rham cohomology

The wedge product of two closed forms is closed, and it is exact if one of the factors is.  So the
wedge product of forms induces a product on de Rham cohomology.

## Main definitions

* `FurtherTheorems.DeRhamCup.wedgeClosed I M p q`: the wedge product of closed forms, bilinearly.
* `FurtherTheorems.DeRhamCup.wedgeClass I M p q`: the product `H^p(M) × H^q(M) → H^(p+q)(M)`.
* `FurtherTheorems.DeRhamCup.cup I M h`: the cup product of classes with parts in several degrees.
-/

open DirectSum Manifold
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.DeRhamCup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The wedge product of closed forms of degrees `p` and `q`, as a bilinear map. -/
def wedgeClosed (p q : ℕ) :
    LinearMap.ker (extDerivLinear I M p) →ₗ[ℝ] LinearMap.ker (extDerivLinear I M q) →ₗ[ℝ]
      LinearMap.ker (extDerivLinear I M (p + q)) :=
  LinearMap.mk₂ ℝ
    (fun α β => ⟨⟨wedgeForms α.1.1 β.1.1, WedgeAlgebra.isSmoothForm_wedgeForms α.1.2 β.1.2⟩,
      LinearMap.mem_ker.2 (StolzTeichner.extDeriv_wedgeForms_eq_zero α.1.2 β.1.2
        (LinearMap.mem_ker.1 α.2) (LinearMap.mem_ker.1 β.2))⟩)
    (fun _ _ _ => Subtype.ext (Subtype.ext (funext fun _ => WedgeAlgebra.wedgeAt_add_left _ _ _)))
    (fun _ _ _ => Subtype.ext (Subtype.ext (funext fun _ => WedgeAlgebra.wedgeAt_smul_left _ _ _)))
    (fun _ _ _ => Subtype.ext (Subtype.ext (funext fun _ => WedgeAlgebra.wedgeAt_add_right _ _ _)))
    (fun _ _ _ => Subtype.ext (Subtype.ext (funext fun _ => WedgeAlgebra.wedgeAt_smul_right _ _ _)))

set_option backward.inferInstanceAs.wrap false in
/-- The product `H^p(M) × H^q(M) → H^(p+q)(M)` of classes of one degree each: the classes of closed
forms `α` and `β` have the class of `α ∧ β` as their product. -/
def wedgeClass (p q : ℕ) :
    deRhamCohomology I M p →ₗ[ℝ] deRhamCohomology I M q →ₗ[ℝ] deRhamCohomology I M (p + q) :=
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _
    (LinearMap.flip ((wedgeClosed I M p q).compr₂ (Submodule.mkQ _)))
      fun _ hβ => LinearMap.ext fun α => (Submodule.Quotient.mk_eq_zero _).2
        (StolzTeichner.wedgeForms_mem_exactForms_right α.1.2 (LinearMap.mem_ker.1 α.2) hβ)))
    fun _ hα => LinearMap.ext fun c => Submodule.Quotient.induction_on _ c fun β =>
      (Submodule.Quotient.mk_eq_zero _).2
        (StolzTeichner.wedgeForms_mem_exactForms_left hα β.1.2 (LinearMap.mem_ker.1 β.2))

/-- The **cup product** on the de Rham cohomology of a smooth manifold, for classes with parts in
several degrees: those of the first factor lie in a set `P` of degrees, those of the second in `Q`
and those of the product in a set `R` that contains all sums `p + q`.  It is the bilinear map that
takes the classes of a closed `p`-form `α` and a closed `q`-form `β` to the class of `α ∧ β`.

See more: standard textbooks -/
def cup {P Q R : ℕ → Prop} (h : ∀ p q, P p → Q q → R (p + q)) :
    (⨁ p : {p // P p}, deRhamCohomology I M p) →ₗ[ℝ]
      (⨁ q : {q // Q q}, deRhamCohomology I M q) →ₗ[ℝ] ⨁ r : {r // R r}, deRhamCohomology I M r :=
  DirectSum.toModule ℝ _ _ fun p => LinearMap.flip (DirectSum.toModule ℝ _ _ fun q =>
    LinearMap.flip ((wedgeClass I M p q).compr₂ (DirectSum.lof ℝ {r // R r}
      (fun r => deRhamCohomology I M r) ⟨p + q, h p q p.2 q.2⟩)))

end FurtherTheorems.DeRhamCup
