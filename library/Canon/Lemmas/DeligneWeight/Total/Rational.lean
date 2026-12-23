/-
Singular cochains with rational and with complex coefficients.
-/
import Canon.Lemmas.DeligneWeight.Total.Cone
import Canon.Lemmas.DeligneWeight.Total.Singular

/-!
# Singular cochains with rational coefficients

The singular cochains with rational coefficients are a direct summand of those with complex
coefficients.  So their weight spectral sequences degenerate if those with complex coefficients do.

## Main results

* `FurtherNotions.DeligneWeight.isDegenerate_cone_rational`
-/

namespace FurtherNotions.DeligneWeight

attribute [local instance] Module.Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {E H : CompactifiedHypercovering X r}

/-- If the weight spectral sequence of a map of hypercoverings **degenerates** for complex
coefficients, it does so for rational coefficients. -/
theorem isDegenerate_cone_rational (f : HypercoveringHom E H)
    (h : ((singularFunctor ℂ).pairFunctor.cone f).IsDegenerate) :
    ((singularFunctor ℚ).pairFunctor.cone f).IsDegenerate := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine h.of_retract ((singularMap (algebraMap ℚ ℂ).toAddMonoidHom).pairFunctor.cone f)
    ((singularMap ρ.toAddMonoidHom).pairFunctor.cone f) fun x => Prod.ext ?_ ?_ <;>
  exact funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    LinearMap.congr_fun hρ _

end FurtherNotions.DeligneWeight
