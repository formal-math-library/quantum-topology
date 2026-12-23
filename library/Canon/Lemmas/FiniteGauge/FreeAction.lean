/-
Principal bundles with finite structure group as free actions.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Covering.Equivariant

/-!
# Principal bundles and free actions

For a finite group `Γ`, a principal `Γ`-bundle over `X` is a space with a free right action of `Γ`
whose quotient is `X`.

* `FiniteGauge.PrincipalBundleB.exists_homeomorph_iff_free`: **the bundles are the free actions.**
-/

open Topology

universe u v

namespace FiniteGauge.PrincipalBundleB

/-- **Principal bundles are free actions**: a Hausdorff space `P` with a right action of the finite
group `Γ` and a map `p` to `X` is a principal `Γ`-bundle over `X` exactly when every group element
acts continuously, only the unit has fixed points, and `p` is the quotient map `P → P / Γ = X`. -/
theorem exists_homeomorph_iff_free {Γ : Type v} [Group Γ] [Finite Γ] {X : Type u}
    [TopologicalSpace X] {P : Type max u v} [TopologicalSpace P] [T2Space P] [MulAction Γᵐᵒᵖ P]
    (p : P → X) :
    (∃ (B : PrincipalBundleB Γ X) (e : B.TotalSpace ≃ₜ P),
      (∀ (g : Γᵐᵒᵖ) x, e (g • x) = g • e x) ∧ ∀ x, p (e x) = B.proj x) ↔
    (∀ g : Γᵐᵒᵖ, Continuous fun x : P => g • x) ∧ (∀ (g : Γᵐᵒᵖ) (x : P), g • x = x → g = 1) ∧
      IsQuotientMap p ∧ ∀ x y, p x = p y ↔ x ∈ MulAction.orbit Γᵐᵒᵖ y := by
  constructor
  · rintro ⟨B, e, he, hp⟩
    have hB := B.isQuotientCoveringMap
    have hp' : p = B.proj ∘ e.symm := funext fun x => by simp [← hp]
    have he' : ∀ (g : Γᵐᵒᵖ) x, g • x = e (g • e.symm x) := fun g x => by simp [he]
    refine ⟨fun g => ?_, fun g x h => ?_, hp' ▸ hB.toIsQuotientMap.comp e.symm.isQuotientMap,
      fun x y => ?_⟩
    · simp only [he']
      exact e.continuous.comp ((hB.toContinuousConstSMul.continuous_const_smul g).comp
        e.symm.continuous)
    · exact hB.eq_one_of_smul_eq (e.injective
        ((he' g x).symm.trans (h.trans (e.apply_symm_apply x).symm)))
    · rw [hp', Function.comp_apply, Function.comp_apply, hB.apply_eq_iff_mem_orbit]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g, (he' g y).trans ((congrArg e hg).trans (e.apply_symm_apply x))⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g, by simp [he']⟩
  · rintro ⟨hc, hf, hq, ho⟩
    have : ContinuousConstSMul Γᵐᵒᵖ P := ⟨hc⟩
    have : Finite Γᵐᵒᵖ := Finite.of_equiv Γ MulOpposite.opEquiv
    exact ⟨⟨P, p, .of_free_finite hq (ho _ _) hf⟩, .refl P, fun _ _ => rfl, fun _ => rfl⟩

end FiniteGauge.PrincipalBundleB
