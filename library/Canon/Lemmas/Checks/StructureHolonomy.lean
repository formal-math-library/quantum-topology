/-
The holonomy of a complete hyperbolic structure and its developing map.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.Lemmas.Hyperbolic.StructureLift

/-!
# Holonomy and the developing map

The points of the universal cover of a complete hyperbolic manifold `X` are the homotopy classes of
paths from a base point.  The developing map `D` sends a class to the end of its lift to `H³`.  The
covering transformation of a loop `α` sends the class of `β` to that of `α` followed by `β`, and the
holonomy of `α` is the isometry by which it changes the developing map.

## Main results

* `Checks.StructureHolonomy.isHolonomy_iff`: the holonomy representations are the homomorphisms `r`
  with `D (α β) = r(α)⁻¹ (D β)` for all loops `α` and paths `β`.
-/

noncomputable section

open Hyperbolic

namespace Checks.StructureHolonomy

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {x y : X} {q₀ : UpperHalfSpace}

/-- The developing map of a complete hyperbolic structure: the class of a path from `x` goes to the
end of the lift of the path from the point `q₀` over `x`. -/
def develop (hq : S.proj q₀ = x) (c : Path.Homotopic.Quotient x y) : UpperHalfSpace :=
  (S.proj_isQuotientCoveringMap.isCoveringMap.monodromy c ⟨q₀, hq⟩).1

/-- The developing map on the class of a path is the end of any lift of the path. -/
theorem develop_mk (hq : S.proj q₀ = x) (γ : Path x y) (L : C(unitInterval, UpperHalfSpace))
    (h0 : L 0 = q₀) (hL : ∀ t, S.proj (L t) = γ t) :
    develop S hq (Path.Homotopic.Quotient.mk γ) = L 1 := by
  have h1 : S.proj (L 1) = y := by rw [hL, γ.target]
  refine congrArg Subtype.val (S.proj_isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
    (ey := ⟨L 1, h1⟩) (Path.Homotopic.Quotient.mk (⟨L, h0, rfl⟩ : Path q₀ (L 1))) ?_)
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL))

/-- A loop whose lift ends at the image of `q₀` under an isometry `g` of the group of the structure
changes the developing map by `g`. -/
theorem develop_trans (hq : S.proj q₀ = x) {α : Path.Homotopic.Quotient x x}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) (h : develop S hq α = g q₀)
    (β : Path.Homotopic.Quotient x y) :
    develop S hq (α.trans β) = g (develop S hq β) := by
  have hp := S.proj_isQuotientCoveringMap
  have hα : hp.isCoveringMap.monodromy α ⟨q₀, hq⟩ = hp.toPermFiber x ⟨g, hg⟩ ⟨q₀, hq⟩ :=
    Subtype.ext h
  rw [develop, hp.isCoveringMap.monodromy_trans_apply, hα, hp.monodromy_toPermFiber]
  rfl

/-- The holonomy representations of a complete hyperbolic structure are the homomorphisms whose
values, inverted because Mathlib multiplies loops in the other order, are the isometries by which
the covering transformations change the developing map. -/
theorem isHolonomy_iff
    {r : FundamentalGroup X x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} :
    S.IsHolonomy r ↔ ∃ (q₀ : UpperHalfSpace) (hq : S.proj q₀ = x), ∀ α : FundamentalGroup X x,
      pslIsometry (r α) ∈ S.Γ ∧ ∀ (y : X) (β : Path.Homotopic.Quotient x y),
        develop S hq (α.toPath.trans β) = (pslIsometry (r α))⁻¹ (develop S hq β) := by
  constructor
  · rintro ⟨q₀, hq, h⟩
    refine ⟨q₀, hq, fun α => ?_⟩
    induction α using Quotient.inductionOn with
    | h γ =>
      obtain ⟨L, h0, hL⟩ := S.exists_loop_lift hq γ
      exact ⟨(h γ).1, fun y β => develop_trans S hq (S.Γ.inv_mem (h γ).1)
        ((develop_mk S hq γ L h0 hL).trans ((h γ).2 L h0 hL)) β⟩
  · rintro ⟨q₀, hq, h⟩
    refine ⟨q₀, hq, fun γ => ⟨(h _).1, fun L h0 hL => ?_⟩⟩
    have h1 := (h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).2 x (.refl x)
    have h2 : develop S hq (.refl x) = q₀ :=
      congrArg Subtype.val (congrFun S.proj_isQuotientCoveringMap.isCoveringMap.monodromy_refl _)
    rw [h2, Path.Homotopic.Quotient.trans_refl] at h1
    exact (develop_mk S hq γ L h0 hL).symm.trans h1

end Checks.StructureHolonomy

end
