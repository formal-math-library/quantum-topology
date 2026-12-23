/-
Restriction of classes of a glued manifold to a piece and extension by zero from one.
-/
import Canon.FieldTheory.BVBFV.SeamClasses

/-!
# Restriction and extension by zero

For a manifold `M` glued from `M₁` and `M₂` the classes of `H(M, ∂₁M)` restrict to `M₁` and those of
`H(M, ∂₂M)` restrict to `M₂`.  Classes of the other piece extend by zero.  The two maps are
consecutive in the exact sequence of the gluing, and adjoint to each other for the pairings.

## Main results

* `BVBFV.BoundaryGluing.restrictA_class`, `restrictB_class`
* `BVBFV.BoundaryGluing.extendA_class`, `extendB_class`
* `BVBFV.BoundaryGluing.classPairing_extendA`, `classPairing_extendB`
* `BVBFV.BoundaryGluing.exists_extendA_eq`, `exists_extendB_eq`: exactness.
-/

open scoped Manifold ContDiff
open Manifold Function FurtherNotions.BVBFV

set_option maxSynthPendingDepth 3

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- The restriction of the class of a form to the first piece is the class of the restricted form.
-/
theorem restrictA_class (α : P.closedA p) (α₁ : P₁.closedA p)
    (h : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) :
    G.restrictA p (P.classA p α) = P₁.classA p α₁ :=
  congrArg (P₁.classA p) (Subtype.ext (Subtype.ext h.symm))

/-- The restriction of the class of a form to the second piece is the class of the restricted form.
-/
theorem restrictB_class (β : P.closedB q) (β₂ : P₂.closedB q)
    (h : β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) :
    G.restrictB q (P.classB q β) = P₂.classB q β₂ :=
  congrArg (P₂.classB q) (Subtype.ext (Subtype.ext h.symm))

/-- A closed form relative to `∂₁M` restricts to a closed form relative to `∂₁M₁` on the first
piece. -/
theorem exists_restrictA (α : P.closedA p) : ∃ α₁ : P₁.closedA p,
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 := by
  obtain ⟨res, -, h, -⟩ := G.exists_restrictionA p
  exact ⟨_, h α⟩

/-- A closed form relative to `∂₂M` restricts to a closed form relative to `∂₂M₂` on the second
piece. -/
theorem exists_restrictB (β : P.closedB q) : ∃ β₂ : P₂.closedB q,
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 := by
  obtain ⟨res, -, h, -⟩ := G.exists_restrictionB q
  exact ⟨_, h β⟩

/-- A form that vanishes on the first piece has the class extended by zero from its class on the
second piece. -/
theorem extendA_class (α : P.closedA p) (α₂ : P₂.closedA p)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0)
    (h₂ : α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) :
    G.extendA p (P₂.classA p α₂) = P.classA p α :=
  Classical.choose_spec (G.exists_classExtensionA p) α α₂ h h₂

/-- A form that vanishes on the second piece has the class extended by zero from its class on the
first piece. -/
theorem extendB_class (β : P.closedB q) (β₁ : P₁.closedB q)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0)
    (h₁ : β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) :
    G.extendB q (P₁.classB q β₁) = P.classB q β :=
  Classical.choose_spec (G.exists_classExtensionB q) β β₁ h h₁

/-- The extension by zero from the second piece is adjoint to the restriction to the second piece.
-/
theorem classPairing_extendA (y : P.cohomologyB q) (x : P₂.cohomologyA p) :
    classPairing P p q y (G.extendA p x) = classPairing P₂ p q (G.restrictB q y) x := by
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  obtain ⟨x, rfl⟩ := classA_surjective P₂ _ x
  obtain ⟨β₂, hβ⟩ := G.exists_restrictB β
  obtain ⟨α, α₂, h, h₂, e⟩ := exists_extension_by_zeroA G x
  rw [← e, G.extendA_class α α₂ h h₂, G.restrictB_class β β₂ hβ, classPairing_apply,
    classPairing_apply]
  exact (wedgeIntegral_eq_of_inl_eq_zero G β h).trans (congrArg₂ _ hβ.symm h₂.symm)

/-- The extension by zero from the first piece is adjoint to the restriction to the first piece. -/
theorem classPairing_extendB (y : P₁.cohomologyB q) (x : P.cohomologyA p) :
    classPairing P p q (G.extendB q y) x = classPairing P₁ p q y (G.restrictA p x) := by
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  obtain ⟨y, rfl⟩ := classB_surjective P₁ _ y
  obtain ⟨α₁, hα⟩ := G.exists_restrictA α
  obtain ⟨β, β₁, h, h₁, e⟩ := exists_extension_by_zeroB G y
  rw [← e, G.extendB_class β β₁ h h₁, G.restrictA_class α α₁ hα, classPairing_apply,
    classPairing_apply]
  exact (wedgeIntegral_eq_of_inr_eq_zero G α h).trans (congrArg₂ _ h₁.symm hα.symm)

/-- A class that is extended by zero from the second piece dies on the first. -/
theorem restrictA_extendA (x : P₂.cohomologyA p) : G.restrictA p (G.extendA p x) = 0 := by
  obtain ⟨y, rfl⟩ := classA_surjective P₂ _ x
  obtain ⟨α, y', hα, hy', e⟩ := exists_extension_by_zeroA G y
  rw [← e, G.extendA_class α y' hα hy', G.restrictA_class α 0 hα.symm, map_zero]

/-- A class that is extended by zero from the first piece dies on the second. -/
theorem restrictB_extendB (y : P₁.cohomologyB q) : G.restrictB q (G.extendB q y) = 0 := by
  obtain ⟨z, rfl⟩ := classB_surjective P₁ _ y
  obtain ⟨β, z', hβ, hz', e⟩ := exists_extension_by_zeroB G z
  rw [← e, G.extendB_class β z' hβ hz', G.restrictB_class β 0 hβ.symm, map_zero]

/-- **Exactness**: a class that dies on the first piece is extended by zero from the second. -/
theorem exists_extendA_eq {x : P.cohomologyA p} (hx : G.restrictA p x = 0) :
    ∃ x₂, G.extendA p x₂ = x := by
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  obtain ⟨α₁, hα₁⟩ := G.exists_restrictA α
  obtain ⟨θ, hθ, e⟩ := exists_inl_eq_zero G hα₁ ((G.restrictA_class α α₁ hα₁).symm.trans hx)
  have hd : Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1) = 0 := by
    rw [extDeriv_pullback θ.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero θ, pullback_zero]
  exact ⟨_, (G.extendA_class θ ⟨⟨_, G.pullback_inr_mem_of_inl_eq_zero θ hθ⟩,
    LinearMap.mem_ker.2 hd⟩ hθ rfl).trans e⟩

/-- **Exactness**: a class that dies on the second piece is extended by zero from the first. -/
theorem exists_extendB_eq {y : P.cohomologyB q} (hy : G.restrictB q y = 0) :
    ∃ y₁, G.extendB q y₁ = y := by
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  obtain ⟨β₂, hβ₂⟩ := G.exists_restrictB β
  obtain ⟨θ, hθ, e⟩ := exists_inr_eq_zero G hβ₂ ((G.restrictB_class β β₂ hβ₂).symm.trans hy)
  have hd : Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1) = 0 := by
    rw [extDeriv_pullback θ.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero θ, pullback_zero]
  exact ⟨_, (G.extendB_class θ ⟨⟨_, G.pullback_inl_mem_of_inr_eq_zero θ hθ⟩,
    LinearMap.mem_ker.2 hd⟩ hθ rfl).trans e⟩

end BVBFV.BoundaryGluing
