/-
Additivity of the line bundle of a group 3-cocycle: the line of a bundle over a space whose base
cycle is the sum of the images of the base cycles of two parts is the product of the lines over
the parts.
-/
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.PullbackPoints

/-!
# Additivity of the line bundle of a group `3`-cocycle

Let `P` be a principal bundle over a space `X` with a base cycle `y`, and let two spaces `Y₁`,
`Y₂` with base cycles `y₁`, `y₂` be mapped to `X` so that `y` is the sum of the images of `y₁`
and `y₂`, as for a disjoint union and its two parts.  Then the product of an element of the
line of `P` over `Y₁` and an element of the line of `P` over `Y₂` is an element of the line of
`P`.

## Main results

* `FiniteGauge.PrincipalBundleB.exists_line_tensor`: the bilinear product of the lines.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace FiniteGauge

namespace PrincipalBundleB

open AlgebraicTopology

variable {Γ : Type v} [Group Γ] {X Y₁ Y₂ : Type u} [TopologicalSpace X] [TopologicalSpace Y₁]
  [TopologicalSpace Y₂] {ω : Γ → Γ → Γ → Circle}

/-- **Additivity of the line.**  Let the base cycle `y` of `X` be the sum of the images of base
cycles `y₁` of `Y₁` and `y₂` of `Y₂` under maps `ι₁`, `ι₂`, as for a disjoint union and its two
parts.  For a `3`-cocycle, when every singular `3`-cycle of `X` is a boundary, there is a
bilinear map from the lines of the pull-backs of a bundle `P` to `Y₁` and `Y₂` to the line of
`P`, whose value at a choice of points and the base cycle of `X` is the product of the values
at the induced choices and the base cycles of `Y₁` and `Y₂`. -/
theorem exists_line_tensor (P : PrincipalBundleB Γ X) (hω : groupCohomology.IsMulCocycle₃B ω)
    {y : singularChain X 2} (hy : singularChainBoundary X 2 y = 0)
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z)
    (ι₁ : C(Y₁, X)) (ι₂ : C(Y₂, X)) (y₁ : singularChain Y₁ 2) (y₂ : singularChain Y₂ 2)
    (hc : y = Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁ +
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₂)).app (op ⦋2⦌)) y₂) :
    ∃ μ : (P.pullback ι₁).line ω y₁ →ₗ[ℂ] (P.pullback ι₂).line ω y₂ →ₗ[ℂ] P.line ω y,
      ∀ (l₁ : (P.pullback ι₁).line ω y₁) (l₂ : (P.pullback ι₂).line ω y₂)
        (S : ∀ x, P.proj ⁻¹' {x}),
        (μ l₁ l₂).1 S (homologousChains.base y) =
          l₁.1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) *
            l₂.1 (P.pullbackPoints ι₂ S) (homologousChains.base y₂) := by
  obtain ⟨S₀⟩ := P.nonempty_points
  refine ⟨LinearMap.mk₂ ℂ (fun l₁ l₂ => (P.lineEquiv hω y hy h3 S₀).symm
    (l₁.1 (P.pullbackPoints ι₁ S₀) (homologousChains.base y₁) *
      l₂.1 (P.pullbackPoints ι₂ S₀) (homologousChains.base y₂))) ?_ ?_ ?_ ?_, fun l₁ l₂ S => ?_⟩
  · intro l₁ l₁' l₂
    rw [← map_add]
    exact congrArg _ (add_mul _ _ _)
  · intro c l₁ l₂
    rw [← map_smul]
    exact congrArg _ (mul_assoc _ _ _)
  · intro l₁ l₂ l₂'
    rw [← map_add]
    exact congrArg _ (mul_add _ _ _)
  · intro c l₁ l₂
    rw [← map_smul]
    exact congrArg _ (mul_left_comm _ _ _)
  · have hval : ((P.lineEquiv hω y hy h3 S₀).symm
        (l₁.1 (P.pullbackPoints ι₁ S₀) (homologousChains.base y₁) *
          l₂.1 (P.pullbackPoints ι₂ S₀) (homologousChains.base y₂))).1 S₀
            (homologousChains.base y) =
        l₁.1 (P.pullbackPoints ι₁ S₀) (homologousChains.base y₁) *
          l₂.1 (P.pullbackPoints ι₂ S₀) (homologousChains.base y₂) :=
      (P.lineEquiv hω y hy h3 S₀).apply_symm_apply _
    have hθ : Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S₀ S)
          ((homologousChains.base y : homologousChains y) : singularChain X 2)) =
        Additive.toMul (Finsupp.linearCombination ℤ
          ((P.pullback ι₁).prismCochain ω (P.pullbackPoints ι₁ S₀) (P.pullbackPoints ι₁ S))
          ((homologousChains.base y₁ : homologousChains y₁) : singularChain Y₁ 2)) *
        Additive.toMul (Finsupp.linearCombination ℤ
          ((P.pullback ι₂).prismCochain ω (P.pullbackPoints ι₂ S₀) (P.pullbackPoints ι₂ S))
          ((homologousChains.base y₂ : homologousChains y₂) : singularChain Y₂ 2)) := by
      change Additive.toMul (Finsupp.linearCombination ℤ (P.prismCochain ω S₀ S) y) =
        Additive.toMul (Finsupp.linearCombination ℤ _ y₁) *
          Additive.toMul (Finsupp.linearCombination ℤ _ y₂)
      rw [linearCombination_prismCochain_pullback, linearCombination_prismCochain_pullback,
        ← toMul_add, ← map_add, ← hc]
    rw [LinearMap.mk₂_apply,
      ((P.lineEquiv hω y hy h3 S₀).symm _).2.2 S₀ S (homologousChains.base y), hval, hθ,
      Circle.coe_mul,
      l₁.2.2 (P.pullbackPoints ι₁ S₀) (P.pullbackPoints ι₁ S) (homologousChains.base y₁),
      l₂.2.2 (P.pullbackPoints ι₂ S₀) (P.pullbackPoints ι₂ S) (homologousChains.base y₂)]
    ring

end PrincipalBundleB

end FiniteGauge
