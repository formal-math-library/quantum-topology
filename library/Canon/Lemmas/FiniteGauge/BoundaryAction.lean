/-
The action of a chain on the lines of a bundle over its two ends: its defining property, values,
norm and composition.
-/
import Canon.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.PullbackPoints

/-!
# The action of a chain: its defining property

For a group `3`-cocycle `ω` and a singular chain `z` from the image of a cycle `y₀` of the
incoming end to the image of a cycle `y₁` of the outgoing end, the numbers `⟨P^*ω(S), z⟩` of a
principal bundle `P` change with the choice `S` of points by the quotient of the values of the
prism cochains of the two ends on `y₁` and `y₀`: this is Stokes' theorem for the prism between
two choices.  The elements of the lines of the two ends change in the same way, so the rule
`(A l) (S|Y₁, y₁) = ⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)`, imposed for one choice of points, holds for
all.  The action of the chain (`FiniteGauge.PrincipalBundleB.chainAction`) is defined by the
rule for one choice of points, over ends whose singular `3`-cycles are boundaries; it is there
the one unitary map of the lines with this rule for every choice.

## Main definitions

* `FiniteGauge.PrincipalBundleB.IsChainAction P ω hω z A`: the unitary map `A` of the lines of
  the two ends has the rule of the action of `z` for every choice of points.

## Main results

* `FiniteGauge.PrincipalBundleB.chainWeight_mul_prismCochain`: the change of the number
  `⟨P^*ω(S), z⟩` with `S`.
* `FiniteGauge.PrincipalBundleB.chainAction_apply`: the values of the action, for every choice
  of points.
* `FiniteGauge.PrincipalBundleB.IsChainAction.eq`: at most one unitary map has the defining
  property.
* `FiniteGauge.PrincipalBundleB.existsUnique_isChainAction`: over ends whose singular
  `3`-cycles are boundaries, for cycles `y₀`, `y₁`, exactly one has it, and
  `FiniteGauge.PrincipalBundleB.IsChainAction.chainAction_eq`: it is the action.
* `FiniteGauge.PrincipalBundleB.norm_chainAction_apply`, `chainAction_eq_comp`: its norm and
  its composition.
* `FiniteGauge.PrincipalBundleB.chainAction_hom`: naturality in the bundle.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace FiniteGauge

namespace PrincipalBundleB

open AlgebraicTopology

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- An element of the line of a bundle is determined by its value at one choice of a point in
every fibre and the base cycle. -/
theorem line_ext {Y : Type u} [TopologicalSpace Y] (Q : PrincipalBundleB Γ Y)
    (ω : Γ → Γ → Γ → Circle) (y : singularChain Y 2) (S : ∀ x, Q.proj ⁻¹' {x})
    {m m' : Q.line ω y}
    (h : m.1 S (homologousChains.base y) = m'.1 S (homologousChains.base y)) : m = m' :=
  sub_eq_zero.1 (Q.line_eq_zero_of_apply_eq_zero y ω S (m - m') (sub_eq_zero.2 h))

variable {Y₀ Y₁ : Type u} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
  (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  {hω : groupCohomology.IsMulCocycle₃B ω} {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)}
  {y₀ : singularChain Y₀ 2} {y₁ : singularChain Y₁ 2}

/-- **The change of the number `⟨P^*ω(S), z⟩` with the choice of points** (Stokes' theorem for
the prism between two choices).  For a `3`-cocycle `ω` and a chain `z` from the image of `y₀`
to the image of `y₁`, the numbers of two choices `S`, `S'` of a point in every fibre are
related by the values of the prism cochains of the pull-backs to the two ends:
`⟨P^*ω(S'), z⟩ * ⟨θ₀(S|Y₀, S'|Y₀), y₀⟩ = ⟨P^*ω(S), z⟩ * ⟨θ₁(S|Y₁, S'|Y₁), y₁⟩`. -/
theorem chainWeight_mul_prismCochain (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (S S' : ∀ x, P.proj ⁻¹' {x}) :
    P.chainWeight ω S' z.chain * Additive.toMul (Finsupp.linearCombination ℤ
        ((P.pullback ι₀).prismCochain ω (P.pullbackPoints ι₀ S) (P.pullbackPoints ι₀ S')) y₀) =
      P.chainWeight ω S z.chain * Additive.toMul (Finsupp.linearCombination ℤ
        ((P.pullback ι₁).prismCochain ω (P.pullbackPoints ι₁ S) (P.pullbackPoints ι₁ S')) y₁) := by
  have h := P.linearCombination_prismCochain_boundary hω S S' z.chain
  rw [z.boundary_eq, map_sub] at h
  rw [linearCombination_prismCochain_pullback, linearCombination_prismCochain_pullback,
    chainWeight, chainWeight, ← toMul_add, ← toMul_add]
  exact congrArg Additive.toMul
    ((sub_eq_sub_iff_add_eq_add.1 h).symm.trans (add_comm _ _))

variable [Fact (singularChainBoundary Y₀ 2 y₀ = 0)] [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]

/-- The unitary isomorphism `A`, from the line of the pull-back of `P` to `Y₀` to the line of
its pull-back to `Y₁`, is the multiplication by the numbers of the chain `z`:
`(A l) (S|Y₁, y₁) = ⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)` for every choice `S` of a point in every fibre
of `P` and every element `l` of the line over `Y₀`, where `S|Y₀` and `S|Y₁` are the choices of
points that `S` induces in the fibres of the pull-backs
(`FiniteGauge.PrincipalBundleB.pullbackPoints`) and `y₀`, `y₁` are the base cycles of the two
lines, between whose images in `X` the chain `z` runs.  This is the defining property of the
action of the chain, for all choices of points at once. -/
def IsChainAction (ω : Γ → Γ → Γ → Circle) (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)) : Prop :=
  ∀ (S : ∀ x, P.proj ⁻¹' {x}) (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)),
    (A l).1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) =
      (P.chainWeight ω S z.chain : ℂ) *
        l.1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀)

variable {P} in
/-- At most one unitary map has the defining property of the action of a chain: an element of
the line over the outgoing end is determined by its value at one induced choice of points and
the base cycle. -/
theorem IsChainAction.eq
    {z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)}
    {A B : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}
    (hA : P.IsChainAction ω hω z A) (hB : P.IsChainAction ω hω z B) : A = B := by
  obtain ⟨S⟩ := P.nonempty_points
  refine LinearIsometryEquiv.ext fun l => ?_
  exact line_ext (P.pullback ι₁) ω y₁ (P.pullbackPoints ι₁ S) ((hA S l).trans (hB S l).symm)

section Surface

variable (h₀ : ∀ z : singularChain Y₀ 3, singularChainBoundary Y₀ 3 z = 0 →
    ∃ c : singularChain Y₀ 4, singularChainBoundary Y₀ 4 c = z)
  (h₁ : ∀ z : singularChain Y₁ 3, singularChainBoundary Y₁ 3 z = 0 →
    ∃ c : singularChain Y₁ 4, singularChainBoundary Y₁ 4 c = z)

include h₀ h₁ in
/-- The rule that defines the action of a chain, at the choice of points that the definition
takes: over ends whose singular `3`-cycles are boundaries, the image of an element `l` of the
line over the incoming end takes, at the points induced over the outgoing end and the cycle
`y₁`, the value `⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)`, for the choice `S` of the definition. -/
theorem chainAction_apply_choice (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    (P.cycleChainAction ω hω z l).1 (P.pullbackPoints ι₁ (Classical.choice P.nonempty_points))
        (homologousChains.base y₁) =
      (P.chainWeight ω (Classical.choice P.nonempty_points) z.chain : ℂ) *
        l.1 (P.pullbackPoints ι₀ (Classical.choice P.nonempty_points))
          (homologousChains.base y₀) := by
  have h : P.cycleChainAction ω hω z = _ := dif_pos ⟨h₀, h₁⟩
  rw [h]
  exact ((P.pullback ι₁).lineEquiv hω y₁ Fact.out h₁
    (P.pullbackPoints ι₁ (Classical.choice P.nonempty_points))).apply_symm_apply _

include h₀ h₁ in
/-- **The values of the action of a chain.**  For a `3`-cocycle `ω` and a chain `z` between the
images of the cycles `y₀`, `y₁` of the two ends, the image of an element `l` of the line over
the incoming end takes, at the choice of points induced by `S` over the outgoing end and the
cycle `y₁`, the value `⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)`, for every choice `S` of a point in every
fibre: the action does not depend on the choice of points in its definition. -/
theorem chainAction_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (S : ∀ x, P.proj ⁻¹' {x}) (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    (P.cycleChainAction ω hω z l).1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) =
      (P.chainWeight ω S z.chain : ℂ) *
        l.1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀) := by
  have h1 := (P.cycleChainAction ω hω z l).2.2
    (P.pullbackPoints ι₁ (Classical.choice P.nonempty_points)) (P.pullbackPoints ι₁ S)
    (homologousChains.base y₁)
  have h2 := l.2.2 (P.pullbackPoints ι₀ (Classical.choice P.nonempty_points))
    (P.pullbackPoints ι₀ S) (homologousChains.base y₀)
  have h3 := congrArg (fun c : Circle => (c : ℂ))
    (P.chainWeight_mul_prismCochain hω z (Classical.choice P.nonempty_points) S)
  simp only [Circle.coe_mul] at h3
  rw [h1, P.chainAction_apply_choice h₀ h₁ hω z l, h2, ← mul_assoc, ← mul_assoc,
    mul_comm _ (P.chainWeight ω (Classical.choice P.nonempty_points) z.chain : ℂ)]
  exact congrArg (· * _) h3.symm

include h₀ h₁ in
/-- **The action of a chain has unit norm**: for a `3`-cocycle it preserves the norms of the
hermitian lines of the two ends. -/
theorem norm_chainAction_apply (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) : ‖P.cycleChainAction ω hω z l‖ = ‖l‖ := by
  obtain ⟨S⟩ := P.nonempty_points
  refine ((P.pullback ι₁).norm_lineSpace ω y₁ _ (P.pullbackPoints ι₁ S)
    (homologousChains.base y₁)).trans (Eq.trans ?_ ((P.pullback ι₀).norm_lineSpace ω y₀ l
      (P.pullbackPoints ι₀ S) (homologousChains.base y₀)).symm)
  exact (congrArg norm (P.chainAction_apply h₀ h₁ hω z S l)).trans
    (by rw [norm_mul, Circle.norm_coe, one_mul])

include h₀ h₁ in
/-- **The action of a chain is unitary and has the defining property.**  For a `3`-cocycle `ω`,
ends whose singular `3`-cycles are boundaries, cycles `y₀`, `y₁` of the ends and a chain `z`
from the image of `y₀` to the image of `y₁`, the action of `z` is a unitary map from the line
of the pull-back of `P` to the incoming end to the line of its pull-back to the outgoing end,
and it has the defining property of the action for every choice of points. -/
theorem exists_isChainAction_chainAction_eq (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)) :
    ∃ A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
        (cycleLineBundle ω hω y₁).obj (P.pullback ι₁),
      P.IsChainAction ω hω z A ∧ P.cycleChainAction ω hω z = A.toLinearEquiv.toLinearMap := by
  obtain ⟨S⟩ := P.nonempty_points
  let e₀ := (P.pullback ι₀).lineEquiv hω y₀ Fact.out h₀ (P.pullbackPoints ι₀ S)
  let e₁ := (P.pullback ι₁).lineEquiv hω y₁ Fact.out h₁ (P.pullbackPoints ι₁ S)
  have hc : (P.chainWeight ω S z.chain : ℂ) ≠ 0 := Circle.coe_ne_zero _
  let A₀ : (P.pullback ι₀).line ω y₀ ≃ₗ[ℂ] (P.pullback ι₁).line ω y₁ :=
    (e₀.trans (LinearEquiv.smulOfNeZero ℂ ℂ _ hc)).trans e₁.symm
  have hA₀ : ∀ l, A₀ l = P.cycleChainAction ω hω z l := fun l =>
    line_ext (P.pullback ι₁) ω y₁ (P.pullbackPoints ι₁ S)
      ((e₁.apply_symm_apply _).trans (P.chainAction_apply h₀ h₁ hω z S l).symm)
  let A : (P.pullback ι₀).lineSpace ω y₀ ≃ₗᵢ[ℂ] (P.pullback ι₁).lineSpace ω y₁ :=
    ⟨A₀, fun l => (congrArg (fun m : (P.pullback ι₁).lineSpace ω y₁ => ‖m‖) (hA₀ l)).trans
      (P.norm_chainAction_apply h₀ h₁ hω z l)⟩
  exact ⟨A, fun S' l => (congrArg (fun m : (P.pullback ι₁).line ω y₁ =>
      m.1 (P.pullbackPoints ι₁ S') (homologousChains.base y₁)) (hA₀ l)).trans
        (P.chainAction_apply h₀ h₁ hω z S' l),
    LinearMap.ext fun l => (hA₀ l).symm⟩

include h₀ h₁ in
/-- **Exactly one unitary map has the defining property of the action of a chain.**  For a
`3`-cocycle `ω`, ends whose singular `3`-cycles are boundaries, cycles `y₀`, `y₁` of the ends
and a chain `z` from the image of `y₀` to the image of `y₁`, exactly one unitary map from the
line of the pull-back of `P` to the incoming end to the line of its pull-back to the outgoing
end has the defining property of the action of `z`. -/
theorem existsUnique_isChainAction (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)) :
    ∃! A, P.IsChainAction ω hω z A := by
  obtain ⟨A, hA, -⟩ := P.exists_isChainAction_chainAction_eq h₀ h₁ hω z
  exact ⟨A, hA, fun B hB => hB.eq hA⟩

variable {P} in
include h₀ h₁ in
/-- Over ends whose singular `3`-cycles are boundaries, the action of a chain is the unitary
map with its defining property. -/
theorem IsChainAction.chainAction_eq
    {z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)}
    {A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}
    (hA : P.IsChainAction ω hω z A) : P.cycleChainAction ω hω z = A.toLinearEquiv.toLinearMap := by
  obtain ⟨B, hB, h⟩ := P.exists_isChainAction_chainAction_eq h₀ h₁ hω z
  rw [h, hB.eq hA]

include h₀ h₁ in
/-- For a `3`-cocycle the action of a chain is a bijection of the lines of the two ends. -/
theorem bijective_chainAction (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)) :
    Function.Bijective (P.cycleChainAction ω hω z) := by
  obtain ⟨A, -, h⟩ := P.exists_isChainAction_chainAction_eq h₀ h₁ hω z
  rw [h]
  exact A.bijective

include h₀ h₁ in
/-- **Gluing.**  For a `3`-cocycle, ends whose singular `3`-cycles are boundaries, a chain `z`
from the image of the cycle `y₀` of `Y₀` to the image of the cycle `y₁` of `Y₁` and a chain
`z'` from the image of `y₁` to the image of the cycle `y₂` of `Y₂`, the action of a chain from
`y₀` to `y₂` that is the sum of `z` and `z'` is the composite of the actions of `z` and of
`z'`. -/
theorem chainAction_eq_comp {Y₂ : Type u} [TopologicalSpace Y₂] {ι₂ : C(Y₂, X)}
    {y₂ : singularChain Y₂ 2} [Fact (singularChainBoundary Y₂ 2 y₂ = 0)]
    (h₂ : ∀ z : singularChain Y₂ 3, singularChainBoundary Y₂ 3 z = 0 →
      ∃ c : singularChain Y₂ 4, singularChainBoundary Y₂ 4 c = z)
    (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (z' : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₂)).app (op ⦋2⦌)) y₂))
    (z'' : ChainBetween
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₂)).app (op ⦋2⦌)) y₂))
    (h : z''.chain = z.chain + z'.chain) :
    P.cycleChainAction ω hω z'' = P.cycleChainAction ω hω z' ∘ₗ P.cycleChainAction ω hω z := by
  obtain ⟨S⟩ := P.nonempty_points
  refine LinearMap.ext fun l => line_ext (P.pullback ι₂) ω y₂ (P.pullbackPoints ι₂ S) ?_
  rw [P.chainAction_apply h₀ h₂ hω z'' S l, LinearMap.comp_apply,
    P.chainAction_apply h₁ h₂ hω z' S, P.chainAction_apply h₀ h₁ hω z S l, h, chainWeight_add,
    Circle.coe_mul]
  ring

include h₀ in
/-- **The action of the zero chain**, from an end to itself, is the identity of the
line: a cylinder of height zero. -/
theorem chainAction_eq_id
    {z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)}
    (h : z.chain = 0) : P.cycleChainAction ω hω z = LinearMap.id := by
  obtain ⟨S⟩ := P.nonempty_points
  refine LinearMap.ext fun l => line_ext (P.pullback ι₀) ω y₀ (P.pullbackPoints ι₀ S) ?_
  rw [P.chainAction_apply h₀ h₀ hω z S l, h, chainWeight_zero, Circle.coe_one, one_mul]
  rfl

end Surface

section Properties

/-- The action depends on the chain only through the numbers `⟨P^*ω(S), z⟩`. -/
theorem chainAction_congr
    {z z' : ChainBetween
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)}
    (h : ∀ S, P.chainWeight ω S z.chain = P.chainWeight ω S z'.chain) :
    P.cycleChainAction ω hω z = P.cycleChainAction ω hω z' := by
  unfold cycleChainAction
  simp only [h]

/-- **The action depends only on the class of the chain relative to its boundary**:
for a `3`-cocycle, two chains between the same cycles that differ by a boundary have the same
action. -/
theorem chainAction_eq_of_chain_eq_add (hω : groupCohomology.IsMulCocycle₃B ω)
    {z z' : ChainBetween
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)}
    (c : singularChain X 4) (h : z'.chain = z.chain + singularChainBoundary X 4 c) :
    P.cycleChainAction ω hω z' = P.cycleChainAction ω hω z :=
  P.chainAction_congr fun S => by
    rw [h, chainWeight_add, P.chainWeight_singularChainBoundary S hω, mul_one]

/-- **The default.**  When some singular `3`-cycle of one of the two ends is not a boundary,
the action of a chain is the zero map. -/
theorem chainAction_eq_zero
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (h : ¬((∀ c : singularChain Y₀ 3, singularChainBoundary Y₀ 3 c = 0 →
        ∃ b : singularChain Y₀ 4, singularChainBoundary Y₀ 4 b = c) ∧
      ∀ c : singularChain Y₁ 3, singularChainBoundary Y₁ 3 c = 0 →
        ∃ b : singularChain Y₁ 4, singularChainBoundary Y₁ 4 b = c)) :
    P.cycleChainAction ω hω z = 0 :=
  dif_neg h

end Properties

section Naturality

variable {P}

/-- The value of the image of an element of a line under the map induced by a morphism of
bundles. -/
theorem lineBundle_map_apply {Y : Type u} [TopologicalSpace Y] {y : singularChain Y 2}
    [Fact (singularChainBoundary Y 2 y = 0)] {Q Q' : PrincipalBundleB Γ Y} (φ : Q ⟶ Q')
    (l : (cycleLineBundle ω hω y).obj Q)
    (S : ∀ x, Q'.proj ⁻¹' {x}) (c : homologousChains y) :
    ((cycleLineBundle ω hω y).map φ l).1 S c = l.1 ((inv φ).mapPoints S) c :=
  rfl

/-- An isomorphism of bundles carries a unitary map with the defining property of the action of
a chain for one bundle to such a map for the other. -/
theorem IsChainAction.hom {P' : PrincipalBundleB Γ X} (φ : P ⟶ P')
    {z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁)}
    {A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}
    (hA : P.IsChainAction ω hω z A) :
    P'.IsChainAction ω hω z
      ((show (cycleLineBundle ω hω y₀).obj (P'.pullback ι₀) ≃ₗᵢ[ℂ]
          (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) from
          (cycleLineBundle ω hω y₀).map ((inv φ).pullback ι₀)).trans
        (A.trans (show (cycleLineBundle ω hω y₁).obj (P.pullback ι₁) ≃ₗᵢ[ℂ]
          (cycleLineBundle ω hω y₁).obj (P'.pullback ι₁) from
          (cycleLineBundle ω hω y₁).map (φ.pullback ι₁)))) := by
  intro S' l'
  have h1 : (inv (φ.pullback ι₁)).mapPoints (P'.pullbackPoints ι₁ S') =
      P.pullbackPoints ι₁ ((inv φ).mapPoints S') := by
    rw [inv_pullback, pullback_mapPoints]
  have h0 : (inv ((inv φ).pullback ι₀)).mapPoints (P.pullbackPoints ι₀ ((inv φ).mapPoints S')) =
      P'.pullbackPoints ι₀ S' := by
    rw [inv_pullback, pullback_mapPoints, IsIso.inv_inv, mapPoints_mapPoints_inv]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  refine (lineBundle_map_apply (φ.pullback ι₁) _ _ _).trans ?_
  rw [h1]
  refine (hA ((inv φ).mapPoints S') _).trans ?_
  rw [← chainWeight_mapPoints φ ω ((inv φ).mapPoints S') z.chain, mapPoints_mapPoints_inv]
  refine congrArg (_ * ·) ?_
  refine (lineBundle_map_apply ((inv φ).pullback ι₀) l' _ _).trans ?_
  rw [h0]

/-- **Naturality of the action of a chain.**  An isomorphism of bundles over `X` carries the
action of a chain for one bundle to that for the other, through the unitary maps of the lines of
the pull-backs to the two ends. -/
theorem chainAction_hom {P' : PrincipalBundleB Γ X} (φ : P ⟶ P')
    (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    P'.cycleChainAction ω hω z ((cycleLineBundle ω hω y₀).map (φ.pullback ι₀) l) =
      (cycleLineBundle ω hω y₁).map (φ.pullback ι₁) (P.cycleChainAction ω hω z l) := by
  by_cases h : (∀ c : singularChain Y₀ 3, singularChainBoundary Y₀ 3 c = 0 →
      ∃ b : singularChain Y₀ 4, singularChainBoundary Y₀ 4 b = c) ∧
    ∀ c : singularChain Y₁ 3, singularChainBoundary Y₁ 3 c = 0 →
      ∃ b : singularChain Y₁ 4, singularChainBoundary Y₁ 4 b = c
  · obtain ⟨A, hA, hAeq⟩ := P.exists_isChainAction_chainAction_eq h.1 h.2 hω z
    rw [(hA.hom φ).chainAction_eq h.1 h.2, hAeq]
    change (cycleLineBundle ω hω y₁).map (φ.pullback ι₁) (A ((cycleLineBundle ω hω y₀).map
      ((inv φ).pullback ι₀) ((cycleLineBundle ω hω y₀).map (φ.pullback ι₀) l))) = _
    have h1 : φ.pullback ι₀ ≫ (inv φ).pullback ι₀ = 𝟙 (P.pullback ι₀) := by
      rw [← inv_pullback, IsIso.hom_inv_id]
    have h2 : (cycleLineBundle ω hω y₀).map ((inv φ).pullback ι₀)
        ((cycleLineBundle ω hω y₀).map (φ.pullback ι₀) l) = l := by
      have h3 := congrArg (fun f : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ⟶
        (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) => (show (cycleLineBundle ω hω y₀).obj
          (P.pullback ι₀) ≃ₗᵢ[ℂ] (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) from f) l)
        (((cycleLineBundle ω hω y₀).map_comp (φ.pullback ι₀) ((inv φ).pullback ι₀)).symm.trans
          ((congrArg (cycleLineBundle ω hω y₀).map h1).trans ((cycleLineBundle ω hω y₀).map_id _)))
      exact h3
    rw [h2]
    rfl
  · rw [P'.chainAction_eq_zero z h, P.chainAction_eq_zero z h, LinearMap.zero_apply,
      LinearMap.zero_apply]
    exact (map_zero (show (cycleLineBundle ω hω y₁).obj (P.pullback ι₁) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P'.pullback ι₁) from
      (cycleLineBundle ω hω y₁).map (φ.pullback ι₁))).symm

end Naturality

end PrincipalBundleB

end FiniteGauge
