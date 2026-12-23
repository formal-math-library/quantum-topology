/-
Tests for the action of a principal bundle over a manifold with boundary, a linear map between
the lines of the bundle over the two ends.
-/
import Canon.Bordism.FundamentalChain
import Canon.Bordism.FundamentalClass
import Canon.FiniteGauge.BoundaryAction
import Canon.Lemmas.AlgebraicTopology.SurfaceCycle
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.FiniteGauge.TorusChainWeight
import Canon.Lemmas.FiniteGauge.TransgressionSphere
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.Triangulation.ChainBetween
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# Tests for `FiniteGauge.PrincipalBundleB.chainAction`

The lines are those of `FiniteGauge.cycleLineBundle` at base cycles `y₀` of `Y₀` and `y₁` of `Y₁`: an
element is a function of a choice of a point in every fibre and of a cycle homologous to the
base cycle.  The image of a chain `y` under a map `ι` is written `singularChainPush 2 ι y`.  The
tests that need elements of the lines assume that the base chains are cycles and that every
singular `3`-cycle of an end is a boundary (`AlgebraicTopology.IsSurfaceCycle`), which holds for
closed surfaces, for the empty space and for the boundary of a simplex.  For closed oriented
surfaces with fundamental cycles these lines and this map are `FiniteGauge.lineBundle` and
`FiniteGauge.PrincipalBundleB.chainAction`; there the rule, gluing and the functoriality of the
lines under maps of surfaces that carry fundamental cycle to fundamental cycle hold outright,
as do the functoriality, orientation, additivity and gluing along cuts of the action, its triviality for the cocycle
`1` and its values on closed `3`-manifolds.

* The rule of the action for all choices of points at once
  (`FiniteGauge.PrincipalBundleB.IsChainAction`): at most one unitary map has it; the opposite
  of a map with the rule does not have it.
* The values: for cycles of ends whose `3`-cycles bound, the values of the action at the
  choices of points induced by any choice `S` and the base cycles are the numbers of the chain,
  on a chain of one singular simplex `ω` of the transports along the edges `01`, `12`, `23`.
  So the action does not depend on the choice of points in its definition: a linear map with
  the rule for one choice of points is the action, the action is a unitary map with the rule
  for every choice, and it is the only one.  At another cycle of the outgoing end, homologous
  to the base cycle, the value is the number of the chain extended by a chain that joins the
  base cycle to it: Freed and Quinn's multiplication by `e^{2πi α(a)}` for a chain `a` from
  one cycle to the other.
* The action has unit norm: it preserves the norms and the inner products of the hermitian
  lines of the two ends, and is bijective.
* The functor of the category of cycles: the zero chain acts as the identity, the sum of two
  chains as the composite, the opposite chain as the inverse; adding a boundary to the chain
  does not change the action.
* Stokes' theorem: the boundary of a singular `4`-chain acts as the identity; for a cocycle that
  is the coboundary of a function of two group elements the action depends only on the two ends
  of the chain.
* Additivity: adding a `3`-cycle to the chain, as for the disjoint union with a closed
  manifold, multiplies the action by the number of the cycle.
* Functoriality: the action of the pull-back of a bundle along a map of the base is the
  multiplication by the number of the bundle on the image of the chain.
* The source's element of the line of the boundary: when the incoming end is empty, the action
  is an element of unit norm of the line of the outgoing end, whose value at the points induced
  by any choice of points and at the boundary of the chain is the number of the chain.  For a
  bordism between closed oriented surfaces with fundamental cycles, the action of a chain that
  represents the fundamental class of the bordism does not depend on the chain and has unit
  norm; it is the exponentiated action of the bundle over the compact oriented `3`-manifold
  with boundary, and for an empty incoming end the element of the line of its boundary.  For
  any two ends it is the map given by one element of unit norm of the line of the whole
  boundary `Y₀ ⊔ Y₁` at the cycle `y₁ - y₀`.
* The default: when some singular `3`-cycle of an end is not a boundary, the action is `0`;
  this does not occur for the ends of a bordism between closed oriented surfaces.
* Naturality: an isomorphism of bundles carries the action for one bundle to that for the
  other.
* The closed case: for empty ends and the cycle of an oriented triangulation the action is the
  multiplication by the action `⟨P^*ω, [X]⟩` of the bundle on the closed manifold; on the torus
  `ℝ³ / ℤ³`, for a bundle with the group `(ℤ / 3)³`, the action of the cube is the
  multiplication by `exp (2 * π * I / 3)`; for every bundle over the torus it is the
  multiplication by the product of the cocycle at the transports along the three coordinate
  loops, over their six orders, with signs.
* An example with boundary, the `3`-ball with its boundary sphere: for a bundle with a
  continuous section the action of the identity simplex has the value `ω` of the quotients of
  the values of a function at the vertices, at the section moved by the function; for the group
  of order two and its non-trivial `3`-cocycle it takes opposite values at two choices of
  points, so it is not a number.
-/

namespace FiniteGauge

universe u v

open CategoryTheory Simplicial Opposite AlgebraicTopology PrincipalBundleB TriangulationB

variable {Γ : Type v} [Group Γ] {X Y₀ Y₁ Y₂ : Type u} [TopologicalSpace X] [TopologicalSpace Y₀]
  [TopologicalSpace Y₁] [TopologicalSpace Y₂] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {ι₂ : C(Y₂, X)}
  {y₀ : singularChain Y₀ 2} {y₁ : singularChain Y₁ 2} {y₂ : singularChain Y₂ 2}

section Property

variable [Fact (singularChainBoundary Y₀ 2 y₀ = 0)] [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
  {P : PrincipalBundleB Γ X} {ω : Γ → Γ → Γ → Circle}
  {hω : groupCohomology.IsMulCocycle₃B ω}
  {z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁)}
  {A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ] (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}

/-- At most one unitary map has the defining property. -/
theorem isChainAction_unique
    {B : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}
    (hA : P.IsChainAction ω hω z A) (hB : P.IsChainAction ω hω z B) : A = B :=
  hA.eq hB

end Property

section Phase

variable [hy₀ : IsSurfaceCycle y₀] [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
  {P : PrincipalBundleB Γ X} {ω : Γ → Γ → Γ → Circle}
  {hω : groupCohomology.IsMulCocycle₃B ω}
  {z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁)}
  {A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ] (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}

/-- Something that fails: when the base chain of the incoming end is a cycle and every singular
`3`-cycle of that end is a boundary, the opposite of a unitary map with the defining property
does not have it; the action is determined with its phase. -/
theorem not_isChainAction_neg (hA : P.IsChainAction ω hω z A) :
    ¬ P.IsChainAction ω hω z (A.trans (LinearIsometryEquiv.neg ℂ)) := by
  intro hB
  obtain ⟨S⟩ := P.nonempty_points
  obtain ⟨l, hl⟩ := (P.pullback ι₀).exists_line_apply hω y₀ hy₀.1 hy₀.2 (P.pullbackPoints ι₀ S) 1
  have h1 : ((A l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S)
        (homologousChains.base y₁) =
      (P.chainWeight ω S z.chain : ℂ) * l.1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀) :=
    hA S l
  have h2 : -((A l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S)
        (homologousChains.base y₁) =
      (P.chainWeight ω S z.chain : ℂ) * l.1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀) :=
    hB S l
  rw [hl, mul_one] at h1 h2
  rw [h1] at h2
  exact Circle.coe_ne_zero _ (by linear_combination (-1 / 2 : ℂ) * h2)

end Phase

section Value

variable [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁]
  (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  (hω : groupCohomology.IsMulCocycle₃B ω)
  (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))

/-- Over ends whose singular `3`-cycles are boundaries, the action is the unitary map with the
rule for all choices of points. -/
theorem chainAction_eq_of_isChainAction
    {A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁)}
    (hA : P.IsChainAction ω hω z A) (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    P.cycleChainAction ω hω z l = A l := by
  rw [hA.chainAction_eq hy₀.2 hy₁.2]
  rfl

end Value

section Existence

variable [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁]
  (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  (hω : groupCohomology.IsMulCocycle₃B ω)
  (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))

/-- For a `3`-cocycle, cycles `y₀`, `y₁` of two ends whose singular `3`-cycles are boundaries
and a chain between their images, exactly one unitary map of the lines has the rule of the
action for all choices of points. -/
theorem existsUnique_isChainAction_of_cycles : ∃! A, P.IsChainAction ω hω z A :=
  P.existsUnique_isChainAction hy₀.2 hy₁.2 hω z

/-- The action is this map: for a `3`-cocycle, cycles of ends whose singular `3`-cycles are
boundaries and a chain between their images, the action is a unitary map of the lines, and it
has the rule for all choices of points. -/
theorem exists_isChainAction_eq_chainAction :
    ∃ A : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
        (cycleLineBundle ω hω y₁).obj (P.pullback ι₁),
      P.IsChainAction ω hω z A ∧ ∀ l, P.cycleChainAction ω hω z l = A l := by
  obtain ⟨A, hA, -⟩ := P.existsUnique_isChainAction hy₀.2 hy₁.2 hω z
  exact ⟨A, hA, fun l => chainAction_eq_of_isChainAction P hω z hA l⟩

/-- Something that fails: a unitary map of the lines that is the opposite of the action does
not have the defining property. -/
theorem not_isChainAction_of_eq_neg_chainAction
    (B : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₁).obj (P.pullback ι₁))
    (hB : ∀ l, B l = -(P.cycleChainAction ω hω z l)) : ¬ P.IsChainAction ω hω z B := by
  obtain ⟨A, hA, -⟩ := P.existsUnique_isChainAction hy₀.2 hy₁.2 hω z
  have hBA : B = A.trans (LinearIsometryEquiv.neg ℂ) := LinearIsometryEquiv.ext fun l => by
    rw [hB, chainAction_eq_of_isChainAction P hω z hA l]
    rfl
  rw [hBA]
  exact not_isChainAction_neg hA

/-- The values of the action: the image of an element `l` of the line over the incoming end
takes, at the choice of points induced by `S` over the outgoing end and the base cycle `y₁`,
the value `⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)`, for every choice `S` of a point in every fibre of the
bundle: the rule of the definition does not depend on the choice of points. -/
theorem chainAction_apply_pullbackPoints (S : ∀ x, P.proj ⁻¹' {x})
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S)
        (homologousChains.base y₁) =
      (P.chainWeight ω S z.chain : ℂ) *
        (l : (P.pullback ι₀).line ω y₀).1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀) :=
  P.chainAction_apply hy₀.2 hy₁.2 hω z S l

/-- The choice of points in the definition is harmless: a linear map of the lines with the rule
`(B l) (S|Y₁, y₁) = ⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)` for one choice `S` of a point in every fibre,
whichever it is, is the action. -/
theorem eq_chainAction_of_apply_pullbackPoints (S : ∀ x, P.proj ⁻¹' {x})
    (B : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀) →ₗ[ℂ] (cycleLineBundle ω hω y₁).obj (P.pullback ι₁))
    (hB : ∀ l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀),
      ((B l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) =
        (P.chainWeight ω S z.chain : ℂ) *
          (l : (P.pullback ι₀).line ω y₀).1 (P.pullbackPoints ι₀ S)
            (homologousChains.base y₀)) :
    B = P.cycleChainAction ω hω z :=
  LinearMap.ext fun l => line_ext (P.pullback ι₁) ω y₁ (P.pullbackPoints ι₁ S)
    ((hB l).trans (P.chainAction_apply hy₀.2 hy₁.2 hω z S l).symm)

/-- The values on a singular simplex: if the chain is one singular simplex `σ`, the image of
`l` takes, at the choice of points induced by `S` over the outgoing end, the value `ω` of the
transports of the bundle along the edges `01`, `12`, `23` of `σ` relative to `S`, times the
value of `l` at the points induced by `S` over the incoming end, both at the base cycles. -/
theorem chainAction_apply_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌)
    (hz : z.chain = Finsupp.single σ 1) (S : ∀ x, P.proj ⁻¹' {x})
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S)
        (homologousChains.base y₁) =
      (ω (P.transport S (SingularSimplex.vertexPath σ 0 1))
        (P.transport S (SingularSimplex.vertexPath σ 1 2))
        (P.transport S (SingularSimplex.vertexPath σ 2 3)) : ℂ) *
        (l : (P.pullback ι₀).line ω y₀).1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀) := by
  rw [P.chainAction_apply hy₀.2 hy₁.2 hω z S l, hz, chainWeight_single, zpow_one]

/-- The values at any cycle of the outgoing end, the multiplication by the number of a chain
from one cycle to the other: if `c₁` is homologous to `y₁`, being `y₁` plus the boundary of
`a₁`, then the image of `l` takes at `S|Y₁` and `c₁` the value
`⟨(P|Y₁)^*ω(S|Y₁), a₁⟩ * ⟨P^*ω(S), z⟩ * l (S|Y₀, y₀)`: the number of the chain `z` extended by
`a₁` in `Y₁`, a chain from `y₀` to `c₁`. -/
theorem chainAction_apply_cycles (S : ∀ x, P.proj ⁻¹' {x})
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) (c₁ : homologousChains y₁)
    (a₁ : singularChain Y₁ 3)
    (hc₁ : (c₁ : singularChain Y₁ 2) = y₁ + singularChainBoundary Y₁ 3 a₁) :
    ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S) c₁ =
      ((P.pullback ι₁).chainWeight ω (P.pullbackPoints ι₁ S) a₁ : ℂ) *
        ((P.chainWeight ω S z.chain : ℂ) *
          (l : (P.pullback ι₀).line ω y₀).1 (P.pullbackPoints ι₀ S)
            (homologousChains.base y₀)) := by
  rw [← P.chainAction_apply hy₀.2 hy₁.2 hω z S l]
  exact ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).2.1
    (P.pullbackPoints ι₁ S) (homologousChains.base y₁) c₁ a₁ hc₁

/-- The action has unit norm: it preserves the norms of the hermitian lines. -/
theorem norm_chainAction (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    ‖P.cycleChainAction ω hω z l‖ = ‖l‖ :=
  P.norm_chainAction_apply hy₀.2 hy₁.2 hω z l

/-- The action preserves the inner products of the hermitian lines. -/
theorem inner_chainAction (l l' : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    inner ℂ (P.cycleChainAction ω hω z l) (P.cycleChainAction ω hω z l') = inner ℂ l l' := by
  obtain ⟨A, hA, -⟩ := P.existsUnique_isChainAction hy₀.2 hy₁.2 hω z
  rw [hA.chainAction_eq hy₀.2 hy₁.2]
  exact A.inner_map_map l l'

/-- The action is a bijection of the line of the incoming end onto the line of the outgoing
end. -/
theorem chainAction_bijective : Function.Bijective (P.cycleChainAction ω hω z) :=
  P.bijective_chainAction hy₀.2 hy₁.2 hω z

end Existence

section Functor

variable (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  (hω : groupCohomology.IsMulCocycle₃B ω)

/-- The zero chain, from a cycle to itself, acts as the identity of the line: the identity
morphism of the category of cycles, a cylinder of height zero. -/
theorem chainAction_refl (ι₀ : C(Y₀, X)) (y₀ : singularChain Y₀ 2) [hy₀ : IsSurfaceCycle y₀] :
    P.cycleChainAction ω hω (ChainBetween.refl (singularChainPush 2 ι₀ y₀)) = LinearMap.id :=
  P.chainAction_eq_id hy₀.2 rfl

/-- Composition: the sum of a chain from `y₀` to `y₁` and a chain from `y₁` to `y₂` acts as the
composite of the actions of the two chains. -/
theorem chainAction_trans [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁]
    [hy₂ : IsSurfaceCycle y₂]
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (z' : ChainBetween (singularChainPush 2 ι₁ y₁) (singularChainPush 2 ι₂ y₂)) :
    P.cycleChainAction ω hω (z.trans z') = P.cycleChainAction ω hω z' ∘ₗ P.cycleChainAction ω hω z :=
  P.chainAction_eq_comp hy₀.2 hy₁.2 hy₂.2 hω z z' (z.trans z') rfl

/-- The opposite chain, from `y₁` back to `y₀`, undoes the action of the chain. -/
theorem chainAction_symm_comp [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁]
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁)) :
    P.cycleChainAction ω hω z.symm ∘ₗ P.cycleChainAction ω hω z = LinearMap.id := by
  rw [← P.chainAction_eq_comp hy₀.2 hy₁.2 hy₀.2 hω z z.symm
    (ChainBetween.refl (singularChainPush 2 ι₀ y₀))
    (by rw [ChainBetween.refl_chain, ChainBetween.symm_chain, add_neg_cancel])]
  exact P.chainAction_eq_id hy₀.2 rfl

/-- The action depends only on the class of the chain relative to its boundary: adding a
boundary to the chain does not change it. -/
theorem chainAction_addBoundary [Fact (singularChainBoundary Y₀ 2 y₀ = 0)]
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (c : singularChain X 4) :
    P.cycleChainAction ω hω (z.addBoundary c) = P.cycleChainAction ω hω z :=
  P.chainAction_eq_of_chain_eq_add hω c rfl

end Functor

section Stokes

variable (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
  (hω : groupCohomology.IsMulCocycle₃B ω)

/-- Stokes' theorem for a boundary: the boundary of a singular `4`-chain, a chain from a cycle
to itself, acts as the identity of the line. -/
theorem chainAction_refl_addBoundary (ι₀ : C(Y₀, X)) (y₀ : singularChain Y₀ 2)
    [IsSurfaceCycle y₀] (c : singularChain X 4) :
    P.cycleChainAction ω hω ((ChainBetween.refl (singularChainPush 2 ι₀ y₀)).addBoundary c) =
      LinearMap.id :=
  (chainAction_addBoundary P hω _ c).trans (chainAction_refl P hω ι₀ y₀)

/-- Stokes' theorem for a coboundary: when the cocycle is the coboundary of a function `ψ` of
two group elements, the action of a chain depends only on its two ends, not on the chain
between them; the number of the chain is the number of `ψ` on its boundary. -/
theorem chainAction_coboundary_eq [Fact (singularChainBoundary Y₀ 2 y₀ = 0)]
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)] (ψ : Γ → Γ → Circle)
    (h : groupCohomology.IsMulCocycle₃B fun a b c =>
      ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹)
    (z z' : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁)) :
    P.cycleChainAction (fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹) h z =
      P.cycleChainAction (fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹) h z' :=
  P.chainAction_congr fun S => by
    rw [chainWeight, chainWeight, charCochain_eq_cochain₃,
      ← (P.toPathTransport S).singularCoboundary_cochain₂ ψ,
      linearCombination_singularCoboundary_eq (R := ℤ),
      linearCombination_singularCoboundary_eq (R := ℤ), z.boundary_eq, z'.boundary_eq]

variable [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁]

/-- Additivity for a closed component: adding a singular `3`-chain `c` to the chain without
changing its two ends, so that `c` is a cycle, as for the disjoint union with a closed oriented
`3`-manifold, multiplies the action by the number `⟨P^*ω(S), c⟩` of the cycle: the action of
the bundle on the closed manifold. -/
theorem chainAction_add_cycle
    (z z' : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (c : singularChain X 3) (hz : z'.chain = z.chain + c) (S : ∀ x, P.proj ⁻¹' {x}) :
    P.cycleChainAction ω hω z' = (P.chainWeight ω S c : ℂ) • P.cycleChainAction ω hω z := by
  refine LinearMap.ext fun l => line_ext (P.pullback ι₁) ω y₁ (P.pullbackPoints ι₁ S) ?_
  refine (P.chainAction_apply hy₀.2 hy₁.2 hω z' S l).trans ?_
  rw [hz, chainWeight_add, Circle.coe_mul, mul_comm (P.chainWeight ω S z.chain : ℂ), mul_assoc,
    ← P.chainAction_apply hy₀.2 hy₁.2 hω z S l]
  rfl

/-- Functoriality: for a map `f` from `X` to a space `X'` and a bundle `P'` over `X'`, the
action of the pull-back of `P'` along `f` on a chain `z` of `X` is the multiplication by the
number of `P'` on the image of `z` under `f`, at the points that a choice `S'` of a point in
every fibre of `P'` induces. -/
theorem chainAction_pullback_apply {X' : Type u} [TopologicalSpace X'] (f : C(X, X'))
    (P' : PrincipalBundleB Γ X')
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (S' : ∀ x, P'.proj ⁻¹' {x}) (l : (cycleLineBundle ω hω y₀).obj ((P'.pullback f).pullback ι₀)) :
    (((P'.pullback f).cycleChainAction ω hω z l : ((P'.pullback f).pullback ι₁).line ω y₁)).1
        ((P'.pullback f).pullbackPoints ι₁ (P'.pullbackPoints f S'))
        (homologousChains.base y₁) =
      (P'.chainWeight ω S' (singularChainPush 3 f z.chain) : ℂ) *
        (l : ((P'.pullback f).pullback ι₀).line ω y₀).1
          ((P'.pullback f).pullbackPoints ι₀ (P'.pullbackPoints f S'))
          (homologousChains.base y₀) := by
  rw [(P'.pullback f).chainAction_apply hy₀.2 hy₁.2 hω z _ l, chainWeight_pullback]

end Stokes

section Element

/-- The source's form of the action, an element of the line of the boundary.  When the incoming
end is empty, so that the boundary of the chain `z` is the cycle `y₁` of the outgoing end and
the line of the incoming end is `ℂ`, the action is an element `e` of unit norm of the line of
the restriction of the bundle to the boundary: for every choice `S` of a point in every fibre,
the value of `e` at the points induced by `S` and at the boundary `y₁` of the chain is the
number `⟨P^*ω(S), z⟩` of the chain, and the action sends `l` to `e` times the one value
of `l`. -/
theorem exists_chainAction_eq_smul_of_isEmpty [IsEmpty Y₀] [hy₁ : IsSurfaceCycle y₁]
    (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁)) :
    ∃ e : (cycleLineBundle ω hω y₁).obj (P.pullback ι₁), ‖e‖ = 1 ∧
      (∀ S : ∀ x, P.proj ⁻¹' {x},
        (e : (P.pullback ι₁).line ω y₁).1 (P.pullbackPoints ι₁ S) (homologousChains.base y₁) =
          (P.chainWeight ω S z.chain : ℂ)) ∧
      ∀ (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀))
        (S₀ : ∀ y, (P.pullback ι₀).proj ⁻¹' {y}) (c₀ : homologousChains y₀),
        P.cycleChainAction ω hω z l = (l : (P.pullback ι₀).line ω y₀).1 S₀ c₀ • e := by
  have hy₀ := isSurfaceCycle_of_isEmpty y₀
  obtain ⟨S⟩ := P.nonempty_points
  have hS₀ : ∀ S₀ : ∀ y, (P.pullback ι₀).proj ⁻¹' {y}, S₀ = P.pullbackPoints ι₀ S :=
    fun S₀ => funext fun y => (IsEmpty.false y).elim
  have hc₀ : ∀ c₀ : homologousChains y₀, c₀ = homologousChains.base y₀ := fun c₀ =>
    have := isEmpty_singularSimplex (X := Y₀) 2
    Subtype.ext (Subsingleton.elim _ _)
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀),
      (l₁ : (P.pullback ι₀).line ω y₀).1 (P.pullbackPoints ι₀ S) (homologousChains.base y₀) = 1 :=
    (P.pullback ι₀).exists_line_apply hω y₀ hy₀.1 hy₀.2 (P.pullbackPoints ι₀ S) 1
  have he : ∀ S' : ∀ x, P.proj ⁻¹' {x},
      ((P.cycleChainAction ω hω z l₁ : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S')
        (homologousChains.base y₁) = (P.chainWeight ω S' z.chain : ℂ) := fun S' =>
    (P.chainAction_apply hy₀.2 hy₁.2 hω z S' l₁).trans <| (congrArg (_ * ·) <|
      (congrArg (fun T => (l₁ : (P.pullback ι₀).line ω y₀).1 T (homologousChains.base y₀))
        (hS₀ (P.pullbackPoints ι₀ S'))).trans hl₁).trans (mul_one _)
  refine ⟨P.cycleChainAction ω hω z l₁, ?_, he, fun l S₀ c₀ => ?_⟩
  · exact (P.norm_chainAction_apply hy₀.2 hy₁.2 hω z l₁).trans
      (((P.pullback ι₀).norm_lineSpace ω y₀ l₁ (P.pullbackPoints ι₀ S)
        (homologousChains.base y₀)).trans ((congrArg norm hl₁).trans norm_one))
  · refine line_ext (P.pullback ι₁) ω y₁ (P.pullbackPoints ι₁ S) ?_
    refine (P.chainAction_apply hy₀.2 hy₁.2 hω z S l).trans ?_
    cases hS₀ S₀
    cases hc₀ c₀
    exact (mul_comm _ _).trans (congrArg (_ * ·) (he S).symm)

/-- For cycles as on surfaces `y₀` and `y₁` of two spaces, the chain `y₁ - y₀` of their disjoint
union is one: the boundary of a piece of space between the two, with the orientation of the
first reversed. -/
theorem isSurfaceCycle_inr_sub_inl [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁] :
    IsSurfaceCycle (singularChainPush 2 (ContinuousMap.sumInr : C(Y₁, Y₀ ⊕ Y₁)) y₁ -
      singularChainPush 2 (ContinuousMap.sumInl : C(Y₀, Y₀ ⊕ Y₁)) y₀) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [map_sub, singularChainBoundary_singularChainPush 2,
      singularChainBoundary_singularChainPush 2, hy₀.1, hy₁.1, map_zero, map_zero, sub_zero]
  · obtain ⟨c₀, c₁, rfl⟩ := exists_singularChainPush_inl_add_inr 3 c
    rw [map_add, singularChainBoundary_singularChainPush 3,
      singularChainBoundary_singularChainPush 3] at hc
    obtain ⟨h₀, h₁⟩ := (singularChainPush_inl_add_inr_inj 2 (d₁ := 0) (d₂ := 0)).1
      (hc.trans (by rw [map_zero, map_zero, add_zero]))
    obtain ⟨b₀, hb₀⟩ := hy₀.2 c₀ h₀
    obtain ⟨b₁, hb₁⟩ := hy₁.2 c₁ h₁
    exact ⟨singularChainPush 4 ContinuousMap.sumInl b₀ + singularChainPush 4 ContinuousMap.sumInr b₁,
      by rw [map_add, singularChainBoundary_singularChainPush 4,
        singularChainBoundary_singularChainPush 4, hb₀, hb₁]⟩

/-- **The element of the line of the whole boundary, for any two ends.**  The boundary is the
disjoint union `Y₀ ⊔ Y₁`, mapped to `X` by `ι₀` and `ι₁`, with the cycle `y₁ - y₀`, in which the
incoming end is reversed.  Exactly one element `e` of the line of the restriction of `P` to the
boundary has, for every choice `S` of a point in every fibre, the number `⟨P^*ω(S), z⟩` of the
chain as its value at the points induced by `S` and at this cycle; it has unit norm, and the
action is the map that it gives: the value of the image of `l` on the outgoing end is the value
of `e` times the value of `l` on the incoming end. -/
theorem existsUnique_boundaryElement [hy₀ : IsSurfaceCycle y₀] [hy₁ : IsSurfaceCycle y₁]
    (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (ι : C(Y₀ ⊕ Y₁, X)) (h₀ : ι.comp ContinuousMap.sumInl = ι₀)
    (h₁ : ι.comp ContinuousMap.sumInr = ι₁) :
    haveI := isSurfaceCycle_inr_sub_inl (y₀ := y₀) (y₁ := y₁)
    ∃! e : (cycleLineBundle ω hω (singularChainPush 2 (ContinuousMap.sumInr : C(Y₁, Y₀ ⊕ Y₁)) y₁ -
        singularChainPush 2 (ContinuousMap.sumInl : C(Y₀, Y₀ ⊕ Y₁)) y₀)).obj (P.pullback ι),
      ‖e‖ = 1 ∧ ∀ S : ∀ x, P.proj ⁻¹' {x},
        (e : (P.pullback ι).line ω _).1 (P.pullbackPoints ι S) (homologousChains.base _) =
            (P.chainWeight ω S z.chain : ℂ) ∧
          ∀ l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀),
            ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 (P.pullbackPoints ι₁ S)
                (homologousChains.base y₁) =
              (e : (P.pullback ι).line ω _).1 (P.pullbackPoints ι S) (homologousChains.base _) *
                (l : (P.pullback ι₀).line ω y₀).1 (P.pullbackPoints ι₀ S)
                  (homologousChains.base y₀) := by
  have := isSurfaceCycle_inr_sub_inl (y₀ := y₀) (y₁ := y₁)
  let ιe : C(PEmpty.{u + 1}, X) := ⟨fun x => x.elim, continuous_of_discreteTopology⟩
  let z' : ChainBetween (singularChainPush 2 ιe 0)
      (singularChainPush 2 ι
        (singularChainPush 2 (ContinuousMap.sumInr : C(Y₁, Y₀ ⊕ Y₁)) y₁ -
          singularChainPush 2 (ContinuousMap.sumInl : C(Y₀, Y₀ ⊕ Y₁)) y₀)) :=
    ⟨z.chain, by rw [z.boundary_eq, map_zero, map_sub, sub_zero, ← singularChainPush_comp,
      ← singularChainPush_comp, h₀, h₁]⟩
  obtain ⟨e, he1, he2, -⟩ := exists_chainAction_eq_smul_of_isEmpty P hω z'
  refine ⟨e, ⟨he1, fun S => ⟨he2 S, fun l => ?_⟩⟩, fun e' he' => ?_⟩
  · exact (P.chainAction_apply hy₀.2 hy₁.2 hω z S l).trans (congrArg (· * _) (he2 S).symm)
  · obtain ⟨S⟩ := P.nonempty_points
    exact line_ext (P.pullback ι) ω _ (P.pullbackPoints ι S)
      ((he'.2 S).1.trans (he2 S).symm)

end Element

section BordismB

/-- **The action of a bundle over a compact oriented `3`-manifold with boundary.**  For a
bordism `W` between closed oriented surfaces with fundamental cycles `y₀`, `y₁` and a bundle
`P` over `W`, the action of a chain that represents the fundamental class of `W` relative to
its boundary, with boundary `y₁ - y₀`, does not depend on that chain: two such chains differ by
a boundary, on which the cocycle integrates to `1`.  This is the source's element of the line
of the restriction of `P` to the boundary of `W`, written as a map from the line of the
incoming end to that of the outgoing end. -/
theorem chainAction_eq_of_fundamentalChain {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z z' : W.FundamentalChain y₀ y₁) :
    P.chainAction ω hω z.toChainBetween = P.chainAction ω hω z'.toChainBetween := by
  obtain ⟨c, hc⟩ := W.exists_boundary_eq_sub z.isFundamentalCycle z'.isFundamentalCycle
    (z.boundary_eq.trans z'.boundary_eq.symm)
  exact (P.chainAction_eq_of_chain_eq_add hω c (by rw [hc]; abel)).symm

/-- For a bordism between closed oriented surfaces with fundamental cycles, exactly one unitary
map has the defining property of the action of a chain that represents the fundamental class
of the bordism. -/
theorem existsUnique_isChainAction_fundamentalChain {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : W.FundamentalChain y₀ y₁) :
    ∃! A, P.IsChainAction ω hω z.toChainBetween A :=
  P.existsUnique_isChainAction (fun _ hc => Y₀.exists_boundary_eq hc)
    (fun _ hc => Y₁.exists_boundary_eq hc) hω z.toChainBetween

/-- For a bordism between closed oriented surfaces the action of a chain that represents its
fundamental class has unit norm: an element of unit norm of the line of the restriction of the
bundle to the boundary. -/
theorem norm_chainAction_fundamentalChain {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : W.FundamentalChain y₀ y₁)
    (l : (lineBundle ω hω y₀).obj (P.pullback W.inEnd)) :
    ‖P.chainAction ω hω z.toChainBetween l‖ = ‖l‖ :=
  P.norm_chainAction_apply (fun _ hc => Y₀.exists_boundary_eq hc)
    (fun _ hc => Y₁.exists_boundary_eq hc) hω z.toChainBetween l

/-- The source's element of the line of the boundary, for a compact oriented `3`-manifold whose
boundary is its outgoing end: a bordism `W` from an empty surface to a closed oriented surface
`Y₁`.  For a bundle `P` over `W`, the action of a chain that represents the fundamental class
of `W` is an element `e` of unit norm of the line of the restriction of `P` to the boundary,
and the value of `e` at the points induced by a choice `S` and the fundamental cycle `y₁` is
the number `⟨P^*ω(S), x⟩` of every chain `x` with boundary `y₁` that represents the fundamental
class of `W`: the section `∂x ↦ e^{2πi α(x)}` of Freed and Quinn, for the pull-back `α` of the
cocycle along the classifying map that `S` gives. -/
theorem exists_chainAction_fundamentalChain_eq_smul {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} [IsEmpty Y₀.carrier] {W : BordismB Y₀ Y₁}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : W.FundamentalChain y₀ y₁) :
    ∃ e : (lineBundle ω hω y₁).obj (P.pullback W.outEnd), ‖e‖ = 1 ∧
      (∀ (x : W.FundamentalChain y₀ y₁) (S : ∀ p, P.proj ⁻¹' {p}),
        (e : (P.pullback W.outEnd).line ω y₁.chain).1 (P.pullbackPoints W.outEnd S)
          (homologousChains.base y₁.chain) = (P.chainWeight ω S x.chain : ℂ)) ∧
      ∀ (l : (lineBundle ω hω y₀).obj (P.pullback W.inEnd))
        (S₀ : ∀ y, (P.pullback W.inEnd).proj ⁻¹' {y}) (c₀ : homologousChains y₀.chain),
        P.chainAction ω hω z.toChainBetween l =
          (l : (P.pullback W.inEnd).line ω y₀.chain).1 S₀ c₀ • e := by
  have hy₀ := isSurfaceCycle_of_isEmpty y₀.chain
  have hy₁ : IsSurfaceCycle y₁.chain := ⟨Fact.out, fun _ hc => Y₁.exists_boundary_eq hc⟩
  obtain ⟨e, he1, he2, he3⟩ := exists_chainAction_eq_smul_of_isEmpty P hω z.toChainBetween
  refine ⟨e, he1, fun x S => ?_, he3⟩
  obtain ⟨e', -, he2', he3'⟩ := exists_chainAction_eq_smul_of_isEmpty P hω x.toChainBetween
  obtain ⟨l, hl⟩ : ∃ l : (lineBundle ω hω y₀).obj (P.pullback W.inEnd),
      (l : (P.pullback W.inEnd).line ω y₀.chain).1 (P.pullbackPoints W.inEnd S)
        (homologousChains.base y₀.chain) = 1 :=
    (P.pullback W.inEnd).exists_line_apply hω y₀.chain hy₀.1 hy₀.2 (P.pullbackPoints W.inEnd S) 1
  have h := he3 l (P.pullbackPoints W.inEnd S) (homologousChains.base y₀.chain)
  have h' := he3' l (P.pullbackPoints W.inEnd S) (homologousChains.base y₀.chain)
  rw [hl, one_smul] at h h'
  rw [← h, show P.cycleChainAction ω hω z.toChainBetween = P.cycleChainAction ω hω x.toChainBetween
    from chainAction_eq_of_fundamentalChain P hω z x, h']
  exact he2' S

/-- The action of a compact oriented `3`-manifold with any boundary, as one element: for a
bordism `W` between closed oriented surfaces and a bundle `P` over `W`, exactly one element `e`
of the line of the restriction of `P` to the whole boundary has as its value, at the points
induced by `S` and at the cycle `y₁ - y₀` of the boundary, the number `⟨P^*ω(S), z⟩` of a chain
`z` that represents the fundamental class of `W`; it has unit norm and the action is the map
that it gives. -/
theorem existsUnique_boundaryElement_fundamentalChain {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : W.FundamentalChain y₀ y₁) :
    let ι : C(Y₀.carrier ⊕ Y₁.carrier, W.carrier) :=
      ⟨Sum.elim W.inEnd W.outEnd, W.inEnd.continuous.sumElim W.outEnd.continuous⟩
    haveI : IsSurfaceCycle y₀.chain := ⟨Fact.out, fun _ hc => Y₀.exists_boundary_eq hc⟩
    haveI : IsSurfaceCycle y₁.chain := ⟨Fact.out, fun _ hc => Y₁.exists_boundary_eq hc⟩
    haveI := isSurfaceCycle_inr_sub_inl (y₀ := y₀.chain) (y₁ := y₁.chain)
    ∃! e : (cycleLineBundle ω hω
        (singularChainPush 2 (ContinuousMap.sumInr : C(Y₁.carrier, Y₀.carrier ⊕ Y₁.carrier))
            y₁.chain -
          singularChainPush 2 (ContinuousMap.sumInl : C(Y₀.carrier, Y₀.carrier ⊕ Y₁.carrier))
            y₀.chain)).obj (P.pullback ι),
      ‖e‖ = 1 ∧ ∀ S : ∀ x, P.proj ⁻¹' {x},
        (e : (P.pullback ι).line ω _).1 (P.pullbackPoints ι S) (homologousChains.base _) =
            (P.chainWeight ω S z.chain : ℂ) ∧
          ∀ l : (lineBundle ω hω y₀).obj (P.pullback W.inEnd),
            ((P.chainAction ω hω z.toChainBetween l : (P.pullback W.outEnd).line ω y₁.chain)).1
                (P.pullbackPoints W.outEnd S) (homologousChains.base y₁.chain) =
              (e : (P.pullback ι).line ω _).1 (P.pullbackPoints ι S) (homologousChains.base _) *
                (l : (P.pullback W.inEnd).line ω y₀.chain).1 (P.pullbackPoints W.inEnd S)
                  (homologousChains.base y₀.chain) :=
  haveI : IsSurfaceCycle y₀.chain := ⟨Fact.out, fun _ hc => Y₀.exists_boundary_eq hc⟩
  haveI : IsSurfaceCycle y₁.chain := ⟨Fact.out, fun _ hc => Y₁.exists_boundary_eq hc⟩
  existsUnique_boundaryElement P hω z.toChainBetween
    ⟨Sum.elim W.inEnd W.outEnd, W.inEnd.continuous.sumElim W.outEnd.continuous⟩
    (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)

/-- Existence: every compact oriented `3`-manifold with boundary, a bordism `W` between closed
oriented surfaces, has for every bundle an action: some chain represents the fundamental class
of `W` between given fundamental cycles of the ends, all such chains act alike, and the map
preserves norms and is a bijection of the two lines. -/
theorem exists_fundamentalChain_chainAction {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁)
    (y₀ : BordismB.FundamentalCycle Y₀) (y₁ : BordismB.FundamentalCycle Y₁)
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    ∃ z : W.FundamentalChain y₀ y₁,
      (∀ z' : W.FundamentalChain y₀ y₁,
        P.chainAction ω hω z'.toChainBetween = P.chainAction ω hω z.toChainBetween) ∧
      (∀ l, ‖P.chainAction ω hω z.toChainBetween l‖ = ‖l‖) ∧
      Function.Bijective (P.chainAction ω hω z.toChainBetween) := by
  obtain ⟨w, hw, hb⟩ :=
    W.exists_isFundamentalCycle_boundary_eq y₀.isFundamentalCycle y₁.isFundamentalCycle
  let z : W.FundamentalChain y₀ y₁ := ⟨⟨w, hb⟩, hw⟩
  exact ⟨z, fun z' => chainAction_eq_of_fundamentalChain P hω z' z,
    norm_chainAction_fundamentalChain P hω z,
    P.bijective_chainAction (fun _ hc => Y₀.exists_boundary_eq hc)
      (fun _ hc => Y₁.exists_boundary_eq hc) hω z.toChainBetween⟩

end BordismB

section Surfaces

variable {G : Type} [Group G] {Z : Type} [TopologicalSpace Z]
  {M₀ M₁ M₂ : BordismB.ClosedOrientedManifold 2}
  {j₀ : C(M₀.carrier, Z)} {j₁ : C(M₁.carrier, Z)} {j₂ : C(M₂.carrier, Z)}
  {m₀ : BordismB.FundamentalCycle M₀} {m₁ : BordismB.FundamentalCycle M₁}
  {m₂ : BordismB.FundamentalCycle M₂} {ω : G → G → G → Circle}

/-- On closed oriented surfaces the action has no default: for every choice of a point in every
fibre the value of the image is the number of the chain times the value of the argument. -/
theorem chainAction_apply_surface (P : PrincipalBundleB G Z)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
    (S : ∀ x, P.proj ⁻¹' {x}) (l : (lineBundle ω hω m₀).obj (P.pullback j₀)) :
    ((P.chainAction ω hω z l : (P.pullback j₁).line ω m₁.chain)).1 (P.pullbackPoints j₁ S)
        (homologousChains.base m₁.chain) =
      (P.chainWeight ω S z.chain : ℂ) *
        (l : (P.pullback j₀).line ω m₀.chain).1 (P.pullbackPoints j₀ S)
          (homologousChains.base m₀.chain) :=
  P.chainAction_apply (fun _ hc => M₀.exists_boundary_eq hc)
    (fun _ hc => M₁.exists_boundary_eq hc) hω z S l

/-- Gluing on closed oriented surfaces: the action of two chains in succession is the composite
of the two actions. -/
theorem chainAction_trans_surface (P : PrincipalBundleB G Z)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
    (z' : ChainBetween (m₁.push j₁) (m₂.push j₂)) :
    P.chainAction ω hω (z.trans z') = P.chainAction ω hω z' ∘ₗ P.chainAction ω hω z :=
  P.chainAction_eq_comp (fun _ hc => M₀.exists_boundary_eq hc)
    (fun _ hc => M₁.exists_boundary_eq hc) (fun _ hc => M₂.exists_boundary_eq hc) hω z z' _ rfl

/-- Functoriality of the lines: a map of closed oriented surfaces that carries one fundamental
cycle to the other, as an orientation-preserving diffeomorphism does, induces for every bundle
`Q` an isometry from the line of the pull-back of `Q` to that of `Q`, with the same values at
corresponding points: the action of the zero chain. -/
theorem exists_lineBundle_pullback_isometry (Q : PrincipalBundleB G M₁.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (ψ : C(M₀.carrier, M₁.carrier))
    (h : singularChainPush 2 ψ m₀.chain = m₁.chain) :
    ∃ A : (lineBundle ω hω m₀).obj (Q.pullback ψ) ≃ₗᵢ[ℂ]
        (lineBundle ω hω m₁).obj (Q.pullback (ContinuousMap.id M₁.carrier)),
      ∀ (S : ∀ x, Q.proj ⁻¹' {x}) (l : (lineBundle ω hω m₀).obj (Q.pullback ψ)),
        ((A l : (Q.pullback (ContinuousMap.id M₁.carrier)).line ω m₁.chain)).1
            (Q.pullbackPoints (ContinuousMap.id M₁.carrier) S)
            (homologousChains.base m₁.chain) =
          (l : (Q.pullback ψ).line ω m₀.chain).1 (Q.pullbackPoints ψ S)
            (homologousChains.base m₀.chain) := by
  let z : ChainBetween (m₀.push ψ) (m₁.push (ContinuousMap.id M₁.carrier)) :=
    ⟨0, by
      change singularChainBoundary _ 3 0 =
        singularChainPush 2 (ContinuousMap.id M₁.carrier) m₁.chain -
          singularChainPush 2 ψ m₀.chain
      rw [map_zero, h, singularChainPush_id, sub_self]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective ⟨Q.chainAction ω hω z, fun l =>
      Q.norm_chainAction_apply (fun _ hc => M₀.exists_boundary_eq hc)
        (fun _ hc => M₁.exists_boundary_eq hc) hω z l⟩
    (Q.bijective_chainAction (fun _ hc => M₀.exists_boundary_eq hc)
      (fun _ hc => M₁.exists_boundary_eq hc) hω z).2, fun S l => ?_⟩
  refine (chainAction_apply_surface Q hω z S l).trans ?_
  change (Q.chainWeight ω S 0 : ℂ) * _ = _
  simp [chainWeight]

/-- Functoriality: a map `f` that carries the chain `z` to the chain `z'` carries the action to
the action: arguments with equal values at corresponding points have images with equal values. -/
theorem chainAction_map_surface {Z' : Type} [TopologicalSpace Z'] (f : C(Z, Z'))
    (P : PrincipalBundleB G Z') (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
    (z' : ChainBetween (m₀.push (f.comp j₀)) (m₁.push (f.comp j₁)))
    (hz : z'.chain = singularChainPush 3 f z.chain) (S : ∀ x, P.proj ⁻¹' {x})
    (l : (lineBundle ω hω m₀).obj ((P.pullback f).pullback j₀))
    (l' : (lineBundle ω hω m₀).obj (P.pullback (f.comp j₀)))
    (hl : (l' : (P.pullback (f.comp j₀)).line ω m₀.chain).1 (P.pullbackPoints (f.comp j₀) S)
        (homologousChains.base m₀.chain) =
      (l : ((P.pullback f).pullback j₀).line ω m₀.chain).1
        ((P.pullback f).pullbackPoints j₀ (P.pullbackPoints f S))
        (homologousChains.base m₀.chain)) :
    ((P.chainAction ω hω z' l' : (P.pullback (f.comp j₁)).line ω m₁.chain)).1
        (P.pullbackPoints (f.comp j₁) S) (homologousChains.base m₁.chain) =
      (((P.pullback f).chainAction ω hω z l : ((P.pullback f).pullback j₁).line ω m₁.chain)).1
        ((P.pullback f).pullbackPoints j₁ (P.pullbackPoints f S))
        (homologousChains.base m₁.chain) := by
  refine (chainAction_apply_surface P hω z' S l').trans ?_
  refine Eq.trans ?_ (chainAction_apply_surface (P.pullback f) hω z (P.pullbackPoints f S) l).symm
  rw [hl, hz, ← chainWeight_pullback]

/-- The action is a section over the bundles: an isomorphism of bundles over `Z` carries the
action of one to that of the other. -/
theorem chainAction_iso_surface {P P' : PrincipalBundleB G Z} (φ : P ⟶ P')
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
    (l : (lineBundle ω hω m₀).obj (P.pullback j₀)) :
    P'.chainAction ω hω z ((lineBundle ω hω m₀).map (φ.pullback j₀) l) =
      (lineBundle ω hω m₁).map (φ.pullback j₁) (P.chainAction ω hω z l) :=
  chainAction_hom φ hω z l

/-- Orientation: the opposite chain, that of the manifold with the opposite orientation, gives
the inverse map, and the value of the inverse is the complex conjugate number. -/
theorem chainAction_symm_surface (P : PrincipalBundleB G Z)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁)) :
    P.chainAction ω hω z.symm ∘ₗ P.chainAction ω hω z = LinearMap.id ∧
      ∀ (S : ∀ x, P.proj ⁻¹' {x}) (l : (lineBundle ω hω m₁).obj (P.pullback j₁)),
        ((P.chainAction ω hω z.symm l : (P.pullback j₀).line ω m₀.chain)).1
            (P.pullbackPoints j₀ S) (homologousChains.base m₀.chain) =
          (starRingEnd ℂ) (P.chainWeight ω S z.chain : ℂ) *
            (l : (P.pullback j₁).line ω m₁.chain).1 (P.pullbackPoints j₁ S)
              (homologousChains.base m₁.chain) := by
  have : IsSurfaceCycle m₀.chain := ⟨Fact.out, fun _ hc => M₀.exists_boundary_eq hc⟩
  have : IsSurfaceCycle m₁.chain := ⟨Fact.out, fun _ hc => M₁.exists_boundary_eq hc⟩
  refine ⟨chainAction_symm_comp P hω z, fun S l => ?_⟩
  refine (chainAction_apply_surface P hω z.symm S l).trans ?_
  rw [ChainBetween.symm_chain, chainWeight_neg, Circle.coe_inv_eq_conj]

/-- Orientation reversal of the manifold: over the bordism with the opposite orientation, whose
incoming end is the outgoing end of `W`, the action of any fundamental chain is inverse to the
action of any fundamental chain of `W`. -/
theorem chainAction_reverse_comp {Γ : Type} [Group Γ]
    {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁}
    {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}
    {ω : Γ → Γ → Γ → Circle} (P : PrincipalBundleB Γ W.carrier)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : W.FundamentalChain y₀ y₁)
    (z' : W.reverse.FundamentalChain y₁ y₀) :
    P.chainAction ω hω (ι₀ := W.outEnd) (ι₁ := W.inEnd) z'.toChainBetween ∘ₗ
      P.chainAction ω hω z.toChainBetween = LinearMap.id := by
  let r : W.reverse.FundamentalChain y₁ y₀ :=
    ⟨⟨-z.chain, z.toChainBetween.symm.boundary_eq⟩,
      z.isFundamentalCycle.neg⟩
  have h := chainAction_eq_of_fundamentalChain (W := W.reverse) P hω z' r
  exact (congrArg (fun f => f ∘ₗ P.chainAction ω hω z.toChainBetween) h).trans
    (chainAction_symm_surface P hω z.toChainBetween).1

/-- Additivity: over a disjoint union of two pieces, with the union of two chains, the action of
a bundle is the product of its actions on the pieces: if the value of `l` is the product of
those of `a` and `b`, the value of the image of `l` is the product of those of their images. -/
theorem chainAction_sum_surface {Z' : Type} [TopologicalSpace Z']
    {N₀ N₁ U₀ U₁ : BordismB.ClosedOrientedManifold 2}
    {k₀ : C(N₀.carrier, Z')} {k₁ : C(N₁.carrier, Z')}
    {n₀ : BordismB.FundamentalCycle N₀} {n₁ : BordismB.FundamentalCycle N₁}
    {u₀ : C(U₀.carrier, Z ⊕ Z')} {u₁ : C(U₁.carrier, Z ⊕ Z')}
    {v₀ : BordismB.FundamentalCycle U₀} {v₁ : BordismB.FundamentalCycle U₁}
    (P : PrincipalBundleB G (Z ⊕ Z')) (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (m₀.push j₀) (m₁.push j₁)) (w : ChainBetween (n₀.push k₀) (n₁.push k₁))
    (t : ChainBetween (v₀.push u₀) (v₁.push u₁))
    (ht : t.chain = singularChainPush 3 (ContinuousMap.sumInl : C(Z, Z ⊕ Z')) z.chain +
      singularChainPush 3 (ContinuousMap.sumInr : C(Z', Z ⊕ Z')) w.chain)
    (S : ∀ x, P.proj ⁻¹' {x}) (l : (lineBundle ω hω v₀).obj (P.pullback u₀))
    (a : (lineBundle ω hω m₀).obj ((P.pullback ContinuousMap.sumInl).pullback j₀))
    (b : (lineBundle ω hω n₀).obj ((P.pullback ContinuousMap.sumInr).pullback k₀))
    (hl : (l : (P.pullback u₀).line ω v₀.chain).1 (P.pullbackPoints u₀ S)
        (homologousChains.base v₀.chain) =
      (a : ((P.pullback ContinuousMap.sumInl).pullback j₀).line ω m₀.chain).1
          ((P.pullback ContinuousMap.sumInl).pullbackPoints j₀
            (P.pullbackPoints ContinuousMap.sumInl S))
          (homologousChains.base m₀.chain) *
        (b : ((P.pullback ContinuousMap.sumInr).pullback k₀).line ω n₀.chain).1
          ((P.pullback ContinuousMap.sumInr).pullbackPoints k₀
            (P.pullbackPoints ContinuousMap.sumInr S))
          (homologousChains.base n₀.chain)) :
    ((P.chainAction ω hω t l : (P.pullback u₁).line ω v₁.chain)).1 (P.pullbackPoints u₁ S)
        (homologousChains.base v₁.chain) =
      (((P.pullback ContinuousMap.sumInl).chainAction ω hω z a :
          ((P.pullback ContinuousMap.sumInl).pullback j₁).line ω m₁.chain)).1
          ((P.pullback ContinuousMap.sumInl).pullbackPoints j₁
            (P.pullbackPoints ContinuousMap.sumInl S))
          (homologousChains.base m₁.chain) *
        (((P.pullback ContinuousMap.sumInr).chainAction ω hω w b :
          ((P.pullback ContinuousMap.sumInr).pullback k₁).line ω n₁.chain)).1
          ((P.pullback ContinuousMap.sumInr).pullbackPoints k₁
            (P.pullbackPoints ContinuousMap.sumInr S))
          (homologousChains.base n₁.chain) := by
  refine (chainAction_apply_surface P hω t S l).trans ?_
  rw [chainAction_apply_surface (P.pullback ContinuousMap.sumInl) hω z _ a,
    chainAction_apply_surface (P.pullback ContinuousMap.sumInr) hω w _ b, hl, ht, chainWeight_add,
    Circle.coe_mul, chainWeight_pullback, chainWeight_pullback]
  ring

/-- Gluing along a cut: `f : Zc → Z` closes up a manifold cut along a surface `N`, so `N` is an
incoming and an outgoing end of the cut chain, whose image is `z`.  The action on the cut
manifold sends a product `a ⊗ b` to `A a ⊗ b`, `A` the action of `z`; the line of `N` being one
dimensional, its contraction over that line is `A`. -/
theorem chainAction_cut_surface {Zc : Type} [TopologicalSpace Zc] (f : C(Zc, Z))
    {N : BordismB.ClosedOrientedManifold 2} {j : C(N.carrier, Z)}
    {n : BordismB.FundamentalCycle N} {k₀ : C((M₀.sum N).carrier, Zc)}
    {k₁ : C((M₁.sum N).carrier, Zc)} {v₀ : BordismB.FundamentalCycle (M₀.sum N)}
    {v₁ : BordismB.FundamentalCycle (M₁.sum N)} (P : PrincipalBundleB G Z)
    (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
    (zc : ChainBetween (v₀.push k₀) (v₁.push k₁))
    (hz : z.chain = singularChainPush 3 f zc.chain) (S : ∀ x, P.proj ⁻¹' {x})
    (l : (lineBundle ω hω v₀).obj ((P.pullback f).pullback k₀))
    (a : (lineBundle ω hω m₀).obj (P.pullback j₀))
    (b : (lineBundle ω hω n).obj (P.pullback j))
    (hl : (l : ((P.pullback f).pullback k₀).line ω v₀.chain).1
        ((P.pullback f).pullbackPoints k₀ (P.pullbackPoints f S))
        (homologousChains.base v₀.chain) =
      (a : (P.pullback j₀).line ω m₀.chain).1 (P.pullbackPoints j₀ S)
          (homologousChains.base m₀.chain) *
        (b : (P.pullback j).line ω n.chain).1 (P.pullbackPoints j S)
          (homologousChains.base n.chain)) :
    (((P.pullback f).chainAction ω hω zc l : ((P.pullback f).pullback k₁).line ω v₁.chain)).1
        ((P.pullback f).pullbackPoints k₁ (P.pullbackPoints f S))
        (homologousChains.base v₁.chain) =
      ((P.chainAction ω hω z a : (P.pullback j₁).line ω m₁.chain)).1 (P.pullbackPoints j₁ S)
          (homologousChains.base m₁.chain) *
        (b : (P.pullback j).line ω n.chain).1 (P.pullbackPoints j S)
          (homologousChains.base n.chain) := by
  refine (chainAction_apply_surface (P.pullback f) hω zc (P.pullbackPoints f S) l).trans ?_
  rw [chainAction_apply_surface P hω z S a, hl, hz, chainWeight_pullback]
  ring

/-- The trivial theory: for the cocycle `1` the action keeps the values, and is trivial. -/
theorem chainAction_one_surface (P : PrincipalBundleB G Z)
    (z : ChainBetween (m₀.push j₀) (m₁.push j₁)) (S : ∀ x, P.proj ⁻¹' {x})
    (l : (lineBundle (1 : G → G → G → Circle) groupCohomology.isMulCocycle₃_one m₀).obj
      (P.pullback j₀)) :
    ((P.chainAction 1 groupCohomology.isMulCocycle₃_one z l :
        (P.pullback j₁).line 1 m₁.chain)).1 (P.pullbackPoints j₁ S)
        (homologousChains.base m₁.chain) =
      (l : (P.pullback j₀).line 1 m₀.chain).1 (P.pullbackPoints j₀ S)
        (homologousChains.base m₀.chain) := by
  refine (chainAction_apply_surface P _ z S l).trans ?_
  have h1 : P.chainWeight 1 S z.chain = 1 := P.chainWeight_one S z.chain
  rw [h1, Circle.coe_one, one_mul]

/-- An example with two ends: the cylinder over a closed oriented surface `M`.  A bundle that
comes from `M` has the same restriction to both ends, and the action of the cylinder carries an
element to the one with the same values. -/
theorem chainAction_cylinder {Γ : Type} [Group Γ] (M : BordismB.ClosedOrientedManifold 2)
    (y : BordismB.FundamentalCycle M) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (Q : PrincipalBundleB Γ M.carrier)
    (z : (BordismB.cylinder M).FundamentalChain y y) (S : ∀ x, Q.proj ⁻¹' {x})
    (l : (lineBundle ω hω y).obj ((Q.pullback (BordismB.cylinderProj M)).pullback
      (BordismB.cylinder M).inEnd)) :
    (((Q.pullback (BordismB.cylinderProj M)).chainAction ω hω z.toChainBetween l :
        ((Q.pullback (BordismB.cylinderProj M)).pullback
          (BordismB.cylinder M).outEnd).line ω y.chain)).1
        ((Q.pullback (BordismB.cylinderProj M)).pullbackPoints (BordismB.cylinder M).outEnd
          (Q.pullbackPoints (BordismB.cylinderProj M) S)) (homologousChains.base y.chain) =
      (l : ((Q.pullback (BordismB.cylinderProj M)).pullback
          (BordismB.cylinder M).inEnd).line ω y.chain).1
        ((Q.pullback (BordismB.cylinderProj M)).pullbackPoints (BordismB.cylinder M).inEnd
          (Q.pullbackPoints (BordismB.cylinderProj M) S)) (homologousChains.base y.chain) := by
  refine (chainAction_apply_surface _ hω z.toChainBetween _ l).trans ?_
  obtain ⟨b, hb⟩ := M.exists_boundary_eq
    (c := singularChainPush 3 (BordismB.cylinderProj M) z.chain) (by
      rw [singularChainBoundary_singularChainPush]
      rw [z.boundary_eq]
      change singularChainPush 2 _ (singularChainPush 2 _ y.chain - singularChainPush 2 _ y.chain) = 0
      rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
        BordismB.cylinderProj_comp_outEnd, BordismB.cylinderProj_comp_inEnd, sub_self])
  rw [chainWeight_pullback, ← hb, Q.chainWeight_singularChainBoundary S hω, Circle.coe_one,
    one_mul]

/-- The closed case: for a closed oriented `3`-manifold, with empty ends, the action is the
multiplication by the exponentiated action `e^{2πi S_X(P)}` of the bundle. -/
theorem chainAction_closed_surface {N : BordismB.ClosedOrientedManifold 3}
    {E₀ E₁ : BordismB.ClosedOrientedManifold 2} [IsEmpty E₀.carrier] [IsEmpty E₁.carrier]
    {i₀ : C(E₀.carrier, N.carrier)} {i₁ : C(E₁.carrier, N.carrier)}
    {e₀ : BordismB.FundamentalCycle E₀} {e₁ : BordismB.FundamentalCycle E₁}
    (P : PrincipalBundleB G N.carrier) (hω : groupCohomology.IsMulCocycle₃B ω)
    (x : BordismB.FundamentalCycle N) (z : ChainBetween (e₀.push i₀) (e₁.push i₁))
    (hz : z.chain = x.chain) (S : ∀ p, P.proj ⁻¹' {p})
    (l : (lineBundle ω hω e₀).obj (P.pullback i₀)) :
    ((P.chainAction ω hω z l : (P.pullback i₁).line ω e₁.chain)).1 (P.pullbackPoints i₁ S)
        (homologousChains.base e₁.chain) =
      (P.closedAction ω hω S x : ℂ) *
        (l : (P.pullback i₀).line ω e₀.chain).1 (P.pullbackPoints i₀ S)
          (homologousChains.base e₀.chain) := by
  refine (chainAction_apply_surface P hω z S l).trans ?_
  rw [hz]
  rfl

/-- A value that is neither `1` nor real: on the torus `ℝ³ / ℤ³` with empty ends, some bundle
with the group `(ℤ / 3)³` has as action of the cube the multiplication by `exp (2πi / 3)`. -/
theorem exists_chainAction_torus_surface :
    ∃ (E : BordismB.ClosedOrientedManifold 2) (e : BordismB.FundamentalCycle E)
      (i : C(E.carrier, Manifold.FlatTorus 3))
      (P : PrincipalBundleB (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) (Manifold.FlatTorus 3))
      (z : ChainBetween (e.push i) (e.push i)),
      z.chain = Manifold.FlatTorus.cubeCycle 3 ∧
        ∀ (S : ∀ p, P.proj ⁻¹' {p}) (l : (lineBundle _ isMulCocycle₃_toCircle_mul e).obj
            (P.pullback i)),
          ((P.chainAction _ isMulCocycle₃_toCircle_mul z l :
              (P.pullback i).line _ e.chain)).1 (P.pullbackPoints i S)
              (homologousChains.base e.chain) =
            Complex.exp (2 * Real.pi * Complex.I / 3) *
              (l : (P.pullback i).line _ e.chain).1 (P.pullbackPoints i S)
                (homologousChains.base e.chain) := by
  let E := BordismB.ClosedOrientedManifold.empty 2
  obtain ⟨e⟩ := BordismB.FundamentalCycle.nonempty E
  obtain ⟨P, hP⟩ := exists_chainWeight_cubeCycle_eq
  let i : C(E.carrier, Manifold.FlatTorus 3) :=
    ⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩
  refine ⟨E, e, i, P, ⟨Manifold.FlatTorus.cubeCycle 3, by
    rw [Manifold.FlatTorus.singularChainBoundary_cubeCycle 2, sub_self]⟩, rfl, fun S l => ?_⟩
  refine (chainAction_apply_surface P isMulCocycle₃_toCircle_mul _ S l).trans ?_
  rw [hP S, LensThreeOne.coe_toCircle_one]

end Surfaces

section Default

/-- The default: when some singular `3`-cycle of the incoming end or of the outgoing end is not
a boundary, the action is the zero map. -/
theorem chainAction_eq_zero_of_not_forall [Fact (singularChainBoundary Y₀ 2 y₀ = 0)]
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)] (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (c : singularChain Y₀ 3 ⊕ singularChain Y₁ 3)
    (hc : c.elim (fun c₀ => singularChainBoundary Y₀ 3 c₀ = 0 ∧
        ∀ b : singularChain Y₀ 4, singularChainBoundary Y₀ 4 b ≠ c₀)
      fun c₁ => singularChainBoundary Y₁ 3 c₁ = 0 ∧
        ∀ b : singularChain Y₁ 4, singularChainBoundary Y₁ 4 b ≠ c₁) :
    P.cycleChainAction ω hω z = 0 := by
  refine P.chainAction_eq_zero z fun h => ?_
  rcases c with c₀ | c₁
  · obtain ⟨b, hb⟩ := h.1 c₀ hc.1
    exact hc.2 b hb
  · obtain ⟨b, hb⟩ := h.2 c₁ hc.1
    exact hc.2 b hb

end Default

section Naturality

/-- Naturality: an isomorphism `φ` of bundles over `X` carries the action of a chain for one
bundle to that for the other, through the unitary maps of the lines that the restrictions of
`φ` to the two ends induce. -/
theorem chainAction_map_pullback [Fact (singularChainBoundary Y₀ 2 y₀ = 0)]
    [Fact (singularChainBoundary Y₁ 2 y₁ = 0)] {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P')
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀)) :
    P'.cycleChainAction ω hω z ((cycleLineBundle ω hω y₀).map (φ.pullback ι₀) l) =
      (cycleLineBundle ω hω y₁).map (φ.pullback ι₁) (P.cycleChainAction ω hω z l) :=
  chainAction_hom φ hω z l

end Naturality

section Closed

/-- The closed case: when both ends are empty and the chain is the cycle of an oriented
triangulation of `X`, the action is the multiplication by the action `⟨P^*ω, [X]⟩` of the
bundle on the closed manifold; the lines of the empty ends are the functions on the one choice
of points and the one cycle, the zero chain. -/
theorem chainAction_singularChain_apply [IsEmpty Y₀] [IsEmpty Y₁] (P : PrincipalBundleB Γ X)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 3)
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (hz : z.chain = o.singularChain) (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀))
    (S₁ : ∀ y, (P.pullback ι₁).proj ⁻¹' {y}) (S₀ : ∀ y, (P.pullback ι₀).proj ⁻¹' {y})
    (c₁ : homologousChains y₁) (c₀ : homologousChains y₀) :
    ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 S₁ c₁ =
      (P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o : ℂ) *
        (l : (P.pullback ι₀).line ω y₀).1 S₀ c₀ := by
  have hy₀ := isSurfaceCycle_of_isEmpty y₀
  have hy₁ := isSurfaceCycle_of_isEmpty y₁
  have e₀ : ∀ c : singularChain Y₀ 2, c = 0 := fun _ =>
    have := isEmpty_singularSimplex (X := Y₀) 2
    Subsingleton.elim _ _
  have e₁ : ∀ c : singularChain Y₁ 2, c = 0 := fun _ =>
    have := isEmpty_singularSimplex (X := Y₁) 2
    Subsingleton.elim _ _
  have hc₁ : c₁ = homologousChains.base y₁ := Subtype.ext ((e₁ _).trans (e₁ _).symm)
  have hc₀ : c₀ = homologousChains.base y₀ := Subtype.ext ((e₀ _).trans (e₀ _).symm)
  obtain ⟨S⟩ := P.nonempty_points
  have hS₁ : S₁ = P.pullbackPoints ι₁ S := funext fun y => (IsEmpty.false y).elim
  have hS₀ : S₀ = P.pullbackPoints ι₀ S := funext fun y => (IsEmpty.false y).elim
  rw [hc₁, hc₀, hS₁, hS₀, P.chainAction_apply hy₀.2 hy₁.2 hω z S l, hz,
    P.chainWeight_singularChain S hω o]

/-- A non-trivial value in the closed case.  Over the torus `ℝ³ / ℤ³` there is a principal
bundle with the group `(ℤ / 3)³` for which, with the cocycle `ω (a, b, c) = ζ ^ (a₁ b₂ c₃)`,
the action of the cube, a chain from the zero cycle of the empty surface to itself, is the
multiplication by `ζ = exp (2 * π * I / 3)`: the bundle whose transports along the three
coordinate loops are the three generators. -/
theorem exists_chainAction_cubeCycle_apply :
    ∃ (P : PrincipalBundleB (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) (Manifold.FlatTorus 3))
      (z : ChainBetween
        (singularChainPush 2 (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))
          (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain)
        (singularChainPush 2 (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))
          (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain)),
      z.chain = Manifold.FlatTorus.cubeCycle 3 ∧
        ∀ l : (cycleLineBundle _ isMulCocycle₃_toCircle_mul
            (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).obj
              (P.pullback (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))),
          ((P.cycleChainAction _ isMulCocycle₃_toCircle_mul z l :
              (P.pullback (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))).line _
                (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain)).1 (fun y => y.elim)
              (homologousChains.base (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain) =
            Complex.exp (2 * Real.pi * Complex.I / 3) *
              (l : (P.pullback (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))).line _
                (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).1 (fun y => y.elim)
                (homologousChains.base (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain) := by
  obtain ⟨P, hP⟩ := exists_chainWeight_cubeCycle_eq
  obtain ⟨S⟩ := P.nonempty_points
  have hy := isSurfaceCycle_of_isEmpty (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain
  refine ⟨P, ⟨Manifold.FlatTorus.cubeCycle 3, by
    rw [Manifold.FlatTorus.singularChainBoundary_cubeCycle 2, sub_self]⟩, rfl, fun l => ?_⟩
  have hS : (fun y : PEmpty.{1} => y.elim) =
      P.pullbackPoints (ChainBetween.ofPEmpty (Manifold.FlatTorus 3)) S :=
    funext fun y => y.elim
  rw [hS]
  refine (P.chainAction_apply hy.2 hy.2 isMulCocycle₃_toCircle_mul _ S l).trans ?_
  change ((P.chainWeight _ S (Manifold.FlatTorus.cubeCycle 3) : Circle) : ℂ) * _ = _
  rw [hP S, LensThreeOne.coe_toCircle_one]

/-- The value on the torus.  Over the torus `ℝ³ / ℤ³`, for every principal bundle `P`, every
`3`-cocycle `ω` and every choice `S` of a point in every fibre, the action of the cube, a chain
from the zero cycle of the empty surface to itself, is the multiplication by the product, over
the six orders `π` of the three coordinate loops, of `ω (g (π 0), g (π 1), g (π 2))` with the
sign of `π` as exponent, where `g j` is the transport of `P` along the `j`-th coordinate loop
relative to `S`: the cube is the sum of six singular simplices, one for every order of the
coordinates, with the signs of the orders.  For the group `(ℤ / 3)³` and the cocycle
`ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` a bundle whose transports are the three generators exists, and
there the product is `ζ = exp (2 * π * I / 3)`: the value of the preceding test. -/
theorem chainAction_cubeCycle {Γ : Type} [Group Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (P : PrincipalBundleB Γ (Manifold.FlatTorus 3))
    (S : ∀ p, P.proj ⁻¹' {p})
    (z : ChainBetween
      (singularChainPush 2 (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))
        (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain)
      (singularChainPush 2 (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))
        (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain))
    (hz : z.chain = Manifold.FlatTorus.cubeCycle 3) :
    P.cycleChainAction ω hω z =
      ((∏ π : Equiv.Perm (Fin 3),
          ω (P.transport S (Manifold.FlatTorus.coordLoop (π 0)))
            (P.transport S (Manifold.FlatTorus.coordLoop (π 1)))
            (P.transport S (Manifold.FlatTorus.coordLoop (π 2))) ^
              ((Equiv.Perm.sign π : ℤˣ) : ℤ) : Circle) : ℂ) • LinearMap.id := by
  have hy := isSurfaceCycle_of_isEmpty (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain
  refine LinearMap.ext fun l => line_ext
    (P.pullback (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))) ω
    (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain
    (P.pullbackPoints (ChainBetween.ofPEmpty (Manifold.FlatTorus 3)) S) ?_
  refine (P.chainAction_apply hy.2 hy.2 hω z S l).trans ?_
  rw [hz, chainWeight, P.toMul_linearCombination_charCochain_cubeCycle S ω]
  rfl

end Closed

section Ball

open TriangulationB.simplexBoundaryB

/-- An example with boundary: the `3`-ball, the standard `3`-simplex, whose boundary sphere is
the outgoing end, the incoming end being empty, with the identity simplex as the chain.  For a
bundle `P` over the ball with a continuous section `S` and a `3`-cocycle `ω`, the action sends
an element `l` of the line of the empty surface to the element of the line of the sphere whose
value, at the points `S x · h x` and the cycle of the four faces, is `ω` of the quotients of
the values of `h` at successive vertices, times the value of `l`. -/
theorem chainAction_simplex_apply {Γ : Type} [Group Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (P : PrincipalBundleB Γ (stdSimplex ℝ (Fin 4)))
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    (h : stdSimplex ℝ (Fin 4) → Γ)
    (l : (cycleLineBundle ω hω (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).obj
      (P.pullback (ChainBetween.ofPEmpty _))) :
    ((P.cycleChainAction ω hω (ChainBetween.simplex 2) l :
        (P.pullback (inclusion 2)).line ω (orientation 2).singularChain)).1
        (P.pullbackPoints (inclusion 2) fun x =>
          ⟨MulOpposite.op (h x) • (S x : P.TotalSpace),
            (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩)
        (homologousChains.base (orientation 2).singularChain) =
      (ω ((h (stdSimplex.vertex 0))⁻¹ * h (stdSimplex.vertex 1))
        ((h (stdSimplex.vertex 1))⁻¹ * h (stdSimplex.vertex 2))
        ((h (stdSimplex.vertex 2))⁻¹ * h (stdSimplex.vertex 3)) : ℂ) *
        (l : (P.pullback (ChainBetween.ofPEmpty _)).line ω
          (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).1 (fun y => y.elim)
          (homologousChains.base (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain) := by
  have hy₁ : IsSurfaceCycle (orientation 2).singularChain :=
    ⟨(orientation 2).singularChainBoundary_singularChain,
      (TriangulationB.simplexBoundaryB 2).exists_singularChainBoundary_eq_of_card_le
        (d := 2) fun s hs => Nat.le_of_lt_succ <|
          (Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs.2)).trans_eq
            ((Finset.card_univ).trans (Fintype.card_fin _))⟩
  have hy₀ := isSurfaceCycle_of_isEmpty (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain
  refine (P.chainAction_apply hy₀.2 hy₁.2 hω (ChainBetween.simplex 2) _ l).trans ?_
  have hw : P.chainWeight ω (fun x => ⟨MulOpposite.op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) (ChainBetween.simplex 2).chain =
      ω ((h (stdSimplex.vertex 0))⁻¹ * h (stdSimplex.vertex 1))
        ((h (stdSimplex.vertex 1))⁻¹ * h (stdSimplex.vertex 2))
        ((h (stdSimplex.vertex 2))⁻¹ * h (stdSimplex.vertex 3)) := by
    rw [ChainBetween.simplex_chain, chainWeight, Finsupp.linearCombination_single, one_smul,
      P.charCochain_smul_of_continuous S hS h ω, SingularSimplex.toMap_ofMap]
    rfl
  rw [hw]
  exact congrArg (fun S' => _ * (l : (P.pullback (ChainBetween.ofPEmpty _)).line ω
    (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).1 S'
    (homologousChains.base (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain))
    (funext fun y : PEmpty.{1} => y.elim)

/-- The action on the ball is not a number.  The group of order two, with generator `g`, has a
`3`-cocycle with `ω (1, 1, 1) = 1`, the non-trivial normalised one, such that for every bundle
over the ball with a continuous section `S` there is a function `h`, with the values `1`, `g`,
`1`, `g` at the vertices, for which the image of `l` under the action of the ball takes, at the
points `S x · h x` and the cycle of the four faces of the sphere, the opposite of the value of
`l`; at the points `S x` it takes the value of `l`, by the formula for the ball.  So the action
is an element of the line of the boundary sphere, not a constant. -/
theorem exists_chainAction_simplex_apply_eq_neg :
    ∃ (ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle)
      (hω : groupCohomology.IsMulCocycle₃B ω), ω 1 1 1 = 1 ∧
      ∀ (P : PrincipalBundleB (Multiplicative (ZMod 2)) (stdSimplex ℝ (Fin 4)))
        (S : ∀ x, P.proj ⁻¹' {x}), (Continuous fun x => (S x : P.TotalSpace)) →
        ∃ h : stdSimplex ℝ (Fin 4) → Multiplicative (ZMod 2),
          ∀ l : (cycleLineBundle ω hω (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).obj
            (P.pullback (ChainBetween.ofPEmpty _)),
          ((P.cycleChainAction ω hω (ChainBetween.simplex 2) l :
              (P.pullback (inclusion 2)).line ω (orientation 2).singularChain)).1
              (P.pullbackPoints (inclusion 2) fun x =>
                ⟨MulOpposite.op (h x) • (S x : P.TotalSpace),
                  (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩)
              (homologousChains.base (orientation 2).singularChain) =
            -(l : (P.pullback (ChainBetween.ofPEmpty _)).line ω
              (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain).1 (fun y => y.elim)
              (homologousChains.base (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain) := by
  refine ⟨_, isMulCocycle₃_zmodTwo, by simp, fun P S hS => ?_⟩
  let h : stdSimplex ℝ (Fin 4) → Multiplicative (ZMod 2) := fun x =>
    if (x : Fin 4 → ℝ) 1 = 1 ∨ (x : Fin 4 → ℝ) 3 = 1 then Multiplicative.ofAdd 1 else 1
  have v : ∀ i j : Fin 4, (stdSimplex.vertex (S := ℝ) i : Fin 4 → ℝ) j = if j = i then 1 else 0 :=
    fun i j => by simp [Pi.single_apply]
  have c : ∀ i j : Fin 4, j ≠ i → (stdSimplex.vertex (S := ℝ) i : Fin 4 → ℝ) j = 0 :=
    fun i j hij => by rw [v, if_neg hij]
  have d : ∀ i : Fin 4, (stdSimplex.vertex (S := ℝ) i : Fin 4 → ℝ) i = 1 :=
    fun i => by rw [v, if_pos rfl]
  have h0 : h (stdSimplex.vertex 0) = 1 := by
    simp only [h]
    rw [c 0 1 (by decide), c 0 3 (by decide), if_neg (by norm_num)]
  have h1 : h (stdSimplex.vertex 1) = Multiplicative.ofAdd 1 := by
    simp only [h]
    rw [d 1, if_pos (Or.inl rfl)]
  have h2 : h (stdSimplex.vertex 2) = 1 := by
    simp only [h]
    rw [c 2 1 (by decide), c 2 3 (by decide), if_neg (by norm_num)]
  have h3 : h (stdSimplex.vertex 3) = Multiplicative.ofAdd 1 := by
    simp only [h]
    rw [d 3, if_pos (Or.inr rfl)]
  refine ⟨h, fun l => ?_⟩
  rw [chainAction_simplex_apply isMulCocycle₃_zmodTwo P S hS h l, h0, h1, h2, h3,
    if_neg (by decide)]
  simp

end Ball

section SurfacesAndClosed

/-- Between surfaces the action multiplies the value by the number of the chain, and in the closed
case, empty ends and the cycle of an oriented triangulation, that number is the action of the
bundle on the manifold, not its inverse. -/
theorem chainAction_surface_and_triangulated :
    (∀ {G : Type} [Group G] {Z : Type} [TopologicalSpace Z]
      {M₀ M₁ : BordismB.ClosedOrientedManifold 2} {j₀ : C(M₀.carrier, Z)} {j₁ : C(M₁.carrier, Z)}
      {m₀ : BordismB.FundamentalCycle M₀} {m₁ : BordismB.FundamentalCycle M₁}
      {ω : G → G → G → Circle} (P : PrincipalBundleB G Z)
      (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
      (S : ∀ x, P.proj ⁻¹' {x}) (l : (lineBundle ω hω m₀).obj (P.pullback j₀)),
      ((P.chainAction ω hω z l : (P.pullback j₁).line ω m₁.chain)).1 (P.pullbackPoints j₁ S)
          (homologousChains.base m₁.chain) =
        (P.chainWeight ω S z.chain : ℂ) *
          (l : (P.pullback j₀).line ω m₀.chain).1 (P.pullbackPoints j₀ S)
            (homologousChains.base m₀.chain)) ∧
    ∀ {Γ : Type} [Group Γ] {X Y₀ Y₁ : Type} [TopologicalSpace X] [TopologicalSpace Y₀]
      [TopologicalSpace Y₁] {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {y₀ : singularChain Y₀ 2}
      {y₁ : singularChain Y₁ 2} [IsEmpty Y₀] [IsEmpty Y₁] (P : PrincipalBundleB Γ X)
      {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
      (o : T.Orientation 3)
      (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
      (_ : z.chain = o.singularChain) (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀))
      (S₁ : ∀ y, (P.pullback ι₁).proj ⁻¹' {y}) (S₀ : ∀ y, (P.pullback ι₀).proj ⁻¹' {y})
      (c₁ : homologousChains y₁) (c₀ : homologousChains y₀),
      ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 S₁ c₁ =
        (P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o : ℂ) *
          (l : (P.pullback ι₀).line ω y₀).1 S₀ c₀ :=
  ⟨fun P hω z S l => chainAction_apply_surface P hω z S l,
    fun P _ hω _ o z hz l S₁ S₀ c₁ c₀ => chainAction_singularChain_apply P hω o z hz l S₁ S₀ c₁ c₀⟩

/-- Between surfaces the action multiplies the value by the number of the chain, and that number on
the torus is the product over the six orders of the coordinate loops: the cocycle is evaluated on
the transports along the successive edges `01`, `12`, `23`. -/
theorem chainAction_surface_and_torus :
    (∀ {G : Type} [Group G] {Z : Type} [TopologicalSpace Z]
      {M₀ M₁ : BordismB.ClosedOrientedManifold 2} {j₀ : C(M₀.carrier, Z)} {j₁ : C(M₁.carrier, Z)}
      {m₀ : BordismB.FundamentalCycle M₀} {m₁ : BordismB.FundamentalCycle M₁}
      {ω : G → G → G → Circle} (P : PrincipalBundleB G Z)
      (hω : groupCohomology.IsMulCocycle₃B ω) (z : ChainBetween (m₀.push j₀) (m₁.push j₁))
      (S : ∀ x, P.proj ⁻¹' {x}) (l : (lineBundle ω hω m₀).obj (P.pullback j₀)),
      ((P.chainAction ω hω z l : (P.pullback j₁).line ω m₁.chain)).1 (P.pullbackPoints j₁ S)
          (homologousChains.base m₁.chain) =
        (P.chainWeight ω S z.chain : ℂ) *
          (l : (P.pullback j₀).line ω m₀.chain).1 (P.pullbackPoints j₀ S)
            (homologousChains.base m₀.chain)) ∧
    ∀ {Γ : Type} [Group Γ] {ω : Γ → Γ → Γ → Circle}
      (hω : groupCohomology.IsMulCocycle₃B ω) (P : PrincipalBundleB Γ (Manifold.FlatTorus 3))
      (S : ∀ p, P.proj ⁻¹' {p})
      (z : ChainBetween
        (singularChainPush 2 (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))
          (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain)
        (singularChainPush 2 (ChainBetween.ofPEmpty (Manifold.FlatTorus 3))
          (Orientation.ofIsEmpty PEmpty.{1} 2).singularChain)),
      z.chain = Manifold.FlatTorus.cubeCycle 3 →
      P.cycleChainAction ω hω z =
        ((∏ π : Equiv.Perm (Fin 3),
            ω (P.transport S (Manifold.FlatTorus.coordLoop (π 0)))
              (P.transport S (Manifold.FlatTorus.coordLoop (π 1)))
              (P.transport S (Manifold.FlatTorus.coordLoop (π 2))) ^
                ((Equiv.Perm.sign π : ℤˣ) : ℤ) : Circle) : ℂ) • LinearMap.id :=
  ⟨fun P hω z S l => chainAction_apply_surface P hω z S l,
    fun hω P S z hz => chainAction_cubeCycle hω P S z hz⟩

end SurfacesAndClosed

end FiniteGauge
