/-
The numbers of a principal bundle on singular chains, and the action of a bundle over a closed
oriented 3-manifold: it does not depend on the choices.
-/
import Canon.FiniteGauge.ClosedAction
import Canon.FiniteGauge.PullbackPoints
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The numbers of a bundle on chains, and the action on a closed oriented `3`-manifold

The number `⟨P^*ω(S), z⟩` of a principal bundle `P`, a choice `S` of a point in every fibre and
a singular `3`-chain `z` (`FiniteGauge.PrincipalBundleB.chainWeight`) is multiplicative in the
chain and natural in the bundle.  For a `3`-cocycle `ω` it is `1` on boundaries, and on a cycle
it does not depend on the choice of the points.  So the action of a bundle over a closed
oriented `3`-manifold depends neither on the choice of the points nor on the cycle that
represents the fundamental class, and it is the same for isomorphic bundles.

## Main results

* `FiniteGauge.PrincipalBundleB.chainWeight_add`, `chainWeight_neg`, `chainWeight_zero`,
  `chainWeight_single`: the number as a function of the chain.
* `FiniteGauge.PrincipalBundleB.chainWeight_mapPoints`, `chainWeight_pullback`: naturality.
* `FiniteGauge.PrincipalBundleB.chainWeight_singularChainBoundary`: boundaries have the number
  `1`, for a cocycle.
* `FiniteGauge.PrincipalBundleB.chainWeight_singularChain`: on the cycle of an oriented
  triangulation of dimension `3` the number is the action of the bundle on the closed manifold.
* `FiniteGauge.PrincipalBundleB.closedAction_eq_of_iso`: the action on a closed oriented
  `3`-manifold depends only on the isomorphism class of the bundle.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

open AlgebraicTopology CategoryTheory Simplicial Opposite

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A morphism of bundles preserves the values of the cochains on chains. -/
theorem chainWeight_mapPoints {P P' : PrincipalBundleB Γ X} (φ : P ⟶ P') (ω : Γ → Γ → Γ → Circle)
    (S : ∀ x, P.proj ⁻¹' {x}) (z : AlgebraicTopology.singularChain X 3) :
    P'.chainWeight ω (φ.mapPoints S) z = P.chainWeight ω S z := by
  unfold chainWeight
  rw [show P'.charCochain (φ.mapPoints S) ω = P.charCochain S ω from charCochain_hom φ S ω]


section ChainWeight

variable (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle) (S : ∀ x, P.proj ⁻¹' {x})

/-- The number of the zero chain is `1`. -/
theorem chainWeight_zero : P.chainWeight ω S 0 = 1 := by
  rw [chainWeight, map_zero]
  rfl

/-- The number of a sum of chains is the product of the numbers of the chains. -/
theorem chainWeight_add (z₁ z₂ : singularChain X 3) :
    P.chainWeight ω S (z₁ + z₂) = P.chainWeight ω S z₁ * P.chainWeight ω S z₂ := by
  rw [chainWeight, map_add]
  rfl

/-- The number of the opposite chain is the inverse, the complex conjugate. -/
theorem chainWeight_neg (z : singularChain X 3) :
    P.chainWeight ω S (-z) = (P.chainWeight ω S z)⁻¹ := by
  rw [chainWeight, map_neg]
  rfl

/-- The number of a multiple of a singular simplex: `ω` of the transports along the edges
`01`, `12`, `23` of the simplex, raised to the coefficient. -/
theorem chainWeight_single (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) (n : ℤ) :
    P.chainWeight ω S (Finsupp.single σ n) =
      ω (P.transport S (SingularSimplex.vertexPath σ 0 1))
        (P.transport S (SingularSimplex.vertexPath σ 1 2))
        (P.transport S (SingularSimplex.vertexPath σ 2 3)) ^ n := by
  rw [chainWeight, Finsupp.linearCombination_single, toMul_zsmul]
  rfl

/-- For the trivial cocycle all numbers are `1`. -/
theorem chainWeight_one (z : singularChain X 3) :
    P.chainWeight (fun _ _ _ => (1 : Circle)) S z = 1 := by
  have h : P.charCochain S (fun _ _ _ => (1 : Circle)) = 0 := rfl
  rw [chainWeight, h]
  simp

/-- Naturality of the number of a chain: the number of a chain of `Y` for the pull-back of the
bundle `P` along `f : Y → X`, with the induced choice of points, is the number of the image of
the chain for `P`. -/
theorem chainWeight_pullback (f : C(Y, X)) (z : singularChain Y 3) :
    (P.pullback f).chainWeight ω (P.pullbackPoints f S) z =
      P.chainWeight ω S (singularChainPush 3 f z) := by
  rw [chainWeight, chainWeight, linearCombination_singularChainPush,
    charCochain_eq_singularCochainMap P (P.pullback f) f
      (F := fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2)
      (continuous_snd.comp continuous_subtype_val) (fun _ _ => rfl) (fun e => e.2.symm) S
      (P.pullbackPoints f S) (fun _ => rfl) ω]
  rfl

variable {ω}

/-- For a `3`-cocycle the number of a boundary is `1`. -/
theorem chainWeight_singularChainBoundary (hω : groupCohomology.IsMulCocycle₃B ω)
    (c : singularChain X 4) : P.chainWeight ω S (singularChainBoundary X 4 c) = 1 := by
  rw [chainWeight, ← linearCombination_singularCoboundary_eq (R := ℤ),
    mem_singularCocycles_iff.1 (P.charCochain_mem_singularCocycles S hω)]
  simp

/-- For a `3`-cocycle, the number of the cycle of an oriented triangulation of dimension `3`
is the exponentiated action of the bundle on the closed manifold, for every choice of points. -/
theorem chainWeight_singularChain (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X}
    (o : T.Orientation 3) :
    P.chainWeight ω S o.singularChain =
      P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o := by
  rw [action, charNumber, P.charClass_eq_mk_charCochain hω S,
    TriangulationB.kronecker_mk_fundamentalClass, chainWeight,
    TriangulationB.Orientation.singularChain, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single]

end ChainWeight

/-- For a `3`-cocycle, the number of a cycle does not depend on the choice of the points in the
fibres: the numbers of two choices differ by the value of the prism cochain on the boundary of
the chain. -/
theorem chainWeight_eq_of_boundary_eq_zero (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S S' : ∀ x, P.proj ⁻¹' {x}) {z : singularChain X 3}
    (hz : singularChainBoundary X 3 z = 0) : P.chainWeight ω S z = P.chainWeight ω S' z := by
  have h := P.linearCombination_prismCochain_boundary hω S S' z
  rw [hz, map_zero] at h
  rw [chainWeight, chainWeight, sub_eq_zero.1 h.symm]

variable {X : BordismB.ClosedOrientedManifold 3}

/-- For a `3`-cocycle, the action of a bundle over a closed oriented `3`-manifold does not
depend on the cycle that represents the fundamental class: two such cycles differ by a
boundary, on which the cocycle of the bundle vanishes. -/
theorem closedAction_eq_of_cycle (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p})
    (x x' : BordismB.FundamentalCycle X) : P.closedAction ω hω S x = P.closedAction ω hω S x' := by
  obtain ⟨b, hb⟩ := X.exists_boundary_eq_sub x'.isFundamentalCycle x.isFundamentalCycle
  have h : x.chain = x'.chain + singularChainBoundary X.carrier 4 b := by
    rw [hb]
    abel
  rw [closedAction, closedAction, h, chainWeight_add, chainWeight_singularChainBoundary P S hω,
    mul_one]

/-- For a `3`-cocycle, the action of a bundle over a closed oriented `3`-manifold does not
depend on the choice of the points in the fibres. -/
theorem closedAction_eq_of_points (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S S' : ∀ p, P.proj ⁻¹' {p})
    (x : BordismB.FundamentalCycle X) : P.closedAction ω hω S x = P.closedAction ω hω S' x :=
  P.chainWeight_eq_of_boundary_eq_zero hω S S'
    (Manifold.IsFundamentalCycle.boundary_eq_zero x.isFundamentalCycle)

/-- **The action on a closed oriented `3`-manifold depends only on the isomorphism class of the
bundle.**  For a `3`-cocycle, isomorphic bundles have the same action, for all choices of the
points in the fibres and of the cycles that represent the fundamental class. -/
theorem closedAction_eq_of_iso {P P' : PrincipalBundleB Γ X.carrier} (e : P ≅ P')
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p})
    (S' : ∀ p, P'.proj ⁻¹' {p}) (x x' : BordismB.FundamentalCycle X) :
    P.closedAction ω hω S x = P'.closedAction ω hω S' x' := by
  rw [P.closedAction_eq_of_cycle hω S x x', ← P'.closedAction_eq_of_points hω (e.hom.mapPoints S)]
  exact (chainWeight_mapPoints e.hom ω S x'.chain).symm

end PrincipalBundleB

end FiniteGauge
