/-
Tests for the action of a principal bundle over a closed oriented 3-manifold.
-/
import Canon.Bordism.FundamentalChain
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.FiniteGauge.BoundaryAction
import Canon.FiniteGauge.CharClass.Sanity
import Canon.FiniteGauge.ClosedAction
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.ClosedAction
import Canon.Lemmas.FiniteGauge.ConstantCochain
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.FiniteGauge.TorusAction
import Canon.Lemmas.FiniteGauge.TorusBundle
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Triangulation.LensSpace
import Canon.Lemmas.Triangulation.TopSimplices

/-!
# Tests for `FiniteGauge.PrincipalBundleB.closedAction`

* The number `⟨P^*ω(S), z⟩` of a chain: `ω` of the transports along the edges `01`, `12`, `23`
  on a singular simplex, multiplicative in the chain, `1` on boundaries for a cocycle.  The
  cocycle law is needed: for a constant function other than `1`, which is no cocycle, the number
  is not `1` on the boundary of a singular `4`-simplex, and it depends on the cycle that
  represents the fundamental class.
* The formula: the action is the product over the singular simplices of the cycle of `ω` of the
  transports along the edges, with the coefficients as exponents.
* Well defined: points in the fibres and a fundamental cycle always exist, and the action
  depends neither on the points chosen in the fibres nor on the cycle that represents the
  fundamental class, so it is one number; isomorphic bundles have the same action.
* The action of a triangulated manifold: when an oriented triangulation induces the orientation
  of the manifold, the action is the value of the characteristic class of the bundle on the
  fundamental class of the triangulation (`FiniteGauge.PrincipalBundleB.action`).
* The action on a manifold with boundary: for a chain with empty ends, a fundamental cycle of
  the closed manifold, the map between the lines of the ends
  (`FiniteGauge.PrincipalBundleB.chainAction`) is the multiplication by the action.
* Values: `1` for a bundle with a continuous section, such as the product bundle, and for every
  bundle over the sphere `S³`; for the product bundle with the points `(p, h p)`, `h` any
  function to the group, the product of `ω` of the quotients `(h p)⁻¹ * h p'` along the edges
  of the simplices; on the torus `ℝ³ / ℤ³` the product of the values of the cocycle
  at the transports along the three coordinate loops in their six orders, with signs, for
  instance `exp (2 * π * I / 3)` for the group `(ℤ / 3)³` and the cocycle `ζ ^ (a₁ b₂ c₃)`,
  which is not the action for the opposite orientation.
* The cocycle: the action is multiplicative in `ω`, it is `1` for the trivial cocycle and for
  a cocycle that is the coboundary of a function of two group elements, so it depends only on
  the cohomology class of the cocycle.
* The manifold: reversing the orientation inverts the action; the action of a bundle over a
  disjoint union is the product of the actions of its restrictions; the action of a pull-back
  along a map that carries a fundamental cycle to a fundamental cycle is the action of the
  bundle.
-/

namespace FiniteGauge

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology PrincipalBundleB BordismB

section Number

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The number of a singular simplex: `ω` of the transports of the bundle along the edges `01`,
`12`, `23` of the simplex, relative to the chosen points. -/
theorem chainWeight_simplex (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S : ∀ x, P.proj ⁻¹' {x}) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    P.chainWeight ω S (Finsupp.single σ 1) =
      ω (P.transport S (SingularSimplex.vertexPath σ 0 1))
        (P.transport S (SingularSimplex.vertexPath σ 1 2))
        (P.transport S (SingularSimplex.vertexPath σ 2 3)) := by
  rw [chainWeight_single, zpow_one]

/-- The number of a sum of chains is the product of the numbers, the number of the opposite
chain is the inverse and the number of the zero chain is `1`: the number is the exponential of
an additive quantity. -/
theorem chainWeight_add_and_neg_and_zero (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S : ∀ x, P.proj ⁻¹' {x}) (z z' : singularChain X 3) :
    P.chainWeight ω S (z + z') = P.chainWeight ω S z * P.chainWeight ω S z' ∧
      P.chainWeight ω S (-z) = (P.chainWeight ω S z)⁻¹ ∧ P.chainWeight ω S 0 = 1 :=
  ⟨P.chainWeight_add ω S z z', P.chainWeight_neg ω S z, P.chainWeight_zero ω S⟩

/-- For a `3`-cocycle the number of a boundary is `1`: the cochain of the bundle is a
cocycle. -/
theorem chainWeight_boundary_eq_one (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ x, P.proj ⁻¹' {x}) (c : singularChain X 4) :
    P.chainWeight ω S (singularChainBoundary X 4 c) = 1 :=
  P.chainWeight_singularChainBoundary S hω c

/-- The cocycle equation is needed: for the constant function with the value `c`, a cocycle
only for `c = 1`, the number of the boundary of a singular `4`-simplex is `c`. -/
theorem chainWeight_const_boundary_simplex (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (c : Circle) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋4⦌) :
    P.chainWeight (fun _ _ _ => c) S (singularChainBoundary X 4 (Finsupp.single σ 1)) = c :=
  congrArg Additive.toMul (P.linearCombination_charCochain_const_boundary_single S c σ)

/-- Something that fails: for a function that is no cocycle the number of a cycle that
represents the fundamental class depends on the cycle, so such a function has no action.  On
the sphere `S³`, for the constant function whose value is a primitive third root of unity, a
bundle has different numbers on two fundamental cycles. -/
theorem exists_chainWeight_fundamentalCycle_ne :
    ∃ (P : PrincipalBundleB (Multiplicative (ZMod 2)) (ClosedOrientedManifold.sphere 3).carrier)
      (S : ∀ p, P.proj ⁻¹' {p}) (x x' : FundamentalCycle (ClosedOrientedManifold.sphere 3)),
      P.chainWeight (fun _ _ _ => ZMod.toCircle (1 : ZMod 3)) S x.chain ≠
        P.chainWeight (fun _ _ _ => ZMod.toCircle (1 : ZMod 3)) S x'.chain := by
  obtain ⟨P⟩ : Nonempty (PrincipalBundleB (Multiplicative (ZMod 2))
    (ClosedOrientedManifold.sphere 3).carrier) := inferInstance
  obtain ⟨S⟩ := P.nonempty_points
  obtain ⟨y, hy⟩ := (ClosedOrientedManifold.sphere 3).exists_isFundamentalCycle
  obtain ⟨p⟩ : Nonempty (ClosedOrientedManifold.sphere 3).carrier := inferInstance
  let σ : (TopCat.toSSet.obj (TopCat.of (ClosedOrientedManifold.sphere 3).carrier)) _⦋4⦌ :=
    SingularSimplex.ofMap (ContinuousMap.const _ p)
  refine ⟨P, S, ⟨y, hy⟩, ⟨_, hy.add_boundary (Finsupp.single σ 1) rfl⟩, fun h => ?_⟩
  change _ = P.chainWeight _ S (y + _) at h
  rw [chainWeight_add, chainWeight_const_boundary_simplex] at h
  exact LensThreeOne.toCircle_one_ne_one (mul_eq_left.1 h.symm)

/-- A computed value: the numbers of the product bundle over the standard `3`-simplex on the
identity simplex.  For the points `(x, h x)`, with any function `h` to the group, the number is
`ω` of the quotients of the values of `h` at successive vertices.  It depends on `h`. -/
theorem chainWeight_productBundle_stdSimplex {Γ : Type} [Group Γ]
    (h : stdSimplex ℝ (Fin 4) → Γ) (ω : Γ → Γ → Γ → Circle) :
    (productBundle Γ (stdSimplex ℝ (Fin 4))).chainWeight ω (fun x => ⟨(x, h x), rfl⟩)
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1) =
      ω ((h (stdSimplex.vertex 0))⁻¹ * h (stdSimplex.vertex 1))
        ((h (stdSimplex.vertex 1))⁻¹ * h (stdSimplex.vertex 2))
        ((h (stdSimplex.vertex 2))⁻¹ * h (stdSimplex.vertex 3)) := by
  rw [chainWeight, Finsupp.linearCombination_single, one_smul,
    charCochain_productBundle_stdSimplex]
  rfl

end Number

section Formula

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3}

/-- **The formula.**  The action is the product, over the singular simplices of the cycle, of
`ω` of the transports of the bundle along the edges `01`, `12`, `23` of the simplex, relative
to the chosen points, raised to the coefficient of the simplex. -/
theorem closedAction_eq_prod (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X) :
    P.closedAction ω hω S x = ∏ σ ∈ x.chain.support,
      ω (P.transport S (SingularSimplex.vertexPath σ 0 1))
        (P.transport S (SingularSimplex.vertexPath σ 1 2))
        (P.transport S (SingularSimplex.vertexPath σ 2 3)) ^ x.chain σ := by
  rw [closedAction, chainWeight, Finsupp.linearCombination_apply, Finsupp.sum, toMul_sum]
  exact Finset.prod_congr rfl fun σ _ => toMul_zsmul _ _

end Formula

section WellDefined

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3}

/-- **The action is well defined.**  The action of a bundle over a closed oriented `3`-manifold
is the same for all choices of the points in the fibres and all cycles that represent the
fundamental class. -/
theorem closedAction_eq_of_points_of_cycle (P : PrincipalBundleB Γ X.carrier)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S S' : ∀ p, P.proj ⁻¹' {p}) (x x' : FundamentalCycle X) :
    P.closedAction ω hω S x = P.closedAction ω hω S' x' :=
  (P.closedAction_eq_of_points hω S S' x).trans (P.closedAction_eq_of_cycle hω S' x x')

/-- **The action of a bundle is one number.**  Every bundle has points in its fibres and every
closed oriented `3`-manifold has a fundamental cycle, so the action can be formed; all choices
give the same number. -/
theorem existsUnique_closedAction (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    ∃! c : Circle, ∃ (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X),
      P.closedAction ω hω S x = c := by
  obtain ⟨S⟩ := P.nonempty_points
  obtain ⟨y, hy⟩ := X.exists_isFundamentalCycle
  refine ⟨P.closedAction ω hω S ⟨y, hy⟩, ⟨S, ⟨y, hy⟩, rfl⟩, ?_⟩
  rintro c ⟨S', x', rfl⟩
  exact closedAction_eq_of_points_of_cycle P hω S' S x' ⟨y, hy⟩

/-- **Functoriality.**  Isomorphic bundles have the same action. -/
theorem closedAction_eq_of_nonempty_iso {P P' : PrincipalBundleB Γ X.carrier}
    (h : Nonempty (P ≅ P')) {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S : ∀ p, P.proj ⁻¹' {p}) (S' : ∀ p, P'.proj ⁻¹' {p}) (x x' : FundamentalCycle X) :
    P.closedAction ω hω S x = P'.closedAction ω hω S' x' :=
  h.elim fun e => closedAction_eq_of_iso e hω S S' x x'

end WellDefined

section Triangulated

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3}

/-- **The action of a triangulated manifold.**  When an oriented triangulation induces the
orientation of the closed oriented `3`-manifold, the action of a bundle is the value of the
characteristic class of the bundle on the fundamental class of the triangulation. -/
theorem closedAction_eq_action (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X)
    {T : TriangulationB X.carrier} (o : T.Orientation 3) (ho : o.IsFundamental X.orientation) :
    P.closedAction ω hω S x =
      P.action (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf o :=
  (action_eq_toMul_linearCombination_of_isFundamentalCycle X.orientation o
    (o.isFundamentalCycle_singularChain_of_forall_isLocalCycleAt ho.1 ho.2) P
    hω.isMulCocycleOf S x.chain x.isFundamentalCycle).symm

end Triangulated

section Boundary

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3} {Y₀ Y₁ : Type}
  [TopologicalSpace Y₀] [TopologicalSpace Y₁] {ι₀ : C(Y₀, X.carrier)} {ι₁ : C(Y₁, X.carrier)}
  {y₀ : singularChain Y₀ 2} {y₁ : singularChain Y₁ 2}
  [Fact (singularChainBoundary Y₀ 2 y₀ = 0)] [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]

/-- **The action on a manifold with boundary, in the closed case.**  The action of a bundle on
a chain between cycles of two ends (`FiniteGauge.PrincipalBundleB.chainAction`) is a map between
the lines of the ends.  When both ends are empty and the chain is a fundamental cycle of the
closed manifold, it is the multiplication by the action of the bundle on the closed manifold;
the lines of the empty ends are the functions on the one choice of points and the one cycle,
the zero chain. -/
theorem chainAction_apply_eq_closedAction_mul [IsEmpty Y₀] [IsEmpty Y₁]
    (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X)
    (z : ChainBetween (singularChainPush 2 ι₀ y₀) (singularChainPush 2 ι₁ y₁))
    (hz : z.chain = x.chain) (l : (cycleLineBundle ω hω y₀).obj (P.pullback ι₀))
    (S₁ : ∀ y, (P.pullback ι₁).proj ⁻¹' {y}) (S₀ : ∀ y, (P.pullback ι₀).proj ⁻¹' {y})
    (c₁ : homologousChains y₁) (c₀ : homologousChains y₀) :
    ((P.cycleChainAction ω hω z l : (P.pullback ι₁).line ω y₁)).1 S₁ c₁ =
      (P.closedAction ω hω S x : ℂ) * (l : (P.pullback ι₀).line ω y₀).1 S₀ c₀ := by
  have e₀ : ∀ (n : ℕ) (c : singularChain Y₀ n), c = 0 := fun n c =>
    have := isEmpty_singularSimplex (X := Y₀) n
    Subsingleton.elim _ _
  have e₁ : ∀ (n : ℕ) (c : singularChain Y₁ n), c = 0 := fun n c =>
    have := isEmpty_singularSimplex (X := Y₁) n
    Subsingleton.elim _ _
  have h₀ : ∀ c : singularChain Y₀ 3, singularChainBoundary Y₀ 3 c = 0 →
      ∃ b : singularChain Y₀ 4, singularChainBoundary Y₀ 4 b = c := fun c _ =>
    ⟨0, (map_zero _).trans (e₀ 3 c).symm⟩
  have h₁ : ∀ c : singularChain Y₁ 3, singularChainBoundary Y₁ 3 c = 0 →
      ∃ b : singularChain Y₁ 4, singularChainBoundary Y₁ 4 b = c := fun c _ =>
    ⟨0, (map_zero _).trans (e₁ 3 c).symm⟩
  have hc₁ : c₁ = homologousChains.base y₁ := Subtype.ext ((e₁ 2 _).trans (e₁ 2 _).symm)
  have hc₀ : c₀ = homologousChains.base y₀ := Subtype.ext ((e₀ 2 _).trans (e₀ 2 _).symm)
  have hS₁ : S₁ = P.pullbackPoints ι₁ S := funext fun y => (IsEmpty.false y).elim
  have hS₀ : S₀ = P.pullbackPoints ι₀ S := funext fun y => (IsEmpty.false y).elim
  rw [hc₁, hc₀, hS₁, hS₀, P.chainAction_apply h₀ h₁ hω z S l, hz]
  rfl

end Boundary

section Values

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3}

/-- A bundle with a continuous section, that is a trivial bundle, has the action `1` for every
cocycle: relative to the points of the section all transports are trivial. -/
theorem closedAction_eq_one_of_continuous (P : PrincipalBundleB Γ X.carrier)
    (S : ∀ p, P.proj ⁻¹' {p}) (hS : Continuous fun p => (S p : P.TotalSpace))
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (x : FundamentalCycle X) :
    P.closedAction ω hω S x = 1 := by
  have h : P.charCochain S ω = 0 := by
    funext σ
    simp only [charCochain, P.transport_eq_one_of_continuous S hS, hω.map_one_one_one]
    rfl
  rw [closedAction, chainWeight, h]
  simp

/-- An example: the product bundle over a closed oriented `3`-manifold has the action `1`, for
every cocycle, every choice of points and every fundamental cycle. -/
theorem closedAction_productBundle {Γ : Type} [Group Γ] (X : ClosedOrientedManifold 3)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (S : ∀ p, (productBundle Γ X.carrier).proj ⁻¹' {p}) (x : FundamentalCycle X) :
    (productBundle Γ X.carrier).closedAction ω hω S x = 1 :=
  ((productBundle Γ X.carrier).closedAction_eq_of_points hω S (fun p => ⟨(p, 1), rfl⟩) x).trans
    (closedAction_eq_one_of_continuous _ _ (continuous_productBundle_one Γ X.carrier) hω x)

/-- A computed value: the product bundle with the points `(p, h p)`, for any function `h` to
the group, continuous or not.  The transport along a path from `p` to `p'` is `(h p)⁻¹ * h p'`,
so the action is the product, over the singular simplices of the cycle, with vertices `p₀`,
`p₁`, `p₂`, `p₃`, of `ω ((h p₀)⁻¹ * h p₁) ((h p₁)⁻¹ * h p₂) ((h p₂)⁻¹ * h p₃)`, raised to the
coefficient of the simplex. -/
theorem closedAction_productBundle_eq_prod {Γ : Type} [Group Γ] (X : ClosedOrientedManifold 3)
    (h : X.carrier → Γ) {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (x : FundamentalCycle X) :
    (productBundle Γ X.carrier).closedAction ω hω (fun p => ⟨(p, h p), rfl⟩) x =
      ∏ σ ∈ x.chain.support,
        ω ((h (SingularSimplex.toMap σ (stdSimplex.vertex 0)))⁻¹ *
            h (SingularSimplex.toMap σ (stdSimplex.vertex 1)))
          ((h (SingularSimplex.toMap σ (stdSimplex.vertex 1)))⁻¹ *
            h (SingularSimplex.toMap σ (stdSimplex.vertex 2)))
          ((h (SingularSimplex.toMap σ (stdSimplex.vertex 2)))⁻¹ *
            h (SingularSimplex.toMap σ (stdSimplex.vertex 3))) ^ x.chain σ := by
  rw [closedAction_eq_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  exact congrArg (fun t : Additive Circle => Additive.toMul t ^ x.chain σ)
    (charCochain_productBundle h ω σ)

/-- The sphere `S³`: every bundle has the action `1`, for every cocycle, every choice of points
and every fundamental cycle; the sphere is simply connected. -/
theorem closedAction_sphere (P : PrincipalBundleB Γ (ClosedOrientedManifold.sphere 3).carrier)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p})
    (x : FundamentalCycle (ClosedOrientedManifold.sphere 3)) : P.closedAction ω hω S x = 1 := by
  obtain ⟨⟨T, o, h⟩, h1⟩ := action_sphere (Γ := Γ) 1
  exact (action_eq_toMul_linearCombination_of_isFundamentalCycle
    (ClosedOrientedManifold.sphere 3).orientation o h P hω.isMulCocycleOf S x.chain
    x.isFundamentalCycle).symm.trans (h1 T o P _ hω.isMulCocycleOf)

end Values

section Cocycle

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3}

/-- The trivial theory: for the trivial cocycle every bundle has the action `1`. -/
theorem closedAction_one (P : PrincipalBundleB Γ X.carrier)
    (h : groupCohomology.IsMulCocycle₃B fun _ _ _ : Γ => (1 : Circle)) (S : ∀ p, P.proj ⁻¹' {p})
    (x : FundamentalCycle X) : P.closedAction (fun _ _ _ => (1 : Circle)) h S x = 1 :=
  P.chainWeight_one S x.chain

/-- The action is multiplicative in the cocycle: the action for the product of two cocycles,
which is a cocycle, is the product of the actions. -/
theorem closedAction_mul (P : PrincipalBundleB Γ X.carrier) {ω ω' : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (hω' : groupCohomology.IsMulCocycle₃B ω')
    (h : groupCohomology.IsMulCocycle₃B fun a b c => ω a b c * ω' a b c)
    (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X) :
    P.closedAction (fun a b c => ω a b c * ω' a b c) h S x =
      P.closedAction ω hω S x * P.closedAction ω' hω' S x := by
  have h' : P.charCochain S (fun a b c => ω a b c * ω' a b c) =
      P.charCochain S ω + P.charCochain S ω' := rfl
  rw [closedAction, closedAction, closedAction, chainWeight, chainWeight, chainWeight, h',
    ← toMul_add]
  congr 1
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]

/-- For a cocycle that is the coboundary of a function `ψ` of two group elements every bundle
has the action `1`: the cochain of the bundle is the coboundary of the cochain of `ψ`, and the
cycle has no boundary. -/
theorem closedAction_coboundary (P : PrincipalBundleB Γ X.carrier) (ψ : Γ → Γ → Circle)
    (h : groupCohomology.IsMulCocycle₃B fun a b c =>
      ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹)
    (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X) :
    P.closedAction (fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹) h S x =
      1 := by
  rw [closedAction, chainWeight, charCochain_eq_cochain₃,
    ← (P.toPathTransport S).singularCoboundary_cochain₂ ψ,
    linearCombination_singularCoboundary_eq (R := ℤ),
    Manifold.IsFundamentalCycle.boundary_eq_zero x.isFundamentalCycle, map_zero]
  rfl

/-- **The action depends only on the cohomology class of the cocycle**: two cocycles whose
quotient is the coboundary of a function of two group elements give every bundle the same
action. -/
theorem closedAction_eq_of_eq_mul_coboundary (P : PrincipalBundleB Γ X.carrier)
    {ω ω' : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω)
    (hω' : groupCohomology.IsMulCocycle₃B ω') (ψ : Γ → Γ → Circle)
    (h : ∀ a b c, ω' a b c = ω a b c * (ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹))
    (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X) :
    P.closedAction ω' hω' S x = P.closedAction ω hω S x := by
  have e : P.charCochain S ω' = P.charCochain S ω +
      P.charCochain S (fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹) := by
    funext σ
    simp only [charCochain, h]
    rfl
  have hψ : Finsupp.linearCombination ℤ
      (P.charCochain S fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹) x.chain =
      0 := by
    rw [charCochain_eq_cochain₃, ← (P.toPathTransport S).singularCoboundary_cochain₂ ψ,
      linearCombination_singularCoboundary_eq (R := ℤ),
      Manifold.IsFundamentalCycle.boundary_eq_zero x.isFundamentalCycle, map_zero]
  rw [closedAction, closedAction, chainWeight, chainWeight, e]
  congr 1
  rw [← add_zero (Finsupp.linearCombination ℤ (P.charCochain S ω) x.chain), ← hψ]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]

end Cocycle

section Manifold

variable {Γ : Type v} [Group Γ] {X X' : ClosedOrientedManifold 3}

/-- **Orientation.**  The opposite of a fundamental cycle is a fundamental cycle of the manifold
with the opposite orientation, and on it the action is the inverse. -/
theorem closedAction_reverse (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X) :
    ∃ x' : FundamentalCycle X.reverse, x'.chain = -x.chain ∧
      closedAction (X := X.reverse) P ω hω S x' = (P.closedAction ω hω S x)⁻¹ :=
  ⟨⟨-x.chain, x.isFundamentalCycle.neg⟩, rfl, P.chainWeight_neg ω S x.chain⟩

/-- The action on the manifold with the opposite orientation is the inverse of the action, for
all choices of the points and of the cycles. -/
theorem closedAction_reverse_eq_inv (P : PrincipalBundleB Γ X.carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S S' : ∀ p, P.proj ⁻¹' {p})
    (x : FundamentalCycle X) (x' : FundamentalCycle X.reverse) :
    closedAction (X := X.reverse) P ω hω S' x' = (P.closedAction ω hω S x)⁻¹ := by
  obtain ⟨x'', -, h⟩ := closedAction_reverse P hω S x
  rw [← h]
  exact closedAction_eq_of_points_of_cycle (X := X.reverse) P hω S' S x' x''

/-- **Naturality.**  If a continuous map `f` between closed oriented `3`-manifolds carries a
fundamental cycle of its source to a fundamental cycle of its target, as an orientation
preserving homeomorphism does, the action of the pull-back of a bundle along `f` is the action
of the bundle, on these cycles and for the induced points. -/
theorem closedAction_pullback (f : C(X'.carrier, X.carrier)) (P : PrincipalBundleB Γ X.carrier)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p})
    (x' : FundamentalCycle X') (x : FundamentalCycle X) (h : x'.push f = x.chain) :
    (P.pullback f).closedAction ω hω (P.pullbackPoints f S) x' = P.closedAction ω hω S x := by
  rw [closedAction, closedAction, chainWeight_pullback, ← h]
  rfl

/-- **Additivity.**  The action of a bundle over a disjoint union of two closed oriented
`3`-manifolds is the product of the actions of its restrictions to the two parts, on a
fundamental cycle which is the sum of fundamental cycles of the parts. -/
theorem closedAction_tensor (P : PrincipalBundleB Γ (X ⊗ X').carrier) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X)
    (x' : FundamentalCycle X') (x'' : FundamentalCycle (X ⊗ X'))
    (h : x''.chain = x.push (⟨Sum.inl, continuous_inl⟩ : C(X.carrier, (X ⊗ X').carrier)) +
      x'.push (⟨Sum.inr, continuous_inr⟩ : C(X'.carrier, (X ⊗ X').carrier))) :
    P.closedAction ω hω S x'' =
      (P.pullback (⟨Sum.inl, continuous_inl⟩ : C(X.carrier, (X ⊗ X').carrier))).closedAction ω
          hω (P.pullbackPoints _ S) x *
        (P.pullback (⟨Sum.inr, continuous_inr⟩ : C(X'.carrier, (X ⊗ X').carrier))).closedAction
          ω hω (P.pullbackPoints _ S) x' := by
  rw [closedAction, closedAction, closedAction, h, chainWeight_add, chainWeight_pullback,
    chainWeight_pullback]
  rfl

end Manifold

section Torus

open Manifold

/-- **The action on the torus.**  Over the torus `ℝ³ / ℤ³` with its standard orientation the
action of a bundle, for every choice of the points and every fundamental cycle, is the product
over the six orders `π` of the three coordinate loops of `ω (g_{π 0}, g_{π 1}, g_{π 2})`, with
the sign of `π` as exponent, where `g₀`, `g₁`, `g₂` are the transports of the bundle along the
coordinate loops relative to any choice `S₀` of points. -/
theorem closedAction_flatTorus_eq_prod {Γ : Type v} [Group Γ]
    (P : PrincipalBundleB Γ (FlatTorus 3)) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) (S₀ S : ∀ p, P.proj ⁻¹' {p})
    (x : FundamentalCycle ⟨FlatTorus 3, FlatTorus.orientation 3⟩) :
    closedAction (X := ⟨FlatTorus 3, FlatTorus.orientation 3⟩) P ω hω S x =
      ∏ π : Equiv.Perm (Fin 3),
        ω (P.transport S₀ (FlatTorus.coordLoop (π 0))) (P.transport S₀ (FlatTorus.coordLoop (π 1)))
          (P.transport S₀ (FlatTorus.coordLoop (π 2))) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  rw [closedAction_eq_of_points_of_cycle (X := ⟨FlatTorus 3, FlatTorus.orientation 3⟩) P hω S S₀
    x ⟨FlatTorus.cubeCycle 3, FlatTorus.isFundamentalCycle_cubeCycle 2⟩]
  exact P.toMul_linearCombination_charCochain_cubeCycle S₀ ω

/-- **All values occur.**  Let `X` be the torus `ℝ³ / ℤ³` with its standard orientation, `Γ` a
commutative group, `g₀`, `g₁`, `g₂` elements of `Γ` and `ω` a `3`-cocycle.  There is a
principal `Γ`-bundle over `X`, one whose transports along the three coordinate loops are `g₀`,
`g₁`, `g₂`, whose action, for every choice of the points and every fundamental cycle, is the
product over the six orders `π` of the loops of `ω (g_{π 0}, g_{π 1}, g_{π 2})`, with the sign
of `π` as exponent. -/
theorem exists_closedAction_flatTorus_eq_prod (X : ClosedOrientedManifold 3)
    (hX : X = ⟨FlatTorus 3, FlatTorus.orientation 3⟩) {Γ : Type} [CommGroup Γ] (g : Fin 3 → Γ)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) :
    ∃ P : PrincipalBundleB Γ X.carrier, ∀ (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X),
      P.closedAction ω hω S x = ∏ π : Equiv.Perm (Fin 3),
        ω (g (π 0)) (g (π 1)) (g (π 2)) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
  subst hX
  obtain ⟨P, S₀, hP⟩ := PrincipalBundleB.exists_transport_coordLoop_eq g
  refine ⟨P, fun S x => ?_⟩
  rw [closedAction_flatTorus_eq_prod P hω S₀ S x]
  simp only [hP]

/-- **A non-trivial action.**  Over the torus `ℝ³ / ℤ³` with its standard orientation there are
a commutative group `Γ` of order `27`, a `3`-cocycle `ω` of `Γ` and a principal `Γ`-bundle whose
action for `ω` is the complex number `exp (2 * π * I / 3)`, for every choice of the points and
every fundamental cycle: the group `(ℤ / 3)³`, the cocycle `ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` with
`ζ = exp (2 * π * I / 3)`, and the bundle of the three generators. -/
theorem exists_closedAction_flatTorus_eq_exp (X : ClosedOrientedManifold 3)
    (hX : X = ⟨FlatTorus 3, FlatTorus.orientation 3⟩) :
    ∃ (Γ : Type) (_ : CommGroup Γ) (ω : Γ → Γ → Γ → Circle)
      (hω : groupCohomology.IsMulCocycle₃B ω) (P : PrincipalBundleB Γ X.carrier),
      Nat.card Γ = 27 ∧ ∀ (S : ∀ p, P.proj ⁻¹' {p}) (x : FundamentalCycle X),
        ((P.closedAction ω hω S x : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  let g : Fin 3 → Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) := fun j =>
    Multiplicative.ofAdd (if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0)
  obtain ⟨P, hP⟩ := exists_closedAction_flatTorus_eq_prod X hX g isMulCocycle₃_toCircle_mul
  refine ⟨Multiplicative (ZMod 3 × ZMod 3 × ZMod 3), inferInstance, _,
    isMulCocycle₃_toCircle_mul, P, ?_, fun S x => ?_⟩
  · rw [Nat.card_eq_fintype_card]
    rfl
  rw [hP S x]
  exact (congrArg Subtype.val prod_toCircle_mul_generators).trans LensThreeOne.coe_toCircle_one

end Torus

section Orientation

variable {Γ : Type v} [Group Γ] {X : ClosedOrientedManifold 3}

/-- The orientation enters the action: when the action of a bundle is the complex number
`exp (2 * π * I / 3)`, as for the bundle over the torus above, its action on the manifold with
the opposite orientation is another number, whatever the points and the fundamental cycles. -/
theorem closedAction_reverse_ne_of_coe_eq_exp (P : PrincipalBundleB Γ X.carrier)
    {ω : Γ → Γ → Γ → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (S S' : ∀ p, P.proj ⁻¹' {p})
    (x : FundamentalCycle X) (x' : FundamentalCycle X.reverse)
    (h : ((P.closedAction ω hω S x : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    closedAction (X := X.reverse) P ω hω S' x' ≠ P.closedAction ω hω S x := by
  intro h'
  have h1 : P.closedAction ω hω S x = ZMod.toCircle (1 : ZMod 3) :=
    Subtype.ext (h.trans LensThreeOne.coe_toCircle_one.symm)
  rw [closedAction_reverse_eq_inv P hω S S' x x', h1] at h'
  exact LensThreeOne.toCircle_one_ne_inv h'.symm

end Orientation

end FiniteGauge
