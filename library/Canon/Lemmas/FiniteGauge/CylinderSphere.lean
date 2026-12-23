/-
The cylinder over the two-sphere, a bordism on which the bundles with a fixed restriction to the
outgoing end have no automorphisms, and the norm of the summands of the path integral.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.FundamentalChain
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.RelativeBundle
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The cylinder over the two-sphere

The cylinder `[0, 1] × S²` is a bordism from the sphere to itself with a non-empty outgoing end.
It is simply connected, so a principal bundle on it has as many automorphisms as the group has
elements, while any two bundles with an identification of the restriction to the outgoing end
are isomorphic by exactly one morphism.  The summands of the path integral of a bordism have
the norm of the values of the section, and for the trivial cocycle the constant functions form
an invariant section.  These facts compute the path integral of the cylinder over the sphere
without the amplitudes of the state spaces.

## Main results

* `BordismB.ClosedOrientedManifold.sphere.fundamentalCycle`: the fundamental cycle of the
  sphere given by the boundary of the simplex.
* `BordismB.simplyConnectedSpace_cylinder_sphere`: the cylinder over `S²` is simply connected.
* `FiniteGauge.nonempty_unique_hom_cylinder_sphere`: bundles on the cylinder over `S²` with an
  identification of the restriction to the outgoing end are uniquely isomorphic.
* `FiniteGauge.card_aut_cylinder_sphere`: a bundle on the cylinder over `S²` has as many
  automorphisms as the group has elements.
* `FiniteGauge.norm_map_hom_chainAction`: the summand of the path integral has the norm of the
  value of the section.
* `FiniteGauge.map_hom_chainAction_eq_of_hom`: the summand is the same on isomorphic bundles
  with an identification.
* `FiniteGauge.constLineSection`: the constant sections of the line bundle of the trivial
  cocycle.
-/

universe u v

open CategoryTheory AlgebraicTopology

noncomputable section

namespace BordismB

/-- The fundamental cycle of the sphere `Sⁿ`, as a closed oriented manifold, given by the
boundary of the `(n + 1)`-simplex with the signs `(-1) ^ a` of its facets. -/
def ClosedOrientedManifold.sphere.fundamentalCycle (n : ℕ) :
    FundamentalCycle (ClosedOrientedManifold.sphere n) :=
  ⟨(Manifold.sphereTriangulationOrientation n).singularChain,
    Manifold.isFundamentalCycle_sphereTriangulation n⟩

/-- The cylinder over the sphere `S²` is simply connected. -/
theorem simplyConnectedSpace_cylinder_sphere :
    SimplyConnectedSpace (cylinder (ClosedOrientedManifold.sphere 2)).carrier := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
    inferInstance
  exact (SimplyConnectedSpace.prod :
    SimplyConnectedSpace (Set.Icc (0 : ℝ) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))

/-- The cylinder over a closed oriented manifold is locally path connected. -/
theorem locallyPathConnectedSpace_cylinder {m : ℕ} (M : ClosedOrientedManifold m) :
    LocallyPathConnectedSpace (cylinder M).carrier :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (m + 1)) _

end BordismB

namespace FiniteGauge

open PrincipalBundleB BordismB

variable {Γ : Type v} [Group Γ]

/-- **The cylinder over the sphere.**  Any two bundles on the cylinder over `S²` with an
identification of the restriction to the outgoing end are isomorphic by exactly one morphism:
the cylinder is simply connected and its outgoing end is connected and not empty. -/
theorem nonempty_unique_hom_cylinder_sphere
    {Q : PrincipalBundleB Γ (ClosedOrientedManifold.sphere 2).carrier}
    (a b : CostructuredArrow
      (pullbackFunctor Γ (cylinder (ClosedOrientedManifold.sphere 2)).outEnd) Q) :
    Nonempty (Unique (a ⟶ b)) := by
  have := simplyConnectedSpace_cylinder_sphere
  have := locallyPathConnectedSpace_cylinder (ClosedOrientedManifold.sphere 2)
  have : SimplyConnectedSpace (ClosedOrientedManifold.sphere 2).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : PathConnectedSpace (ClosedOrientedManifold.sphere 2).carrier := inferInstance
  have := full_pullbackFunctor_of_simplyConnectedSpace (Γ := Γ)
    (cylinder (ClosedOrientedManifold.sphere 2)).outEnd
  have := faithful_pullbackFunctor (Γ := Γ) (cylinder (ClosedOrientedManifold.sphere 2)).outEnd
  exact CostructuredArrow.nonempty_unique_hom
    (pullbackFunctor Γ (cylinder (ClosedOrientedManifold.sphere 2)).outEnd) a b

/-- A bundle on the cylinder over the sphere `S²` has as many automorphisms as the group has
elements. -/
theorem card_aut_cylinder_sphere
    (P : PrincipalBundleB Γ (cylinder (ClosedOrientedManifold.sphere 2)).carrier) :
    Nat.card (Aut P) = Nat.card Γ := by
  have := simplyConnectedSpace_cylinder_sphere
  have := locallyPathConnectedSpace_cylinder (ClosedOrientedManifold.sphere 2)
  exact card_aut_of_simplyConnectedSpace P

section Norm

variable {Y₀ Y₁ : ClosedOrientedManifold 2} {W : BordismB Y₀ Y₁} {y₀ : FundamentalCycle Y₀}
  {y₁ : FundamentalCycle Y₁} {ω : Γ → Γ → Γ → Circle}

/-- **The summand has the norm of the value of the section.**  For a `3`-cocycle and a bordism
between closed oriented surfaces, the summand of a bundle `P` with an identification `θ` in the
path integral has the norm of the value of the section at the restriction of `P` to the
incoming end: the action of the fundamental chain and the map of lines of `θ` are unitary. -/
theorem norm_map_hom_chainAction (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : W.FundamentalChain y₀ y₁)
    (v : ModuleCat.sectionsSubmodule
      (cycleLineBundle ω hω y₀.chain ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    {Q : PrincipalBundleB Γ Y₁.carrier} (P : PrincipalBundleB Γ W.carrier)
    (θ : P.pullback W.outEnd ⟶ Q) :
    ‖(cycleLineBundle ω hω y₁.chain).map θ
        (P.cycleChainAction ω hω z.toChainBetween (v.1 (P.pullback W.inEnd)))‖ =
      ‖(show (cycleLineBundle ω hω y₀.chain).obj (P.pullback W.inEnd) from
        v.1 (P.pullback W.inEnd))‖ :=
  (LinearIsometryEquiv.norm_map _ _).trans
    (P.norm_chainAction_apply (fun _ hc => Y₀.exists_boundary_eq hc)
      (fun _ hc => Y₁.exists_boundary_eq hc) hω z.toChainBetween _)

/-- An invariant section of the line bundle has the same norm at isomorphic bundles. -/
theorem norm_section_eq_of_iso {X : Type} [TopologicalSpace X] {y : singularChain X 2}
    [Fact (singularChainBoundary X 2 y = 0)]
    (hω : groupCohomology.IsMulCocycle₃B ω)
    (v : ModuleCat.sectionsSubmodule
      (cycleLineBundle ω hω y ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    {P Q : PrincipalBundleB Γ X} (φ : P ⟶ Q) :
    ‖(show (cycleLineBundle ω hω y).obj Q from v.1 Q)‖ =
      ‖(show (cycleLineBundle ω hω y).obj P from v.1 P)‖ := by
  have h : (cycleLineBundle ω hω y).map φ (v.1 P) = v.1 Q := v.2 φ
  rw [← h]
  exact LinearIsometryEquiv.norm_map _ _

end Norm

section Summand

open Simplicial Opposite

variable {X Y₀ Y₁ : Type u} [TopologicalSpace X] [TopologicalSpace Y₀] [TopologicalSpace Y₁]
  {ι₀ : C(Y₀, X)} {ι₁ : C(Y₁, X)} {y₀ : singularChain Y₀ 2} {y₁ : singularChain Y₁ 2}
  [Fact (singularChainBoundary Y₀ 2 y₀ = 0)] [Fact (singularChainBoundary Y₁ 2 y₁ = 0)]
  {ω : Γ → Γ → Γ → Circle}

/-- **The summand of the path integral depends on the class only.**  A morphism between two
bundles on `X` with an identification of the pull-back to `Y₁` carries the summand of the one to
the summand of the other: the section is invariant, the action of the chain is natural in the
bundle, and the identifications are compatible. -/
theorem map_hom_chainAction_eq_of_hom (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : ChainBetween (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₀)).app (op ⦋2⦌)) y₀)
      (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι₁)).app (op ⦋2⦌)) y₁))
    (v : ModuleCat.sectionsSubmodule (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    {Q : PrincipalBundleB Γ Y₁} {a b : CostructuredArrow (pullbackFunctor Γ ι₁) Q} (f : a ⟶ b) :
    (cycleLineBundle ω hω y₁).map a.hom (a.left.cycleChainAction ω hω z (v.1 (a.left.pullback ι₀))) =
      (cycleLineBundle ω hω y₁).map b.hom (b.left.cycleChainAction ω hω z (v.1 (b.left.pullback ι₀))) := by
  have hv : (cycleLineBundle ω hω y₀).map (f.left.pullback ι₀) (v.1 (a.left.pullback ι₀)) =
      v.1 (b.left.pullback ι₀) := v.2 (f.left.pullback ι₀)
  have hw : (cycleLineBundle ω hω y₁).map a.hom =
      (cycleLineBundle ω hω y₁).map (f.left.pullback ι₁) ≫ (cycleLineBundle ω hω y₁).map b.hom :=
    (congrArg (cycleLineBundle ω hω y₁).map (CostructuredArrow.w f).symm).trans
      ((cycleLineBundle ω hω y₁).map_comp ((pullbackFunctor Γ ι₁).map f.left) b.hom)
  rw [← hv, chainAction_hom f.left hω z, hw]
  rfl

end Summand

section Const

variable {X : Type u} [TopologicalSpace X]

/-- The constant section with value `c` of the line bundle of the trivial cocycle: on every
bundle it is the function with value `c` at every choice of points and every cycle.  All the
phases of the trivial cocycle are `1`. -/
def constLineSection (Γ : Type v) [Group Γ] (y : singularChain X 2)
    [Fact (singularChainBoundary X 2 y = 0)] (c : ℂ) :
    ModuleCat.sectionsSubmodule
      (cycleLineBundle (1 : Γ → Γ → Γ → Circle) groupCohomology.isMulCocycle₃_one y ⋙
        forget₂ HermitianSpace (ModuleCat ℂ)) :=
  ⟨fun P => (⟨fun _ _ => c,
      fun S _ _ a _ => by
        have h : P.charCochain S (1 : Γ → Γ → Γ → Circle) = 0 := rfl
        rw [h, Finsupp.linearCombination_zero, LinearMap.zero_apply, toMul_zero, Circle.coe_one,
          one_mul],
      fun S S' y' => by
        have h : P.prismCochain (1 : Γ → Γ → Γ → Circle) S S' = 0 := by
          funext σ
          simp [prismCochain, prismWeight]
        rw [h, Finsupp.linearCombination_zero, LinearMap.zero_apply, toMul_zero, Circle.coe_one,
          one_mul]⟩ :
      P.line (1 : Γ → Γ → Γ → Circle) y),
    fun {_ _} _ => rfl⟩

/-- The value of the constant section. -/
theorem constLineSection_apply (y : singularChain X 2) [Fact (singularChainBoundary X 2 y = 0)]
    (c : ℂ) (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (y' : homologousChains y) :
    ((constLineSection Γ y c).1 P : P.line (1 : Γ → Γ → Γ → Circle) y).1 S y' = c :=
  rfl

end Const

end FiniteGauge
