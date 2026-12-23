/-
The hermitian lines of the principal bundles over a closed oriented manifold form a hermitian
line bundle over the groupoid of the bundles; values for surfaces, coboundaries and points.
-/
import Canon.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.BundleLine
import Canon.Lemmas.FiniteGauge.PointPhase
import Canon.Lemmas.FiniteGauge.StateSpaceLine

/-!
# The line bundle of a cocycle over the bundles on a closed manifold

The hermitian lines `L_Q` of the principal bundles `Q` over a closed oriented manifold `Y` of
dimension `d`, for a `(d + 1)`-cocycle of the group (`FiniteGauge.nerveBundleLine`), are the values
of a functor from the groupoid of the bundles to the hermitian lines and their unitary
isomorphisms: a morphism of bundles acts by transport of structure.

## Main definitions

* `FiniteGauge.nerveBundleLine.map f`: the unitary isomorphism of the lines that a morphism `f` of
  bundles induces.
* `FiniteGauge.bundleLineFunctor α hα Y`: the hermitian line bundle `Q ↦ L_Q`.
* `FiniteGauge.nerveBundleLine.lineBundleEquiv`: on a closed oriented surface the line `L_Q` is the
  value of the line bundle of a `3`-cocycle (`FiniteGauge.lineBundle`).
* `FiniteGauge.nerveBundleLine.ofCochain β`: for the coboundary of a cochain `β` the line `L_Q` has
  the element `(S, y) ↦ ⟨S^*β, y⟩`, of norm one.

## Main results

* `FiniteGauge.nerveBundleLine.apply_eq_of_one`: for the trivial cocycle the elements of `L_Q` are
  the constant functions.
* `FiniteGauge.nerveBundleLine.apply_points_point`: over the positive point and for a character `χ`
  of the group, the line `L_Q` consists of the functions `l` on the fibre of `Q` with
  `l (p · g) = χ g * l p`.
-/

universe v

open AlgebraicTopology CategoryTheory ComplexConjugate groupCohomology Simplicial

noncomputable section

namespace FiniteGauge

open BordismB

variable {Γ : Type v} [Group Γ]

namespace PrincipalBundleB

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A morphism of principal bundles preserves the cochains of the bundles, in every degree. -/
theorem transportCochain_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (ω : (Fin n → Γ) → Circle) (S : ∀ x, P.proj ⁻¹' {x}) :
    Q.transportCochain (f.mapPoints S) ω = P.transportCochain S ω := by
  rw [transportCochain_eq_cochain, transportCochain_eq_cochain, toPathTransport_mapPoints]

/-- A morphism of principal bundles preserves the prism cochains, in every degree. -/
theorem prism_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (ω : (Fin (n + 1) → Γ) → Circle) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    (Q.toPathTransport (f.mapPoints S)).prism ω (Q.gaugeDiff (f.mapPoints S) (f.mapPoints S')) =
      (P.toPathTransport S).prism ω (P.gaugeDiff S S') := by
  rw [toPathTransport_mapPoints]
  exact congrArg _ (funext fun x => gaugeDiff_mapPoints f S S' x)

end PrincipalBundleB

namespace nerveBundleLine

variable {d : ℕ} {α : (Fin (d + 1) → Γ) → Circle}
  {hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α} {Y : ClosedOrientedManifold d}

/-- The linear map of the lines of two principal bundles that a morphism `f` of the bundles
induces by transport of structure: it sends `l` to the function `(S, y) ↦ l (f⁻¹ ∘ S, y)`. -/
def mapLinear {P Q : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q) :
    nerveBundleLine α hα P →ₗ[ℂ] nerveBundleLine α hα Q where
  toFun l := mk (fun S y => l ((inv f).mapPoints S) y)
    (fun S y y' a h => by
      rw [← PrincipalBundleB.transportCochain_mapPoints (inv f) α S]
      exact apply_eq_of_chain_eq l _ h)
    (fun S S' y => by
      rw [← PrincipalBundleB.prism_mapPoints (inv f) α S S']
      exact apply_points l _ _ y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The formula of the map of the lines induced by a morphism of bundles. -/
@[simp]
theorem mapLinear_apply {P Q : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q)
    (l : nerveBundleLine α hα P) (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    mapLinear f l S y = l ((inv f).mapPoints S) y :=
  rfl

/-- The identity of a bundle induces the identity of its line. -/
theorem mapLinear_id (P : PrincipalBundleB Γ Y.carrier) (l : nerveBundleLine α hα P) :
    mapLinear (𝟙 P) l = l := by
  ext S y
  rw [mapLinear_apply, IsIso.inv_id]
  rfl

/-- The map of the lines induced by a composite of morphisms of bundles is the composite of the
induced maps. -/
theorem mapLinear_comp {P Q R : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q) (g : Q ⟶ R)
    (l : nerveBundleLine α hα P) : mapLinear (f ≫ g) l = mapLinear g (mapLinear f l) := by
  ext S y
  rw [mapLinear_apply, mapLinear_apply, mapLinear_apply, IsIso.inv_comp]
  rfl

/-- The map of the lines induced by a morphism of bundles preserves the norm. -/
theorem norm_mapLinear {P Q : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q)
    (l : nerveBundleLine α hα P) : ‖mapLinear f l‖ = ‖l‖ := by
  obtain ⟨S⟩ := Q.nonempty_points
  rw [norm_eq _ S ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩, mapLinear_apply,
    ← norm_eq l]

/-- **A morphism of bundles induces a unitary isomorphism of their lines**, by transport of
structure: it sends `l` to the function `(S, y) ↦ l (f⁻¹ ∘ S, y)`. -/
def map {P Q : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q) :
    nerveBundleLine α hα P ≃ₗᵢ[ℂ] nerveBundleLine α hα Q :=
  ⟨LinearEquiv.ofLinearMap (mapLinear f) (mapLinear (inv f))
      (LinearMap.ext fun l => by
        rw [LinearMap.comp_apply, ← mapLinear_comp, IsIso.inv_hom_id, mapLinear_id]
        rfl)
      (LinearMap.ext fun l => by
        rw [LinearMap.comp_apply, ← mapLinear_comp, IsIso.hom_inv_id, mapLinear_id]
        rfl),
    norm_mapLinear f⟩

/-- The formula of the unitary isomorphism of the lines induced by a morphism of bundles. -/
@[simp]
theorem map_apply {P Q : PrincipalBundleB Γ Y.carrier} (f : P ⟶ Q) (l : nerveBundleLine α hα P)
    (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    map f l S y = l ((inv f).mapPoints S) y :=
  rfl

end nerveBundleLine

/-- The **hermitian line bundle** of a `(d + 1)`-cocycle `α` of the group `Γ` over the groupoid
of the principal `Γ`-bundles on a closed oriented manifold `Y` of dimension `d`: the functor to
the hermitian vector spaces and their unitary isomorphisms that sends a bundle `Q` to its line
`L_Q` (`FiniteGauge.nerveBundleLine`) and a morphism `f` of bundles to the unitary isomorphism
`l ↦ ((S, y) ↦ l (f⁻¹ ∘ S, y))`. -/
def bundleLineFunctor {d : ℕ} (α : (Fin (d + 1) → Γ) → Circle)
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (Y : ClosedOrientedManifold d) :
    PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{v} where
  obj Q := nerveBundleLine α hα Q
  map f := nerveBundleLine.map f
  map_id P := LinearIsometryEquiv.ext fun l => nerveBundleLine.mapLinear_id P l
  map_comp f g := LinearIsometryEquiv.ext fun l => nerveBundleLine.mapLinear_comp f g l

/-- The values of the line bundle of a cocycle are lines. -/
instance bundleLineFunctor.fact_finrank {d : ℕ} (α : (Fin (d + 1) → Γ) → Circle)
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) α) (Y : ClosedOrientedManifold d)
    (Q : PrincipalBundleB Γ Y.carrier) :
    Fact (Module.finrank ℂ ((bundleLineFunctor α hα Y).obj Q) = 1) :=
  ⟨nerveBundleLine.finrank_eq_one hα Q⟩

namespace nerveBundleLine

section Surface

variable {Y : ClosedOrientedManifold 2} {ω : Γ → Γ → Γ → Circle} (hω : IsMulCocycle₃B ω)
  (y₀ : FundamentalCycle Y) (Q : PrincipalBundleB Γ Y.carrier)

/-- **On a closed oriented surface the line of a bundle is the value of the line bundle of a
`3`-cocycle** (`FiniteGauge.lineBundle`) at the bundle, for every fundamental cycle `y₀` as base
cycle: the unitary isomorphism restricts a function of the choices of points and of the
fundamental cycles to the cycles homologous to `y₀`, which are all the fundamental cycles. -/
def lineBundleEquiv :
    nerveBundleLine (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf Q ≃ₗᵢ[ℂ]
      (cycleLineBundle ω hω y₀.chain).obj Q :=
  ⟨{  toFun := fun l => (⟨fun S y => l S
          ⟨y.1, StateSpace₃.isFundamentalCycle_of_mem y₀.isFundamentalCycle y.2⟩,
          fun S y y' a h => apply_eq_of_chain_eq l S h,
          fun S S' y => by
            rw [PrincipalBundleB.prismCochain_eq, ← PathTransport.prism_two]
            exact apply_points l S S' _⟩ : Q.line ω y₀.chain)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun l => mk (fun S y => (l : Q.line ω y₀.chain).1 S
          ⟨y.chain, StateSpace₃.mem_of_isFundamentalCycle y₀.isFundamentalCycle
            y.isFundamentalCycle⟩)
        (fun S y y' a h => (l : Q.line ω y₀.chain).2.1 S _ _ a h)
        (fun S S' y => by
          have h := (l : Q.line ω y₀.chain).2.2 S S' ⟨y.chain,
            StateSpace₃.mem_of_isFundamentalCycle y₀.isFundamentalCycle y.isFundamentalCycle⟩
          rw [PrincipalBundleB.prismCochain_eq, ← PathTransport.prism_two] at h
          exact h)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl },
    fun l => by
      obtain ⟨S⟩ := Q.nonempty_points
      exact (Q.norm_lineSpace ω y₀.chain _ S (homologousChains.base y₀.chain)).trans
        (norm_eq l S y₀).symm⟩

/-- The isomorphism with the value of the line bundle of a `3`-cocycle keeps the values. -/
theorem lineBundleEquiv_apply
    (l : nerveBundleLine (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) hω.isMulCocycleOf Q)
    (S : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle Y) :
    (lineBundleEquiv hω y₀ Q l : Q.line ω y₀.chain).1 S
        ⟨y.chain, StateSpace₃.mem_of_isFundamentalCycle y₀.isFundamentalCycle
          y.isFundamentalCycle⟩ = l S y :=
  rfl

end Surface

section Values

variable {d : ℕ} {Y : ClosedOrientedManifold d} {Q : PrincipalBundleB Γ Y.carrier}

/-- **For the trivial cocycle the elements of the line of a bundle are the constant
functions**: the line is `ℂ`. -/
theorem apply_eq_of_one
    (l : nerveBundleLine (1 : (Fin (d + 1) → Γ) → Circle) (isMulCocycleOf_one 1 (d + 1)) Q)
    (S S' : ∀ x, Q.proj ⁻¹' {x}) (y y' : FundamentalCycle Y) : l S y = l S' y' := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub y'.isFundamentalCycle
    y.isFundamentalCycle
  have ha' : y.chain = HAdd.hAdd (β := singularChain Y.carrier d) y'.chain
      (singularChainBoundary Y.carrier (d + 1) a) := by
    rw [ha]
    exact (add_sub_cancel _ _).symm
  rw [apply_eq_of_chain_eq l S ha', apply_points l S' S y', PathTransport.prism_one,
    PrincipalBundleB.transportCochain_eq_cochain, PathTransport.cochain_one,
    chainPhase_zero_left, chainPhase_zero_left, Circle.coe_one, one_mul, one_mul]

end Values

section Coboundary

variable {n : ℕ} {Y : ClosedOrientedManifold (n + 1)} {Q : PrincipalBundleB Γ Y.carrier}

/-- **The line of a bundle for a coboundary is trivialised by the cochain.**  For the coboundary
of a group cochain `β` of degree `d` the line `L_Q` of a bundle over a closed oriented manifold
of dimension `d ≥ 1` has the element `(S, y) ↦ ⟨S^*β, y⟩`, the value on the fundamental cycle
of the cochain of the bundle for `β`. -/
def ofCochain (β : (Fin (n + 1) → Γ) → Circle) :
    nerveBundleLine (mulCoboundaryOf (1 : Γ →* MulAut Circle) β)
      (isMulCocycleOf_mulCoboundaryOf_one β) Q :=
  mk (fun S y => (chainPhase (Q.transportCochain S β) y.chain : ℂ))
    (fun S y y' a h => by
      rw [h, chainPhase_add_right, ← chainPhase_singularCoboundary,
        PrincipalBundleB.transportCochain_eq_cochain, PathTransport.singularCoboundary_cochain,
        PrincipalBundleB.transportCochain_eq_cochain, Circle.coe_mul, mul_comm])
    (fun S S' y => by
      have hy : singularChainBoundary Y.carrier (n + 1) y.chain = 0 :=
        Manifold.IsFundamentalCycle.boundary_eq_zero y.isFundamentalCycle
      rw [PrincipalBundleB.transportCochain_eq_cochain,
        PrincipalBundleB.transportCochain_eq_cochain, Q.toPathTransport_eq_gauge S S',
        PathTransport.cochain_gauge_eq, chainPhase_add_left, chainPhase_add_left,
        chainPhase_singularCoboundary, hy, chainPhase_zero_right, mul_one, Circle.coe_mul,
        mul_comm])

/-- The values of the element of the line that a cochain gives for its coboundary. -/
@[simp]
theorem ofCochain_apply (β : (Fin (n + 1) → Γ) → Circle) (S : ∀ x, Q.proj ⁻¹' {x})
    (y : FundamentalCycle Y) :
    (ofCochain β : nerveBundleLine _ _ Q) S y = (chainPhase (Q.transportCochain S β) y.chain : ℂ) :=
  rfl

/-- The element of the line that a cochain gives for its coboundary has norm one. -/
theorem norm_ofCochain (β : (Fin (n + 1) → Γ) → Circle) :
    ‖(ofCochain β : nerveBundleLine _ _ Q)‖ = 1 := by
  obtain ⟨S⟩ := Q.nonempty_points
  rw [norm_eq _ S ⟨stateCycle Y, isFundamentalCycle_stateCycle Y⟩, ofCochain_apply,
    Circle.norm_coe]

end Coboundary

section Point

variable {Q : PrincipalBundleB Γ point.carrier}

/-- **Over the positive point the line of a bundle for a character `χ` of the group is the line
of the `χ`-equivariant functions on the fibre**: an element `l` satisfies
`l S' y = χ g * l S y` when the point `S'` of the fibre is the point `S` moved by `g`. -/
theorem apply_points_point (χ : Γ →* Circle)
    (l : nerveBundleLine (fun g : Fin 1 → Γ => χ (g 0))
      ((isMulCocycleOf_one_degree_one_iff _).2 χ.map_mul) Q)
    (S S' : ∀ x, Q.proj ⁻¹' {x}) (y : FundamentalCycle point) :
    l S' y = (χ (Q.gaugeDiff S S' (0 : EuclideanSpace ℝ (Fin 0))) : ℂ) * l S y := by
  rw [apply_points l S S' y, chainPhase_prism_point _ _ _ y.isFundamentalCycle]

end Point

end nerveBundleLine

end FiniteGauge
