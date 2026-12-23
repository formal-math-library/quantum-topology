/-
The state space of a group cocycle is the space of invariant sections of the lines of a class on
the base of a universal bundle.
-/
import Canon.FiniteGauge.MatrixElement
import Canon.Lemmas.Checks.FiniteGauge.UniversalLine
import Canon.Lemmas.FiniteGauge.BundleLineState

/-!
# The state space from a universal bundle

Freed and Quinn build the Hilbert space of a closed oriented `d`-manifold `Y` in three steps: a
cocycle `α` on the base of a universal bundle gives a metrized line for every principal bundle over
`Y`, an isomorphism of bundles gives an isometry of their lines, and the space is that of the
invariant sections, with the inner product in which every class of bundles counts with the inverse
of the order of its group of automorphisms.  `FiniteGauge.StateSpace` is written with a group
cocycle `ω`, path transports and cycles.

For a cocycle `α` that differs by a coboundary from the one that the universal bundle makes of `ω`,
the two spaces are isometric here, the value of an element at a bundle being the value of the
section in the trivialization of its line by a classifying map.

## Main definitions

* `Checks.GaugeTheory.stateIsometry Y hα hω T β hβ`: the isometry.

## Main results

* `Checks.GaugeTheory.value_stateIsometry`: the values of an element of the state space are those of
  the section in a trivialization.
* `Checks.GaugeTheory.isInner_iff`: `FiniteGauge.StateSpace.IsInner` is the formula for the inner
  product of invariant sections.
-/

universe v w

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
open groupCohomology

noncomputable section

namespace Checks.GaugeTheory

section Sections

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} {Y : ClosedOrientedManifold d}
  {F F' : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{w}}
  [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)]
  [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F'.obj Q) = 1)]

/-- A map from one family of lines on the bundles over `Y` to another takes invariant sections to
invariant sections. -/
theorem isInvariantSection_app (e : F ⟶ F') (s : invariantSectionSpace Y F) :
    IsInvariantSection F' fun Q => ConcreteCategory.hom (e.app Q) (s Q) :=
  (ModuleCat.mem_sectionsSubmodule_iff (F' ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) _).mpr
    fun {P Q} φ => by
      have h := congrArg (fun f : F.obj P ⟶ F'.obj Q => ConcreteCategory.hom f (s P))
        (e.naturality φ)
      exact h.symm.trans (congrArg (ConcreteCategory.hom (e.app Q))
        (invariantSectionSpace.map_apply s φ))

/-- The linear map of the spaces of invariant sections given by a map of families of lines. -/
def sectionsMap (e : F ⟶ F') : invariantSectionSpace Y F →ₗ[ℂ] invariantSectionSpace Y F' where
  toFun s := invariantSectionSpace.mk _ (isInvariantSection_app e s)
  map_add' _ _ := Subtype.ext (funext fun Q => map_add (ConcreteCategory.hom (e.app Q)) _ _)
  map_smul' _ _ := Subtype.ext (funext fun Q => map_smul (ConcreteCategory.hom (e.app Q)) _ _)

/-- Isomorphic families of metrized lines have isometric spaces of invariant sections. -/
def sectionsIsometry (e : F ≅ F') : invariantSectionSpace Y F ≃ₗᵢ[ℂ] invariantSectionSpace Y F' :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (sectionsMap e.hom) (sectionsMap e.inv)
      (LinearMap.ext fun s => Subtype.ext (funext fun Q =>
        congrArg (fun f : F'.obj Q ⟶ F'.obj Q => ConcreteCategory.hom f (s Q))
          (e.inv_hom_id_app Q)))
      (LinearMap.ext fun s => Subtype.ext (funext fun Q =>
        congrArg (fun f : F.obj Q ⟶ F.obj Q => ConcreteCategory.hom f (s Q))
          (e.hom_inv_id_app Q))))
    (fun _ _ => finsum_congr fun c => congrArg _
      ((ConcreteCategory.hom (e.hom.app c.out)).inner_map_map _ _))

end Sections

section States

variable {Γ B : Type} [Group Γ] [Finite Γ] [TopologicalSpace B] {E : PrincipalBundleB Γ B}
  [ContractibleSpace E.TotalSpace] {d : ℕ} {Y : ClosedOrientedManifold d}
  {α : singularCochain B (Additive Circle) (d + 1)}
  {hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0}
  {ω : (Fin (d + 1) → Γ) → Circle} (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
  (T : ∀ b, E.proj ⁻¹' {b}) (β : singularCochain B (Additive Circle) d)
  (hβ : α = E.transportCochain T ω + singularCoboundary ℤ B (Additive Circle) d β)

/-- The line that a cocycle on the base of a universal bundle attaches to a bundle has dimension
one. -/
instance fact_finrank_universalLineBundle (Q : PrincipalBundleB Γ Y.carrier) :
    Fact (Module.finrank ℂ ((universalLineBundle E α hα Y).obj Q) = 1) :=
  ⟨metrizedLine.finrank_eq_one E hα Q⟩

variable (Y hα) in
/-- The isometry from the space of invariant sections of the lines that a cocycle `α` on the base of
a universal bundle attaches to the bundles over `Y` to the state space of a group cocycle `ω`, for a
cochain `β` whose coboundary is the difference of `α` and the singular cocycle of `ω`. -/
def stateIsometry : invariantSectionSpace Y (universalLineBundle E α hα Y) ≃ₗᵢ[ℂ]
    StateSpace ω hω Y :=
  (sectionsIsometry (universalLineBundleIso Y hα hω T β hβ)).trans
    (LinearEquiv.isometryOfInner StateSpace.sectionsEquiv fun f f' =>
      StateSpace.isInner_sectionsEquiv (stateCycle Y) (isFundamentalCycle_stateCycle Y) f f').symm

/-- The value at a bundle `Q` with a point chosen in every fibre of the element of the state space
that belongs to an invariant section `v` is the value of the element of the line of the group
cocycle that belongs to `v Q`. -/
theorem value_stateIsometry_eq_lineEquiv
    (v : invariantSectionSpace Y (universalLineBundle E α hα Y))
    (Q : PrincipalBundleB Γ Y.carrier) (S : ∀ y, Q.proj ⁻¹' {y}) (y : FundamentalCycle Y) :
    StateSpace.value (Q.toPathTransport S) y (stateIsometry Y hα hω T β hβ v) =
      lineEquiv Q hα hω T β (v Q) S y := by
  refine (StateSpace.sectionsEquiv_apply (stateIsometry Y hα hω T β hβ v) Q S y).symm.trans ?_
  have h : StateSpace.sectionsEquiv (stateIsometry Y hα hω T β hβ v) =
      sectionsIsometry (universalLineBundleIso Y hα hω T β hβ) v :=
    StateSpace.sectionsEquiv.apply_symm_apply _
  rw [h]
  rfl

/-- The value at a bundle `Q` of the element of the state space that belongs to an invariant section
`v` is, up to the phase of `β`, the value of `v` in the trivialization of the line of `Q` by a
classifying map `f` and a fundamental cycle `y`, when the points over `Q` are those that `f`
induces. -/
theorem value_stateIsometry (v : invariantSectionSpace Y (universalLineBundle E α hα Y))
    (Q : PrincipalBundleB Γ Y.carrier) {f : ClassifyingMap E Q} {S : ∀ y, Q.proj ⁻¹' {y}}
    (hS : IsInduced T f S) (y : FundamentalCycle Y) :
    StateSpace.value (Q.toPathTransport S) y (stateIsometry Y hα hω T β hβ v) =
      (chainPhase (singularCochainMap ℤ (Additive Circle) d f.base β) y.chain : ℂ)⁻¹ *
        (show metrizedLine E α hα Q from v Q) f y :=
  (value_stateIsometry_eq_lineEquiv hω T β hβ v Q S y).trans (lineEquiv_apply hω T β hβ _ hS y)

/-- The function that `FiniteGauge.StateSpace.IsInner` singles out is the inner product of invariant
sections, the sum over the classes of bundles of the inner products of the values divided by the
orders of the groups of automorphisms. -/
theorem isInner_iff (H : StateSpace ω hω Y → StateSpace ω hω Y → ℂ) :
    StateSpace.IsInner H ↔ ∀ v v' : invariantSectionSpace Y (universalLineBundle E α hα Y),
      H (stateIsometry Y hα hω T β hβ v) (stateIsometry Y hα hω T β hβ v') =
        ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
          (Nat.card (Aut c.out) : ℂ)⁻¹ * inner ℂ (v c.out) (v' c.out) := by
  have key : ∀ v v' : invariantSectionSpace Y (universalLineBundle E α hα Y),
      inner ℂ (stateIsometry Y hα hω T β hβ v) (stateIsometry Y hα hω T β hβ v') =
        ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
          (Nat.card (Aut c.out) : ℂ)⁻¹ * inner ℂ (v c.out) (v' c.out) :=
    (stateIsometry Y hα hω T β hβ).inner_map_map
  constructor
  · intro hH v v'
    exact (hH _ (isFundamentalCycle_stateCycle Y) _ _).trans (key v v')
  · intro hH y hy f f'
    obtain ⟨v, rfl⟩ := (stateIsometry Y hα hω T β hβ).surjective f
    obtain ⟨v', rfl⟩ := (stateIsometry Y hα hω T β hβ).surjective f'
    rw [hH, ← key]
    exact (StateSpace.isInner_sectionsEquiv (stateCycle Y) (isFundamentalCycle_stateCycle Y)
      _ _).symm.trans (StateSpace.isInner_sectionsEquiv y hy _ _)

end States

end Checks.GaugeTheory
