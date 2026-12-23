/-
The action and the partition function of a group cocycle are those of a class on the base of a
universal bundle.
-/
import Canon.FiniteGauge.Amplitude
import Canon.FiniteGauge.ClosedAction
import Canon.FiniteGauge.DijkgraafWittenAction
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.Checks.FiniteGauge.ClassifyingCocycle
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.BundleClassIntegral
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.ClosedPartitionFunction
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.FiniteGauge.MetrizedLine

/-!
# The action and the partition function from a universal bundle

Freed and Quinn attach to a class `α` in `H^{d+1}(BΓ; ℝ/ℤ)` and a principal `Γ`-bundle `P` over a
closed oriented manifold `X` of dimension `d + 1` the action `S_X(P) = α(F̄_*[X])`, for any
classifying map `F` of `P` (`FiniteGauge.PrincipalBundleB.dijkgraafWittenAction`), and to `X` the
partition function, the sum of `e^{2πi S_X(P)} / #Aut P` over the classes of bundles.  The notions
`FiniteGauge.PrincipalBundleB.action`, `FiniteGauge.PrincipalBundleB.closedAction`,
`FiniteGauge.twistedPartitionFunction` and `FiniteGauge.IsDijkgraafWittenInvariant` are written with
a group cocycle `ω`, path transports and, for the last one, homomorphisms of fundamental groups.

Here `α` is said to be the class of `ω` when the exponential of a cocycle of `α` and the singular
cocycle that the universal bundle makes of `ω` differ by a coboundary.  Every `α` is the class of
some `ω` and every `ω` has a class, and for an `α` and an `ω` that belong together all four notions
have the values of the definitions by classifying maps, for every manifold and every bundle.

## Main definitions

* `Checks.GaugeTheory.IsClassOf E ω α`: the class `α` on the base of `E` is the class of `ω`.

## Main results

* `Checks.GaugeTheory.exists_isClassOf`, `Checks.GaugeTheory.exists_isClassOf_cocycle`: every class
  is the class of a group cocycle, and every group cocycle has a class.
* `Checks.GaugeTheory.action_eq_toCircle`, `Checks.GaugeTheory.closedAction_eq_toCircle`: the
  action.
* `Checks.GaugeTheory.twistedPartitionFunction_eq`,
  `Checks.GaugeTheory.isDijkgraafWittenInvariant_iff`: the partition function.
-/

open AlgebraicTopology BordismB CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB
open groupCohomology
open scoped Manifold

noncomputable section

namespace Checks.GaugeTheory

section Exponential

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The exponential `x ↦ e^{2πix}` from `ℝ / ℤ` to the circle group, written additively. -/
def expHom : UnitAddCircle →+ Additive Circle where
  toFun x := Additive.ofMul (AddCircle.toCircle x)
  map_zero' := congrArg Additive.ofMul AddCircle.toCircle_zero
  map_add' _ _ := congrArg Additive.ofMul (AddCircle.toCircle_add _ _)

/-- The exponential of a singular cochain with values in `ℝ / ℤ`. -/
def expCochain (φ : singularCochain X UnitAddCircle n) : singularCochain X (Additive Circle) n :=
  fun σ => expHom (φ σ)

/-- The value on a chain of the exponential of a cochain is the exponential of its value. -/
theorem chainPhase_expCochain (φ : singularCochain X UnitAddCircle n) (z : singularChain X n) :
    chainPhase (expCochain φ) z = (Finsupp.linearCombination ℤ φ z).toCircle :=
  congrArg Additive.toMul (LinearMap.map_finsupp_linearCombination expHom.toIntLinearMap z).symm

/-- The coboundary of the exponential of a cochain is the exponential of its coboundary. -/
theorem singularCoboundary_expCochain (φ : singularCochain X UnitAddCircle n) :
    singularCoboundary ℤ X (Additive Circle) n (expCochain φ) =
      expCochain (singularCoboundary ℤ X UnitAddCircle n φ) := funext fun σ => by
  simp only [expCochain, singularCoboundary_apply_eq_sum, map_sum, map_zsmul]

/-- The exponential of a cochain is a cocycle exactly when the cochain is one. -/
theorem singularCoboundary_expCochain_eq_zero_iff (φ : singularCochain X UnitAddCircle n) :
    singularCoboundary ℤ X (Additive Circle) n (expCochain φ) = 0 ↔
      φ ∈ singularCocyclesB ℤ X UnitAddCircle n := by
  rw [singularCoboundary_expCochain, mem_singularCocycles_iff]
  refine ⟨fun h => funext fun σ => ?_, fun h => ?_⟩
  · refine AddCircle.injective_toCircle one_ne_zero ?_
    exact (congrArg Additive.toMul (congrFun h σ)).trans AddCircle.toCircle_zero.symm
  · rw [h]
    exact funext fun σ => map_zero expHom

/-- Every singular cochain with values in the circle group is an exponential. -/
theorem expCochain_surjective : Function.Surjective
    (expCochain : singularCochain X UnitAddCircle n → singularCochain X (Additive Circle) n) :=
  fun ψ => ⟨fun σ => (AddCircle.homeomorphCircle one_ne_zero).symm (ψ σ).toMul, funext fun σ =>
    (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans
      ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply (ψ σ).toMul)⟩

end Exponential

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] (E : PrincipalBundleB Γ B) {n : ℕ}

/-- The class `α` in `H^n(B; ℝ / ℤ)`, on the base `B` of the principal bundle `E`, is the **class of
the group cocycle `ω`** with values in the circle: for a choice `T` of a point in every fibre of `E`
and a cocycle `φ` that represents `α`, the exponential of `φ` and the singular cocycle whose value
on a simplex is `ω` of the transports of `E` along its successive edges differ by a coboundary. -/
def IsClassOf (ω : (Fin n → Γ) → Circle) (α : singularCohomologyB ℤ B UnitAddCircle n) : Prop :=
  ∃ (T : ∀ b, E.proj ⁻¹' {b}) (φ : singularCocyclesB ℤ B UnitAddCircle n),
    Submodule.Quotient.mk φ = α ∧
      expCochain (φ : singularCochain B UnitAddCircle n) - E.transportCochain T ω ∈
        singularCoboundariesB ℤ B (Additive Circle) n

/-- **Every class of positive degree on the base of a universal bundle is the class of a group
cocycle.** -/
theorem exists_isClassOf [ContractibleSpace E.TotalSpace]
    (α : singularCohomologyB ℤ B UnitAddCircle (n + 1)) :
    ∃ ω : (Fin (n + 1) → Γ) → Circle,
      IsMulCocycleOf (1 : Γ →* MulAut Circle) ω ∧ IsClassOf E ω α := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  have T : ∀ b, E.proj ⁻¹' {b} := E.nonempty_points.some
  have h : singularCoboundary ℤ B (Additive Circle) (n + 1)
      (expCochain (φ : singularCochain B UnitAddCircle (n + 1))) = 0 :=
    (singularCoboundary_expCochain_eq_zero_iff _).2 φ.2
  obtain ⟨ω, hω, β, hβ⟩ := exists_groupCocycle E T h
  exact ⟨ω, hω, T, φ, rfl, β, (sub_eq_iff_eq_add'.2 hβ).symm⟩

/-- **Every group cocycle has a class** on the base of every principal bundle. -/
theorem exists_isClassOf_cocycle {ω : (Fin n → Γ) → Circle}
    (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω) : ∃ α, IsClassOf E ω α := by
  have T : ∀ b, E.proj ⁻¹' {b} := E.nonempty_points.some
  obtain ⟨φ, hφ⟩ := expCochain_surjective (E.transportCochain T ω)
  have h : φ ∈ singularCocyclesB ℤ B UnitAddCircle n := by
    rw [← singularCoboundary_expCochain_eq_zero_iff, hφ, ← mem_singularCocycles_iff]
    exact (E.toPathTransport T).cochain_mem_singularCocycles hω
  exact ⟨_, T, ⟨φ, h⟩, rfl, by rw [hφ, sub_self]; exact Submodule.zero_mem _⟩

variable {E} [ContractibleSpace E.TotalSpace] {ω : (Fin (n + 1) → Γ) → Circle}
  {α : singularCohomologyB ℤ B UnitAddCircle (n + 1)} {X : ClosedOrientedManifold (n + 1)}
  (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)

include hω in
omit [ContractibleSpace E.TotalSpace] in
/-- For a group cocycle, the number of a bundle on a singular cycle does not depend on the choice of
a point in every fibre. -/
theorem chainPhase_transportCochain_eq {Y : Type} [TopologicalSpace Y] (P : PrincipalBundleB Γ Y)
    (S S' : ∀ x, P.proj ⁻¹' {x}) {z : singularChain Y (n + 1)}
    (hz : singularChainBoundary Y (n + 1) z = 0) :
    chainPhase (P.transportCochain S' ω) z = chainPhase (P.transportCochain S ω) z := by
  rw [transportCochain_eq_cochain, transportCochain_eq_cochain, P.toPathTransport_eq_gauge S S',
    chainPhase_cochain_gauge_of_boundary_eq_zero hω _ _ hz]

include hω in
/-- **The action is the number of a fundamental cycle.**  When `α` is the class of the group cocycle
`ω`, the exponential of `α(F̄_*[X])`, for a classifying map `F` of the bundle `P`, is the product,
over the simplices of any fundamental cycle of `X`, of `ω` of the transports of `P` along the
successive edges, with the coefficients as exponents, for any choice `S` of a point in every fibre
of `P`. -/
theorem toCircle_dijkgraafWittenAction_eq (hα : IsClassOf E ω α)
    (P : PrincipalBundleB Γ X.carrier) (S : ∀ x, P.proj ⁻¹' {x}) (x : FundamentalCycle X) :
    (P.dijkgraafWittenAction E α).toCircle = chainPhase (P.transportCochain S ω) x.chain := by
  obtain ⟨T, φ, rfl, hφ⟩ := hα
  have hx := x.isFundamentalCycle.boundary_eq_zero
  let f : C(X.carrier, B) := (P.classifyingMap E).1
  obtain ⟨F, hF, hf⟩ := (P.classifyingMap E).2
  have e0 : P.dijkgraafWittenAction E (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (singularCochainMap ℤ UnitAddCircle (n + 1) f
        (φ : singularCochain B UnitAddCircle (n + 1))) x.chain := by
    have h := singularCohomologyB.kronecker_map ℤ f (Submodule.Quotient.mk φ) X.fundamentalClass
    rw [singularCohomologyB.map_mk, X.kronecker_mk_fundamentalClass _ x.isFundamentalCycle] at h
    exact h.symm
  obtain ⟨S', hS'⟩ := exists_section_map E P f hF hf T
  have e1 : expCochain (singularCochainMap ℤ UnitAddCircle (n + 1) f
        (φ : singularCochain B UnitAddCircle (n + 1))) =
      P.transportCochain S' ω + singularCochainMap ℤ (Additive Circle) (n + 1) f
        (expCochain (φ : singularCochain B UnitAddCircle (n + 1)) - E.transportCochain T ω) := by
    rw [map_sub, transportCochain_eq_singularCochainMap E P f F.continuous hF hf T S' hS' ω,
      add_sub_cancel]
    rfl
  rw [e0, ← chainPhase_expCochain, e1, chainPhase_add_left, chainPhase_singularCochainMap,
    chainPhase_eq_one_of_mem_singularCoboundariesB hφ (by
      rw [singularChainBoundary_singularChainPush, hx, map_zero]), mul_one,
    chainPhase_transportCochain_eq hω P S S' hx]

/-- **The action on a triangulated manifold** is the exponential of `α(F̄_*[X])`, for every oriented
triangulation that induces the orientation of the manifold. -/
theorem action_eq_toCircle (hα : IsClassOf E ω α) (P : PrincipalBundleB Γ X.carrier)
    {K : TriangulationB X.carrier} (o : K.Orientation (n + 1))
    (ho : Manifold.IsFundamentalCycle X.orientation o.singularChain) :
    P.action ω hω o = (P.dijkgraafWittenAction E α).toCircle := by
  have S : ∀ x, P.proj ⁻¹' {x} := P.nonempty_points.some
  rw [toCircle_dijkgraafWittenAction_eq hω hα P S ⟨o.singularChain, ho⟩, PrincipalBundleB.action,
    charNumber, P.charClass_eq_mk hω S,
    TriangulationB.kronecker_mk_fundamentalClass_eq_linearCombination]
  rfl

/-- **The action on a closed oriented `3`-manifold** is the exponential of `α(F̄_*[X])`, for every
choice of points and every fundamental cycle. -/
theorem closedAction_eq_toCircle {ω : Γ → Γ → Γ → Circle} (hω : IsMulCocycle₃B ω)
    {α : singularCohomologyB ℤ B UnitAddCircle 3} {X : ClosedOrientedManifold 3}
    (hα : IsClassOf E (fun g : Fin 3 → Γ => ω (g 0) (g 1) (g 2)) α)
    (P : PrincipalBundleB Γ X.carrier) (S : ∀ x, P.proj ⁻¹' {x}) (x : FundamentalCycle X) :
    P.closedAction ω hω S x = (P.dijkgraafWittenAction E α).toCircle :=
  (toCircle_dijkgraafWittenAction_eq hω.isMulCocycleOf hα P S x).symm

/-- **The partition function of a triangulated manifold** is the sum of
`exp (2πi α(F̄_*[X])) / #Aut P` over the isomorphism classes of principal bundles. -/
theorem twistedPartitionFunction_eq (hα : IsClassOf E ω α)
    {K : TriangulationB X.carrier} (o : K.Orientation (n + 1))
    (ho : Manifold.IsFundamentalCycle X.orientation o.singularChain) :
    twistedPartitionFunction ω hω o =
      ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X.carrier)),
        ((c.out.dijkgraafWittenAction E α).toCircle : ℂ) / (Nat.card (Aut c.out) : ℂ) := by
  rw [twistedPartitionFunction_eq_finsum_out]
  exact finsum_congr fun c => by rw [action_eq_toCircle hω hα c.out o ho]

/-- **The Dijkgraaf–Witten invariant of a closed oriented manifold**, connected or not, is the sum
of `exp (2πi α(F̄_*[X])) / #Aut P` over the isomorphism classes of principal bundles, and no other
number. -/
theorem isDijkgraafWittenInvariant_iff [Finite Γ] (hα : IsClassOf E ω α) (z : ℂ) :
    IsDijkgraafWittenInvariant ω hω X.orientation z ↔
      z = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X.carrier)),
        ((c.out.dijkgraafWittenAction E α).toCircle : ℂ) / (Nat.card (Aut c.out) : ℂ) := by
  have hloc : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 (n + 1)) X.carrier
  have hX : SemilocallySimplyConnected X.carrier :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 (n + 1)) X.carrier
  have hfin : ∀ x : X.carrier, Finite (FundamentalGroup X.carrier x →* Γ) :=
    finite_monoidHom_fundamentalGroup hX
  have key : ∀ {w₀ : singularChain X.carrier (n + 1)},
      Manifold.IsFundamentalCycle X.orientation w₀ →
      (∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X.carrier)),
        ((c.out.dijkgraafWittenAction E α).toCircle : ℂ) / (Nat.card (Aut c.out) : ℂ)) =
      bundleIntegral (∅ : Set X.carrier) Set.univ
        fun ρ : PathTransport X.carrier Γ => (chainPhase (ρ.cochain ω) w₀ : ℂ) := fun {w₀} hw₀ =>
    finsum_isoClass_eq_bundleIntegral hX _
      (fun ρ k => by
        rw [chainPhase_cochain_gauge_of_boundary_eq_zero hω ρ k hw₀.boundary_eq_zero])
      (fun P => ((P.dijkgraafWittenAction E α).toCircle : ℂ))
      (fun P S => congrArg _ (toCircle_dijkgraafWittenAction_eq hω hα P S ⟨w₀, hw₀⟩))
  constructor
  · rintro ⟨x, w, hx, hw, hb, hfund, rfl⟩
    rw [key hfund]
    exact (bundleIntegral_chainPhase_cochain_finsum hω x hx (fun c => hfin _) w hw hb).symm
  · rintro rfl
    obtain ⟨w₀, hw₀⟩ := X.exists_isFundamentalCycle
    obtain ⟨w, hw, -, hsum, hcyc⟩ := exists_connectedComponents_decomposition w₀
    choose x hx using fun c : ConnectedComponents X.carrier => ConnectedComponents.surjective_coe c
    have hw' : ∀ c, w c ∈ singularChainsIn X.carrier (connectedComponent (x c)) (n + 1) :=
      fun c => by
        have h := hw c
        rwa [show ConnectedComponents.mk ⁻¹' {c} = connectedComponent (x c) from by
          ext y
          rw [Set.mem_preimage, Set.mem_singleton_iff]
          conv_lhs => rw [← hx c]
          exact ConnectedComponents.coe_eq_coe'] at h
    have hb := hcyc hw₀.boundary_eq_zero
    refine ⟨x, w, hx, hw', hb, by rw [hsum]; exact hw₀, ?_⟩
    rw [key hw₀, ← hsum,
      bundleIntegral_chainPhase_cochain_finsum hω x hx (fun c => hfin _) w hw' hb]

end Checks.GaugeTheory
