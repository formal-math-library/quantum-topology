/-
The amplitudes of bordisms between surfaces and the invariant of closed three-manifolds in
Dijkgraaf–Witten theory, for a cocycle written as a function of three arguments.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.FiniteGauge.AmplitudeAdjoint
import Canon.Lemmas.FiniteGauge.AmplitudeBend
import Canon.Lemmas.FiniteGauge.AmplitudeDiffeomorph
import Canon.Lemmas.FiniteGauge.AmplitudeEquiv
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.AmplitudeGluing
import Canon.Lemmas.FiniteGauge.AmplitudeSum
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.FiniteGauge.BoundaryFiniteness
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.ClosedAmplitude
import Canon.Lemmas.FiniteGauge.HolonomyAction
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.InvariantLink
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.RelativeHolonomyCount
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.FiniteGauge.StateSpaceTensor
import Canon.Lemmas.FiniteGauge.SurfaceStateSpace
import Canon.Lemmas.FiniteGauge.TorusAction
import Canon.Lemmas.FundamentalGroup.FlatTorusCommutingFamily
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Manifold.Orientation.Sum

/-!
# Amplitudes of bordisms between surfaces, for a cocycle of three arguments

Facts on the amplitudes `FiniteGauge.IsAmplitude₃` of the oriented bordisms between closed
surfaces and on the invariant `FiniteGauge.IsDijkgraafWittenInvariant₃` of closed oriented
manifolds of dimension three, for a `3`-cocycle written as a function of three group elements.
The tests of `FiniteGauge.IsAmplitude` and `FiniteGauge.IsDijkgraafWittenInvariant` in these
dimensions are these facts, carried along `FiniteGauge.isAmplitude_iff_isAmplitude_three` and
`FiniteGauge.isDijkgraafWittenInvariant_iff_three`.

* The invariant of a connected and of a simply connected manifold; the sphere `S³`, with the
  invariant `1 / |G|`; coboundaries; the untwisted invariant, `|Hom(π₁, G)| / |G|`; the twisted
  partition function of a triangulation; disjoint unions; the torus `ℝ³ / ℤ³`.
* The amplitude of the empty bordism, of closed simply connected bordisms and of the sphere
  `S³`.
* The laws: cylinders, gluing, equivalent bordisms, diffeomorphisms, the opposite orientation,
  disjoint unions, bent cylinders.
-/

namespace FiniteGauge

open AlgebraicTopology BordismB CategoryTheory Simplicial
open scoped ComplexConjugate ContDiff Manifold TensorProduct

variable {G : Type*} [Group G]

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {o : Manifold.Orientation I M}

/-- **The invariant of a connected manifold** is the number `|G|⁻¹ ∑ ⟨γ^*α, [M]⟩` of the
sources: for a connected manifold the product over the connected components has one factor,
for a base point `x` and a fundamental cycle `w` without boundary. -/
theorem isDijkgraafWittenInvariant₃_iff_of_connectedSpace [ConnectedSpace M] (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα o z ↔ ∃ (x : M) (w : singularChain M 3),
      singularChainBoundary M 3 w = 0 ∧ Manifold.IsFundamentalCycle o w ∧
        z = (Nat.card G : ℂ)⁻¹ *
          ∑ᶠ γ : FundamentalGroup M x →* G, (holonomyAction₃ α x γ w : ℂ) := by
  have : Unique (ConnectedComponents M) :=
    ⟨⟨ConnectedComponents.mk (Classical.arbitrary M)⟩, fun c => Subsingleton.elim _ _⟩
  constructor
  · rintro ⟨x, w, -, -, hb, hw, rfl⟩
    refine ⟨x default, w default, hb default, ?_, ?_⟩
    · rwa [finsum_unique] at hw
    · rw [finprod_unique]
  · rintro ⟨x, w, hb, hw, rfl⟩
    refine ⟨fun _ => x, fun _ => w, fun c => Subsingleton.elim _ _, fun c => ?_, fun _ => hb,
      ?_, ?_⟩
    · rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_singularChainsIn_univ w
    · rwa [finsum_unique]
    · rw [finprod_unique]

/-- **A closed simply connected `3`-manifold has the invariant `1 / |G|`**, for every cocycle:
there is one flat bundle, the trivial one, with `|G|` automorphisms and action `1`. -/
theorem isDijkgraafWittenInvariant₃_iff_of_simplyConnectedSpace [SimplyConnectedSpace M]
    (hα : groupCohomology.IsMulCocycle₃B α) {w₀ : singularChain M 3}
    (hw₀ : Manifold.IsFundamentalCycle o w₀) (hb : singularChainBoundary M 3 w₀ = 0) (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα o z ↔ z = (Nat.card G : ℂ)⁻¹ := by
  have key : ∀ (x : M) (w : singularChain M 3), singularChainBoundary M 3 w = 0 →
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup M x →* G, (holonomyAction₃ α x γ w : ℂ) =
        (Nat.card G : ℂ)⁻¹ := by
    intro x w hw
    have : Unique (FundamentalGroup M x →* G) :=
      ⟨⟨1⟩, fun f => MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one]⟩
    rw [finsum_unique, holonomyAction₃_of_simplyConnectedSpace hα x _ hw, Circle.coe_one, mul_one]
  rw [isDijkgraafWittenInvariant₃_iff_of_connectedSpace]
  constructor
  · rintro ⟨x, w, hw, -, rfl⟩
    exact key x w hw
  · rintro rfl
    obtain ⟨x⟩ : Nonempty M := inferInstance
    exact ⟨x, w₀, hb, hw₀, (key x w₀ hb).symm⟩

/-- **The three-sphere**: its invariant is `1 / |G|` for every group and every cocycle. -/
theorem isDijkgraafWittenInvariant₃_sphere_three_iff (hα : groupCohomology.IsMulCocycle₃B α)
    (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα (Manifold.sphereOrientation 3) z ↔ z = (Nat.card G : ℂ)⁻¹ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isDijkgraafWittenInvariant₃_iff_of_simplyConnectedSpace hα
    (Manifold.isFundamentalCycle_sphereTriangulation 3)
    (Manifold.isFundamentalCycle_sphereTriangulation 3).boundary_eq_zero z

/-- **The invariant depends on the class of the cocycle only**: a cocycle `α'` which is the
product of the cocycle `α` with the coboundary of a function `ψ` of two group elements has the
same invariant. -/
theorem IsDijkgraafWittenInvariant₃.mul_coboundary (ψ : G → G → Circle)
    {α' : G → G → G → Circle} (hα' : groupCohomology.IsMulCocycle₃B α')
    (hψ : ∀ a b c, α' a b c = α a b c * (ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹))
    {z : ℂ} (h : IsDijkgraafWittenInvariant₃ α hα o z) :
    IsDijkgraafWittenInvariant₃ α' hα' o z := by
  obtain rfl : α' =
      fun a b c => α a b c * (ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹) :=
    funext fun a => funext fun b => funext fun c => hψ a b c
  obtain ⟨x, w, hx, hS, hb, hw, rfl⟩ := h
  refine ⟨x, w, hx, hS, hb, hw, finprod_congr fun c => ?_⟩
  congr 1
  exact finsum_congr fun γ => by rw [holonomyAction₃_mul_coboundary α ψ _ γ (hb c)]

/-- **The untwisted invariant counts homomorphisms.**  For the trivial cocycle the invariant of
a closed connected manifold is the number of the homomorphisms from the fundamental group to
`G`, divided by the order of `G`. -/
theorem isDijkgraafWittenInvariant₃_one_iff [PathConnectedSpace M] {w₀ : singularChain M 3}
    (hw₀ : Manifold.IsFundamentalCycle o w₀) (hb : singularChainBoundary M 3 w₀ = 0) (x₀ : M)
    (z : ℂ) :
    IsDijkgraafWittenInvariant₃ (G := G) (fun _ _ _ => (1 : Circle))
        groupCohomology.isMulCocycle₃_one o z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card (FundamentalGroup M x₀ →* G) : ℂ) := by
  have key : ∀ (x : M) (w : singularChain M 3),
      ∑ᶠ γ : FundamentalGroup M x →* G,
          (holonomyAction₃ (fun _ _ _ => (1 : Circle)) x γ w : ℂ) =
        (Nat.card (FundamentalGroup M x₀ →* G) : ℂ) := by
    intro x w
    rw [← Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv (N := G)
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀)), ← finsum_one_eq_natCard]
    exact finsum_congr fun γ => by rw [holonomyAction₃_one, Circle.coe_one]
  rw [isDijkgraafWittenInvariant₃_iff_of_connectedSpace]
  constructor
  · rintro ⟨x, w, -, -, rfl⟩
    rw [key]
  · rintro rfl
    exact ⟨x₀, w₀, hb, hw₀, by rw [key]⟩

/-- **The twisted invariant is the partition function of the bundles.**  For a finite group and
a cocycle `α`, on a closed connected manifold with an oriented triangulation whose chain is a
fundamental cycle, the partition function of finite gauge theory twisted by `α`, the sum of
`⟨P^*α, [M]⟩ / #Aut P` over the classes of principal `G`-bundles `P`, is the Dijkgraaf–Witten
invariant: the sum over the classes of bundles with the masses `1 / #Aut P` is `|G|⁻¹` times
the sum over the homomorphisms of the fundamental group. -/
theorem isDijkgraafWittenInvariant₃_twistedPartitionFunction_of_isFundamentalCycle [Finite G]
    [PathConnectedSpace M] [LocallyPathConnectedSpace M] (hM : SemilocallySimplyConnected M)
    (hα : groupCohomology.IsMulCocycle₃B α) {T : TriangulationB M} (oT : T.Orientation 3)
    (h : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsDijkgraafWittenInvariant₃ α hα o
      (twistedPartitionFunction (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf oT) :=
  isDijkgraafWittenInvariant_twistedPartitionFunction hM hα o oT h

/-- **The three-sphere, through the bundles.**  The twisted partition function of the
three-sphere, triangulated as the boundary of the `4`-simplex, is its Dijkgraaf–Witten
invariant `1 / |G|`, for every cocycle. -/
theorem twistedPartitionFunction₃_sphereTriangulation_three [Finite G]
    (hα : groupCohomology.IsMulCocycle₃B α) :
    twistedPartitionFunction (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf
        (Manifold.sphereTriangulationOrientation 3) = (Nat.card G : ℂ)⁻¹ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact (isDijkgraafWittenInvariant₃_sphere_three_iff hα _).1
    (isDijkgraafWittenInvariant_twistedPartitionFunction_of_chartedSpace hα _ _
      (Manifold.isFundamentalCycle_sphereTriangulation 3))

end Invariant

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}

/-- **Two components: the invariant is the product.**  The disjoint union of two closed simply
connected `3`-manifolds has the invariant `1 / |G|²`, the product of the invariants of the two
components, for every cocycle. -/
theorem isDijkgraafWittenInvariant₃_sum_iff_of_simplyConnectedSpace [SimplyConnectedSpace M]
    [SimplyConnectedSpace M'] (hα : groupCohomology.IsMulCocycle₃B α)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    {w₁ : singularChain M 3} {w₂ : singularChain M' 3}
    (hw₁ : Manifold.IsFundamentalCycle o w₁) (hb₁ : singularChainBoundary M 3 w₁ = 0)
    (hw₂ : Manifold.IsFundamentalCycle o' w₂) (hb₂ : singularChainBoundary M' 3 w₂ = 0)
    (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα (o.sum o') z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)⁻¹ :=
  isDijkgraafWittenInvariant_sum_of_simplyConnectedSpace_iff hα hw₁ hb₁ hw₂ hb₂ z

/-- **Two three-spheres** have the invariant `1 / |G|²`: the invariant of a closed manifold is
the product of the invariants of its connected components. -/
theorem isDijkgraafWittenInvariant₃_sphere_three_sum_iff
    (hα : groupCohomology.IsMulCocycle₃B α) (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα
        ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)⁻¹ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isDijkgraafWittenInvariant₃_sum_iff_of_simplyConnectedSpace hα
    (Manifold.isFundamentalCycle_sphereTriangulation 3)
    (Manifold.isFundamentalCycle_sphereTriangulation 3).boundary_eq_zero
    (Manifold.isFundamentalCycle_sphereTriangulation 3)
    (Manifold.isFundamentalCycle_sphereTriangulation 3).boundary_eq_zero z

end Sum

section Amplitude

variable {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}

/-- **The bordism without points has the identity as amplitude**: the empty manifold has one
bundle, with one automorphism and action `1`. -/
theorem isAmplitude₃_emptyBordism_iff
    (Φ : StateSpace₃ α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace₃ (G := G) α hα (ClosedOrientedManifold.empty 2)) :
    IsAmplitude₃ α hα (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)) Φ ↔ Φ = LinearMap.id := by
  constructor
  · intro h
    refine LinearMap.ext fun f => StateSpace₃.ext fun τ y => ?_
    have hw : Manifold.IsFundamentalCycle (emptyBordism (ClosedOrientedManifold.empty 2)
        (ClosedOrientedManifold.empty 2)).orientation
        (0 : singularChain (emptyBordism (ClosedOrientedManifold.empty 2)
          (ClosedOrientedManifold.empty 2)).carrier 3) :=
      ⟨finrank_euclideanSpace_fin, by rw [map_zero]; exact Submodule.zero_mem _,
        fun x => isEmptyElim x⟩
    have e := h f τ 0 y y hw (StateSpace₃.isFundamentalCycle_of_isEmpty y)
      (StateSpace₃.isFundamentalCycle_of_isEmpty y)
      ((singularChain_eq_zero_of_isEmpty _).trans (singularChain_eq_zero_of_isEmpty _).symm)
    rw [amplitude_integral_of_isEmpty _ f τ] at e
    exact e
  · rintro rfl f τ' w y y' - - - -
    rw [amplitude_integral_of_isEmpty _ f τ', singularChain_eq_zero_of_isEmpty y,
      singularChain_eq_zero_of_isEmpty y']
    rfl

/-- **The amplitude of a closed simply connected `3`-manifold is `1 / |G|`.**  For a bordism
`W` between empty surfaces, simply connected and with a fundamental cycle, and a cocycle: the
one flat bundle has `|G|` automorphisms and action `1`, so the amplitude multiplies the states
of the empty surface by `1 / |G|`. -/
theorem isAmplitude₃_iff_of_simplyConnectedSpace (hα : groupCohomology.IsMulCocycle₃B α)
    (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    [SimplyConnectedSpace W.carrier] {w₀ : singularChain W.carrier 3}
    (hw₀ : Manifold.IsFundamentalCycle W.orientation w₀)
    (Φ : StateSpace₃ α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace₃ (G := G) α hα (ClosedOrientedManifold.empty 2)) :
    IsAmplitude₃ α hα W Φ ↔ Φ = (Nat.card G : ℂ)⁻¹ • LinearMap.id := by
  have hrange : Set.range W.outEnd = ∅ := Set.range_eq_empty _
  have key : ∀ (f : StateSpace₃ α hα (ClosedOrientedManifold.empty 2))
      (τ' : PathTransport (ClosedOrientedManifold.empty 2).carrier G)
      (w : singularChain W.carrier 3)
      (y : singularChain (ClosedOrientedManifold.empty 2).carrier 2),
      Manifold.IsFundamentalCycle W.orientation w →
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
        (fun ρ => (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      (Nat.card G : ℂ)⁻¹ * f τ' y := by
    intro f τ' w y hw
    have hb := boundary_eq_zero_of_isEmpty W hw
    have h₀ : PathTransport.trivial W.carrier G ∈
        ({ρ | ρ.comap W.outEnd = τ'} : Set (PathTransport W.carrier G)) :=
      PathTransport.eq_of_isEmpty _ _
    rw [hrange, bundleIntegral_eq_of_forall_gauge ∅ _ h₀
      (fun ρ _ => by
        obtain ⟨k, hk⟩ := ρ.exists_eq_trivial_gauge
        exact ⟨k, fun x hx => absurd hx (Set.notMem_empty _), hk⟩)
      (fun ρ _ => by
        rw [chainPhase_cochain₃_eq_one_of_simplyConnectedSpace hα ρ hb,
          chainPhase_cochain₃_eq_one_of_simplyConnectedSpace hα _ hb,
          PathTransport.eq_of_isEmpty (ρ.comap W.inEnd)
            ((PathTransport.trivial W.carrier G).comap W.inEnd)]),
      card_stabilizer_trivial, chainPhase_cochain₃_eq_one_of_simplyConnectedSpace hα _ hb,
      PathTransport.eq_of_isEmpty (PathTransport.comap _ _) τ', Circle.coe_one, one_mul,
      div_eq_inv_mul]
  constructor
  · intro h
    refine LinearMap.ext fun f => StateSpace₃.ext fun τ y => ?_
    have e := h f τ w₀ y y hw₀ (StateSpace₃.isFundamentalCycle_of_isEmpty y)
      (StateSpace₃.isFundamentalCycle_of_isEmpty y)
      (by rw [boundary_eq_zero_of_isEmpty W hw₀, singularChain_eq_zero_of_isEmpty y, map_zero,
        map_zero, sub_zero])
    rw [key f τ w₀ y hw₀] at e
    exact e
  · rintro rfl f τ' w y y' hw - - -
    rw [key f τ' w y hw, singularChain_eq_zero_of_isEmpty y, singularChain_eq_zero_of_isEmpty y']
    rfl

/-- **The invariant of a closed connected triangulated manifold is its twisted partition
function**: for a connected bordism `W` between empty surfaces with an oriented triangulation
whose chain is a fundamental cycle, the sum of `⟨P^*α, [W]⟩ / #Aut P` over the classes of
principal `G`-bundles `P` over `W` is the Dijkgraaf–Witten invariant of `W`. -/
theorem isDijkgraafWittenInvariant₃_twistedPartitionFunction_of_bordism [Finite G]
    (hα : groupCohomology.IsMulCocycle₃B α)
    (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    [ConnectedSpace W.carrier] {T : TriangulationB W.carrier} (oT : T.Orientation 3)
    (hT : Manifold.IsFundamentalCycle W.orientation oT.singularChain) :
    IsDijkgraafWittenInvariant₃ α hα W.orientation
      (twistedPartitionFunction (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf
        oT) := by
  have : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) W.carrier
  have : PathConnectedSpace W.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact isDijkgraafWittenInvariant_twistedPartitionFunction
    (ChartedSpace.semilocallySimplyConnected_halfSpace 3 W.carrier) hα W.orientation oT hT

end Amplitude

section Sphere

variable {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}

/-- The three-sphere, as a bordism from the empty surface to itself, is simply connected. -/
theorem simplyConnectedSpace_sphere_carrier : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
  EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)

/-- **The amplitude of the three-sphere is the multiplication by `1 / |G|`**, for every cocycle:
the sphere has one flat bundle, with `|G|` automorphisms and action `1`. -/
theorem isAmplitude₃_sphere_iff (hα : groupCohomology.IsMulCocycle₃B α)
    (Φ : StateSpace₃ α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace₃ (G := G) α hα (ClosedOrientedManifold.empty 2)) :
    IsAmplitude₃ α hα (BordismB.sphere 2) Φ ↔ Φ = (Nat.card G : ℂ)⁻¹ • LinearMap.id := by
  have := simplyConnectedSpace_sphere_carrier
  exact isAmplitude₃_iff_of_simplyConnectedSpace hα (BordismB.sphere 2)
    (Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation 3) Φ

/-- The invariant of the three-sphere, as a bordism from the empty surface to itself, is
`1 / |G|`. -/
theorem isDijkgraafWittenInvariant₃_sphere_iff (hα : groupCohomology.IsMulCocycle₃B α) (z : ℂ) :
    IsDijkgraafWittenInvariant₃ α hα (BordismB.sphere 2).orientation z ↔
      z = (Nat.card G : ℂ)⁻¹ := by
  have : SimplyConnectedSpace (Manifold.OverHalfSpace 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :=
    simplyConnectedSpace_sphere_carrier
  have hw := Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation 3
  exact isDijkgraafWittenInvariant₃_iff_of_simplyConnectedSpace hα hw
    (boundary_eq_zero_of_isEmpty (BordismB.sphere 2) hw) z

/-- The identity is not the amplitude of the three-sphere when the group has more than one
element: the sphere and the empty bordism have different amplitudes. -/
theorem not_isAmplitude₃_sphere_id [Finite G] [Nontrivial G]
    (hα : groupCohomology.IsMulCocycle₃B α) :
    ¬ IsAmplitude₃ (G := G) α hα (BordismB.sphere 2) LinearMap.id := by
  rw [isAmplitude₃_sphere_iff hα]
  intro h
  obtain ⟨f, hf⟩ := StateSpace₃.exists_apply_eq_of_isEmpty (G := G) α hα
    (ClosedOrientedManifold.empty 2) 1
  have e := congrArg (fun Ψ : StateSpace₃ α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
    StateSpace₃ (G := G) α hα (ClosedOrientedManifold.empty 2) =>
      Ψ f (PathTransport.trivial _ G) 0) h
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at e
  rw [StateSpace₃.smul_apply, hf, mul_one] at e
  have h1 : (Nat.card G : ℂ) = 1 := inv_eq_one.1 e.symm
  have h2 : Nat.card G = 1 := by exact_mod_cast h1
  exact (Finite.one_lt_card (α := G)).ne' h2

end Sphere

section Laws

variable {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' S'' : ClosedOrientedManifold 2}

/-- **The amplitude of a cylinder is the identity**, and no other linear map. -/
theorem isAmplitude₃_cylinder_iff (Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ (G := G) α hα S) :
    IsAmplitude₃ α hα (BordismB.cylinder S) Φ ↔ Φ = LinearMap.id :=
  ⟨fun h => h.unique (isAmplitude_cylinder S), fun h => h ▸ isAmplitude_cylinder S⟩

/-- **The gluing law.**  The amplitude of a bordism glued from `W₁` and `W₂` along the middle
surface is the composite of the amplitudes of `W₁` and `W₂`. -/
theorem IsAmplitude₃.eq_comp_of_isGluing [Finite G] {W₁ : BordismB S S'} {W₂ : BordismB S' S''}
    {X : BordismB S S''} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (hX : IsGluing W₁ W₂ X j₁ j₂) {Φ₁ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'}
    {Φ₂ : StateSpace₃ α hα S' →ₗ[ℂ] StateSpace₃ α hα S''}
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S''} (h₁ : IsAmplitude₃ α hα W₁ Φ₁)
    (h₂ : IsAmplitude₃ α hα W₂ Φ₂) (h : IsAmplitude₃ α hα X Φ) : Φ = Φ₂ ∘ₗ Φ₁ :=
  h.unique (h₁.comp hX h₂)

/-- **The invariant of a closed manifold cut along a surface.**  If the closed manifold `X` is
glued from a bordism `W₁` from the empty surface to `S'` and a bordism `W₂` from `S'` to the
empty surface, then the composite of the amplitudes of `W₁` and `W₂` is the multiplication by
the invariant of `X`: the invariant is the pairing of the vectors of the two pieces. -/
theorem IsAmplitude₃.comp_eq_smul_of_isGluing [Finite G]
    {W₁ : BordismB (ClosedOrientedManifold.empty 2) S'}
    {W₂ : BordismB S' (ClosedOrientedManifold.empty 2)}
    {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (hX : IsGluing W₁ W₂ X j₁ j₂)
    {Φ₁ : StateSpace₃ α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ] StateSpace₃ α hα S'}
    {Φ₂ : StateSpace₃ α hα S' →ₗ[ℂ] StateSpace₃ α hα (ClosedOrientedManifold.empty 2)}
    (h₁ : IsAmplitude₃ α hα W₁ Φ₁) (h₂ : IsAmplitude₃ α hα W₂ Φ₂) {z : ℂ}
    (hz : IsDijkgraafWittenInvariant₃ α hα X.orientation z) : Φ₂ ∘ₗ Φ₁ = z • LinearMap.id :=
  (h₁.comp hX h₂).eq_smul_id hz

/-- **Equivalent bordisms have the same amplitudes**: the amplitude depends only on the class
of the bordism under the orientation-preserving diffeomorphisms which respect the collars. -/
theorem isAmplitude₃_iff_of_equiv {W W' : BordismB S S'} (hW : W.Equiv W')
    (Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ (G := G) α hα S') :
    IsAmplitude₃ α hα W Φ ↔ IsAmplitude₃ α hα W' Φ :=
  ⟨fun h => h.of_equiv hW, fun h => h.of_equiv hW.symm⟩

/-- The state `φ'` of `S'` is the **transport** of the state `φ` of `S` along the
diffeomorphism `f` from `S` to `S'`: `φ' (τ, y) = φ (f^* τ, f⁻¹_* y)`. -/
def IsTransport₃ {S S' : ClosedOrientedManifold 2} (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (φ : StateSpace₃ α hα S) (φ' : StateSpace₃ α hα S') : Prop :=
  ∀ (τ : PathTransport S'.carrier G) (y : singularChain S'.carrier 2),
    φ' τ y = φ (τ.comap ⟨f, f.continuous⟩) (singularChainPush 2 ⟨f.symm, f.symm.continuous⟩ y)

/-- `ψ` is an **orientation-preserving diffeomorphism of bordisms** from `W` to `W'` which
restricts to the orientation-preserving diffeomorphisms `f` of the incoming ends and `f'` of
the outgoing ends. -/
def IsDiffeomorphOver₃ {S₁ S₁' S₂ S₂' : ClosedOrientedManifold 2} (W : BordismB S₁ S₁')
    (W' : BordismB S₂ S₂') (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (f : S₁.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.carrier) (f' : S₁'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂'.carrier) :
    Prop :=
  W.orientation.Preserves W'.orientation ψ ∧ S₁.orientation.Preserves S₂.orientation f ∧
    S₁'.orientation.Preserves S₂'.orientation f' ∧ (∀ x, ψ (W.inEnd x) = W'.inEnd (f x)) ∧
    ∀ x, ψ (W.outEnd x) = W'.outEnd (f' x)

/-- **The amplitudes are natural under orientation-preserving diffeomorphisms.**  Let `ψ` be a
diffeomorphism from the bordism `W` to the bordism `W'` which preserves the orientations and
restricts to the diffeomorphisms `f` of the incoming ends and `f'` of the outgoing ends.  If
the state `φ'` is the transport of the state `φ` along `f`, then the amplitude of `W'` at `φ'`
is the transport along `f'` of the amplitude of `W` at `φ`. -/
theorem IsAmplitude₃.apply_eq_of_diffeomorph {S₁ S₁' S₂ S₂' : ClosedOrientedManifold 2}
    {W : BordismB S₁ S₁'} {W' : BordismB S₂ S₂'}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier}
    {f : S₁.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.carrier} {f' : S₁'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂'.carrier}
    (hψ : IsDiffeomorphOver₃ W W' ψ f f') {Φ : StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₁'}
    {Φ' : StateSpace₃ α hα S₂ →ₗ[ℂ] StateSpace₃ α hα S₂'} (h : IsAmplitude₃ α hα W Φ)
    (h' : IsAmplitude₃ α hα W' Φ') {φ : StateSpace₃ α hα S₁} {φ' : StateSpace₃ α hα S₂}
    (hφ : IsTransport₃ f φ φ') : IsTransport₃ f' (Φ φ) (Φ' φ') := fun τ' y' => by
  obtain ⟨hψ, hf, hf', hin, hout⟩ := hψ
  have e : φ' = StateSpace₃.map α hα f hf φ :=
    Subtype.ext (funext fun τ => funext fun y =>
      (hφ τ y).trans (StateSpace₃.map_apply f hf φ τ y).symm)
  rw [e, h.map_apply_of_diffeomorph ψ f f' hψ hf hf' hin hout h' φ, StateSpace₃.map_apply]

/-- **The amplitude of the mapping cylinder of a diffeomorphism is the transport of states.**
For an orientation-preserving diffeomorphism `f` from `S` to `S'`, the amplitudes of the
bordism attached to `f`, the cylinder over `S` whose outgoing end is read through `f`, are
the linear maps which send every state to its transport along `f`. -/
theorem isAmplitude₃_ofDiffeo_iff (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f)
    (Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ (G := G) α hα S') :
    IsAmplitude₃ α hα (BordismB.ofDiffeo f hf) Φ ↔ ∀ φ, IsTransport₃ f φ (Φ φ) := by
  refine ⟨fun h φ τ y => ?_, fun h => ?_⟩
  · rw [h.unique (isAmplitude_ofDiffeo f hf)]
    exact StateSpace₃.map_apply f hf φ τ y
  · have e : Φ = (StateSpace₃.map α hα f hf).toLinearMap :=
      LinearMap.ext fun φ => Subtype.ext (funext fun τ => funext fun y =>
        (h φ τ y).trans (StateSpace₃.map_apply f hf φ τ y).symm)
    exact e ▸ isAmplitude_ofDiffeo f hf

/-- **The amplitude of the bordism with the opposite orientation is the adjoint**, for the
hermitian forms of the state spaces of the two ends. -/
theorem IsAmplitude₃.inner_apply_eq_of_reverse [Finite G] {W : BordismB S S'}
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'}
    {Ψ : StateSpace₃ α hα S' →ₗ[ℂ] StateSpace₃ α hα S} (hΦ : IsAmplitude₃ α hα W Φ)
    (hΨ : IsAmplitude₃ α hα W.reverse Ψ) {B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ}
    {B' : StateSpace₃ α hα S' → StateSpace₃ α hα S' → ℂ} (hB : StateSpace₃.IsInner B)
    (hB' : StateSpace₃.IsInner B') (u : StateSpace₃ α hα S) (v : StateSpace₃ α hα S') :
    B' (Φ u) v = B u (Ψ v) :=
  hΦ.adjoint hΨ hB hB' u v

/-- The state `F` of the disjoint union of `S₁` and `S₂` is the **product** of the states
`f₁` of `S₁` and `f₂` of `S₂`: its value at a path transport `τ` and the sum of a chain of
`S₁` and a chain of `S₂` is the product of the values of `f₁` and `f₂` at the restrictions of
`τ` and the two chains. -/
def IsProductState₃ {S₁ S₂ : ClosedOrientedManifold 2} (F : StateSpace₃ α hα (S₁.sum S₂))
    (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂) : Prop :=
  ∀ (τ : PathTransport (S₁.sum S₂).carrier G) (y₁ : singularChain S₁.carrier 2)
    (y₂ : singularChain S₂.carrier 2),
    F τ (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
        singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) =
      f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
        f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂

/-- **The amplitude of a disjoint union is the tensor product of the amplitudes.**  Two states
`f₁` of `S₁` and `f₂` of `S₂` have exactly one product, a state of the disjoint union, and an
amplitude of the disjoint union of two bordisms sends the product of `f₁` and `f₂` to the
product of their images under amplitudes of the two bordisms. -/
theorem IsAmplitude₃.apply_sum [Finite G] {S₁ S₂ S₁' S₂' : ClosedOrientedManifold 2}
    {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'}
    {Φ₁ : StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₁'}
    {Φ₂ : StateSpace₃ α hα S₂ →ₗ[ℂ] StateSpace₃ α hα S₂'}
    {Φ : StateSpace₃ α hα (S₁.sum S₂) →ₗ[ℂ] StateSpace₃ α hα (S₁'.sum S₂')}
    (h₁ : IsAmplitude₃ α hα W₁ Φ₁) (h₂ : IsAmplitude₃ α hα W₂ Φ₂)
    (h : IsAmplitude₃ α hα (W₁.sum W₂) Φ) (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂) :
    (∃! F, IsProductState₃ F f₁ f₂) ∧
      ∀ F, IsProductState₃ F f₁ f₂ → IsProductState₃ (Φ F) (Φ₁ f₁) (Φ₂ f₂) := by
  have key : ∀ F, IsProductState₃ F f₁ f₂ → F = StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂) :=
    fun F hF => StateSpace₃.ext fun τ y => by
      obtain ⟨y₁, y₂, rfl⟩ := exists_eq_singularChainPush_add 2 y
      rw [hF, StateSpace₃.tensorEquiv_tmul_apply]
  refine ⟨⟨_, StateSpace₃.tensorEquiv_tmul_apply f₁ f₂, key⟩, fun F hF τ' y₁' y₂' => ?_⟩
  rw [h.unique (h₁.sum h₂), key F hF]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul]
  exact StateSpace₃.tensorEquiv_tmul_apply _ _ _ _ _

/-- **Bending the outgoing end to the incoming side gives the matrix coefficients.**  A bordism
`W` from `S` to `S'` is, with the same oriented manifold and the same collars, a bordism from
the disjoint union of `S'` with the opposite orientation and `S` to the empty surface, and an
amplitude `Ψ` of this bent bordism is a linear form.  A state `u` of `S'` has a conjugate, the
state `u' (τ, y) = conj (u (τ, -y))` of `S'` with the opposite orientation, and on every
product of `u'` and a state `v` of `S` the form `Ψ` takes the value `(u, Φ v)`: the hermitian
form of `u` and the image of `v` under an amplitude `Φ` of `W`. -/
theorem IsAmplitude₃.bendOut_apply_of_isProductState [Finite G] {W : BordismB S S'}
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'}
    {Ψ : StateSpace₃ α hα (S'.reverse.sum S) →ₗ[ℂ]
      StateSpace₃ α hα (ClosedOrientedManifold.empty 2)}
    (hΦ : IsAmplitude₃ α hα W Φ) (hΨ : IsAmplitude₃ α hα W.bendOut Ψ)
    {B' : StateSpace₃ α hα S' → StateSpace₃ α hα S' → ℂ} (hB' : StateSpace₃.IsInner B')
    (u : StateSpace₃ α hα S') (v : StateSpace₃ α hα S) :
    ∃ u' : StateSpace₃ α hα S'.reverse, (∀ τ y, u' τ y = conj (u τ (-y))) ∧
      ∀ F, IsProductState₃ F u' v → ∀ τ, Ψ F τ 0 = B' u (Φ v) :=
  ⟨StateSpace₃.conjReverse α hα S' u, fun _ _ => rfl, fun _ hF τ =>
    hΦ.bendOut_apply hΨ hB' u v (fun _ _ => rfl) hF τ⟩

end Laws

section Torus

open Manifold.FlatTorus

/-- **The untwisted invariant of the three-dimensional torus** `ℝ³ / ℤ³`, for a commutative
group `A`, is the square of the order of `A`: the fundamental group is `ℤ³`, there are `|A|³`
homomorphisms to `A`, and the sum is divided by `|A|`. -/
theorem isDijkgraafWittenInvariant₃_one_flatTorus_three_iff {A : Type*} [CommGroup A] (z : ℂ) :
    IsDijkgraafWittenInvariant₃ (G := A) (fun _ _ _ => (1 : Circle))
        groupCohomology.isMulCocycle₃_one (Manifold.FlatTorus.orientation 3) z ↔
      z = (Nat.card A : ℂ) ^ 2 := by
  have := pathConnectedSpace 3
  rw [isDijkgraafWittenInvariant₃_one_iff (isFundamentalCycle_cubeCycle 2)
    (singularChainBoundary_cubeCycle 2) 0, card_monoidHom_fundamentalGroup, Nat.cast_pow]
  rcases eq_or_ne (Nat.card A : ℂ) 0 with h | h
  · rw [h]
    norm_num
  · rw [show (Nat.card A : ℂ)⁻¹ * (Nat.card A : ℂ) ^ 3 = (Nat.card A : ℂ) ^ 2 by
      field_simp]

/-- **The untwisted invariant of the three-dimensional torus for a group which is not
commutative.**  For the symmetric group on three letters the invariant of the torus `ℝ³ / ℤ³`
is `8`: the fundamental group is `ℤ³`, its homomorphisms to the group are the `48` triples of
permutations which commute with each other, and the sum is divided by the order `6`. -/
theorem isDijkgraafWittenInvariant₃_one_flatTorus_three_perm_three_iff (z : ℂ) :
    IsDijkgraafWittenInvariant₃ (G := Equiv.Perm (Fin 3)) (fun _ _ _ => (1 : Circle))
        groupCohomology.isMulCocycle₃_one (Manifold.FlatTorus.orientation 3) z ↔ z = 8 := by
  have := pathConnectedSpace 3
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [isDijkgraafWittenInvariant₃_one_iff (isFundamentalCycle_cubeCycle 2)
    (singularChainBoundary_cubeCycle 2) 0,
    card_monoidHom_fundamentalGroup_eq_card_commutingFamily,
    card_commutingFamily_three_perm_three, hcard]
  norm_num

/-- **The twisted invariant of the three-dimensional torus.**  For the group `(ℤ / 2)³` and the
cocycle `(-1) ^ (a₁ b₂ c₃)` the number `22` is a Dijkgraaf–Witten invariant of the torus
`ℝ³ / ℤ³`: of the `512` homomorphisms from `ℤ³` the `168` surjective ones have the action `-1`
on the cube and the others the action `1`, and `(344 - 168) / 8 = 22`. -/
theorem isDijkgraafWittenInvariant₃_flatTorus_three :
    IsDijkgraafWittenInvariant₃
      (fun a b c : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) =>
        ZMod.toCircle (a.toAdd.1 * b.toAdd.2.1 * c.toAdd.2.2))
      TrilinearCocycle.isMulCocycle₃_cocycle (Manifold.FlatTorus.orientation 3) 22 := by
  change IsDijkgraafWittenInvariant₃ TrilinearCocycle.cocycle
    TrilinearCocycle.isMulCocycle₃_cocycle (Manifold.FlatTorus.orientation 3) 22
  have := pathConnectedSpace 3
  have hb := singularChainBoundary_cubeCycle 2
  refine (isDijkgraafWittenInvariant₃_iff_of_connectedSpace 22).2
    ⟨0, cubeCycle 3, hb, isFundamentalCycle_cubeCycle 2, ?_⟩
  have key : ∀ γ : FundamentalGroup (Manifold.FlatTorus 3) 0 →*
      Multiplicative (ZMod 2 × ZMod 2 × ZMod 2),
      holonomyAction₃ TrilinearCocycle.cocycle 0 γ (cubeCycle 3) =
        ∏ π : Equiv.Perm (Fin 3), TrilinearCocycle.cocycle
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 0)))))⁻¹
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 1)))))⁻¹
          (γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (coordLoop (π 2)))))⁻¹ ^
            ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by
    intro γ
    obtain ⟨τ, hτ⟩ := exists_pathTransport_holonomy (0 : Manifold.FlatTorus 3) γ
    rw [holonomyAction₃_eq_chainPhase TrilinearCocycle.isMulCocycle₃_cocycle 0 γ τ hτ
      isPathConnected_univ (Set.mem_univ _) (mem_singularChainsIn_univ _) hb,
      τ.chainPhase_cochain₃_cubeCycle_of_holonomy γ hτ]
  simp only [key]
  rw [TrilinearCocycle.finsum_prod_cocycle]
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [hcard]
  norm_num

/-- The twisted invariant of the three-dimensional torus, as a bordism from the empty surface to
itself, is `22`. -/
theorem isDijkgraafWittenInvariant₃_closedFlatTorus :
    IsDijkgraafWittenInvariant₃
      (fun a b c : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) =>
        ZMod.toCircle (a.toAdd.1 * b.toAdd.2.1 * c.toAdd.2.2))
      TrilinearCocycle.isMulCocycle₃_cocycle (BordismB.closedFlatTorus 2).orientation 22 :=
  isDijkgraafWittenInvariant₃_flatTorus_three.overHalfSpace

end Torus

end FiniteGauge
