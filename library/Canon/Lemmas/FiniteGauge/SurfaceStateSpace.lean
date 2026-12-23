/-
The state spaces of closed oriented surfaces in Dijkgraaf–Witten theory, for a cocycle written as
a function of three arguments: laws, examples and the hermitian form.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.Reverse
import Canon.Lemmas.FiniteGauge.StateSpaceThree
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Covering.OrbitCountWeighted
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.FiniteGauge.StateSpaceCoherence
import Canon.Lemmas.FiniteGauge.StateSpaceConj
import Canon.Lemmas.FiniteGauge.StateSpaceSections
import Canon.Lemmas.FiniteGauge.StateSpaceTensorInner
import Canon.Lemmas.FundamentalGroup.FlatTorusCommutingPairs
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.GroupTheory.PermThreeCommuting
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# The state spaces of closed oriented surfaces, for a cocycle of three arguments

Facts on the state space `FiniteGauge.StateSpace₃` of a closed oriented surface and on its
hermitian form, for a `3`-cocycle written as a function of three group elements.  The tests of
`FiniteGauge.StateSpace` in dimension two are these facts, carried along
`FiniteGauge.StateSpace.equivThree`.

* The laws of a state; the untwisted theory, where the states are the gauge invariant functions
  of the path transports; the surface without points, where the constant functions are states.
* Simply connected surfaces: a state is fixed by its values on the trivial path transport, and
  for every `3`-cocycle there is a state whose value on the gauge transform of the trivial path
  transport by `h` is the value of the prism cochain of `h`.
* The sphere `S²`: the state space is a line for every `3`-cocycle, with the hermitian form
  `conj (f τ y) * f' τ y / |G|` at the trivial path transport.
* The torus `ℝ² / ℤ²`: for the trivial cocycle and a group with more than one element the state
  space has two linearly independent states; for a finite commutative group `A` it has
  dimension `|A|²`, for the symmetric group on three letters dimension eight, and the state `1`
  has the norm square `3`.
* The twist: where `α g g⁻¹ g ≠ 1`, a simply connected surface has a state which is `1` at the
  trivial path transport and not `1` at a gauge transform of it.
* The line of a bundle is not zero when the automorphisms of the bundle act trivially on it.
* The integral over bundles on a space without points, on a simply connected space, and with
  the gauge fixed everywhere.
* The hermitian form: its integrand does not depend on the choices; on a path-connected
  surface it is a sum over the homomorphisms of the fundamental group, and the volume of the
  flat bundles is `#Hom(π₁, G) / |G|`.
* Every closed oriented surface: a state is fixed by its values on one fundamental cycle;
  disjoint unions have the tensor product, with the product of the dimensions;
  orientation-preserving diffeomorphisms act by isometries.
* The untwisted theory on a connected surface: the states are the conjugation invariant
  functions of the homomorphisms from the fundamental group.
* The link with `FiniteGauge.transgression` on a triangulated surface.
-/

namespace FiniteGauge

open AlgebraicTopology BordismB SingularSimplex CategoryTheory Simplicial Opposite
open MonoidalCategory groupCohomology
open BordismB.ClosedOrientedManifold (sphere)
open scoped ComplexConjugate Manifold

variable {G : Type*} [Group G]

namespace StateSpace₃

section Laws

variable {α : G → G → G → Circle} {hα : IsMulCocycle₃B α} {S : ClosedOrientedManifold 2}

/-- A state vanishes on the chains that are not fundamental cycles. -/
theorem apply_of_not_isFundamentalCycle (f : StateSpace₃ α hα S) (τ : PathTransport S.carrier G)
    {y : singularChain S.carrier 2} (hy : ¬ Manifold.IsFundamentalCycle S.orientation y) :
    f τ y = 0 :=
  f.2.1 τ y hy

/-- A state is multiplied by the value of the prism cochain under a gauge transformation. -/
theorem apply_gauge (f : StateSpace₃ α hα S) (τ : PathTransport S.carrier G) (h : S.carrier → G)
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y) :
    f (τ.gauge h) y = (chainPhase (τ.prism₃ α h) y : ℂ) * f τ y :=
  f.2.2.1 τ h y hy

/-- A state is multiplied by the value of the cochain of the path transport when the boundary
of a `3`-chain is added to the fundamental cycle. -/
theorem apply_add_boundary (f : StateSpace₃ α hα S) (τ : PathTransport S.carrier G)
    {y : singularChain S.carrier 2} (a : singularChain S.carrier 3)
    (hy : Manifold.IsFundamentalCycle S.orientation y) :
    f τ (y + singularChainBoundary S.carrier 3 a) = (chainPhase (τ.cochain₃ α) a : ℂ) * f τ y :=
  f.2.2.2 τ y a hy

/-- Two states with the same values are equal. -/
theorem ext {f g : StateSpace₃ α hα S} (h : ∀ τ y, f τ y = g τ y) : f = g :=
  Subtype.ext (funext fun τ => funext fun y => h τ y)

/-- States are added pointwise. -/
theorem add_apply (f g : StateSpace₃ α hα S) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier 2) : (f + g) τ y = f τ y + g τ y :=
  rfl

/-- States are multiplied by complex numbers pointwise. -/
theorem smul_apply (c : ℂ) (f : StateSpace₃ α hα S) (τ : PathTransport S.carrier G)
    (y : singularChain S.carrier 2) : (c • f) τ y = c * f τ y :=
  rfl

/-- The zero state vanishes everywhere. -/
theorem zero_apply (τ : PathTransport S.carrier G) (y : singularChain S.carrier 2) :
    (0 : StateSpace₃ α hα S) τ y = 0 :=
  rfl

end Laws

section Untwisted

variable {S : ClosedOrientedManifold 2}

/-- The prism cochain of the trivial cocycle is trivial. -/
theorem chainPhase_prism₃_one_fun (τ : PathTransport S.carrier G) (h : S.carrier → G)
    (y : singularChain S.carrier 2) :
    chainPhase (τ.prism₃ (fun _ _ _ => (1 : Circle)) h) y = 1 := by
  have h0 : τ.prism₃ (fun _ _ _ => (1 : Circle)) h = 0 := by
    funext s
    simp only [PathTransport.prism₃, PathTransport.prismTerm, ofMul_one, sub_self, add_zero,
      Pi.zero_apply]
  rw [h0, chainPhase_zero_left]

/-- The cochain of a path transport and the trivial cocycle is trivial. -/
theorem chainPhase_cochain₃_one_fun (τ : PathTransport S.carrier G)
    (a : singularChain S.carrier 3) :
    chainPhase (τ.cochain₃ (fun _ _ _ => (1 : Circle))) a = 1 := by
  have h0 : τ.cochain₃ (fun _ _ _ => (1 : Circle)) = 0 := by
    funext s
    simp only [PathTransport.cochain₃_apply, ofMul_one, Pi.zero_apply]
  rw [h0, chainPhase_zero_left]

/-- **The untwisted theory**: a state of the theory with the trivial cocycle takes the same
value on gauge equivalent path transports, so it is a function of the isomorphism class of the
flat bundle. -/
theorem apply_gauge_of_one (f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S)
    (τ : PathTransport S.carrier G) (h : S.carrier → G) (y : singularChain S.carrier 2) :
    f (τ.gauge h) y = f τ y := by
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · rw [apply_gauge f τ h hy, chainPhase_prism₃_one_fun, Circle.coe_one, one_mul]
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle f _ hy]

/-- In the untwisted theory a state takes the same value on homologous fundamental cycles. -/
theorem apply_add_boundary_of_one
    (f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S)
    (τ : PathTransport S.carrier G) {y : singularChain S.carrier 2}
    (a : singularChain S.carrier 3) (hy : Manifold.IsFundamentalCycle S.orientation y) :
    f τ (y + singularChainBoundary S.carrier 3 a) = f τ y := by
  rw [apply_add_boundary f τ a hy, chainPhase_cochain₃_one_fun, Circle.coe_one, one_mul]

/-- **The state space of the untwisted theory contains the functions of the flat bundles**:
every function of the path transports which is invariant under gauge transformations is the
restriction of a state to any fundamental cycle. -/
theorem exists_apply_eq_of_one (F : PathTransport S.carrier G → ℂ)
    (hF : ∀ (τ : PathTransport S.carrier G) (h : S.carrier → G), F (τ.gauge h) = F τ) :
    ∃ f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S,
      ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = F τ := by
  classical
  refine ⟨⟨fun τ y => if Manifold.IsFundamentalCycle S.orientation y then F τ else 0,
    fun τ y hy => if_neg hy, fun τ h y hy => ?_, fun τ y a hy => ?_⟩, fun τ y hy => if_pos hy⟩
  · simp only [if_pos hy]
    rw [chainPhase_prism₃_one_fun, Circle.coe_one, one_mul, hF]
  · simp only [if_pos hy, if_pos (hy.add_boundary a rfl)]
    rw [chainPhase_cochain₃_one_fun, Circle.coe_one, one_mul]

end Untwisted

section Empty

variable (α : G → G → G → Circle) (hα : IsMulCocycle₃B α) (S : ClosedOrientedManifold 2)
  [IsEmpty S.carrier]

/-- A surface without points has no singular simplices. -/
theorem isEmpty_simplex_of_isEmpty (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋n⦌) :=
  ⟨fun s => isEmptyElim (toMap s (stdSimplex.vertex 0))⟩

variable {S} in
/-- The only singular chain of a surface without points is the zero chain. -/
theorem eq_zero_of_isEmpty {n : ℕ} (y : singularChain S.carrier n) : y = 0 :=
  have := isEmpty_simplex_of_isEmpty S n
  Subsingleton.elim _ _

variable {S} in
/-- The zero chain is a fundamental cycle of a surface without points. -/
theorem isFundamentalCycle_of_isEmpty (y : singularChain S.carrier 2) :
    Manifold.IsFundamentalCycle S.orientation y := by
  refine ⟨finrank_euclideanSpace_fin, ?_, fun x => isEmptyElim x⟩
  rw [eq_zero_of_isEmpty y, map_zero]
  exact Submodule.zero_mem _

/-- The state space of a surface without points contains the constant functions. -/
theorem exists_apply_eq_of_isEmpty (c : ℂ) : ∃ f : StateSpace₃ α hα S, ∀ τ y, f τ y = c := by
  refine ⟨⟨fun _ _ => c, fun τ y hy => (hy (isFundamentalCycle_of_isEmpty y)).elim,
    fun τ h y _ => ?_, fun τ y a _ => ?_⟩, fun _ _ => rfl⟩
  · rw [eq_zero_of_isEmpty y, chainPhase_zero_right, Circle.coe_one, one_mul]
  · rw [eq_zero_of_isEmpty a, chainPhase_zero_right, Circle.coe_one, one_mul]

end Empty

section SimplyConnected

variable {α : G → G → G → Circle}

/-- The values of the prism cochains of two successive gauge transformations on a cycle
multiply to the value of the prism cochain of the product. -/
theorem chainPhase_prism₃_mul (hα : IsMulCocycle₃B α) {X : Type}
    [TopologicalSpace X] (τ : PathTransport X G) (h k : X → G) {z : singularChain X 2}
    (hz : singularChainBoundary X 2 z = 0) :
    chainPhase (τ.prism₃ α fun x => h x * k x) z =
      chainPhase (τ.prism₃ α h) z * chainPhase ((τ.gauge h).prism₃ α k) z := by
  unfold chainPhase
  rw [PathTransport.linearCombination_prism₃_mul τ hα h k hz, toMul_add]

/-- On a path-connected space the value on a cycle of the prism cochain between the trivial path
transport and a gauge transform of it does not depend on the gauge function. -/
theorem chainPhase_trivial_prism₃_eq (hα : IsMulCocycle₃B α) {X : Type}
    [TopologicalSpace X] [PathConnectedSpace X] {h h' : X → G}
    (e : (PathTransport.trivial X G).gauge h = (PathTransport.trivial X G).gauge h')
    {z : singularChain X 2} (hz : singularChainBoundary X 2 z = 0) :
    chainPhase ((PathTransport.trivial X G).prism₃ α h) z =
      chainPhase ((PathTransport.trivial X G).prism₃ α h') z := by
  unfold chainPhase
  rw [PathTransport.linearCombination_trivial_prism₃_eq hα e hz]

open Classical in
/-- **A simply connected surface has a state with the value `1` on the trivial bundle**, for
every `3`-cocycle: on the gauge transform of the trivial path transport by `h` it takes the
value of the prism cochain of `h` on the fundamental cycle. -/
theorem exists_apply_trivial_gauge_eq (hα : IsMulCocycle₃B α)
    (S : ClosedOrientedManifold 2) [SimplyConnectedSpace S.carrier] :
    ∃ f : StateSpace₃ α hα S, ∀ (h : S.carrier → G) (y : singularChain S.carrier 2),
      Manifold.IsFundamentalCycle S.orientation y →
      f ((PathTransport.trivial S.carrier G).gauge h) y =
        chainPhase ((PathTransport.trivial S.carrier G).prism₃ α h) y := by
  have key : ∀ (τ : PathTransport S.carrier G) (h : S.carrier → G)
      (y : singularChain S.carrier 2), Manifold.IsFundamentalCycle S.orientation y →
      τ = (PathTransport.trivial S.carrier G).gauge h →
      chainPhase ((PathTransport.trivial S.carrier G).prism₃ α
        τ.exists_eq_trivial_gauge.choose) y =
        chainPhase ((PathTransport.trivial S.carrier G).prism₃ α h) y := fun τ h y hy hτ =>
    chainPhase_trivial_prism₃_eq hα (τ.exists_eq_trivial_gauge.choose_spec.symm.trans hτ)
      hy.boundary_eq_zero
  refine ⟨⟨fun τ y => if Manifold.IsFundamentalCycle S.orientation y then
      (chainPhase ((PathTransport.trivial S.carrier G).prism₃ α
        τ.exists_eq_trivial_gauge.choose) y : ℂ) else 0,
    fun τ y hy => if_neg hy, fun τ k y hy => ?_, fun τ y a hy => ?_⟩, fun h y hy => ?_⟩
  · obtain ⟨h, hτ⟩ := τ.exists_eq_trivial_gauge
    have hk : τ.gauge k = (PathTransport.trivial S.carrier G).gauge fun x => h x * k x := by
      rw [hτ, PathTransport.gauge_gauge]
    simp only [if_pos hy]
    rw [key _ _ y hy hk, key _ _ y hy hτ, chainPhase_prism₃_mul hα _ h k hy.boundary_eq_zero,
      ← hτ, Circle.coe_mul, mul_comm]
  · obtain ⟨h, hτ⟩ := τ.exists_eq_trivial_gauge
    have hy' := hy.add_boundary a rfl
    simp only [if_pos hy, if_pos hy']
    rw [key _ _ _ hy' hτ, key _ _ y hy hτ, chainPhase_add_right, ← chainPhase_singularCoboundary,
      Circle.coe_mul, mul_comm]
    congr 2
    have h1 := (PathTransport.trivial S.carrier G).cochain₃_gauge hα h
    rw [PathTransport.cochain₃_trivial hα, zero_add, ← hτ] at h1
    rw [h1]
  · change (if Manifold.IsFundamentalCycle S.orientation y then _ else _) = _
    rw [if_pos hy, key _ h y hy rfl]

/-- **On a simply connected surface a state is fixed by its values on the trivial path
transport**: every path transport of the surface is a gauge transform of the trivial one. -/
theorem apply_eq_of_simplyConnectedSpace {hα : IsMulCocycle₃B α} {S : ClosedOrientedManifold 2}
    [SimplyConnectedSpace S.carrier] (f g : StateSpace₃ α hα S)
    (hfg : ∀ y, f (PathTransport.trivial S.carrier G) y = g (PathTransport.trivial S.carrier G) y) :
    f = g := by
  refine ext fun τ y => ?_
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
    rw [apply_gauge f _ h hy, apply_gauge g _ h hy, hfg]
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle g _ hy]

end SimplyConnected

end StateSpace₃

section Integral

variable {X : Type} [TopologicalSpace X]

/-- On a space without points there is one flat bundle, without automorphisms other than the
identity: the integral of a function over the bundles is its value. -/
theorem bundleIntegral_empty_univ_of_isEmpty [IsEmpty X] (F : PathTransport X G → ℂ)
    (τ : PathTransport X G) : bundleIntegral (∅ : Set X) Set.univ F = F τ := by
  have hsub : ∀ ρ ρ' : PathTransport X G, ρ = ρ' := fun ρ ρ' =>
    PathTransport.ext' fun {x} => isEmptyElim x
  have : Unique (Quotient (gaugeSetoid (G := G) (∅ : Set X) Set.univ)) :=
    { default := Quotient.mk _ ⟨τ, Set.mem_univ _⟩
      uniq := fun c => by
        induction c using Quotient.ind with
        | _ ρ => exact congrArg _ (Subtype.ext (hsub _ _)) }
  unfold bundleIntegral
  rw [finsum_unique]
  have hcard : Nat.card {k : X → G // (∀ x ∈ (∅ : Set X), k x = 1) ∧
      (default : Quotient (gaugeSetoid (G := G) (∅ : Set X) Set.univ)).out.1.gauge k =
        (default : Quotient (gaugeSetoid (G := G) (∅ : Set X) Set.univ)).out.1} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (funext fun x => isEmptyElim x)⟩,
      ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x, hsub _ _⟩⟩⟩
  rw [hcard, Nat.cast_one, div_one]
  exact congrArg F (hsub _ τ)

/-- **The path transports taken in the classes do not matter**: two families of path
transports that represent the classes give the same sum, for a function which takes the same
value on gauge equivalent path transports. -/
theorem finsum_rep_div_card_eq (B : Set X) (C : Set (PathTransport X G))
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (k : X → G), ρ ∈ C → ρ.gauge k ∈ C → (∀ x ∈ B, k x = 1) →
      F (ρ.gauge k) = F ρ)
    (r r' : Quotient (gaugeSetoid B C) → C) (hr : ∀ c, Quotient.mk (gaugeSetoid B C) (r c) = c)
    (hr' : ∀ c, Quotient.mk (gaugeSetoid B C) (r' c) = c) :
    (∑ᶠ c : Quotient (gaugeSetoid B C), F (r c).1 /
        (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ (r c).1.gauge k = (r c).1} : ℂ)) =
      ∑ᶠ c : Quotient (gaugeSetoid B C), F (r' c).1 /
        (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ (r' c).1.gauge k = (r' c).1} : ℂ) :=
  (bundleIntegral_eq_finsum_of_rep B C F hF r hr).symm.trans
    (bundleIntegral_eq_finsum_of_rep B C F hF r' hr')

/-- **On a simply connected space there is one flat bundle, with the group `G` of
automorphisms**: the integral over the bundles of a gauge invariant function is its value on
the trivial path transport divided by the order of `G`. -/
theorem bundleIntegral_empty_univ_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (F : PathTransport X G → ℂ) (hF : ∀ (ρ : PathTransport X G) (k : X → G), F (ρ.gauge k) = F ρ) :
    bundleIntegral (∅ : Set X) Set.univ F =
      F (PathTransport.trivial X G) / (Nat.card G : ℂ) := by
  have : Unique (Quotient (gaugeSetoid (G := G) (∅ : Set X) Set.univ)) :=
    { default := Quotient.mk _ ⟨PathTransport.trivial X G, Set.mem_univ _⟩
      uniq := fun c => by
        induction c using Quotient.ind with
        | _ ρ =>
          obtain ⟨h, hh⟩ := ρ.1.exists_eq_trivial_gauge
          exact (Quotient.sound (s := gaugeSetoid (G := G) (∅ : Set X) Set.univ)
            (a := ⟨PathTransport.trivial X G, Set.mem_univ _⟩) (b := ρ)
            ⟨h, fun x hx => (Set.notMem_empty x hx).elim, hh⟩).symm }
  rw [bundleIntegral_eq_finsum_of_rep (∅ : Set X) Set.univ F (fun ρ k _ _ _ => hF ρ k)
    (fun _ => ⟨PathTransport.trivial X G, Set.mem_univ _⟩) fun c => (Unique.eq_default _).trans
      (Unique.eq_default c).symm, finsum_unique]
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have e : {k : X → G // (∀ x ∈ (∅ : Set X), k x = 1) ∧
      (PathTransport.trivial X G).gauge k = PathTransport.trivial X G} ≃ G :=
    { toFun := fun k => k.1 x₀
      invFun := fun c => ⟨fun _ => c, fun x hx => (Set.notMem_empty x hx).elim,
        PathTransport.trivial_gauge_const c⟩
      left_inv := fun k => by
        obtain ⟨c, hc⟩ := (PathTransport.trivial_gauge_eq_self_iff k.1).1 k.2.2
        exact Subtype.ext (by
          change (fun _ => k.1 x₀) = k.1
          rw [hc])
      right_inv := fun c => rfl }
  rw [Nat.card_congr e]

/-- **The volume of the space of flat bundles on a simply connected space is `1 / |G|`.** -/
theorem bundleIntegral_empty_univ_one_of_simplyConnectedSpace [SimplyConnectedSpace X] :
    bundleIntegral (G := G) (∅ : Set X) Set.univ (fun _ => 1) = (Nat.card G : ℂ)⁻¹ := by
  rw [bundleIntegral_empty_univ_of_simplyConnectedSpace _ fun _ _ => rfl, one_div]

/-- With the gauge fixed at all points every path transport is a class of its own, without
automorphisms other than the identity: the integral is the sum over the path transports. -/
theorem bundleIntegral_univ_eq_finsum (C : Set (PathTransport X G)) (F : PathTransport X G → ℂ) :
    bundleIntegral (Set.univ : Set X) C F = ∑ᶠ ρ : C, F ρ.1 := by
  have hk : ∀ k : X → G, (∀ x ∈ (Set.univ : Set X), k x = 1) → k = fun _ => 1 := fun k hk =>
    funext fun x => hk x (Set.mem_univ x)
  have hcard : ∀ ρ : PathTransport X G, Nat.card {k : X → G //
      (∀ x ∈ (Set.univ : Set X), k x = 1) ∧ ρ.gauge k = ρ} = 1 := fun ρ => by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hk _ a.2.1).trans (hk _ b.2.1).symm)⟩,
      ⟨⟨fun _ => 1, fun _ _ => rfl, ρ.gauge_one⟩⟩⟩
  have hrel : ∀ ρ ρ' : C, (gaugeSetoid (G := G) (Set.univ : Set X) C).r ρ ρ' → ρ = ρ' := by
    rintro ρ ρ' ⟨k, hk1, hk2⟩
    rw [hk k hk1, PathTransport.gauge_one] at hk2
    exact Subtype.ext hk2.symm
  let e : C ≃ Quotient (gaugeSetoid (G := G) (Set.univ : Set X) C) :=
    { toFun := Quotient.mk _
      invFun := Quotient.out
      left_inv := fun ρ => hrel _ _ (Quotient.exact (Quotient.out_eq _))
      right_inv := fun c => Quotient.out_eq c }
  unfold bundleIntegral
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun ρ => ?_
  rw [hcard, Nat.cast_one, div_one]
  exact congrArg (fun ρ' : C => F ρ'.1) (e.left_inv ρ)

end Integral

namespace StateSpace₃

section Inner

variable {α : G → G → G → Circle} {hα : IsMulCocycle₃B α} {S : ClosedOrientedManifold 2}

/-- The integrand of the hermitian form is gauge invariant: the phases cancel. -/
theorem conj_apply_gauge_mul (f f' : StateSpace₃ α hα S) (τ : PathTransport S.carrier G)
    (h : S.carrier → G) (y : singularChain S.carrier 2) :
    conj (f (τ.gauge h) y) * f' (τ.gauge h) y = conj (f τ y) * f' τ y := by
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · rw [apply_gauge f τ h hy, apply_gauge f' τ h hy, map_mul]
    have h1 : conj (chainPhase (τ.prism₃ α h) y : ℂ) * (chainPhase (τ.prism₃ α h) y : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]
      norm_num
    linear_combination (conj (f τ y) * f' τ y) * h1
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle f τ hy, map_zero,
      zero_mul, zero_mul]

/-- The integrand of the hermitian form does not depend on the fundamental cycle in its class:
the phases of a boundary cancel. -/
theorem conj_apply_add_boundary_mul (f f' : StateSpace₃ α hα S) (τ : PathTransport S.carrier G)
    {y : singularChain S.carrier 2} (a : singularChain S.carrier 3)
    (hy : Manifold.IsFundamentalCycle S.orientation y) :
    conj (f τ (y + singularChainBoundary S.carrier 3 a)) *
        f' τ (y + singularChainBoundary S.carrier 3 a) = conj (f τ y) * f' τ y := by
  rw [apply_add_boundary f τ a hy, apply_add_boundary f' τ a hy, map_mul]
  have h1 : conj (chainPhase (τ.cochain₃ α) a : ℂ) * (chainPhase (τ.cochain₃ α) a : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    norm_num
  linear_combination (conj (f τ y) * f' τ y) * h1

/-- **The hermitian form of a simply connected surface**: one bundle, with `|G|`
automorphisms, so `B f f' = conj (f τ y) * f' τ y / |G|` at the trivial path transport `τ`. -/
theorem IsInner.apply_of_simplyConnectedSpace [SimplyConnectedSpace S.carrier]
    {B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y) (f f' : StateSpace₃ α hα S) :
    B f f' = conj (f (PathTransport.trivial S.carrier G) y) *
      f' (PathTransport.trivial S.carrier G) y / (Nat.card G : ℂ) := by
  rw [hB y hy f f', bundleIntegral_empty_univ_of_simplyConnectedSpace _
    fun ρ k => conj_apply_gauge_mul f f' ρ k y]

/-- **The vacuum of a simply connected surface has the norm square `1 / |G|`**: a state with
the value `1` on the trivial bundle. -/
theorem IsInner.apply_self_of_simplyConnectedSpace [SimplyConnectedSpace S.carrier]
    {B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y) {f : StateSpace₃ α hα S}
    (hf : f (PathTransport.trivial S.carrier G) y = 1) : B f f = (Nat.card G : ℂ)⁻¹ := by
  rw [hB.apply_of_simplyConnectedSpace hy, hf, map_one, one_mul, one_div]

/-- **The hermitian form as a sum over the homomorphisms of the fundamental group.**  On a path
connected surface, for a finite group, `B f f' = |G|⁻¹ * ∑ conj (f (τ γ) y) * f' (τ γ) y`, the
sum over all homomorphisms `γ` from the fundamental group to `G`, where `τ γ` is a path
transport with the holonomy `γ`.  A class of bundles with holonomy `γ` has as many homomorphisms
as `γ` has conjugates, `|G| / #Z` for the centraliser `Z` of the image of `γ`, so it counts with
the mass `1 / #Z`, the inverse of the number of its automorphisms, and not with `1 / |G|`. -/
theorem IsInner.apply_eq_finsum_holonomy [Finite G] [PathConnectedSpace S.carrier] (x : S.carrier)
    [Finite (FundamentalGroup S.carrier x →* G)]
    {B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) (f f' : StateSpace₃ α hα S) :
    B f f' = (Nat.card G : ℂ)⁻¹ *
      ∑ᶠ γ : FundamentalGroup S.carrier x →* G, conj (f (τ γ) y) * f' (τ γ) y := by
  rw [hB y hy f f']
  exact bundleIntegral_univ_eq_finsum_holonomy x _
    (fun ρ k => conj_apply_gauge_mul f f' ρ k y) τ hτ

/-- **The volume of the flat bundles on a surface** is `#Hom(π₁(S), G) / |G|`: in the untwisted
theory this is the norm square of a state which is `1` on every bundle.  (If every class of
bundles counted `1 / |G|` it would be the number of the classes divided by `|G|`, which is
smaller as soon as a homomorphism has a conjugate other than itself.) -/
theorem IsInner.apply_self_of_one_eq_card_div [Finite G] [PathConnectedSpace S.carrier]
    (x : S.carrier) [Finite (FundamentalGroup S.carrier x →* G)]
    {B : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S →
      StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S → ℂ} (hB : IsInner B)
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y)
    {f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S}
    (hf : ∀ τ, f τ y = 1) :
    B f f = (Nat.card (FundamentalGroup S.carrier x →* G) : ℂ) / (Nat.card G : ℂ) := by
  choose τ hτ using fun γ : FundamentalGroup S.carrier x →* G =>
    PathTransport.exists_holonomyHom_eq (G := G) x γ
  rw [hB.apply_eq_finsum_holonomy x hy τ hτ f f]
  have h : ∀ γ : FundamentalGroup S.carrier x →* G, conj (f (τ γ) y) * f (τ γ) y = 1 := fun γ => by
    rw [hf, map_one, one_mul]
  rw [finsum_congr h]
  have := Fintype.ofFinite (FundamentalGroup S.carrier x →* G)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one, div_eq_inv_mul]

end Inner

section Link

variable {α : G → G → G → Circle} {hα : IsMulCocycle₃B α} {S : ClosedOrientedManifold 2}

/-- **The state space is the space of the invariant sections of the transgression line
bundle**: for an oriented triangulation of the surface whose chain is a fundamental cycle, the
restriction of the states is a linear equivalence of `StateSpace₃ α hα S` with the space of the
invariant sections of `FiniteGauge.transgressionLineBundle`.  The surface has the homology of
a closed surface where it is used: every fundamental cycle differs from the chain of the
triangulation by a boundary, and every singular `3`-cycle is a boundary. -/
theorem exists_linearEquiv_sections {T : TriangulationB S.carrier} (o : T.Orientation 2)
    (ho : Manifold.IsFundamentalCycle S.orientation o.singularChain) :
    ∃ Φ : StateSpace₃ α hα S ≃ₗ[ℂ] ModuleCat.sectionsSubmodule
        (transgressionLineBundle α hα o ⋙ forget₂ HermitianSpace (ModuleCat ℂ)),
      ∀ (f : StateSpace₃ α hα S) (P : PrincipalBundleB G S.carrier) (pts : ∀ x, P.proj ⁻¹' {x}),
        ((Φ f).1 P : P.transgressionLine α o).1 pts =
          f (P.toPathTransport pts) o.singularChain :=
  ⟨sectionsEquiv hα ho
      (fun _ hy =>
        let ⟨a, ha⟩ := S.exists_boundary_eq_sub ho hy
        ⟨a, by rw [ha]; abel⟩)
      fun _ hc =>
        let ⟨b, hb⟩ := S.exists_boundary_eq hc
        ⟨b, hb.symm⟩,
    fun _ _ _ => rfl⟩

end Link

section Sphere

variable {α : G → G → G → Circle} {hα : IsMulCocycle₃B α}

/-- The sphere `S²` is simply connected. -/
theorem simplyConnectedSpace_sphere : SimplyConnectedSpace (sphere 2).carrier :=
  EuclideanSpace.simplyConnectedSpace_sphere le_rfl

/-- The boundary of the tetrahedron, projected radially, is a fundamental cycle of the sphere
`S²`. -/
theorem isFundamentalCycle_sphere :
    Manifold.IsFundamentalCycle (sphere 2).orientation
      (Manifold.sphereTriangulationOrientation 2).singularChain :=
  Manifold.isFundamentalCycle_sphereTriangulation 2

/-- **The vacuum of the sphere**: for every `3`-cocycle the sphere `S²` has a state with the
value `1` at the trivial bundle, on the boundary of the tetrahedron; its norm square is
`1 / |G|`. -/
theorem exists_apply_trivial_eq_one_sphere :
    ∃ f : StateSpace₃ α hα (sphere 2),
      f (PathTransport.trivial (sphere 2).carrier G)
        (Manifold.sphereTriangulationOrientation 2).singularChain = 1 ∧
      ∀ B : StateSpace₃ α hα (sphere 2) → StateSpace₃ α hα (sphere 2) → ℂ, IsInner B →
        B f f = (Nat.card G : ℂ)⁻¹ := by
  have := simplyConnectedSpace_sphere
  obtain ⟨f, hf⟩ := exists_apply_trivial_gauge_eq hα (sphere 2)
  have h1 : f (PathTransport.trivial (sphere 2).carrier G)
      (Manifold.sphereTriangulationOrientation 2).singularChain = 1 := by
    have h2 := hf (fun _ => 1) _ isFundamentalCycle_sphere
    rw [PathTransport.gauge_one, chainPhase_prism₃_one hα _ _
      isFundamentalCycle_sphere.boundary_eq_zero, Circle.coe_one] at h2
    exact h2
  exact ⟨f, h1, fun B hB => hB.apply_self_of_simplyConnectedSpace isFundamentalCycle_sphere h1⟩

/-- **The fundamental cycles of the sphere `S²` differ by boundaries**: every fundamental cycle
is the boundary of the tetrahedron plus a boundary, so the fundamental class is one class. -/
theorem exists_eq_add_boundary_sphere {y y' : singularChain (sphere 2).carrier 2}
    (hy : Manifold.IsFundamentalCycle (sphere 2).orientation y)
    (hy' : Manifold.IsFundamentalCycle (sphere 2).orientation y') :
    ∃ w : singularChain (sphere 2).carrier 3,
      y' = y + singularChainBoundary (sphere 2).carrier 3 w := by
  obtain ⟨w, hw⟩ := Manifold.exists_boundary_eq_sub_of_isFundamentalCycle_sphere hy hy'
  exact ⟨w, eq_add_of_sub_eq' hw.symm⟩

/-- **A state of the sphere `S²` is fixed by one number**, its value at the trivial bundle on
the boundary of the tetrahedron: every bundle is trivial and every fundamental cycle differs
from that one by a boundary. -/
theorem eq_of_apply_trivial_eq_sphere (f g : StateSpace₃ α hα (sphere 2))
    (h : f (PathTransport.trivial (sphere 2).carrier G)
        (Manifold.sphereTriangulationOrientation 2).singularChain =
      g (PathTransport.trivial (sphere 2).carrier G)
        (Manifold.sphereTriangulationOrientation 2).singularChain) : f = g := by
  have := simplyConnectedSpace_sphere
  refine apply_eq_of_simplyConnectedSpace f g fun y => ?_
  by_cases hy : Manifold.IsFundamentalCycle (sphere 2).orientation y
  · obtain ⟨w, rfl⟩ := exists_eq_add_boundary_sphere isFundamentalCycle_sphere hy
    rw [apply_add_boundary f _ w isFundamentalCycle_sphere,
      apply_add_boundary g _ w isFundamentalCycle_sphere, h]
  · rw [apply_of_not_isFundamentalCycle f _ hy, apply_of_not_isFundamentalCycle g _ hy]

/-- **The state space of the sphere `S²` is a line**, `E(S²) = ℂ`, for every `3`-cocycle: it
is spanned by the vacuum, the state with the value `1` at the trivial bundle. -/
theorem finrank_sphere : Module.finrank ℂ (StateSpace₃ α hα (sphere 2)) = 1 := by
  obtain ⟨f₁, h1, -⟩ := exists_apply_trivial_eq_one_sphere (hα := hα)
  refine finrank_eq_one f₁ (fun h0 => ?_) fun f =>
    ⟨f (PathTransport.trivial (sphere 2).carrier G)
      (Manifold.sphereTriangulationOrientation 2).singularChain, ?_⟩
  · exact zero_ne_one ((zero_apply _ _).symm.trans (h0 ▸ h1))
  · exact eq_of_apply_trivial_eq_sphere _ _
      ((smul_apply _ f₁ _ _).trans (by rw [h1, mul_one]))

/-- **The sphere `S²` has a hermitian form**: the form
`B f f' = conj (f τ y) * f' τ y / |G|`, at the trivial path transport `τ` and the boundary `y`
of the tetrahedron, satisfies the relation on every fundamental cycle of the sphere. -/
theorem isInner_sphere :
    IsInner fun f f' : StateSpace₃ α hα (sphere 2) =>
      conj (f (PathTransport.trivial (sphere 2).carrier G)
          (Manifold.sphereTriangulationOrientation 2).singularChain) *
        f' (PathTransport.trivial (sphere 2).carrier G)
          (Manifold.sphereTriangulationOrientation 2).singularChain / (Nat.card G : ℂ) := by
  have := simplyConnectedSpace_sphere
  intro y hy f f'
  obtain ⟨w, rfl⟩ := exists_eq_add_boundary_sphere isFundamentalCycle_sphere hy
  rw [bundleIntegral_empty_univ_of_simplyConnectedSpace _
      fun ρ k => conj_apply_gauge_mul f f' ρ k _,
    conj_apply_add_boundary_mul f f' _ w isFundamentalCycle_sphere]

end Sphere

section Torus

open AlgebraicTopology.TorusCup Manifold.FlatTorus

/-- The torus `ℝ² / ℤ²` is path connected. -/
theorem pathConnectedSpace_flatTorus : PathConnectedSpace (Manifold.FlatTorus 2) := by
  have hs : Function.Surjective ofProd := fun t =>
    ⟨toProd t, congrArg (fun f : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) => f t)
      ofProd_comp_toProd⟩
  exact hs.pathConnectedSpace ofProd.continuous

/-- For every element `g` of the group there is a homomorphism from the fundamental group of
the torus `ℝ² / ℤ²` to the group which sends the class of the lower side of the unit square to
`g`: the power of `g` by the winding number in the first direction. -/
theorem exists_monoidHom_flatTorus (g : G) :
    ∃ γ : FundamentalGroup (Manifold.FlatTorus 2) (ofProd base) →* G,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((segLoop (0, 0) (1, 0) cover_zero cover_one_zero).map ofProd.continuous))) = g := by
  refine ⟨(zpowersHom G g).comp ((AddMonoidHom.toMultiplicativeRight windOne).comp
    (FundamentalGroup.map toProd (ofProd base))), ?_⟩
  have h : FundamentalGroup.map toProd (ofProd base)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((segLoop (0, 0) (1, 0) cover_zero cover_one_zero).map ofProd.continuous))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (segLoop (0, 0) (1, 0) cover_zero cover_one_zero)) := rfl
  have h1 := windOne_loopOne
  rw [loopOne] at h1
  change g ^ windOne (Additive.ofMul (FundamentalGroup.map toProd (ofProd base)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((segLoop (0, 0) (1, 0) cover_zero cover_one_zero).map ofProd.continuous))))) = g
  rw [h, h1, zpow_one]

/-- **A flat bundle of the torus with a given holonomy**: for every element `g` of the group
there is a path transport on the torus `ℝ² / ℤ²` whose transport along the lower side of the
unit square is `g`; if `g ≠ 1` it is not a gauge transform of the trivial path transport, so
the bundle is not trivial. -/
theorem exists_pathTransport_flatTorus (g : G) :
    ∃ τ : PathTransport (Manifold.FlatTorus 2) G,
      τ.toFun ((segLoop (0, 0) (1, 0) cover_zero cover_one_zero).map ofProd.continuous) = g ∧
      (g ≠ 1 → ∀ h : Manifold.FlatTorus 2 → G, τ ≠ (PathTransport.trivial _ G).gauge h) := by
  have := pathConnectedSpace_flatTorus
  obtain ⟨γ, hγ⟩ := exists_monoidHom_flatTorus g⁻¹
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq (ofProd base) γ
  have h1 : τ.toFun ((segLoop (0, 0) (1, 0) cover_zero cover_one_zero).map
      ofProd.continuous) = g := by
    have h := DFunLike.congr_fun hτ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((segLoop (0, 0) (1, 0) cover_zero cover_one_zero).map ofProd.continuous)))
    rw [PathTransport.holonomyHom_mk, hγ] at h
    exact inv_injective h
  refine ⟨τ, h1, fun hg h e => hg ?_⟩
  rw [← h1, e, PathTransport.trivial_gauge_toFun, inv_mul_cancel]

/-- **The state space of the torus is not a line.**  For the trivial cocycle and a group with
more than one element, the torus `ℝ² / ℤ²` has two linearly independent states: one which is
`1` on every flat bundle, and one which is `1` on the trivial bundle and `0` on the bundles
that are not trivial (on the unit square cut along its diagonal). -/
theorem exists_linearIndependent_flatTorus [Nontrivial G] :
    ∃ f f' : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one flatTorus,
      (∀ τ, f τ Manifold.FlatTorus.fundamentalCycle = 1) ∧
      (∀ h : flatTorus.carrier → G,
        f' ((PathTransport.trivial _ G).gauge h) Manifold.FlatTorus.fundamentalCycle = 1) ∧
      (∀ τ : PathTransport flatTorus.carrier G,
        (∀ h : flatTorus.carrier → G, τ ≠ (PathTransport.trivial _ G).gauge h) →
          f' τ Manifold.FlatTorus.fundamentalCycle = 0) ∧
      LinearIndependent ℂ ![f, f'] := by
  classical
  have hy : Manifold.IsFundamentalCycle flatTorus.orientation
      Manifold.FlatTorus.fundamentalCycle := Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨τ₁, -, hτ₁⟩ := exists_pathTransport_flatTorus g
  obtain ⟨f, hf⟩ := exists_apply_eq_of_one (S := flatTorus) (G := G) (fun _ => 1) fun _ _ => rfl
  obtain ⟨f', hf'⟩ := exists_apply_eq_of_one (S := flatTorus) (G := G)
    (fun τ => if ∃ h : flatTorus.carrier → G, τ = (PathTransport.trivial _ G).gauge h then 1
      else 0) fun τ k => by
        have hiff : (∃ h : flatTorus.carrier → G,
            τ.gauge k = (PathTransport.trivial _ G).gauge h) ↔
            ∃ h : flatTorus.carrier → G, τ = (PathTransport.trivial _ G).gauge h := by
          constructor
          · rintro ⟨h, e⟩
            refine ⟨fun x => h x * (k x)⁻¹, ?_⟩
            rw [← PathTransport.gauge_gauge, ← e, PathTransport.gauge_gauge]
            simp only [mul_inv_cancel]
            exact τ.gauge_one.symm
          · rintro ⟨h, e⟩
            exact ⟨fun x => h x * k x, by rw [e, PathTransport.gauge_gauge]⟩
        simp only [hiff]
  refine ⟨f, f', fun τ => hf τ _ hy, fun h => (hf' _ _ hy).trans (if_pos ⟨h, rfl⟩),
    fun τ hτ => (hf' τ _ hy).trans (if_neg fun ⟨h, e⟩ => hτ h e), ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have key : ∀ τ : PathTransport flatTorus.carrier G,
      s * f τ Manifold.FlatTorus.fundamentalCycle +
        t * f' τ Manifold.FlatTorus.fundamentalCycle = 0 := fun τ =>
    (congrArg (fun u : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one flatTorus =>
      u τ Manifold.FlatTorus.fundamentalCycle) hst :)
  have e1 : s * 1 + t * 0 = 0 :=
    (congrArg₂ (fun a b : ℂ => s * a + t * b) (hf τ₁ _ hy)
      ((hf' τ₁ _ hy).trans (if_neg fun ⟨h, e⟩ => hτ₁ hg h e))).symm.trans (key τ₁)
  have e2 : s * 1 + t * 1 = 0 :=
    (congrArg₂ (fun a b : ℂ => s * a + t * b) (hf (PathTransport.trivial _ G) _ hy)
      ((hf' (PathTransport.trivial _ G) _ hy).trans
        (if_pos ⟨fun _ => 1, (PathTransport.gauge_one _).symm⟩))).symm.trans
      (key (PathTransport.trivial _ G))
  rw [mul_one, mul_zero, add_zero] at e1
  rw [e1, zero_mul, zero_add, mul_one] at e2
  exact ⟨e1, e2⟩

end Torus

section Twist

/-- **A state is not gauge invariant where the cocycle is not trivial**: let `g` be an element
of the group with `α g g⁻¹ g ≠ 1`.  A simply connected surface with two points and a
fundamental cycle, as the sphere, has a state, a fundamental cycle and a gauge transformation
such that the state is `1` at the trivial path transport and is not `1` at its gauge transform.
The gauge function is `1` at one point and `g` at another; the cycle is either the given one or
its sum with the boundary of a singular tetrahedron that runs twice along a path between the two
points, on which the cocycle of the gauge transform has the value `α g g⁻¹ g`. -/
theorem exists_apply_gauge_ne_one_of_apply_inv_ne_one {α : G → G → G → Circle}
    (hα : IsMulCocycle₃B α) {g : G} (hg : α g g⁻¹ g ≠ 1) (S : ClosedOrientedManifold 2)
    [SimplyConnectedSpace S.carrier] [Nontrivial S.carrier] {y : singularChain S.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y) :
    ∃ (f : StateSpace₃ α hα S) (y' : singularChain S.carrier 2) (h : S.carrier → G),
      Manifold.IsFundamentalCycle S.orientation y' ∧
        f (PathTransport.trivial S.carrier G) y' = 1 ∧
        f ((PathTransport.trivial S.carrier G).gauge h) y' ≠ 1 := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_trivial_gauge_eq hα S
  have hf1 : ∀ y' : singularChain S.carrier 2, Manifold.IsFundamentalCycle S.orientation y' →
      f (PathTransport.trivial S.carrier G) y' = 1 := fun y' hy' => by
    have h2 := hf (fun _ => 1) y' hy'
    rwa [PathTransport.gauge_one, chainPhase_prism₃_one hα _ _ hy'.boundary_eq_zero,
      Circle.coe_one] at h2
  obtain ⟨q₀, q₁, hq⟩ := exists_pair_ne S.carrier
  let γ : Path q₀ q₁ := PathConnectedSpace.somePath q₀ q₁
  let h : S.carrier → G := fun x => if x = q₁ then g else 1
  have hh0 : h q₀ = 1 := if_neg hq
  have hh1 : h q₁ = g := if_pos rfl
  have hmem : ∀ t : stdSimplex ℝ (Fin 4), t.1 1 + t.1 3 ∈ unitInterval := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    rw [Fin.sum_univ_four] at h1
    exact ⟨add_nonneg (h0 1) (h0 3), by linarith [h0 0, h0 2]⟩
  let φ : C(stdSimplex ℝ (Fin 4), unitInterval) :=
    ⟨fun t => ⟨t.1 1 + t.1 3, hmem t⟩, Continuous.subtype_mk
      (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 3).comp continuous_subtype_val)) _⟩
  let s : (TopCat.toSSet.obj (TopCat.of S.carrier)) _⦋3⦌ :=
    ofMap ((⟨γ, γ.continuous⟩ : C(unitInterval, S.carrier)).comp φ)
  have hφ0 : ∀ i : Fin 4, i = 0 ∨ i = 2 → φ (stdSimplex.vertex i) = 0 := by
    rintro i (rfl | rfl) <;> exact Subtype.ext (by simp [φ])
  have hφ1 : ∀ i : Fin 4, i = 1 ∨ i = 3 → φ (stdSimplex.vertex i) = 1 := by
    rintro i (rfl | rfl) <;> exact Subtype.ext (by simp [φ])
  have hs : ∀ i : Fin 4, toMap s (stdSimplex.vertex i) = γ (φ (stdSimplex.vertex i)) := fun i => by
    rw [toMap_ofMap]
    rfl
  have hv0 : ∀ i : Fin 4, i = 0 ∨ i = 2 → h (toMap s (stdSimplex.vertex i)) = 1 := fun i hi => by
    rw [hs, hφ0 i hi, γ.source, hh0]
  have hv1 : ∀ i : Fin 4, i = 1 ∨ i = 3 → h (toMap s (stdSimplex.vertex i)) = g := fun i hi => by
    rw [hs, hφ1 i hi, γ.target, hh1]
  have hval : chainPhase (((PathTransport.trivial S.carrier G).gauge h).cochain₃ α)
      (Finsupp.single s 1) = α g g⁻¹ g := by
    unfold chainPhase
    rw [Finsupp.linearCombination_single, one_smul, PathTransport.cochain₃_apply]
    simp only [PathTransport.edgeValue_gauge, hv0 0 (Or.inl rfl), hv0 2 (Or.inr rfl),
      hv1 1 (Or.inl rfl), hv1 3 (Or.inr rfl)]
    have e : ∀ i j : Fin 4, (PathTransport.trivial S.carrier G).edgeValue s i j = 1 :=
      fun _ _ => rfl
    simp only [e, inv_one, one_mul, mul_one, toMul_ofMul]
  have hy₁ := hy.add_boundary (Finsupp.single s 1) rfl
  have hstep : chainPhase ((PathTransport.trivial S.carrier G).prism₃ α h)
      (y + singularChainBoundary S.carrier 3 (Finsupp.single s 1)) =
      chainPhase ((PathTransport.trivial S.carrier G).prism₃ α h) y * α g g⁻¹ g := by
    rw [chainPhase_add_right, ← chainPhase_singularCoboundary, ← hval]
    congr 2
    have h1 := (PathTransport.trivial S.carrier G).cochain₃_gauge hα h
    rw [PathTransport.cochain₃_trivial hα, zero_add] at h1
    exact h1.symm
  have hcoe : ∀ z : Circle, z ≠ 1 → (z : ℂ) ≠ 1 := fun z hz e =>
    hz (Circle.ext (by rw [e, Circle.coe_one]))
  by_cases h1 : chainPhase ((PathTransport.trivial S.carrier G).prism₃ α h) y = 1
  · refine ⟨f, _, h, hy₁, hf1 _ hy₁, ?_⟩
    rw [hf h _ hy₁, hstep, h1, one_mul]
    exact hcoe _ hg
  · refine ⟨f, y, h, hy, hf1 y hy, ?_⟩
    rw [hf h y hy]
    exact hcoe _ h1

/-- The number `exp (i π) = -1` of the circle is not `1`. -/
theorem exp_pi_ne_one : Circle.exp Real.pi ≠ 1 := by
  rw [Ne, Circle.exp_eq_one]
  rintro ⟨n, hn⟩
  have h2 : (2 * n - 1 : ℝ) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  · exact Real.pi_ne_zero h3

/-- The function `(a, b, c) ↦ exp (i π a b c)` of three elements of the group `ℤ / 2`, each
taken as the number `0` or `1`, is a `3`-cocycle of that group with values in the circle: it is
`-1` at the triple of the generator and `1` at the seven other triples. -/
theorem isMulCocycle₃_exp_pi_mul_val :
    IsMulCocycle₃B fun a b c : Multiplicative (ZMod 2) =>
      Circle.exp (Real.pi * (((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val *
        (Multiplicative.toAdd c).val : ℕ) : ℝ)) := by
  have he : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  intro g₁ g₂ g₃ g₄
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g₁
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g₂
  obtain ⟨c, rfl⟩ := Multiplicative.ofAdd.surjective g₃
  obtain ⟨d, rfl⟩ := Multiplicative.ofAdd.surjective g₄
  simp only [← ofAdd_add, toAdd_ofAdd]
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hv : (1 : ZMod 2).val = 1 := rfl
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> rcases h2 c with rfl | rfl <;>
    rcases h2 d with rfl | rfl <;> simp [h11, he, hv]

/-- **The twist is there for a finite group**: for the group `ℤ / 2` and its cocycle
`exp (i π a b c)`, which is `-1` at the triple of the generator, a simply connected surface
with two points and a fundamental cycle, as the sphere, has a state, a fundamental cycle and a
gauge transformation such that the state is `1` at the trivial path transport and is not `1` at
its gauge transform: the states of the twisted theory with group `ℤ / 2` are not gauge
invariant functions. -/
theorem exists_apply_gauge_ne_one_zmod_two (S : ClosedOrientedManifold 2)
    [SimplyConnectedSpace S.carrier] [Nontrivial S.carrier] {y : singularChain S.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y) :
    ∃ (f : StateSpace₃ (fun a b c : Multiplicative (ZMod 2) => Circle.exp (Real.pi *
        (((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val *
          (Multiplicative.toAdd c).val : ℕ) : ℝ)))
        isMulCocycle₃_exp_pi_mul_val S)
      (y' : singularChain S.carrier 2) (h : S.carrier → Multiplicative (ZMod 2)),
      Manifold.IsFundamentalCycle S.orientation y' ∧
        f (PathTransport.trivial S.carrier (Multiplicative (ZMod 2))) y' = 1 ∧
        f ((PathTransport.trivial S.carrier (Multiplicative (ZMod 2))).gauge h) y' ≠ 1 := by
  refine exists_apply_gauge_ne_one_of_apply_inv_ne_one isMulCocycle₃_exp_pi_mul_val
    (g := Multiplicative.ofAdd 1) ?_ S hy
  have hv : (1 : ZMod 2).val = 1 := rfl
  have hn : (-1 : ZMod 2).val = 1 := rfl
  simp only [toAdd_inv, toAdd_ofAdd, hv, hn, mul_one, Nat.cast_one]
  exact exp_pi_ne_one

/-- The sphere `S²` has two points. -/
theorem nontrivial_sphere : Nontrivial (sphere 2).carrier := by
  have h : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ -EuclideanSpace.single (0 : Fin 3) 1 := by
    intro e
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v.ofLp) e) 0
    simp at h1
    linarith
  exact ⟨⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    (⟨-EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
    fun e => h (congrArg Subtype.val e)⟩⟩

/-- **The states of the sphere are twisted for a finite group**: for the group `ℤ / 2` and
its cocycle `exp (i π a b c)` the sphere `S²` has a state with the value `1` at the trivial
path transport and another value at a gauge transform of it, on some fundamental cycle. -/
theorem exists_apply_gauge_ne_one_zmod_two_sphere :
    ∃ (f : StateSpace₃ (fun a b c : Multiplicative (ZMod 2) => Circle.exp (Real.pi *
        (((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val *
          (Multiplicative.toAdd c).val : ℕ) : ℝ)))
        isMulCocycle₃_exp_pi_mul_val (sphere 2))
      (y' : singularChain (sphere 2).carrier 2)
      (h : (sphere 2).carrier → Multiplicative (ZMod 2)),
      Manifold.IsFundamentalCycle (sphere 2).orientation y' ∧
        f (PathTransport.trivial (sphere 2).carrier (Multiplicative (ZMod 2))) y' = 1 ∧
        f ((PathTransport.trivial (sphere 2).carrier (Multiplicative (ZMod 2))).gauge h) y'
          ≠ 1 :=
  have := simplyConnectedSpace_sphere
  have := nontrivial_sphere
  exists_apply_gauge_ne_one_zmod_two (sphere 2) isFundamentalCycle_sphere

end Twist

section Existence

variable {α : G → G → G → Circle}

/-- The prism cochain of the trivial gauge transformation has the value `1` on every cycle. -/
theorem chainPhase_prism₃_one (hα : IsMulCocycle₃B α) {X : Type} [TopologicalSpace X]
    (τ : PathTransport X G) {z : singularChain X 2} (hz : singularChainBoundary X 2 z = 0) :
    chainPhase (τ.prism₃ α fun _ => 1) z = 1 := by
  have h := chainPhase_prism₃_mul hα τ (fun _ => 1) (fun _ => 1) hz
  rw [τ.gauge_one] at h
  simp only [mul_one] at h
  exact mul_eq_left.1 h.symm

/-- If the gauge transformations that fix a path transport have the phase `1` on a cycle, then
the value of the prism cochain of a gauge transformation on the cycle depends only on the gauge
transform of the path transport. -/
theorem chainPhase_prism₃_eq_of_gauge_eq (hα : IsMulCocycle₃B α) {X : Type} [TopologicalSpace X]
    {τ : PathTransport X G} {z : singularChain X 2} (hz : singularChainBoundary X 2 z = 0)
    (hstab : ∀ k : X → G, τ.gauge k = τ → chainPhase (τ.prism₃ α k) z = 1) {k k' : X → G}
    (e : τ.gauge k = τ.gauge k') :
    chainPhase (τ.prism₃ α k) z = chainPhase (τ.prism₃ α k') z := by
  have h1 := chainPhase_prism₃_mul hα τ k (fun x => (k x)⁻¹) hz
  have h2 := chainPhase_prism₃_mul hα τ k' (fun x => (k x)⁻¹) hz
  simp only [mul_inv_cancel] at h1
  rw [chainPhase_prism₃_one hα τ hz] at h1
  have h3 : τ.gauge (fun x => k' x * (k x)⁻¹) = τ := by
    rw [← PathTransport.gauge_gauge, ← e, PathTransport.gauge_gauge]
    simp only [mul_inv_cancel]
    exact τ.gauge_one
  rw [hstab _ h3, ← e] at h2
  exact mul_right_cancel (h1.symm.trans h2)

open Classical in
/-- **The line of a bundle whose automorphisms act trivially is not zero.**  Let the gauge
transformations that fix the path transport `τ₀` have the phase `1` on a fundamental cycle
`y₀`.  Then, for every `3`-cocycle, there is a state with the value `1` at `τ₀` and `y₀`: at
the gauge transform of `τ₀` by `k` its value on `y₀` is the value of the prism cochain of `k`,
and it vanishes on the path transports that are not gauge transforms of `τ₀`.  With
`apply_eq_zero_of_chainPhase_ne_one`: the line of a bundle has dimension one if the
automorphisms of the bundle act trivially on it, and is zero otherwise.  The proof uses that
every singular `3`-cycle of a closed surface is a boundary. -/
theorem exists_apply_gauge_eq_chainPhase (hα : IsMulCocycle₃B α) {S : ClosedOrientedManifold 2}
    {τ₀ : PathTransport S.carrier G} {y₀ : singularChain S.carrier 2}
    (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀)
    (hstab : ∀ k : S.carrier → G, τ₀.gauge k = τ₀ → chainPhase (τ₀.prism₃ α k) y₀ = 1) :
    ∃ f : StateSpace₃ α hα S, f τ₀ y₀ = 1 ∧
      (∀ k : S.carrier → G, f (τ₀.gauge k) y₀ = chainPhase (τ₀.prism₃ α k) y₀) ∧
      ∀ τ, (¬ ∃ k : S.carrier → G, τ = τ₀.gauge k) → ∀ y, f τ y = 0 := by
  have hz₀ := hy₀.boundary_eq_zero
  have h₃ : ∀ c : singularChain S.carrier 3, singularChainBoundary S.carrier 3 c = 0 →
      ∃ b : singularChain S.carrier 4, c = singularChainBoundary S.carrier 4 b := fun _ hc =>
    let ⟨b, hb⟩ := S.exists_boundary_eq hc
    ⟨b, hb.symm⟩
  -- the cochain of a path transport has the same value on `3`-chains with the same boundary
  have hph : ∀ (τ : PathTransport S.carrier G) (c c' : singularChain S.carrier 3),
      singularChainBoundary S.carrier 3 c = singularChainBoundary S.carrier 3 c' →
      chainPhase (τ.cochain₃ α) c = chainPhase (τ.cochain₃ α) c' := by
    intro τ c c' hcc
    obtain ⟨b, hb⟩ := h₃ (c - c') (by rw [map_sub, hcc, sub_self])
    have h1 := chainPhase_sub_right (τ.cochain₃ α) c c'
    rw [hb, chainPhase_cochain₃_boundary hα τ b] at h1
    exact div_eq_one.1 h1.symm
  -- a `3`-chain between `y₀` and every fundamental cycle
  have hA : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      ∃ a : singularChain S.carrier 3, singularChainBoundary S.carrier 3 a = y - y₀ :=
    fun y hy => S.exists_boundary_eq_sub hy₀ hy
  let A : singularChain S.carrier 2 → singularChain S.carrier 3 := fun y =>
    if hy : Manifold.IsFundamentalCycle S.orientation y then (hA y hy).choose else 0
  have hAs : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      singularChainBoundary S.carrier 3 (A y) = y - y₀ := fun y hy => by
    simp only [A, dif_pos hy]
    exact (hA y hy).choose_spec
  -- a gauge function for every gauge transform of `τ₀`
  let K : PathTransport S.carrier G → S.carrier → G := fun τ =>
    if h : ∃ k, τ = τ₀.gauge k then h.choose else fun _ => 1
  have hK : ∀ τ, (∃ k, τ = τ₀.gauge k) → τ = τ₀.gauge (K τ) := fun τ h => by
    simp only [K, dif_pos h]
    exact h.choose_spec
  have key : ∀ τ k, τ = τ₀.gauge k →
      chainPhase (τ₀.prism₃ α (K τ)) y₀ = chainPhase (τ₀.prism₃ α k) y₀ := fun τ k hτ =>
    chainPhase_prism₃_eq_of_gauge_eq hα hz₀ hstab ((hK τ ⟨k, hτ⟩).symm.trans hτ)
  have hf : ∃ f : StateSpace₃ α hα S,
      (∀ k : S.carrier → G, f (τ₀.gauge k) y₀ = chainPhase (τ₀.prism₃ α k) y₀) ∧
      ∀ τ, (¬ ∃ k : S.carrier → G, τ = τ₀.gauge k) → ∀ y, f τ y = 0 := by
    refine ⟨⟨fun τ y =>
        if (∃ k, τ = τ₀.gauge k) ∧ Manifold.IsFundamentalCycle S.orientation y then
          (chainPhase (τ₀.prism₃ α (K τ)) y₀ : ℂ) * (chainPhase (τ.cochain₃ α) (A y) : ℂ)
        else 0,
      fun τ y hy => if_neg fun h => hy h.2, fun τ h y hy => ?_, fun τ y a hy => ?_⟩,
      fun k => ?_, fun τ hτ y => if_neg fun h => hτ h.1⟩
    · by_cases hτ : ∃ k, τ = τ₀.gauge k
      · obtain ⟨k, rfl⟩ := hτ
        have hk' : (τ₀.gauge k).gauge h = τ₀.gauge fun x => k x * h x :=
          PathTransport.gauge_gauge _ _ _
        have hsplit : chainPhase ((τ₀.gauge k).prism₃ α h) y =
            chainPhase ((τ₀.gauge k).prism₃ α h) y₀ *
              chainPhase ((τ₀.gauge k).prism₃ α h) (y - y₀) := by
          rw [← chainPhase_add_right, add_sub_cancel]
        simp only [if_pos (⟨⟨_, hk'⟩, hy⟩ : (∃ k', (τ₀.gauge k).gauge h = τ₀.gauge k') ∧ _),
          if_pos (⟨⟨k, rfl⟩, hy⟩ : (∃ k', τ₀.gauge k = τ₀.gauge k') ∧ _)]
        rw [key _ _ hk', key _ k rfl, chainPhase_prism₃_mul hα τ₀ k h hz₀,
          (τ₀.gauge k).cochain₃_gauge hα h, chainPhase_add_left, chainPhase_singularCoboundary,
          hAs y hy, hsplit]
        simp only [Circle.coe_mul]
        ring
      · have hτ' : ¬ ∃ k, τ.gauge h = τ₀.gauge k := by
          rintro ⟨k, hk⟩
          refine hτ ⟨fun x => k x * (h x)⁻¹, ?_⟩
          rw [← PathTransport.gauge_gauge, ← hk, PathTransport.gauge_gauge]
          simp only [mul_inv_cancel]
          exact τ.gauge_one.symm
        simp only [if_neg fun h' : (∃ k, τ.gauge h = τ₀.gauge k) ∧ _ => hτ' h'.1,
          if_neg fun h' : (∃ k, τ = τ₀.gauge k) ∧ _ => hτ h'.1, mul_zero]
    · have hy' := hy.add_boundary a rfl
      by_cases hτ : ∃ k, τ = τ₀.gauge k
      · have h1 : chainPhase (τ.cochain₃ α) (A (y + singularChainBoundary S.carrier 3 a)) =
            chainPhase (τ.cochain₃ α) (a + A y) := hph τ _ _ (by
          rw [hAs _ hy', map_add, hAs y hy]
          abel)
        simp only [if_pos (⟨hτ, hy'⟩ : (∃ k, τ = τ₀.gauge k) ∧ _),
          if_pos (⟨hτ, hy⟩ : (∃ k, τ = τ₀.gauge k) ∧ _)]
        rw [h1, chainPhase_add_right, Circle.coe_mul]
        ring
      · simp only [if_neg fun h' : (∃ k, τ = τ₀.gauge k) ∧ _ => hτ h'.1, mul_zero]
    · change (if _ then _ else _) = _
      rw [if_pos ⟨⟨k, rfl⟩, hy₀⟩, key _ k rfl,
        hph _ (A y₀) 0 (by rw [hAs y₀ hy₀, sub_self, map_zero]), chainPhase_zero_right,
        Circle.coe_one, mul_one]
  obtain ⟨f, hf1, hf0⟩ := hf
  refine ⟨f, ?_, hf1, hf0⟩
  have h1 := hf1 fun _ => 1
  rwa [τ₀.gauge_one, chainPhase_prism₃_one hα τ₀ hz₀, Circle.coe_one] at h1

end Existence

section EverySurface

open scoped TensorProduct ContDiff

variable {α : G → G → G → Circle} {hα : IsMulCocycle₃B α}

/-- **A state is fixed by its values on one fundamental cycle**: two states that agree there
on every path transport are equal. -/
theorem eq_of_forall_apply_eq {S : ClosedOrientedManifold 2} {y₀ : singularChain S.carrier 2}
    (hy₀ : Manifold.IsFundamentalCycle S.orientation y₀) {f g : StateSpace₃ α hα S}
    (h : ∀ τ : PathTransport S.carrier G, f τ y₀ = g τ y₀) : f = g := by
  refine ext_of_isFundamentalCycle fun τ y hy => ?_
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy₀ hy
  have hya : y = y₀ + singularChainBoundary S.carrier 3 a := by
    rw [ha]
    abel
  rw [hya, apply_add_boundary f τ a hy₀, apply_add_boundary g τ a hy₀, h τ]

/-- **The state space of a disjoint union is the tensor product of the state spaces, with the
product of the hermitian forms**, for a finite group: there is a linear isomorphism which sends
`f₁ ⊗ f₂` to the state whose value at a path transport `τ` and the sum of a chain `y₁` of `S₁`
and a chain `y₂` of `S₂` is the product of the values of `f₁` and `f₂` at the restrictions of
`τ` and at `y₁`, `y₂`, and the hermitian form of the disjoint union on two such products is the
product of the hermitian forms of the two surfaces. -/
theorem exists_tensor_linearEquiv_isInner [Finite G] (S₁ S₂ : ClosedOrientedManifold 2) :
    ∃ e : StateSpace₃ α hα S₁ ⊗[ℂ] StateSpace₃ α hα S₂ ≃ₗ[ℂ] StateSpace₃ α hα (S₁.sum S₂),
      (∀ (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂)
        (τ : PathTransport (S₁.sum S₂).carrier G) (y₁ : singularChain S₁.carrier 2)
        (y₂ : singularChain S₂.carrier 2),
        e (f₁ ⊗ₜ[ℂ] f₂) τ
            (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
              singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))
                y₂) =
          f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
            f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂) ∧
      ∀ (B₁ : StateSpace₃ α hα S₁ → StateSpace₃ α hα S₁ → ℂ)
        (B₂ : StateSpace₃ α hα S₂ → StateSpace₃ α hα S₂ → ℂ)
        (B : StateSpace₃ α hα (S₁.sum S₂) → StateSpace₃ α hα (S₁.sum S₂) → ℂ),
        IsInner B₁ → IsInner B₂ → IsInner B →
          ∀ (u₁ v₁ : StateSpace₃ α hα S₁) (u₂ v₂ : StateSpace₃ α hα S₂),
            B (e (u₁ ⊗ₜ[ℂ] u₂)) (e (v₁ ⊗ₜ[ℂ] v₂)) = B₁ u₁ v₁ * B₂ u₂ v₂ :=
  ⟨tensorEquiv α hα S₁ S₂, tensorEquiv_tmul_apply,
    fun _ _ _ h₁ h₂ h => h₁.tensorEquiv_tmul h₂ h⟩

/-- **The dimension of the state space is multiplicative under disjoint union**, for a finite
group. -/
theorem finrank_sum [Finite G] (S₁ S₂ : ClosedOrientedManifold 2) :
    Module.finrank ℂ (StateSpace₃ α hα (S₁.sum S₂)) =
      Module.finrank ℂ (StateSpace₃ α hα S₁) * Module.finrank ℂ (StateSpace₃ α hα S₂) := by
  rw [← (tensorEquiv α hα S₁ S₂).finrank_eq, Module.finrank_tensorProduct]

/-- **The state spaces and their hermitian forms are natural under orientation-preserving
diffeomorphisms**: such a diffeomorphism `f` from `S` to `S'` gives a linear isomorphism of the
state spaces, which sends a state `φ` to the state whose value at a path transport `τ'` and a
chain `y'` of `S'` is the value of `φ` at the pull-back of `τ'` along `f` and the image of `y'`
under the inverse of `f`; it carries the hermitian form of `S` to the hermitian form of `S'`. -/
theorem exists_linearEquiv_of_diffeomorph_isInner {S S' : ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    ∃ e : StateSpace₃ α hα S ≃ₗ[ℂ] StateSpace₃ α hα S',
      (∀ (φ : StateSpace₃ α hα S) (τ' : PathTransport S'.carrier G)
        (y' : singularChain S'.carrier 2),
        e φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
          (singularChainPush 2 ⟨f.symm, f.symm.continuous⟩ y')) ∧
      ∀ (B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ)
        (B' : StateSpace₃ α hα S' → StateSpace₃ α hα S' → ℂ),
        IsInner B → IsInner B' → ∀ φ ψ : StateSpace₃ α hα S, B' (e φ) (e ψ) = B φ ψ := by
  obtain ⟨e, he⟩ := exists_map (α := α) (hα := hα) f hf
  refine ⟨e, he, fun B B' hB hB' φ ψ => ?_⟩
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  have hback : singularChainPush 2 ⟨f.symm, f.symm.continuous⟩
      (singularChainPush 2 ⟨f, f.continuous⟩ y) = y := by
    rw [← singularChainPush_comp, diffeomorph_symm_comp, singularChainPush_id]
  have hfun : (fun τ' : PathTransport S'.carrier G =>
        conj (e φ τ' (singularChainPush 2 ⟨f, f.continuous⟩ y)) *
          e ψ τ' (singularChainPush 2 ⟨f, f.continuous⟩ y)) =
      fun τ' => conj (φ (τ'.comap ⟨f, f.continuous⟩) y) * ψ (τ'.comap ⟨f, f.continuous⟩) y :=
    funext fun τ' => by rw [he, he, hback]
  rw [hB' _ (hy.push_diffeomorph f hf), hB y hy, hfun]
  exact bundleIntegral_comap_homeomorph (G := G) f.symm.toHomeomorph (∅ : Set S.carrier)
    Set.univ (fun τ => conj (φ τ y) * ψ τ y) fun ρ k _ _ _ => conj_apply_gauge_mul φ ψ ρ k y

end EverySurface

section TorusVolume

/-- **The volume of the flat bundles on the torus for the symmetric group on three letters is
`3`.**  In the untwisted theory of the group of the permutations of three letters, a state of
the torus `ℝ² / ℤ²` which is `1` on every bundle has the norm square `18 / 6 = 3`: the
fundamental group has eighteen homomorphisms to the group, the pairs of commuting permutations,
in eight classes under conjugation, and a class counts with the inverse of the order of the
centraliser of its image, `1 / 6`, `1 / 2` or `1 / 3`.  With every class counted `1 / 6` the
value would be `8 / 6`. -/
theorem IsInner.apply_self_flatTorus_perm_three
    {B : StateSpace₃ (fun _ _ _ : Equiv.Perm (Fin 3) => (1 : Circle)) isMulCocycle₃_one flatTorus →
      StateSpace₃ (fun _ _ _ : Equiv.Perm (Fin 3) => (1 : Circle)) isMulCocycle₃_one flatTorus → ℂ}
    (hB : IsInner B)
    {f : StateSpace₃ (fun _ _ _ : Equiv.Perm (Fin 3) => (1 : Circle)) isMulCocycle₃_one flatTorus}
    (hf : ∀ τ, f τ Manifold.FlatTorus.fundamentalCycle = 1) : B f f = 3 := by
  have hp : PathConnectedSpace flatTorus.carrier := Manifold.FlatTorus.pathConnectedSpace 2
  let x : flatTorus.carrier := (0 : Manifold.FlatTorus 2)
  have hcard : Nat.card (FundamentalGroup flatTorus.carrier x →* Equiv.Perm (Fin 3)) = 18 :=
    (Manifold.FlatTorus.card_monoidHom_fundamentalGroup_two (Equiv.Perm (Fin 3)) 0).trans
      Manifold.FlatTorus.card_commutingPairs_perm_three
  have hfin : Finite (FundamentalGroup flatTorus.carrier x →* Equiv.Perm (Fin 3)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hB.apply_self_of_one_eq_card_div x
    (Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle :
      Manifold.IsFundamentalCycle flatTorus.orientation Manifold.FlatTorus.fundamentalCycle) hf,
    hcard, h6]
  norm_num

end TorusVolume

section Holonomy

variable {S : ClosedOrientedManifold 2}

/-- The holonomy of a gauge transform, as a homomorphism: the holonomy followed by the inner
automorphism of the inverse of the value of the gauge transformation at the base point. -/
theorem holonomyHom_gauge_eq_conj_comp (τ : PathTransport S.carrier G) (k : S.carrier → G)
    (x : S.carrier) :
    (τ.gauge k).holonomyHom x = (MulAut.conj (k x)⁻¹).toMonoidHom.comp (τ.holonomyHom x) := by
  refine MonoidHom.ext fun c => ?_
  rw [PathTransport.holonomyHom_gauge]
  change _ = (k x)⁻¹ * τ.holonomyHom x c * ((k x)⁻¹)⁻¹
  rw [inv_inv]

/-- **In the untwisted theory a state is a function of the conjugacy class of the holonomy**:
on a connected surface it takes the same value on two path transports whose holonomies at a
point are conjugate, on any two fundamental cycles. -/
theorem apply_eq_apply_of_holonomyHom_eq_conj_of_one [PathConnectedSpace S.carrier]
    (f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S) (x : S.carrier)
    {τ τ' : PathTransport S.carrier G} {g : G}
    (h : τ'.holonomyHom x = (MulAut.conj g).toMonoidHom.comp (τ.holonomyHom x))
    {y y' : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y') : f τ' y' = f τ y := by
  have h1 : τ'.holonomyHom x = (τ.gauge fun _ => g⁻¹).holonomyHom x := by
    rw [holonomyHom_gauge_eq_conj_comp, inv_inv, h]
  obtain ⟨k, hk⟩ := exists_eq_gauge_of_holonomyHom_eq (τ.gauge fun _ => g⁻¹) τ' x h1
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hy'
  have hya : y' = y + singularChainBoundary S.carrier 3 a := by
    rw [ha]
    abel
  rw [hya, apply_add_boundary_of_one f τ' a hy, hk, apply_gauge_of_one, apply_gauge_of_one]

/-- **The states of the untwisted theory on a connected surface are the conjugation invariant
functions of the homomorphisms of the fundamental group.**  For a base point `x` and a function
`F` of the homomorphisms from `π₁(S, x)` to `G` which is invariant under conjugation by the
elements of `G`, there is exactly one state whose value at a path transport, on every
fundamental cycle, is the value of `F` at its holonomy. -/
theorem existsUnique_apply_eq_holonomyHom_of_one [PathConnectedSpace S.carrier] (x : S.carrier)
    (F : (FundamentalGroup S.carrier x →* G) → ℂ)
    (hF : ∀ (g : G) (γ : FundamentalGroup S.carrier x →* G),
      F ((MulAut.conj g).toMonoidHom.comp γ) = F γ) :
    ∃! f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S,
      ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = F (τ.holonomyHom x) := by
  obtain ⟨f, hf⟩ := exists_apply_eq_of_one (S := S) (fun τ => F (τ.holonomyHom x))
    fun τ k => by rw [holonomyHom_gauge_eq_conj_comp, hF]
  exact ⟨f, hf, fun f' hf' => ext_of_isFundamentalCycle fun τ y hy => by rw [hf' τ y hy, hf τ y hy]⟩

/-- **The state space of the untwisted theory on a connected surface is the space of the
functions of the conjugacy classes of homomorphisms of the fundamental group.**  If a set `R`
of homomorphisms from `π₁(S, x)` to `G` contains exactly one conjugate of every homomorphism,
the values of the states at path transports with holonomies in `R` identify the state space
with the functions on `R`. -/
theorem exists_linearEquiv_fun_of_one [PathConnectedSpace S.carrier] (x : S.carrier)
    (R : Set (FundamentalGroup S.carrier x →* G))
    (hR : ∀ γ : FundamentalGroup S.carrier x →* G,
      ∃! r, r ∈ R ∧ ∃ g : G, r = (MulAut.conj g).toMonoidHom.comp γ) :
    ∃ e : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S ≃ₗ[ℂ] (R → ℂ),
      ∀ (f : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S) (r : R)
        (τ : PathTransport S.carrier G) (y : singularChain S.carrier 2),
        Manifold.IsFundamentalCycle S.orientation y → τ.holonomyHom x = r → e f r = f τ y := by
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  choose T hT using fun γ : FundamentalGroup S.carrier x →* G =>
    PathTransport.exists_holonomyHom_eq (G := G) x γ
  let L : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S →ₗ[ℂ] (R → ℂ) :=
    { toFun := fun f r => f (T r.1) y₀
      map_add' := fun f f' => funext fun r => add_apply f f' _ _
      map_smul' := fun c f => funext fun r => smul_apply c f _ _ }
  have hconj : ∀ (g g' : G) (γ : FundamentalGroup S.carrier x →* G),
      (MulAut.conj g').toMonoidHom.comp ((MulAut.conj g).toMonoidHom.comp γ) =
        (MulAut.conj (g' * g)).toMonoidHom.comp γ := fun g g' γ =>
    MonoidHom.ext fun c => by
      change g' * (g * γ c * g⁻¹) * g'⁻¹ = g' * g * γ c * (g' * g)⁻¹
      group
  have hone : ∀ γ : FundamentalGroup S.carrier x →* G,
      γ = (MulAut.conj (1 : G)).toMonoidHom.comp γ := fun γ =>
    MonoidHom.ext fun c => by
      change γ c = 1 * γ c * 1⁻¹
      rw [one_mul, inv_one, mul_one]
  have hinj : Function.Injective L := by
    intro f f' h
    refine eq_of_forall_apply_eq hy₀ fun τ => ?_
    obtain ⟨r, ⟨hr, g, hg⟩, -⟩ := hR (τ.holonomyHom x)
    have e1 := apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (τ := τ) (τ' := T r) (g := g)
      (by rw [hT, hg]) hy₀ hy₀
    have e2 := apply_eq_apply_of_holonomyHom_eq_conj_of_one f' x (τ := τ) (τ' := T r) (g := g)
      (by rw [hT, hg]) hy₀ hy₀
    rw [← e1, ← e2]
    exact congrFun h ⟨r, hr⟩
  have hsurj : Function.Surjective L := by
    intro u
    have hrep : ∀ (g : G) (γ : FundamentalGroup S.carrier x →* G),
        (hR ((MulAut.conj g).toMonoidHom.comp γ)).choose = (hR γ).choose := fun g γ => by
      obtain ⟨hmem, g', hg'⟩ := (hR ((MulAut.conj g).toMonoidHom.comp γ)).choose_spec.1
      exact (hR γ).choose_spec.2 _ ⟨hmem, g' * g, hg'.trans (hconj g g' γ)⟩
    obtain ⟨f, hf, -⟩ := existsUnique_apply_eq_holonomyHom_of_one (S := S) x
      (fun γ => u ⟨(hR γ).choose, (hR γ).choose_spec.1.1⟩)
      fun g γ => congrArg u (Subtype.ext (hrep g γ))
    refine ⟨f, funext fun r => ?_⟩
    change f (T r.1) y₀ = u r
    rw [hf _ _ hy₀, hT]
    exact congrArg u (Subtype.ext ((hR r.1).choose_spec.2 r.1 ⟨r.2, 1, hone r.1⟩).symm)
  refine ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun f r τ y hy hτ => ?_⟩
  change f (T r.1) y₀ = f τ y
  refine (apply_eq_apply_of_holonomyHom_eq_conj_of_one f x (τ := T r.1) (τ' := τ) (g := 1) ?_
    hy₀ hy).symm
  rw [hτ, hT]
  exact hone r.1

/-- **The number of states of the untwisted theory on a connected surface** is the number of
the conjugacy classes of homomorphisms of the fundamental group, the number of the classes of
flat bundles: the dimension of the state space is the number of elements of a finite set of
homomorphisms from `π₁(S, x)` to `G` which contains exactly one conjugate of every
homomorphism. -/
theorem finrank_of_one_eq_card [PathConnectedSpace S.carrier] (x : S.carrier)
    (R : Set (FundamentalGroup S.carrier x →* G)) [Finite R]
    (hR : ∀ γ : FundamentalGroup S.carrier x →* G,
      ∃! r, r ∈ R ∧ ∃ g : G, r = (MulAut.conj g).toMonoidHom.comp γ) :
    Module.finrank ℂ (StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one S) =
      Nat.card R := by
  obtain ⟨e, -⟩ := exists_linearEquiv_fun_of_one (S := S) x R hR
  have := Fintype.ofFinite R
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Holonomy

section TorusStates

open Manifold.FlatTorus

/-- **The torus has `|A|²` states** in the untwisted theory of a finite commutative group `A`:
the state space of the torus `ℝ² / ℤ²` has a basis indexed by the homomorphisms from `ℤ²` to
`A`, the flat bundles. -/
theorem finrank_flatTorus_of_one_of_commGroup (A : Type*) [CommGroup A] [Finite A] :
    Module.finrank ℂ (StateSpace₃ (fun _ _ _ : A => (1 : Circle)) isMulCocycle₃_one flatTorus) =
      Nat.card A ^ 2 := by
  have : PathConnectedSpace flatTorus.carrier := pathConnectedSpace_flatTorus
  have hcard : Nat.card (FundamentalGroup flatTorus.carrier (0 : Manifold.FlatTorus 2) →* A) =
      Nat.card A ^ 2 := card_monoidHom_fundamentalGroup A 0
  have hfin : Finite (FundamentalGroup flatTorus.carrier (0 : Manifold.FlatTorus 2) →* A) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 Nat.card_pos.ne')
  have hfin' : Finite (Set.univ :
      Set (FundamentalGroup flatTorus.carrier (0 : Manifold.FlatTorus 2) →* A)) :=
    Finite.of_equiv _ (Equiv.Set.univ _).symm
  rw [finrank_of_one_eq_card (S := flatTorus) (0 : Manifold.FlatTorus 2) Set.univ fun γ =>
    ⟨γ, ⟨Set.mem_univ _, 1, MonoidHom.ext fun c => by
      change γ c = 1 * γ c * 1⁻¹
      rw [one_mul, inv_one, mul_one]⟩, fun r hr => by
      obtain ⟨-, g, rfl⟩ := hr
      refine MonoidHom.ext fun c => ?_
      change g * γ c * g⁻¹ = γ c
      rw [mul_comm, inv_mul_cancel_left]⟩, Nat.card_congr (Equiv.Set.univ _), hcard]

/-- **The torus has eight states for the symmetric group on three letters.**  In the untwisted
theory of the group of the permutations of three letters the state space of the torus
`ℝ² / ℤ²` has dimension `8`: the `18` pairs of commuting permutations, the homomorphisms of the
fundamental group, fall into eight classes under conjugation, the classes of flat bundles.  (It
is neither the space of the functions of all `18` homomorphisms nor a line.) -/
theorem finrank_flatTorus_of_one_perm_three :
    Module.finrank ℂ (StateSpace₃ (fun _ _ _ : Equiv.Perm (Fin 3) => (1 : Circle))
      isMulCocycle₃_one flatTorus) = 8 := by
  have : PathConnectedSpace flatTorus.carrier := pathConnectedSpace_flatTorus
  let e : (FundamentalGroup flatTorus.carrier (0 : Manifold.FlatTorus 2) →* Equiv.Perm (Fin 3)) ≃
      {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} :=
    (windingEquiv 2).monoidHomCongrLeftEquiv.trans (commutingPairEquiv (Equiv.Perm (Fin 3)))
  have he : ∀ (g : Equiv.Perm (Fin 3))
      (γ : FundamentalGroup flatTorus.carrier (0 : Manifold.FlatTorus 2) →* Equiv.Perm (Fin 3)),
      (e ((MulAut.conj g).toMonoidHom.comp γ) : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) =
        (g * (e γ).1.1 * g⁻¹, g * (e γ).1.2 * g⁻¹) := fun _ _ => rfl
  let R : Set (FundamentalGroup flatTorus.carrier (0 : Manifold.FlatTorus 2) →*
      Equiv.Perm (Fin 3)) :=
    {γ | (e γ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ∈ Equiv.Perm.commutingPairsFinThree}
  have hcard : Nat.card R = 8 :=
    (Nat.card_congr (e.subtypeEquiv fun γ => Iff.rfl)).trans
      Equiv.Perm.card_commutingPairsFinThree
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  rw [finrank_of_one_eq_card (S := flatTorus) (0 : Manifold.FlatTorus 2) R fun γ => ?_, hcard]
  obtain ⟨q, hq, g, hg⟩ := Equiv.Perm.exists_conj_mem_commutingPairsFinThree (e γ) (e γ).2
  have hr : (e ((MulAut.conj g).toMonoidHom.comp γ) :
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = q := (he g γ).trans hg.symm
  refine ⟨(MulAut.conj g).toMonoidHom.comp γ, ⟨?_, g, rfl⟩, ?_⟩
  · change (e ((MulAut.conj g).toMonoidHom.comp γ) :
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ∈ Equiv.Perm.commutingPairsFinThree
    rw [hr]
    exact hq
  · rintro r' ⟨hr', g', rfl⟩
    refine e.injective (Subtype.ext (Eq.trans ?_ hr.symm))
    refine Equiv.Perm.eq_of_conj_commutingPairsFinThree q hq _ hr' ⟨g' * g⁻¹, ?_⟩
    refine (he g' γ).trans ?_
    subst hg
    exact Prod.ext
      (show g' * (e γ).1.1 * g'⁻¹ = g' * g⁻¹ * (g * (e γ).1.1 * g⁻¹) * (g' * g⁻¹)⁻¹ by group)
      (show g' * (e γ).1.2 * g'⁻¹ = g' * g⁻¹ * (g * (e γ).1.2 * g⁻¹) * (g' * g⁻¹)⁻¹ by group)

end TorusStates

end StateSpace₃

end FiniteGauge
