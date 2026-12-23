/-
Tests for the amplitudes of bordisms and the invariant of closed manifolds in the gauge theory
with finite gauge group twisted by a group cocycle.
-/
import Canon.FiniteGauge.Amplitude
import Canon.FiniteGauge.StateSpace.Sanity
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.CircleInvariant
import Canon.Lemmas.FiniteGauge.CylinderDegree
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.FiniteGauge.SurfaceAmplitude
import Canon.Lemmas.Bordism.BoundaryConvention
import Canon.Lemmas.Bordism.SignedCountInvariant
import Canon.Lemmas.Manifold.FundamentalCycleRigid

/-!
# Tests for `FiniteGauge.IsAmplitude` and `FiniteGauge.IsDijkgraafWittenInvariant`

The amplitude of a bordism and the invariant of a closed manifold are defined in every
dimension.  Most sections hold in every dimension; the others are for bordisms between surfaces
and closed manifolds of dimension three, Dijkgraaf–Witten theory, where the facts of
`Canon.Lemmas.FiniteGauge.SurfaceAmplitude` for a cocycle written as a function of three
arguments are carried along `FiniteGauge.isAmplitude_iff_mapEquivThree` and
`FiniteGauge.isDijkgraafWittenInvariant_iff_three`.

* The action of a homomorphism of the fundamental group: trivial cocycle, inverse cocycle,
  negative chain, and, for a cocycle of any degree, independence of the path transport.
* The invariant in every dimension: connected manifolds, the manifold without points, a wrong
  dimension, the opposite orientation, the inverse cocycle, and the untwisted invariant
  `|Hom(π₁, G)| / |G|`, the partition function; the path transports with given holonomies do
  not matter; simply connected manifolds and the spheres of dimension at least two, for every
  cocycle; the class of the cocycle.
* The amplitude in every dimension: it is unique; the bordism without points has the identity;
  an empty incoming end gives the boundary value of the path integral, in the untwisted theory
  the number of the extensions of the holonomy.
* Only closed manifolds have an invariant: a manifold with an invariant is compact, and its
  boundary is empty; the interval has none.
* Closed manifolds in every dimension: the invariant is the integral of the action over the flat
  bundles, it exists and is unique, it is the same for equivalent manifolds and multiplicative
  on disjoint unions, and the amplitude is the multiplication by the invariant; every bordism
  has exactly one amplitude, written with any transversal of the classes of flat bundles.
* Cylinders in every dimension: the amplitude is the identity.  Dimension `0 + 1`, where a
  cocycle is a homomorphism `α` to the circle group: the interval has the identity of the state
  space of the point, and the circle has the invariant `|G|⁻¹ ∑ α g`, the dimension of that
  state space, `1` in the untwisted theory of every finite group.
* Dimension three: the sphere `S³`, coboundaries of functions of two arguments, the torus
  `ℝ³ / ℤ³` (untwisted, and twisted with the value `22`), the twisted partition function of a
  triangulation.  The untwisted invariant of the torus `ℝ² / ℤ²` is the number of the conjugacy
  classes.
* Bordisms between surfaces: cylinders, gluing, equivalent bordisms, diffeomorphisms, the
  opposite orientation, disjoint unions, bent cylinders.
-/

namespace FiniteGauge

open AlgebraicTopology BordismB CategoryTheory Simplicial groupCohomology
open scoped ComplexConjugate ContDiff Manifold TensorProduct

variable {G : Type*} [Group G]

section Action

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The action for the trivial cocycle is `1`, in every degree. -/
theorem holonomyAction_one (x : X) (γ : FundamentalGroup X x →* G) (w : singularChain X n) :
    holonomyAction (1 : (Fin n → G) → Circle) x γ w = 1 := by
  rw [holonomyAction, PathTransport.cochain_one, chainPhase_zero_left]

/-- The action on the negative of a chain is the inverse of the action. -/
theorem holonomyAction_neg (α : (Fin n → G) → Circle) (x : X) (γ : FundamentalGroup X x →* G)
    (w : singularChain X n) : holonomyAction α x γ (-w) = (holonomyAction α x γ w)⁻¹ :=
  chainPhase_neg_right _ _

/-- The action for the inverse cocycle is the inverse of the action. -/
theorem holonomyAction_inv (α : (Fin n → G) → Circle) (x : X) (γ : FundamentalGroup X x →* G)
    (w : singularChain X n) : holonomyAction α⁻¹ x γ w = (holonomyAction α x γ w)⁻¹ := by
  have e : ∀ τ : PathTransport X G, τ.cochain α⁻¹ = -τ.cochain α := fun _ => rfl
  rw [holonomyAction, e, chainPhase_neg_left, holonomyAction]

end Action

section Invariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : ℕ} {α : (Fin n → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {o : Manifold.Orientation I M}

/-- **The invariant of a connected manifold** is the number `|G|⁻¹ ∑ ⟨γ^*α, [M]⟩` of the
sources: for a connected manifold the product over the connected components has one factor,
for a base point `x` and a fundamental cycle `w` without boundary. -/
theorem isDijkgraafWittenInvariant_iff_of_connectedSpace [ConnectedSpace M] (z : ℂ) :
    IsDijkgraafWittenInvariant α hα o z ↔ ∃ (x : M) (w : singularChain M n),
      singularChainBoundary M n w = 0 ∧ Manifold.IsFundamentalCycle o w ∧
        z = (Nat.card G : ℂ)⁻¹ *
          ∑ᶠ γ : FundamentalGroup M x →* G, (holonomyAction α x γ w : ℂ) := by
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

/-- **The invariant of the manifold without points is `1`**: the empty product. -/
theorem isDijkgraafWittenInvariant_iff_of_isEmpty [IsEmpty M] (h : Module.finrank ℝ E = n)
    (z : ℂ) : IsDijkgraafWittenInvariant α hα o z ↔ z = 1 := by
  have : IsEmpty (ConnectedComponents M) :=
    ⟨fun c => isEmptyElim (Quotient.out c)⟩
  constructor
  · rintro ⟨x, w, -, -, -, -, rfl⟩
    exact finprod_of_isEmpty _
  · rintro rfl
    refine ⟨fun c => isEmptyElim c, fun c => isEmptyElim c, fun c => isEmptyElim c,
      fun c => isEmptyElim c, fun c => isEmptyElim c, ?_, (finprod_of_isEmpty _).symm⟩
    rw [finsum_of_isEmpty]
    exact ⟨h, by rw [map_zero]; exact Submodule.zero_mem _, fun x => isEmptyElim x⟩

/-- A manifold whose dimension is not the degree of the cocycle has no invariant. -/
theorem not_isDijkgraafWittenInvariant_of_finrank_ne (h : Module.finrank ℝ E ≠ n) (z : ℂ) :
    ¬ IsDijkgraafWittenInvariant α hα o z := by
  rintro ⟨x, w, -, -, -, hw, -⟩
  exact h hw.1

/-- **Reversing the orientation conjugates the invariant.** -/
theorem IsDijkgraafWittenInvariant.neg {z : ℂ} (h : IsDijkgraafWittenInvariant α hα o z) :
    IsDijkgraafWittenInvariant α hα (-o) (conj z) := by
  obtain ⟨x, w, hx, hS, hb, hw, rfl⟩ := h
  refine ⟨x, fun c => -w c, hx, fun c => Submodule.neg_mem _ (hS c),
    fun c => by rw [map_neg, hb, neg_zero], ?_, ?_⟩
  · rw [finsum_neg_distrib]
    exact hw.neg
  · refine Eq.trans (MonoidHom.map_finprod_of_injective (starRingEnd ℂ).toMonoidHom
      (starRingEnd ℂ).injective _) (finprod_congr fun c => ?_)
    change conj _ = _
    rw [map_mul, map_inv₀, Complex.conj_natCast]
    congr 1
    refine Eq.trans (AddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).toAddMonoidHom
      (starRingEnd ℂ).injective _) (finsum_congr fun γ => ?_)
    rw [holonomyAction_neg, Circle.coe_inv_eq_conj]
    rfl

/-- **The invariant for the inverse cocycle is the conjugate.** -/
theorem IsDijkgraafWittenInvariant.inv {z : ℂ} (h : IsDijkgraafWittenInvariant α hα o z) :
    IsDijkgraafWittenInvariant α⁻¹ hα.inv o (conj z) := by
  obtain ⟨x, w, hx, hS, hb, hw, rfl⟩ := h
  refine ⟨x, w, hx, hS, hb, hw, ?_⟩
  refine Eq.trans (MonoidHom.map_finprod_of_injective (starRingEnd ℂ).toMonoidHom
    (starRingEnd ℂ).injective _) (finprod_congr fun c => ?_)
  change conj _ = _
  rw [map_mul, map_inv₀, Complex.conj_natCast]
  congr 1
  refine Eq.trans (AddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).toAddMonoidHom
    (starRingEnd ℂ).injective _) (finsum_congr fun γ => ?_)
  rw [holonomyAction_inv, Circle.coe_inv_eq_conj]
  rfl

/-- **The untwisted invariant counts homomorphisms**, in every dimension.  For the trivial
cocycle the invariant of a closed connected manifold is the number of the homomorphisms from
the fundamental group to `G`, divided by the order of `G`. -/
theorem isDijkgraafWittenInvariant_one_iff [PathConnectedSpace M] {w₀ : singularChain M n}
    (hw₀ : Manifold.IsFundamentalCycle o w₀) (hb : singularChainBoundary M n w₀ = 0) (x₀ : M)
    (z : ℂ) :
    IsDijkgraafWittenInvariant (G := G) (1 : (Fin n → G) → Circle) (isMulCocycleOf_one 1 n) o z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card (FundamentalGroup M x₀ →* G) : ℂ) := by
  have key : ∀ (x : M) (w : singularChain M n),
      ∑ᶠ γ : FundamentalGroup M x →* G,
          (holonomyAction (1 : (Fin n → G) → Circle) x γ w : ℂ) =
        (Nat.card (FundamentalGroup M x₀ →* G) : ℂ) := by
    intro x w
    rw [← Nat.card_congr (MulEquiv.monoidHomCongrLeftEquiv (N := G)
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀)), ← finsum_one_eq_natCard]
    exact finsum_congr fun γ => by rw [holonomyAction_one, Circle.coe_one]
  rw [isDijkgraafWittenInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨x, w, -, -, rfl⟩
    rw [key]
  · rintro rfl
    exact ⟨x₀, w₀, hb, hw₀, by rw [key]⟩

/-- **The untwisted invariant is the partition function of the bundles**, in every dimension.
For the trivial cocycle the invariant of a closed connected manifold is the sum of the masses
`1 / #Aut P` over the classes of principal `G`-bundles, the partition function of untwisted
finite gauge theory. -/
theorem isDijkgraafWittenInvariant_one_iff_partitionFunction [Finite G] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hM : SemilocallySimplyConnected M)
    {w₀ : singularChain M n} (hw₀ : Manifold.IsFundamentalCycle o w₀)
    (hb : singularChainBoundary M n w₀ = 0) (z : ℂ) :
    IsDijkgraafWittenInvariant (G := G) (1 : (Fin n → G) → Circle) (isMulCocycleOf_one 1 n) o z ↔
      z = (partitionFunction G M : ℂ) := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  rw [isDijkgraafWittenInvariant_one_iff hw₀ hb x₀, partitionFunction_eq_card_div_card hM x₀,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, inv_mul_eq_div]

/-- **The untwisted invariant of a sphere** of dimension `n ≥ 2` is `1 / |G|`: the sphere is
simply connected, so the trivial homomorphism is the only one. -/
theorem isDijkgraafWittenInvariant_one_sphere_iff {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    IsDijkgraafWittenInvariant (G := G) (1 : (Fin n → G) → Circle) (isMulCocycleOf_one 1 n)
        (Manifold.sphereOrientation n) z ↔ z = (Nat.card G : ℂ)⁻¹ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := n) hn
  have hw := Manifold.isFundamentalCycle_sphereTriangulation n
  obtain ⟨x₀⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := inferInstance
  have : Unique (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x₀ →*
      G) :=
    ⟨⟨1⟩, fun f => MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one]⟩
  rw [isDijkgraafWittenInvariant_one_iff hw hw.boundary_eq_zero x₀,
    Nat.card_unique (α := FundamentalGroup _ x₀ →* G), Nat.cast_one, mul_one]

end Invariant

section Cocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **The action is the action of any path transport with the given holonomy**, in every
degree: for a cocycle `α` of degree `n`, a path-connected set `S` that carries the cycle `w`
and contains the base point, the action `⟨γ^*α, w⟩` is the value on `w` of the cochain of every
path transport `τ` whose holonomy at the base point is `γ`. -/
theorem holonomyAction_eq_chainPhase {X : Type} [TopologicalSpace X] {n : ℕ}
    {α : (Fin n → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (x : X)
    (γ : FundamentalGroup X x →* G) (τ : PathTransport X G)
    (hτ : ∀ p : Path x x,
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = (τ.toFun p)⁻¹)
    {S : Set X} (hS : IsPathConnected S) (hx : x ∈ S) {w : singularChain X n}
    (hwS : w ∈ singularChainsIn X S n) (hw : singularChainBoundary X n w = 0) :
    holonomyAction α x γ w = chainPhase (τ.cochain α) w :=
  holonomyAction_eq_chainPhase_of_forall_loop hα x γ τ hτ hS hx hwS hw

/-- **The choice of the path transports is harmless**, in every degree.  On a path-connected
manifold every homomorphism `γ` of the fundamental group is the holonomy of a path transport;
and for a cocycle `α` of degree `n`, every family `τ` of path transports with these holonomies,
and every fundamental cycle `w` without boundary, the number `|G|⁻¹ ∑ ⟨(τ γ)^*α, w⟩` is an
invariant. -/
theorem isDijkgraafWittenInvariant_finsum_chainPhase [PathConnectedSpace M] {n : ℕ}
    {α : (Fin n → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}
    {w : singularChain M n} (hw : Manifold.IsFundamentalCycle o w)
    (hb : singularChainBoundary M n w = 0) (x : M) :
    (∃ τ : (FundamentalGroup M x →* G) → PathTransport M G, ∀ γ (p : Path x x),
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = ((τ γ).toFun p)⁻¹) ∧
    ∀ τ : (FundamentalGroup M x →* G) → PathTransport M G, (∀ γ (p : Path x x),
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = ((τ γ).toFun p)⁻¹) →
      IsDijkgraafWittenInvariant α hα o ((Nat.card G : ℂ)⁻¹ *
        ∑ᶠ γ : FundamentalGroup M x →* G, (chainPhase ((τ γ).cochain α) w : ℂ)) := by
  refine ⟨⟨fun γ => (exists_pathTransport_holonomy x γ).choose,
    fun γ => (exists_pathTransport_holonomy x γ).choose_spec⟩, fun τ hτ => ?_⟩
  refine (isDijkgraafWittenInvariant_iff_of_connectedSpace _).2 ⟨x, w, hb, hw, ?_⟩
  congr 1
  refine finsum_congr fun γ => ?_
  rw [holonomyAction_eq_chainPhase hα x γ (τ γ) (hτ γ) isPathConnected_univ (Set.mem_univ _)
    (mem_singularChainsIn_univ _) hb]

variable {m : ℕ} {α : (Fin (m + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **A closed simply connected manifold has the invariant `1 / |G|`**, in every dimension
`m + 1` and for every cocycle: there is one flat bundle, the trivial one, with `|G|`
automorphisms and action `1`. -/
theorem isDijkgraafWittenInvariant_iff_of_simplyConnectedSpace [SimplyConnectedSpace M]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {w₀ : singularChain M (m + 1)}
    (hw₀ : Manifold.IsFundamentalCycle o w₀) (hb : singularChainBoundary M (m + 1) w₀ = 0)
    (z : ℂ) : IsDijkgraafWittenInvariant α hα o z ↔ z = (Nat.card G : ℂ)⁻¹ := by
  have key : ∀ (x : M) (w : singularChain M (m + 1)), singularChainBoundary M (m + 1) w = 0 →
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup M x →* G, (holonomyAction α x γ w : ℂ) =
        (Nat.card G : ℂ)⁻¹ := by
    intro x w hw
    have : Unique (FundamentalGroup M x →* G) :=
      ⟨⟨1⟩, fun f => MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one]⟩
    rw [finsum_unique, holonomyAction_of_simplyConnectedSpace hα x _ hw, Circle.coe_one, mul_one]
  rw [isDijkgraafWittenInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨x, w, hw, -, rfl⟩
    exact key x w hw
  · rintro rfl
    obtain ⟨x⟩ : Nonempty M := inferInstance
    exact ⟨x, w₀, hb, hw₀, (key x w₀ hb).symm⟩

/-- **The spheres**: the invariant of the sphere of dimension `m + 1 ≥ 2` is `1 / |G|`, for
every group and every cocycle of degree `m + 1`. -/
theorem isDijkgraafWittenInvariant_sphere_succ_iff (hm : 1 ≤ m)
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (Manifold.sphereOrientation (m + 1)) z ↔
      z = (Nat.card G : ℂ)⁻¹ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := m + 1) (by omega)
  exact isDijkgraafWittenInvariant_iff_of_simplyConnectedSpace hα
    (Manifold.isFundamentalCycle_sphereTriangulation (m + 1))
    (Manifold.isFundamentalCycle_sphereTriangulation (m + 1)).boundary_eq_zero z

/-- **The invariant is unique** on a closed simply connected manifold, for a cocycle of any
positive degree: the base point and the fundamental cycle do not matter. -/
theorem IsDijkgraafWittenInvariant.eq_of_simplyConnectedSpace [SimplyConnectedSpace M]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {z z' : ℂ}
    (h : IsDijkgraafWittenInvariant α hα o z) (h' : IsDijkgraafWittenInvariant α hα o z') :
    z = z' := by
  obtain ⟨x, w, hb, hw, -⟩ := (isDijkgraafWittenInvariant_iff_of_connectedSpace z).1 h
  rw [(isDijkgraafWittenInvariant_iff_of_simplyConnectedSpace hα hw hb z).1 h,
    (isDijkgraafWittenInvariant_iff_of_simplyConnectedSpace hα hw hb z').1 h']

/-- **The invariant depends on the class of the cocycle only**, in every positive degree: the
product of a cocycle `α` with the coboundary of a cochain `β` of the group has the same
invariant. -/
theorem IsDijkgraafWittenInvariant.mul_mulCoboundaryOf (β : (Fin m → G) → Circle) {z : ℂ}
    (h : IsDijkgraafWittenInvariant α hα o z) :
    IsDijkgraafWittenInvariant (α * mulCoboundaryOf (1 : G →* MulAut Circle) β)
      (hα.mul (isMulCocycleOf_mulCoboundaryOf_one β)) o z := by
  obtain ⟨x, w, hx, hS, hb, hw, rfl⟩ := h
  refine ⟨x, w, hx, hS, hb, hw, finprod_congr fun c => ?_⟩
  congr 1
  exact finsum_congr fun γ => by rw [holonomyAction_mul_mulCoboundaryOf α β _ γ (hb c)]

end Cocycle

section InvariantThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {α : (Fin 3 → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {o : Manifold.Orientation I M}

/-- **The three-sphere**: its invariant is `1 / |G|` for every group and every cocycle. -/
theorem isDijkgraafWittenInvariant_sphere_three_iff
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (Manifold.sphereOrientation 3) z ↔ z = (Nat.card G : ℂ)⁻¹ :=
  (isDijkgraafWittenInvariant_iff_three _ z).trans
    (isDijkgraafWittenInvariant₃_sphere_three_iff hα.isMulCocycle₃B z)

/-- The invariant of the three-sphere is not `1` when the group has more than one element: the
sum over the homomorphisms is divided by the order of the group. -/
theorem not_isDijkgraafWittenInvariant_sphere_three_one [Finite G] [Nontrivial G]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    ¬ IsDijkgraafWittenInvariant α hα (Manifold.sphereOrientation 3) 1 := by
  rw [isDijkgraafWittenInvariant_sphere_three_iff hα]
  intro h
  have h1 : (Nat.card G : ℂ) = 1 := inv_eq_one.1 h.symm
  have h2 : Nat.card G = 1 := by exact_mod_cast h1
  exact (Finite.one_lt_card (α := G)).ne' h2

/-- The two-sphere has no invariant for a cocycle of degree three. -/
theorem not_isDijkgraafWittenInvariant_sphere_two (z : ℂ) :
    ¬ IsDijkgraafWittenInvariant α hα (Manifold.sphereOrientation 2) z :=
  not_isDijkgraafWittenInvariant_of_finrank_ne (by rw [finrank_euclideanSpace_fin]; norm_num) z

/-- **The invariant depends on the class of the cocycle only**: a cocycle `α'` which is the
product of the cocycle `α` with the coboundary of a function `ψ` of two group elements has the
same invariant. -/
theorem IsDijkgraafWittenInvariant.mul_coboundary (ψ : G → G → Circle)
    {α' : (Fin 3 → G) → Circle} (hα' : IsMulCocycleOf (1 : G →* MulAut Circle) α')
    (hψ : ∀ a b c, α' ![a, b, c] =
      α ![a, b, c] * (ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹))
    {z : ℂ} (h : IsDijkgraafWittenInvariant α hα o z) :
    IsDijkgraafWittenInvariant α' hα' o z :=
  (isDijkgraafWittenInvariant_iff_three o z).2
    (IsDijkgraafWittenInvariant₃.mul_coboundary ψ hα'.isMulCocycle₃B hψ
      ((isDijkgraafWittenInvariant_iff_three o z).1 h))

/-- The partition function of untwisted finite gauge theory on the three-sphere is its
Dijkgraaf–Witten invariant for the trivial cocycle. -/
theorem isDijkgraafWittenInvariant_one_sphere_three [Finite G] :
    IsDijkgraafWittenInvariant (G := G) (1 : (Fin 3 → G) → Circle) (isMulCocycleOf_one 1 3)
      (Manifold.sphereOrientation 3)
      (partitionFunction G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact (isDijkgraafWittenInvariant_one_iff_partitionFunction (.of_simplyConnectedSpace _)
    (Manifold.isFundamentalCycle_sphereTriangulation 3)
    (Manifold.isFundamentalCycle_sphereTriangulation 3).boundary_eq_zero _).2 rfl

/-- The twisted partition function of a cocycle on triples is that of the function
`fun g => α ![g 0, g 1, g 2]`, the same function. -/
private theorem twistedPartitionFunction_eta [Finite G]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {X : Type} [TopologicalSpace X]
    {T : TriangulationB X} (oT : T.Orientation 3) :
    twistedPartitionFunction (fun g : Fin 3 → G => α ![g 0, g 1, g 2])
      hα.isMulCocycle₃B.isMulCocycleOf oT = twistedPartitionFunction α hα oT := by
  congr 1
  exact tuple_three_eta α

/-- **The twisted invariant is the partition function of the bundles.**  For a finite group and
a cocycle `α`, on a closed connected manifold with an oriented triangulation whose chain is a
fundamental cycle, the partition function of finite gauge theory twisted by `α`, the sum of
`⟨P^*α, [M]⟩ / #Aut P` over the classes of principal `G`-bundles `P`, is the Dijkgraaf–Witten
invariant: the sum over the classes of bundles with the masses `1 / #Aut P` is `|G|⁻¹` times
the sum over the homomorphisms of the fundamental group. -/
theorem isDijkgraafWittenInvariant_twistedPartitionFunction_of_isFundamentalCycle [Finite G]
    [PathConnectedSpace M] [LocallyPathConnectedSpace M] (hM : SemilocallySimplyConnected M)
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {T : TriangulationB M}
    (oT : T.Orientation 3) (h : Manifold.IsFundamentalCycle o oT.singularChain) :
    IsDijkgraafWittenInvariant α hα o (twistedPartitionFunction α hα oT) := by
  rw [isDijkgraafWittenInvariant_iff_three, ← twistedPartitionFunction_eta hα oT]
  exact isDijkgraafWittenInvariant₃_twistedPartitionFunction_of_isFundamentalCycle hM
    hα.isMulCocycle₃B oT h

/-- **The three-sphere, through the bundles.**  The twisted partition function of the
three-sphere, triangulated as the boundary of the `4`-simplex, is its Dijkgraaf–Witten
invariant `1 / |G|`, for every cocycle. -/
theorem twistedPartitionFunction_sphereTriangulation_three [Finite G]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    twistedPartitionFunction α hα (Manifold.sphereTriangulationOrientation 3) =
      (Nat.card G : ℂ)⁻¹ := by
  rw [← twistedPartitionFunction_eta hα]
  exact twistedPartitionFunction₃_sphereTriangulation_three hα.isMulCocycle₃B

end InvariantThree

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {α : (Fin 3 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **Two components: the invariant is the product.**  The disjoint union of two closed simply
connected `3`-manifolds has the invariant `1 / |G|²`, the product of the invariants of the two
components, for every cocycle. -/
theorem isDijkgraafWittenInvariant_sum_iff_of_simplyConnectedSpace [SimplyConnectedSpace M]
    [SimplyConnectedSpace M'] (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    {w₁ : singularChain M 3} {w₂ : singularChain M' 3}
    (hw₁ : Manifold.IsFundamentalCycle o w₁) (hb₁ : singularChainBoundary M 3 w₁ = 0)
    (hw₂ : Manifold.IsFundamentalCycle o' w₂) (hb₂ : singularChainBoundary M' 3 w₂ = 0)
    (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (o.sum o') z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)⁻¹ :=
  (isDijkgraafWittenInvariant_iff_three _ z).trans
    (isDijkgraafWittenInvariant₃_sum_iff_of_simplyConnectedSpace hα.isMulCocycle₃B hw₁ hb₁ hw₂
      hb₂ z)

/-- **Two three-spheres** have the invariant `1 / |G|²`: the invariant of a closed manifold is
the product of the invariants of its connected components. -/
theorem isDijkgraafWittenInvariant_sphere_three_sum_iff
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα
        ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) z ↔
      z = (Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)⁻¹ :=
  (isDijkgraafWittenInvariant_iff_three _ z).trans
    (isDijkgraafWittenInvariant₃_sphere_three_sum_iff hα.isMulCocycle₃B z)

end Sum

section Amplitude

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The amplitude of a bordism is unique**, in every dimension: every closed oriented
manifold has a fundamental cycle, and a bordism has a fundamental cycle whose boundary is the
difference of given fundamental cycles of its ends. -/
theorem IsAmplitude.unique {S S' : ClosedOrientedManifold d} {W : BordismB S S'}
    {Φ Φ' : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'} (h : IsAmplitude α hα W Φ)
    (h' : IsAmplitude α hα W Φ') : Φ = Φ' := by
  refine LinearMap.ext fun f => StateSpace.ext fun τ' y' => ?_
  by_cases hy' : Manifold.IsFundamentalCycle S'.orientation y'
  · obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
    obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
    exact (h f τ' w y y' hw hy hy' hb).trans (h' f τ' w y y' hw hy hy' hb).symm
  · rw [StateSpace.apply_of_not_isFundamentalCycle _ τ' hy',
      StateSpace.apply_of_not_isFundamentalCycle _ τ' hy']

/-- The integral in the amplitude of a bordism without points: one bundle, one automorphism,
action `1`. -/
private theorem bundleIntegral_amplitude_of_isEmpty {S S' : ClosedOrientedManifold d}
    (W : BordismB S S') [IsEmpty W.carrier] [IsEmpty S.carrier] (f : StateSpace α hα S)
    (τ : PathTransport S.carrier G) (τ' : PathTransport S'.carrier G)
    (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
        (fun ρ => (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) = f τ y := by
  have hS' : IsEmpty S'.carrier := ⟨fun x => isEmptyElim (W.outEnd x)⟩
  have h₀ : PathTransport.trivial W.carrier G ∈
      ({ρ | ρ.comap W.outEnd = τ'} : Set (PathTransport W.carrier G)) :=
    PathTransport.eq_of_isEmpty _ _
  rw [bundleIntegral_eq_of_isEmpty _ _ h₀, singularChain_eq_zero_of_isEmpty w,
    chainPhase_zero_right, Circle.coe_one, one_mul,
    PathTransport.eq_of_isEmpty (PathTransport.comap _ _) τ]

/-- **The bordism without points has the identity as amplitude**, in every dimension: the
empty manifold has one bundle, with one automorphism and action `1`. -/
theorem isAmplitude_emptyBordism_iff
    (Φ : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty d)) :
    IsAmplitude α hα (emptyBordism (ClosedOrientedManifold.empty d)
      (ClosedOrientedManifold.empty d)) Φ ↔ Φ = LinearMap.id := by
  constructor
  · intro h
    refine LinearMap.ext fun f => StateSpace.ext fun τ y => ?_
    have hw : Manifold.IsFundamentalCycle (emptyBordism (ClosedOrientedManifold.empty d)
        (ClosedOrientedManifold.empty d)).orientation
        (0 : singularChain (emptyBordism (ClosedOrientedManifold.empty d)
          (ClosedOrientedManifold.empty d)).carrier (d + 1)) :=
      ⟨finrank_euclideanSpace_fin, by rw [map_zero]; exact Submodule.zero_mem _,
        fun x => isEmptyElim x⟩
    have e := h f τ 0 y y hw (StateSpace.isFundamentalCycle_of_isEmpty y)
      (StateSpace.isFundamentalCycle_of_isEmpty y)
      ((singularChain_eq_zero_of_isEmpty _).trans (singularChain_eq_zero_of_isEmpty _).symm)
    rw [bundleIntegral_amplitude_of_isEmpty _ f τ] at e
    exact e
  · rintro rfl f τ' w y y' - - - -
    rw [bundleIntegral_amplitude_of_isEmpty _ f τ', singularChain_eq_zero_of_isEmpty y,
      singularChain_eq_zero_of_isEmpty y']
    rfl

/-- The zero map is not the amplitude of the bordism without points. -/
theorem not_isAmplitude_emptyBordism_zero :
    ¬ IsAmplitude (G := G) α hα (emptyBordism (ClosedOrientedManifold.empty d)
      (ClosedOrientedManifold.empty d)) 0 := by
  rw [isAmplitude_emptyBordism_iff]
  intro h
  obtain ⟨f, hf⟩ := StateSpace.exists_apply_eq_of_isEmpty (G := G) α hα
    (ClosedOrientedManifold.empty d) 1
  have e := congrArg (fun Φ : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
    StateSpace (G := G) α hα (ClosedOrientedManifold.empty d) =>
      Φ f (PathTransport.trivial _ G) 0) h
  simp only [LinearMap.zero_apply, LinearMap.id_coe, id_eq] at e
  rw [StateSpace.zero_apply, hf] at e
  exact zero_ne_one e

omit [Finite G] in
/-- The invariant of the bordism without points is `1`, and its amplitude is the
multiplication by `1`. -/
theorem isDijkgraafWittenInvariant_emptyBordism_iff (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (emptyBordism (ClosedOrientedManifold.empty d)
      (ClosedOrientedManifold.empty d)).orientation z ↔ z = 1 :=
  isDijkgraafWittenInvariant_iff_of_isEmpty finrank_euclideanSpace_fin z

/-- **An empty incoming end: the boundary value of the path integral**, in every dimension.
For a bordism `W` from a manifold without points to `S'`, the amplitude sends a state `f` of
the empty manifold, a number, to `f` times the integral of the action over the flat bundles on
`W` with a given restriction to `S'`. -/
theorem isAmplitude_iff_of_isEmpty {S S' : ClosedOrientedManifold d} [IsEmpty S.carrier]
    (W : BordismB S S') (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S') :
    IsAmplitude α hα W Φ ↔
      ∀ (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
        (w : singularChain W.carrier (d + 1)) (y' : singularChain S'.carrier d),
        Manifold.IsFundamentalCycle W.orientation w →
        Manifold.IsFundamentalCycle S'.orientation y' →
        singularChainBoundary W.carrier (d + 1) w = singularChainPush d W.outEnd y' →
        Φ f τ' y' = f (PathTransport.trivial S.carrier G) 0 *
          bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
            fun ρ => (chainPhase (ρ.cochain α) w : ℂ) := by
  have key : ∀ (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
      (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d),
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
          (fun ρ => (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) =
        f (PathTransport.trivial S.carrier G) 0 *
          bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
            fun ρ => (chainPhase (ρ.cochain α) w : ℂ) := by
    intro f τ' w y
    rw [mul_comm, ← bundleIntegral_mul_const, singularChain_eq_zero_of_isEmpty y]
    congr 1
    funext ρ
    rw [PathTransport.eq_of_isEmpty (ρ.comap W.inEnd) (PathTransport.trivial S.carrier G)]
  constructor
  · intro h f τ' w y' hw hy' e
    rw [← key f τ' w 0]
    exact h f τ' w 0 y' hw (StateSpace.isFundamentalCycle_of_isEmpty 0) hy'
      (by rw [e, map_zero, sub_zero])
  · intro h f τ' w y y' hw _ hy' e
    rw [key f τ' w y]
    refine h f τ' w y' hw hy' ?_
    rw [e, singularChain_eq_zero_of_isEmpty y, map_zero, sub_zero]

/-- **The untwisted amplitude is a volume**, in every dimension.  For the trivial cocycle and a
bordism `W` from a manifold without points to `S'`, the amplitude sends the state `f` of the
empty manifold, a number, to `f` times the mass of the flat bundles on `W` with a given
restriction to `S'`. -/
theorem isAmplitude_one_iff_of_isEmpty {S S' : ClosedOrientedManifold d} [IsEmpty S.carrier]
    (W : BordismB S S')
    (Φ : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S →ₗ[ℂ]
      StateSpace (G := G) (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S') :
    IsAmplitude (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) W Φ ↔
      ∀ (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S)
        (τ' : PathTransport S'.carrier G) (w : singularChain W.carrier (d + 1))
        (y' : singularChain S'.carrier d), Manifold.IsFundamentalCycle W.orientation w →
        Manifold.IsFundamentalCycle S'.orientation y' →
        singularChainBoundary W.carrier (d + 1) w = singularChainPush d W.outEnd y' →
        Φ f τ' y' = f (PathTransport.trivial S.carrier G) 0 *
          bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} fun _ => 1 := by
  rw [isAmplitude_iff_of_isEmpty]
  have e : ∀ (ρ : PathTransport W.carrier G) (w : singularChain W.carrier (d + 1)),
      (chainPhase (ρ.cochain (1 : (Fin (d + 1) → G) → Circle)) w : ℂ) = 1 := by
    intro ρ w
    rw [PathTransport.cochain_one, chainPhase_zero_left, Circle.coe_one]
  simp only [e]

/-- **The untwisted amplitude counts the extensions of the holonomy**, the source's
`Z_X(γ) = #(ι^*)⁻¹(γ)`, in every dimension.  For the trivial cocycle and a path-connected
bordism `W` from a manifold without points to a path-connected manifold `S'` with a point
`y₀`, the amplitude sends the state `f` of the empty manifold, a number, at a flat bundle `τ'`
on `S'` to `f` times the number of the homomorphisms `β` from the fundamental group of `W` to
`G` which restrict, along the map of fundamental groups that the outgoing end induces, to the
holonomy of `τ'`: on every loop `p` of `S'` at `y₀` the inverse of the transport of `τ'`. -/
theorem isAmplitude_one_iff_card_of_isEmpty {S S' : ClosedOrientedManifold d}
    [IsEmpty S.carrier] [PathConnectedSpace S'.carrier] (W : BordismB S S')
    [PathConnectedSpace W.carrier] (y₀ : S'.carrier)
    (Φ : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S →ₗ[ℂ]
      StateSpace (G := G) (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S') :
    IsAmplitude (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) W Φ ↔
      ∀ (f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S)
        (τ' : PathTransport S'.carrier G) (w : singularChain W.carrier (d + 1))
        (y' : singularChain S'.carrier d), Manifold.IsFundamentalCycle W.orientation w →
        Manifold.IsFundamentalCycle S'.orientation y' →
        singularChainBoundary W.carrier (d + 1) w = singularChainPush d W.outEnd y' →
        Φ f τ' y' = f (PathTransport.trivial S.carrier G) 0 *
          (Nat.card {β : FundamentalGroup W.carrier (W.outEnd y₀) →* G // ∀ p : Path y₀ y₀,
            β (FundamentalGroup.map W.outEnd y₀
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
                (τ'.toFun p)⁻¹} : ℂ) := by
  have hinj : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  rw [isAmplitude_one_iff_of_isEmpty]
  simp only [bundleIntegral_one_eq_card_extensions W.outEnd hinj y₀]
  rfl

/-- On the state space of the empty manifold the multiplications by two numbers are equal only
if the numbers are: the constant `1` is a state. -/
theorem eq_of_smul_id_eq_smul_id {z z' : ℂ}
    (e : (z • LinearMap.id : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty d)) = z' • LinearMap.id) :
    z = z' := by
  obtain ⟨f, hf⟩ := StateSpace.exists_apply_eq_of_isEmpty (G := G) α hα
    (ClosedOrientedManifold.empty d) 1
  have e' := congrArg (fun Ψ : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
    StateSpace (G := G) α hα (ClosedOrientedManifold.empty d) =>
      Ψ f (PathTransport.trivial _ G) 0) e
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at e'
  rw [StateSpace.smul_apply, StateSpace.smul_apply, hf, mul_one, mul_one] at e'
  exact e'

end Amplitude

section ClosedDegree

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The invariant is the partition function** `∫ e^{2πi S} dμ` of the sources, in every
dimension: for a finite group and a fundamental cycle `w₀` without boundary of a compact
manifold, the invariant, the product over the components of `|G|⁻¹` times the sum over the
homomorphisms of the fundamental group, is the integral of the action on `w₀` over all flat
bundles up to all gauge transformations, each class with the mass `1 / #Aut`. -/
theorem isDijkgraafWittenInvariant_iff_eq_bundleIntegral
    {S S' : ClosedOrientedManifold d} (W : BordismB S S') {w₀ : singularChain W.carrier (d + 1)}
    (hw₀ : Manifold.IsFundamentalCycle W.orientation w₀)
    (hb : singularChainBoundary W.carrier (d + 1) w₀ = 0) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα W.orientation z ↔
      z = bundleIntegral (∅ : Set W.carrier) Set.univ
        fun ρ => (chainPhase (ρ.cochain α) w₀ : ℂ) :=
  ⟨fun h => h.unique (isDijkgraafWittenInvariant_bundleIntegral_cochain W hw₀ hb),
    fun h => h ▸ isDijkgraafWittenInvariant_bundleIntegral_cochain W hw₀ hb⟩

/-- **A closed oriented manifold has exactly one Dijkgraaf–Witten invariant**, in every
dimension `d + 1`, for a finite group and a cocycle of degree `d + 1`: the base points, the
cycles of the components and the path transports with the given holonomies do not matter. -/
theorem existsUnique_isDijkgraafWittenInvariant
    (W : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d)) :
    ∃! z : ℂ, IsDijkgraafWittenInvariant α hα W.orientation z :=
  let ⟨z, hz⟩ := exists_isDijkgraafWittenInvariant_of_isEmpty (α := α) (hα := hα) W
  ⟨z, hz, fun _ hz' => hz'.unique hz⟩

/-- **The amplitude of a closed manifold is the multiplication by its invariant**, and no other
linear map, in every dimension.  For a bordism `W` between manifolds without points, connected
or not, a finite group and a cocycle: the sum over the classes of flat bundles with the masses
`1 / #Aut` is the product, over the components, of `|G|⁻¹` times the sum over the homomorphisms
of the fundamental group to `G`. -/
theorem isAmplitude_iff_eq_smul
    {W : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d)} {z : ℂ}
    (hz : IsDijkgraafWittenInvariant α hα W.orientation z)
    (Φ : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty d)) :
    IsAmplitude α hα W Φ ↔ Φ = z • LinearMap.id := by
  have hrange : Set.range W.outEnd = ∅ := Set.range_eq_empty _
  have hset : ∀ τ' : PathTransport (ClosedOrientedManifold.empty d).carrier G,
      ({ρ | ρ.comap W.outEnd = τ'} : Set (PathTransport W.carrier G)) = Set.univ := fun τ' =>
    Set.eq_univ_of_forall fun ρ => PathTransport.eq_of_isEmpty _ _
  have key : ∀ (τ' : PathTransport (ClosedOrientedManifold.empty d).carrier G)
      (w : singularChain W.carrier (d + 1)), Manifold.IsFundamentalCycle W.orientation w →
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
        (fun ρ => (chainPhase (ρ.cochain α) w : ℂ)) = z := by
    intro τ' w hw
    rw [hrange, hset]
    exact ((isDijkgraafWittenInvariant_iff_eq_bundleIntegral W hw
      (singularChainBoundary_eq_zero_of_isEmpty W hw) z).1 hz).symm
  rw [isAmplitude_iff_of_isEmpty]
  constructor
  · intro h
    refine LinearMap.ext fun f => StateSpace.ext fun τ y => ?_
    obtain ⟨w, hw, hbd⟩ := W.exists_isFundamentalCycle_boundary_eq
      (StateSpace.isFundamentalCycle_of_isEmpty
        (0 : singularChain (ClosedOrientedManifold.empty d).carrier d))
      (StateSpace.isFundamentalCycle_of_isEmpty y)
    have e := h f τ w y hw (StateSpace.isFundamentalCycle_of_isEmpty y)
      (by rw [hbd, map_zero, sub_zero])
    rw [key τ w hw] at e
    rw [e, LinearMap.smul_apply, LinearMap.id_apply, StateSpace.smul_apply, mul_comm,
      PathTransport.eq_of_isEmpty τ (PathTransport.trivial _ G),
      singularChain_eq_zero_of_isEmpty y]
  · rintro rfl f τ' w y' hw - -
    rw [key τ' w hw, LinearMap.smul_apply, LinearMap.id_apply, StateSpace.smul_apply, mul_comm,
      PathTransport.eq_of_isEmpty τ' (PathTransport.trivial _ G),
      singularChain_eq_zero_of_isEmpty y']

/-- The amplitude of a closed manifold is the multiplication by its invariant, in every
dimension. -/
theorem IsAmplitude.eq_smul_of_isDijkgraafWittenInvariant
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {W : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d)}
    {Φ : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty d)} (h : IsAmplitude α hα W Φ)
    {z : ℂ} (hz : IsDijkgraafWittenInvariant α hα W.orientation z) : Φ = z • LinearMap.id :=
  (isAmplitude_iff_eq_smul hz Φ).1 h

/-- **The amplitude of a closed simply connected manifold is `1 / |G|`**, in every dimension.
For a bordism `W` between manifolds without points, simply connected and with a fundamental
cycle, and a cocycle: the one flat bundle has `|G|` automorphisms and action `1`, so the
amplitude multiplies the states of the empty manifold by `1 / |G|`. -/
theorem isAmplitude_iff_of_simplyConnectedSpace (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (W : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d))
    [SimplyConnectedSpace W.carrier] {w₀ : singularChain W.carrier (d + 1)}
    (hw₀ : Manifold.IsFundamentalCycle W.orientation w₀)
    (Φ : StateSpace α hα (ClosedOrientedManifold.empty d) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty d)) :
    IsAmplitude α hα W Φ ↔ Φ = (Nat.card G : ℂ)⁻¹ • LinearMap.id :=
  isAmplitude_iff_eq_smul ((isDijkgraafWittenInvariant_iff_of_simplyConnectedSpace hα hw₀
    (singularChainBoundary_eq_zero_of_isEmpty W hw₀) _).2 rfl) Φ

/-- **Equivalent closed manifolds have the same invariant**, in every dimension: the invariant
of a closed oriented manifold does not change under an orientation-preserving
diffeomorphism. -/
theorem isDijkgraafWittenInvariant_iff_of_equiv {S S' : ClosedOrientedManifold d}
    {W W' : BordismB S S'} (hW : W.Equiv W') (z : ℂ) :
    IsDijkgraafWittenInvariant α hα W.orientation z ↔
      IsDijkgraafWittenInvariant α hα W'.orientation z :=
  ⟨fun h => h.of_equiv hW, fun h => h.of_equiv hW.symm⟩

/-- **The invariant of a disjoint union is the product of the invariants**, in every dimension,
for a finite group and any two closed oriented manifolds, simply connected or not, connected or
not. -/
theorem isDijkgraafWittenInvariant_sum_iff {S₁ S₁' S₂ S₂' : ClosedOrientedManifold d}
    {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'}
    {z₁ z₂ : ℂ} (h₁ : IsDijkgraafWittenInvariant α hα W₁.orientation z₁)
    (h₂ : IsDijkgraafWittenInvariant α hα W₂.orientation z₂) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (W₁.sum W₂).orientation z ↔ z = z₁ * z₂ :=
  ⟨fun h => h.unique (h₁.sum h₂), fun h => h ▸ h₁.sum h₂⟩

/-- **Every bordism has exactly one amplitude**, in every dimension, for a finite group and a
cocycle: the path integral exists, it is a state of the outgoing end and does not depend on the
fundamental cycles, and the conditions on the fundamental cycles determine the linear map. -/
theorem existsUnique_isAmplitude {S S' : ClosedOrientedManifold d} (W : BordismB S S') :
    ∃! Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S', IsAmplitude α hα W Φ :=
  let ⟨Φ, h⟩ := exists_isAmplitude_bordism (α := α) (hα := hα) W
  ⟨Φ, h, fun _ h' => h'.unique h⟩

end ClosedDegree

section Circle

variable [Finite G]

/-- **The amplitude of a cylinder is the identity**, and no other linear map, in every
dimension and for every cocycle: the cylinder has one flat bundle with a given restriction to
its outgoing end, without automorphisms which are trivial there, and its action is the phase
between the fundamental cycles of the two ends. -/
theorem isAmplitude_cylinder_iff_eq_id {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
    {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} (S : ClosedOrientedManifold d)
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S) :
    IsAmplitude α hα (BordismB.cylinder S) Φ ↔ Φ = LinearMap.id :=
  ⟨fun h => h.unique (isAmplitude_cylinder_id S), fun h => h ▸ isAmplitude_cylinder_id S⟩

variable {α : (Fin 1 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The theory in dimension `0 + 1`: the interval.**  A cocycle of degree one is a
homomorphism from the group to the circle group.  The amplitude of the interval `[0, 1]`, the
cylinder over the point, is the identity of the state space of the point, and no other linear
map. -/
theorem isAmplitude_cylinder_point_iff
    (Φ : StateSpace α hα BordismB.point →ₗ[ℂ] StateSpace (G := G) α hα BordismB.point) :
    IsAmplitude α hα (BordismB.cylinder BordismB.point) Φ ↔ Φ = LinearMap.id :=
  isAmplitude_cylinder_iff_eq_id BordismB.point Φ

/-- **The theory in dimension `0 + 1`: the circle.**  For a homomorphism `α` from a finite
group `G` to the circle group, the invariant of the circle `ℝ / ℤ` is `|G|⁻¹ ∑ α g`, for every
group, commutative or not: the flat bundles are the elements `g` of `G`, the transports once
around the circle, with the action `α g`. -/
theorem isDijkgraafWittenInvariant_circle_iff (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (BordismB.closedFlatTorus 0).orientation z ↔
      z = (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, (α (fun _ => g) : ℂ) := by
  rw [isDijkgraafWittenInvariant_iff_eq_bundleIntegral (BordismB.closedFlatTorus 0)
    (BordismB.isFundamentalCycle_cubeCycle_closedFlatTorus 0)
    (Manifold.FlatTorus.singularChainBoundary_cubeCycle 0) z]
  exact Eq.congr_right (bundleIntegral_chainPhase_cochain_cubeCycle_one hα)

/-- **The untwisted invariant of the circle is `1`**, for every finite group: there are `|G|`
homomorphisms from the fundamental group `ℤ` to `G`. -/
theorem isDijkgraafWittenInvariant_one_circle_iff (z : ℂ) :
    IsDijkgraafWittenInvariant (G := G) (1 : (Fin 1 → G) → Circle) (isMulCocycleOf_one 1 1)
        (BordismB.closedFlatTorus 0).orientation z ↔ z = 1 := by
  have h : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [isDijkgraafWittenInvariant_circle_iff]
  simp only [Pi.one_apply, Circle.coe_one]
  rw [finsum_one_eq_natCard, inv_mul_cancel₀ h]

/-- **The invariant of the circle is the dimension of the state space of the point**, for every
homomorphism `α` from the group to the circle group: `1` for the trivial homomorphism and `0`
for every other one.  The circle is the interval with its two ends glued to each other, and the
gluing law asks for the trace of the amplitude of the interval, the identity. -/
theorem isDijkgraafWittenInvariant_circle_iff_finrank_point
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (BordismB.closedFlatTorus 0).orientation z ↔
      z = (Module.finrank ℂ (StateSpace α hα BordismB.point) : ℂ) := by
  by_cases h : ∃ g : G, α (fun _ => g) ≠ 1
  · obtain ⟨g, hg⟩ := h
    rw [isDijkgraafWittenInvariant_circle_iff hα, finsum_coe_eq_zero_of_ne_one hα hg, mul_zero,
      StateSpace.finrank_point_of_ne_one hg, Nat.cast_zero]
  · obtain rfl : α = 1 := funext fun g => by
      have e : g = fun _ => g 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [e]
      exact not_not.1 fun hg => h ⟨g 0, hg⟩
    rw [isDijkgraafWittenInvariant_one_circle_iff, StateSpace.finrank_point_of_one.1,
      Nat.cast_one]

/-- **A twisted circle**: for the group of two elements and the sign, the invariant of the
circle is `0`, as the state space of the point is zero. -/
theorem isDijkgraafWittenInvariant_circle_sign_iff (z : ℂ) :
    IsDijkgraafWittenInvariant (fun g : Fin 1 → ℤˣ => if g 0 = 1 then (1 : Circle) else -1)
        StateSpace.isMulCocycleOf_sign (BordismB.closedFlatTorus 0).orientation z ↔ z = 0 := by
  rw [isDijkgraafWittenInvariant_circle_iff_finrank_point, StateSpace.finrank_point_sign,
    Nat.cast_zero]

end Circle

section Closed

variable [Finite G]

variable {α : (Fin 3 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The invariant of a closed connected triangulated manifold is its twisted partition
function**: for a connected bordism `W` between empty surfaces with an oriented triangulation
whose chain is a fundamental cycle, the sum of `⟨P^*α, [W]⟩ / #Aut P` over the classes of
principal `G`-bundles `P` over `W` is the Dijkgraaf–Witten invariant of `W`. -/
theorem isDijkgraafWittenInvariant_twistedPartitionFunction_of_bordism
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
    [ConnectedSpace W.carrier] {T : TriangulationB W.carrier} (oT : T.Orientation 3)
    (hT : Manifold.IsFundamentalCycle W.orientation oT.singularChain) :
    IsDijkgraafWittenInvariant α hα W.orientation (twistedPartitionFunction α hα oT) := by
  rw [isDijkgraafWittenInvariant_iff_three, ← twistedPartitionFunction_eta hα oT]
  exact isDijkgraafWittenInvariant₃_twistedPartitionFunction_of_bordism hα.isMulCocycle₃B W oT hT

/-- **The amplitude of a closed connected manifold is the multiplication by the twisted
partition function**: the path integral over the flat bundles on a connected bordism `W`
between empty surfaces, with an oriented triangulation whose chain is a fundamental cycle, is
the sum of `⟨P^*α, [W]⟩ / #Aut P` over the classes of principal `G`-bundles `P` over `W`. -/
theorem IsAmplitude.eq_smul_twistedPartitionFunction
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    [ConnectedSpace W.carrier] {T : TriangulationB W.carrier} (oT : T.Orientation 3)
    (hT : Manifold.IsFundamentalCycle W.orientation oT.singularChain)
    {Φ : StateSpace α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty 2)} (h : IsAmplitude α hα W Φ) :
    Φ = twistedPartitionFunction α hα oT • LinearMap.id :=
  h.eq_smul_of_isDijkgraafWittenInvariant hα
    (isDijkgraafWittenInvariant_twistedPartitionFunction_of_bordism hα W oT hT)

/-- The invariant of a closed connected triangulated manifold is its twisted partition function,
and no other number. -/
theorem isDijkgraafWittenInvariant_iff_eq_twistedPartitionFunction
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    [ConnectedSpace W.carrier] {T : TriangulationB W.carrier} (oT : T.Orientation 3)
    (hT : Manifold.IsFundamentalCycle W.orientation oT.singularChain) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα W.orientation z ↔ z = twistedPartitionFunction α hα oT := by
  have hz := isDijkgraafWittenInvariant_twistedPartitionFunction_of_bordism hα W oT hT
  exact ⟨fun hz' => (existsUnique_isDijkgraafWittenInvariant W).unique hz' hz, fun e => e ▸ hz⟩

end Closed

section Sphere

variable [Finite G]

variable {α : (Fin 3 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The amplitude of the three-sphere is the multiplication by `1 / |G|`**, for every cocycle:
the sphere has one flat bundle, with `|G|` automorphisms and action `1`. -/
theorem isAmplitude_sphere_iff (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (Φ : StateSpace α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace (G := G) α hα (ClosedOrientedManifold.empty 2)) :
    IsAmplitude α hα (BordismB.sphere 2) Φ ↔ Φ = (Nat.card G : ℂ)⁻¹ • LinearMap.id := by
  rw [isAmplitude_iff_mapEquivThree, isAmplitude₃_sphere_iff hα.isMulCocycle₃B,
    StateSpace.mapEquivThree_eq_smul_id_iff]

omit [Finite G] in
/-- The invariant of the three-sphere, as a bordism from the empty surface to itself, is
`1 / |G|`. -/
theorem isDijkgraafWittenInvariant_sphere_iff (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (z : ℂ) :
    IsDijkgraafWittenInvariant α hα (BordismB.sphere 2).orientation z ↔
      z = (Nat.card G : ℂ)⁻¹ :=
  (isDijkgraafWittenInvariant_iff_three _ z).trans
    (isDijkgraafWittenInvariant₃_sphere_iff hα.isMulCocycle₃B z)

omit [Finite G] in
/-- **The spheres as bordisms**: the invariant of the sphere of dimension `d + 1 ≥ 2`, a bordism
from the empty manifold to itself, is `1 / |G|` for every cocycle of degree `d + 1`. -/
theorem isDijkgraafWittenInvariant_sphere_succ_iff_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {β : (Fin (d + 1) → G) → Circle} (hβ : IsMulCocycleOf (1 : G →* MulAut Circle) β) (z : ℂ) :
    IsDijkgraafWittenInvariant β hβ (BordismB.sphere d).orientation z ↔
      z = (Nat.card G : ℂ)⁻¹ := by
  have hc : SimplyConnectedSpace (Manifold.OverHalfSpace (d + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := d + 1) (by omega)
  have hw := Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation (d + 1)
  exact isDijkgraafWittenInvariant_iff_of_simplyConnectedSpace hβ hw
    (singularChainBoundary_eq_zero_of_isEmpty (BordismB.sphere d) hw) z

/-- **The amplitude of a sphere is the multiplication by `1 / |G|`**, in every dimension
`d + 1 ≥ 2` and for every cocycle: the sphere has one flat bundle, with `|G|` automorphisms and
action `1`. -/
theorem isAmplitude_sphere_iff_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {β : (Fin (d + 1) → G) → Circle} (hβ : IsMulCocycleOf (1 : G →* MulAut Circle) β)
    (Φ : StateSpace β hβ (ClosedOrientedManifold.empty d) →ₗ[ℂ]
      StateSpace (G := G) β hβ (ClosedOrientedManifold.empty d)) :
    IsAmplitude β hβ (BordismB.sphere d) Φ ↔ Φ = (Nat.card G : ℂ)⁻¹ • LinearMap.id :=
  isAmplitude_iff_eq_smul ((isDijkgraafWittenInvariant_sphere_succ_iff_of_one_le hd hβ _).2 rfl) Φ

/-- The identity is not the amplitude of the three-sphere when the group has more than one
element: the sphere and the empty bordism have different amplitudes. -/
theorem not_isAmplitude_sphere_id [Nontrivial G]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    ¬ IsAmplitude (G := G) α hα (BordismB.sphere 2) LinearMap.id := by
  rw [isAmplitude_iff_mapEquivThree, StateSpace.mapEquivThree_id]
  exact not_isAmplitude₃_sphere_id hα.isMulCocycle₃B

/-- **The three-sphere as a bordism, through the bundles.**  The three-sphere, as a bordism
from the empty surface to itself, has an oriented triangulation whose chain is a fundamental
cycle, and its amplitude is the multiplication by the twisted partition function of that
triangulation: the sum over the principal bundles and the path integral over the flat bundles
agree on it. -/
theorem exists_isAmplitude_sphere_iff_twistedPartitionFunction
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) :
    ∃ (T : TriangulationB (BordismB.sphere 2).carrier) (oT : T.Orientation 3),
      Manifold.IsFundamentalCycle (BordismB.sphere 2).orientation oT.singularChain ∧
        ∀ Φ : StateSpace α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
            StateSpace (G := G) α hα (ClosedOrientedManifold.empty 2),
          IsAmplitude α hα (BordismB.sphere 2) Φ ↔
            Φ = twistedPartitionFunction α hα oT • LinearMap.id := by
  have hc : SimplyConnectedSpace (BordismB.sphere 2).carrier := simplyConnectedSpace_sphere_carrier
  have hw := Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation 3
  refine ⟨_, _, hw, fun Φ => ?_⟩
  rw [isAmplitude_sphere_iff hα, ← (isDijkgraafWittenInvariant_sphere_iff hα _).1
    (isDijkgraafWittenInvariant_twistedPartitionFunction_of_bordism hα (BordismB.sphere 2) _ hw)]

end Sphere

section Choice

variable [Finite G]

variable {d : ℕ}

/-- The chains `w`, `y`, `y'` are fundamental cycles of the bordism `W`, of its incoming end and
of its outgoing end with `∂w = y' - y`, the cycles of the ends being carried to `W` by the
inclusions of the ends. -/
def IsFundamentalTriple {S S' : ClosedOrientedManifold d} (W : BordismB S S')
    (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
    (y' : singularChain S'.carrier d) : Prop :=
  Manifold.IsFundamentalCycle W.orientation w ∧ Manifold.IsFundamentalCycle S.orientation y ∧
    Manifold.IsFundamentalCycle S'.orientation y' ∧
    singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y

/-- The set `R` of path transports on the bordism `W` is a **transversal** of the flat bundles
on `W` with restriction `τ'` to the outgoing end: its members restrict to `τ'`, and every path
transport with restriction `τ'` is the gauge transform of exactly one member of `R` by a gauge
transformation which is `1` on the outgoing end. -/
def IsTransversal {S S' : ClosedOrientedManifold d} (W : BordismB S S')
    (τ' : PathTransport S'.carrier G) (R : Set (PathTransport W.carrier G)) : Prop :=
  (∀ r ∈ R, r.comap W.outEnd = τ') ∧
    ∀ ρ : PathTransport W.carrier G, ρ.comap W.outEnd = τ' →
      ∃! r, r ∈ R ∧ ∃ k : W.carrier → G, (∀ x ∈ Set.range W.outEnd, k x = 1) ∧ ρ = r.gauge k

/-- Every bordism has fundamental cycles with `∂w = y' - y`, in every dimension. -/
theorem exists_isFundamentalTriple {S S' : ClosedOrientedManifold d} (W : BordismB S S') :
    ∃ w y y', IsFundamentalTriple W w y y' := by
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  exact ⟨w, y, y', hw, hy, hy', hb⟩

variable {α : (Fin (d + 1) → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' : ClosedOrientedManifold d}

/-- **The amplitude does not depend on the path transports taken in the classes**, in every
dimension.  The integral in the definition takes the integrand, and the number of the
automorphisms, on one path transport of every class of flat bundles.  Every restriction `τ'`
has a transversal, and the linear map `Φ` is the amplitude of `W` if and only if, for every
transversal `R` of the flat bundles with restriction `τ'`, the value `(Φ f) τ' y'` is the sum
over `R` of the action times the state divided by the number of the automorphisms: the sum of
the sources, over the classes of bundles, whatever bundle is taken in each class. -/
theorem isAmplitude_iff_forall_isTransversal (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S') :
    (∀ τ' : PathTransport S'.carrier G, ∃ R, IsTransversal W τ' R) ∧
      (IsAmplitude α hα W Φ ↔
        ∀ (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
          (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
          (y' : singularChain S'.carrier d) (R : Set (PathTransport W.carrier G)),
          IsFundamentalTriple W w y y' → IsTransversal W τ' R →
          Φ f τ' y' = ∑ᶠ r : R, (chainPhase (r.1.cochain α) w : ℂ) * f (r.1.comap W.inEnd) y /
            (Nat.card {k : W.carrier → G //
              (∀ x ∈ Set.range W.outEnd, k x = 1) ∧ r.1.gauge k = r.1} : ℂ)) := by
  have hex : ∀ τ' : PathTransport S'.carrier G, ∃ R, IsTransversal W τ' R :=
    exists_transversal_comap_outEnd W
  refine ⟨hex, fun h f τ' w y y' R hT hR => ?_, fun h f τ' w y y' hw hy hy' hb => ?_⟩
  · rw [← bundleIntegral_amplitude_eq_finsum_transversal hα W f τ' w y y' hT.2.1 hT.2.2.1
      hT.2.2.2 R hR.1 hR.2]
    exact h f τ' w y y' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  · obtain ⟨R, hR⟩ := hex τ'
    rw [bundleIntegral_amplitude_eq_finsum_transversal hα W f τ' w y y' hy hy' hb R hR.1 hR.2]
    exact h f τ' w y y' R ⟨hw, hy, hy', hb⟩ hR

/-- **An empty outgoing end: the path integral as a linear form**, in every dimension.  For a
path-connected bordism `W` from `S` to a manifold without points, an amplitude sends a state
`f` of `S` to the number `|G|⁻¹ ∑ ⟨(τ γ)^*α, w⟩ * f (τ γ restricted to S) y`, the sum over the
homomorphisms `γ` from the fundamental group of `W` to `G`, for any family `τ` of path
transports with these holonomies and fundamental cycles with `∂w = -y`.  No gauge is fixed
here, and a flat bundle on `W` counts with all its automorphisms; at an empty incoming end,
the bundles with a given restriction to the outgoing end are counted with the gauge fixed on
that end, as in `isAmplitude_one_iff_card_of_isEmpty`: the two ends do not play the same
role. -/
theorem isAmplitude_iff_of_isEmpty_outEnd [IsEmpty S'.carrier] (W : BordismB S S')
    [PathConnectedSpace W.carrier] (x : W.carrier)
    (τ : (FundamentalGroup W.carrier x →* G) → PathTransport W.carrier G)
    (hτ : ∀ γ (p : Path x x),
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = ((τ γ).toFun p)⁻¹)
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S') :
    IsAmplitude α hα W Φ ↔
      ∀ (f : StateSpace α hα S) (w : singularChain W.carrier (d + 1))
        (y : singularChain S.carrier d), Manifold.IsFundamentalCycle W.orientation w →
        Manifold.IsFundamentalCycle S.orientation y →
        singularChainBoundary W.carrier (d + 1) w = -singularChainPush d W.inEnd y →
        Φ f (PathTransport.trivial S'.carrier G) 0 = (Nat.card G : ℂ)⁻¹ *
          ∑ᶠ γ : FundamentalGroup W.carrier x →* G,
            (chainPhase ((τ γ).cochain α) w : ℂ) * f ((τ γ).comap W.inEnd) y := by
  constructor
  · intro h f w y hw hy hb
    rw [← bundleIntegral_amplitude_eq_finsum_holonomy hα W x τ hτ f
      (PathTransport.trivial S'.carrier G) w y hy hb]
    exact h f _ w y 0 hw hy (StateSpace.isFundamentalCycle_of_isEmpty 0)
      (by rw [hb, map_zero, zero_sub])
  · intro h f τ' w y y' hw hy _ hb
    have hb' : singularChainBoundary W.carrier (d + 1) w = -singularChainPush d W.inEnd y := by
      rw [hb, singularChain_eq_zero_of_isEmpty y', map_zero, zero_sub]
    rw [bundleIntegral_amplitude_eq_finsum_holonomy hα W x τ hτ f τ' w y hy hb',
      ← h f w y hw hy hb', PathTransport.eq_of_isEmpty τ' (PathTransport.trivial S'.carrier G),
      singularChain_eq_zero_of_isEmpty y']

end Choice

section Laws

variable [Finite G]

variable {d : ℕ}

/-- The state `φ'` of `S'` is the **transport** of the state `φ` of `S` along the
diffeomorphism `f` from `S` to `S'`: `φ' (τ, y) = φ (f^* τ, f⁻¹_* y)`. -/
def IsTransport {α : (Fin (d + 1) → G) → Circle}
    {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S S' : ClosedOrientedManifold d}
    (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier) (φ : StateSpace α hα S)
    (φ' : StateSpace α hα S') : Prop :=
  ∀ (τ : PathTransport S'.carrier G) (y : singularChain S'.carrier d),
    φ' τ y = φ (τ.comap ⟨f, f.continuous⟩) (singularChainPush d ⟨f.symm, f.symm.continuous⟩ y)

/-- `ψ` is an **orientation-preserving diffeomorphism of bordisms** from `W` to `W'` which
restricts to the orientation-preserving diffeomorphisms `f` of the incoming ends and `f'` of
the outgoing ends. -/
def IsDiffeomorphOver {S₁ S₁' S₂ S₂' : ClosedOrientedManifold d} (W : BordismB S₁ S₁')
    (W' : BordismB S₂ S₂') (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ W'.carrier)
    (f : S₁.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S₂.carrier) (f' : S₁'.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S₂'.carrier) :
    Prop :=
  W.orientation.Preserves W'.orientation ψ ∧ S₁.orientation.Preserves S₂.orientation f ∧
    S₁'.orientation.Preserves S₂'.orientation f' ∧ (∀ x, ψ (W.inEnd x) = W'.inEnd (f x)) ∧
    ∀ x, ψ (W.outEnd x) = W'.outEnd (f' x)

/-- The state `F` of the disjoint union of `S₁` and `S₂` is the **product** of the states
`f₁` of `S₁` and `f₂` of `S₂`: its value at a path transport `τ` and the sum of a chain of
`S₁` and a chain of `S₂` is the product of the values of `f₁` and `f₂` at the restrictions of
`τ` and the two chains. -/
def IsProductState {α : (Fin (d + 1) → G) → Circle}
    {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S₁ S₂ : ClosedOrientedManifold d}
    (F : StateSpace α hα (S₁.sum S₂)) (f₁ : StateSpace α hα S₁) (f₂ : StateSpace α hα S₂) :
    Prop :=
  ∀ (τ : PathTransport (S₁.sum S₂).carrier G) (y₁ : singularChain S₁.carrier d)
    (y₂ : singularChain S₂.carrier d),
    F τ (singularChainPush d (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
        singularChainPush d (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) =
      f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
        f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂

variable {α : (Fin 3 → G) → Circle} {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S S' S'' : ClosedOrientedManifold 2}

/-- **The amplitude of a cylinder is the identity**, and no other linear map. -/
theorem isAmplitude_cylinder_iff (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S) :
    IsAmplitude α hα (BordismB.cylinder S) Φ ↔ Φ = LinearMap.id := by
  rw [isAmplitude_iff_mapEquivThree, isAmplitude₃_cylinder_iff,
    StateSpace.mapEquivThree_eq_id_iff]

/-- **The gluing law.**  The amplitude of a bordism glued from `W₁` and `W₂` along the middle
surface is the composite of the amplitudes of `W₁` and `W₂`. -/
theorem IsAmplitude.eq_comp_of_isGluing {W₁ : BordismB S S'} {W₂ : BordismB S' S''}
    {X : BordismB S S''} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (hX : IsGluing W₁ W₂ X j₁ j₂) {Φ₁ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    {Φ₂ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα S''}
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S''} (h₁ : IsAmplitude α hα W₁ Φ₁)
    (h₂ : IsAmplitude α hα W₂ Φ₂) (h : IsAmplitude α hα X Φ) : Φ = Φ₂ ∘ₗ Φ₁ := by
  refine (StateSpace.mapEquivThree hα S S'').injective ?_
  rw [StateSpace.mapEquivThree_comp]
  exact IsAmplitude₃.eq_comp_of_isGluing hX ((isAmplitude_iff_mapEquivThree _ _).1 h₁)
    ((isAmplitude_iff_mapEquivThree _ _).1 h₂) ((isAmplitude_iff_mapEquivThree _ _).1 h)

/-- **The invariant of a closed manifold cut along a surface.**  If the closed manifold `X` is
glued from a bordism `W₁` from the empty surface to `S'` and a bordism `W₂` from `S'` to the
empty surface, then the composite of the amplitudes of `W₁` and `W₂` is the multiplication by
the invariant of `X`: the invariant is the pairing of the vectors of the two pieces. -/
theorem IsAmplitude.comp_eq_smul_of_isGluing
    {W₁ : BordismB (ClosedOrientedManifold.empty 2) S'}
    {W₂ : BordismB S' (ClosedOrientedManifold.empty 2)}
    {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (hX : IsGluing W₁ W₂ X j₁ j₂)
    {Φ₁ : StateSpace α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ] StateSpace α hα S'}
    {Φ₂ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα (ClosedOrientedManifold.empty 2)}
    (h₁ : IsAmplitude α hα W₁ Φ₁) (h₂ : IsAmplitude α hα W₂ Φ₂) {z : ℂ}
    (hz : IsDijkgraafWittenInvariant α hα X.orientation z) : Φ₂ ∘ₗ Φ₁ = z • LinearMap.id := by
  refine (StateSpace.mapEquivThree_eq_smul_id_iff _ z).1 ?_
  rw [StateSpace.mapEquivThree_comp]
  exact IsAmplitude₃.comp_eq_smul_of_isGluing hX ((isAmplitude_iff_mapEquivThree _ _).1 h₁)
    ((isAmplitude_iff_mapEquivThree _ _).1 h₂) ((isDijkgraafWittenInvariant_iff_three _ z).1 hz)

/-- **Equivalent bordisms have the same amplitudes**: the amplitude depends only on the class
of the bordism under the orientation-preserving diffeomorphisms which respect the collars. -/
theorem isAmplitude_iff_of_equiv {W W' : BordismB S S'} (hW : W.Equiv W')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S') :
    IsAmplitude α hα W Φ ↔ IsAmplitude α hα W' Φ := by
  rw [isAmplitude_iff_mapEquivThree, isAmplitude_iff_mapEquivThree]
  exact isAmplitude₃_iff_of_equiv hW _

/-- **The amplitudes are natural under orientation-preserving diffeomorphisms.**  Let `ψ` be a
diffeomorphism from the bordism `W` to the bordism `W'` which preserves the orientations and
restricts to the diffeomorphisms `f` of the incoming ends and `f'` of the outgoing ends.  If
the state `φ'` is the transport of the state `φ` along `f`, then the amplitude of `W'` at `φ'`
is the transport along `f'` of the amplitude of `W` at `φ`. -/
theorem IsAmplitude.apply_eq_of_diffeomorph {S₁ S₁' S₂ S₂' : ClosedOrientedManifold 2}
    {W : BordismB S₁ S₁'} {W' : BordismB S₂ S₂'}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier}
    {f : S₁.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.carrier} {f' : S₁'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂'.carrier}
    (hψ : IsDiffeomorphOver W W' ψ f f') {Φ : StateSpace α hα S₁ →ₗ[ℂ] StateSpace α hα S₁'}
    {Φ' : StateSpace α hα S₂ →ₗ[ℂ] StateSpace α hα S₂'} (h : IsAmplitude α hα W Φ)
    (h' : IsAmplitude α hα W' Φ') {φ : StateSpace α hα S₁} {φ' : StateSpace α hα S₂}
    (hφ : IsTransport f φ φ') : IsTransport f' (Φ φ) (Φ' φ') := by
  have e := IsAmplitude₃.apply_eq_of_diffeomorph (ψ := ψ) (f := f) (f' := f') hψ
    ((isAmplitude_iff_mapEquivThree _ _).1 h) ((isAmplitude_iff_mapEquivThree _ _).1 h')
    (φ := StateSpace.equivThree hα S₁ φ) (φ' := StateSpace.equivThree hα S₂ φ') hφ
  intro τ' y'
  have e' := e τ' y'
  rw [StateSpace.mapEquivThree_apply, StateSpace.mapEquivThree_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at e'
  exact e'

/-- **The amplitude of the mapping cylinder of a diffeomorphism is the transport of states.**
For an orientation-preserving diffeomorphism `f` from `S` to `S'`, the amplitudes of the
bordism attached to `f`, the cylinder over `S` whose outgoing end is read through `f`, are
the linear maps which send every state to its transport along `f`. -/
theorem isAmplitude_ofDiffeo_iff (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f)
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace (G := G) α hα S') :
    IsAmplitude α hα (BordismB.ofDiffeo f hf) Φ ↔ ∀ φ, IsTransport f φ (Φ φ) := by
  refine (isAmplitude_iff_mapEquivThree _ Φ).trans ((isAmplitude₃_ofDiffeo_iff f hf _).trans
    ⟨fun h φ τ y => ?_, fun h φ τ y => ?_⟩)
  · have e := h (StateSpace.equivThree hα S φ) τ y
    rw [StateSpace.mapEquivThree_apply, LinearEquiv.symm_apply_apply] at e
    exact e
  · exact h ((StateSpace.equivThree hα S).symm φ) τ y

/-- **The amplitude of the bordism with the opposite orientation is the adjoint**, for the
hermitian forms of the state spaces of the two ends. -/
theorem IsAmplitude.inner_apply_eq_of_reverse {W : BordismB S S'}
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    {Ψ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα S} (hΦ : IsAmplitude α hα W Φ)
    (hΨ : IsAmplitude α hα W.reverse Ψ) {B : StateSpace α hα S → StateSpace α hα S → ℂ}
    {B' : StateSpace α hα S' → StateSpace α hα S' → ℂ} (hB : StateSpace.IsInner B)
    (hB' : StateSpace.IsInner B') (u : StateSpace α hα S) (v : StateSpace α hα S') :
    B' (Φ u) v = B u (Ψ v) := by
  have e := IsAmplitude₃.inner_apply_eq_of_reverse ((isAmplitude_iff_mapEquivThree _ _).1 hΦ)
    ((isAmplitude_iff_mapEquivThree _ _).1 hΨ) ((StateSpace.isInner_iff_isInner_three B).1 hB)
    ((StateSpace.isInner_iff_isInner_three B').1 hB') (StateSpace.equivThree hα S u)
    (StateSpace.equivThree hα S' v)
  simpa only [StateSpace.mapEquivThree_apply, LinearEquiv.symm_apply_apply] using e

/-- **The amplitude of a disjoint union is the tensor product of the amplitudes.**  Two states
`f₁` of `S₁` and `f₂` of `S₂` have exactly one product, a state of the disjoint union, and an
amplitude of the disjoint union of two bordisms sends the product of `f₁` and `f₂` to the
product of their images under amplitudes of the two bordisms. -/
theorem IsAmplitude.apply_sum {S₁ S₂ S₁' S₂' : ClosedOrientedManifold 2}
    {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'}
    {Φ₁ : StateSpace α hα S₁ →ₗ[ℂ] StateSpace α hα S₁'}
    {Φ₂ : StateSpace α hα S₂ →ₗ[ℂ] StateSpace α hα S₂'}
    {Φ : StateSpace α hα (S₁.sum S₂) →ₗ[ℂ] StateSpace α hα (S₁'.sum S₂')}
    (h₁ : IsAmplitude α hα W₁ Φ₁) (h₂ : IsAmplitude α hα W₂ Φ₂)
    (h : IsAmplitude α hα (W₁.sum W₂) Φ) (f₁ : StateSpace α hα S₁) (f₂ : StateSpace α hα S₂) :
    (∃! F, IsProductState F f₁ f₂) ∧
      ∀ F, IsProductState F f₁ f₂ → IsProductState (Φ F) (Φ₁ f₁) (Φ₂ f₂) := by
  obtain ⟨⟨F₃, hF₃, hu⟩, h3⟩ := IsAmplitude₃.apply_sum
    ((isAmplitude_iff_mapEquivThree _ _).1 h₁) ((isAmplitude_iff_mapEquivThree _ _).1 h₂)
    ((isAmplitude_iff_mapEquivThree _ _).1 h) (StateSpace.equivThree hα S₁ f₁)
    (StateSpace.equivThree hα S₂ f₂)
  refine ⟨⟨(StateSpace.equivThree hα (S₁.sum S₂)).symm F₃, hF₃, fun F hF => ?_⟩,
    fun F hF τ y₁ y₂ => ?_⟩
  · rw [LinearEquiv.eq_symm_apply]
    exact hu (StateSpace.equivThree hα (S₁.sum S₂) F) hF
  · have e := h3 (StateSpace.equivThree hα (S₁.sum S₂) F) hF τ y₁ y₂
    rw [StateSpace.mapEquivThree_apply, StateSpace.mapEquivThree_apply,
      StateSpace.mapEquivThree_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at e
    exact e

/-- **Bending the outgoing end to the incoming side gives the matrix coefficients.**  A bordism
`W` from `S` to `S'` is, with the same oriented manifold and the same collars, a bordism from
the disjoint union of `S'` with the opposite orientation and `S` to the empty surface, and an
amplitude `Ψ` of this bent bordism is a linear form.  A state `u` of `S'` has a conjugate, the
state `u' (τ, y) = conj (u (τ, -y))` of `S'` with the opposite orientation, and on every
product of `u'` and a state `v` of `S` the form `Ψ` takes the value `(u, Φ v)`: the hermitian
form of `u` and the image of `v` under an amplitude `Φ` of `W`. -/
theorem IsAmplitude.bendOut_apply_of_isProductState {W : BordismB S S'}
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    {Ψ : StateSpace α hα (S'.reverse.sum S) →ₗ[ℂ]
      StateSpace α hα (ClosedOrientedManifold.empty 2)}
    (hΦ : IsAmplitude α hα W Φ) (hΨ : IsAmplitude α hα W.bendOut Ψ)
    {B' : StateSpace α hα S' → StateSpace α hα S' → ℂ} (hB' : StateSpace.IsInner B')
    (u : StateSpace α hα S') (v : StateSpace α hα S) :
    ∃ u' : StateSpace α hα S'.reverse, (∀ τ y, u' τ y = conj (u τ (-y))) ∧
      ∀ F, IsProductState F u' v → ∀ τ, Ψ F τ 0 = B' u (Φ v) := by
  obtain ⟨u₃, hu₃, h3⟩ := IsAmplitude₃.bendOut_apply_of_isProductState
    ((isAmplitude_iff_mapEquivThree _ _).1 hΦ) ((isAmplitude_iff_mapEquivThree _ _).1 hΨ)
    ((StateSpace.isInner_iff_isInner_three B').1 hB') (StateSpace.equivThree hα S' u)
    (StateSpace.equivThree hα S v)
  refine ⟨(StateSpace.equivThree hα S'.reverse).symm u₃, hu₃, fun F hF τ => ?_⟩
  have e := h3 (StateSpace.equivThree hα (S'.reverse.sum S) F) hF τ
  simpa only [StateSpace.mapEquivThree_apply, LinearEquiv.symm_apply_apply,
    StateSpace.equivThree_apply] using e

/-- **The bent cylinder is the hermitian form.**  The cylinder over `S` with its outgoing end
bent to the incoming side is a bordism from the disjoint union of `S` with the opposite
orientation and `S` to the empty surface.  Its amplitude sends every product of the conjugate
`u' (τ, y) = conj (u (τ, -y))` of a state `u` of `S` and a state `v` of `S` to the hermitian
form `(u, v)`. -/
theorem IsAmplitude.bendOut_cylinder_apply
    {Ψ : StateSpace α hα (S.reverse.sum S) →ₗ[ℂ]
      StateSpace α hα (ClosedOrientedManifold.empty 2)}
    (hΨ : IsAmplitude α hα (BordismB.cylinder S).bendOut Ψ)
    {B : StateSpace α hα S → StateSpace α hα S → ℂ} (hB : StateSpace.IsInner B)
    (u v : StateSpace α hα S) :
    ∃ u' : StateSpace α hα S.reverse, (∀ τ y, u' τ y = conj (u τ (-y))) ∧
      ∀ F, IsProductState F u' v → ∀ τ, Ψ F τ 0 = B u v :=
  ((isAmplitude_cylinder_iff LinearMap.id).2 rfl).bendOut_apply_of_isProductState hΨ hB u v

end Laws

section Torus

variable [Finite G]

open Manifold.FlatTorus

/-- **The untwisted invariant of a torus, in every dimension.**  For a finite commutative group
`A` the invariant of the torus `ℝ^(m + 1) / ℤ^(m + 1)` is `|A| ^ m`: the fundamental group is
`ℤ^(m + 1)`, there are `|A| ^ (m + 1)` homomorphisms to `A`, and the sum is divided by `|A|`.
For the circle, `m = 0`, the invariant is `1`. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_iff {A : Type*} [CommGroup A] [Finite A]
    (m : ℕ) (z : ℂ) :
    IsDijkgraafWittenInvariant (G := A) (1 : (Fin (m + 1) → A) → Circle)
        (isMulCocycleOf_one 1 (m + 1)) (Manifold.FlatTorus.orientation (m + 1)) z ↔
      z = (Nat.card A : ℂ) ^ m := by
  have := pathConnectedSpace (m + 1)
  have h : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [isDijkgraafWittenInvariant_one_iff (isFundamentalCycle_cubeCycle m)
    (singularChainBoundary_cubeCycle m) 0, card_monoidHom_fundamentalGroup, Nat.cast_pow,
    pow_succ, ← mul_assoc, mul_comm _ ((Nat.card A : ℂ) ^ m), mul_assoc, inv_mul_cancel₀ h,
    mul_one]

/-- **The untwisted invariant of the three-dimensional torus** `ℝ³ / ℤ³`, for a commutative
group `A`, is the square of the order of `A`. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_three_iff {A : Type*} [CommGroup A] (z : ℂ) :
    IsDijkgraafWittenInvariant (G := A) (1 : (Fin 3 → A) → Circle) (isMulCocycleOf_one 1 3)
        (Manifold.FlatTorus.orientation 3) z ↔ z = (Nat.card A : ℂ) ^ 2 :=
  (isDijkgraafWittenInvariant_iff_three _ z).trans
    (isDijkgraafWittenInvariant₃_one_flatTorus_three_iff z)

/-- **The untwisted invariant of the two-dimensional torus for a group which is not
commutative.**  For the symmetric group on three letters the invariant of the torus `ℝ² / ℤ²`,
for a cocycle of degree two, is `3`: the `18` pairs of commuting permutations divided by the
order `6`, the number of the conjugacy classes of the group. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_two_perm_three_iff (z : ℂ) :
    IsDijkgraafWittenInvariant (G := Equiv.Perm (Fin 3))
        (1 : (Fin 2 → Equiv.Perm (Fin 3)) → Circle) (isMulCocycleOf_one 1 2)
        (Manifold.FlatTorus.orientation 2) z ↔ z = 3 := by
  have := pathConnectedSpace 2
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [isDijkgraafWittenInvariant_one_iff (isFundamentalCycle_cubeCycle 1)
    (singularChainBoundary_cubeCycle 1) 0, card_monoidHom_fundamentalGroup_two,
    card_commutingPairs_perm_three, hcard]
  norm_num

/-- **The untwisted invariant of the two-dimensional torus is the number of the conjugacy
classes** of the group, for every finite group: the homomorphisms from the fundamental group
`ℤ²` are the pairs of commuting elements, `|G|` times the number of the conjugacy classes of
them, and the sum is divided by the order of `G`. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_two_iff (z : ℂ) :
    IsDijkgraafWittenInvariant (G := G) (1 : (Fin 2 → G) → Circle) (isMulCocycleOf_one 1 2)
        (Manifold.FlatTorus.orientation 2) z ↔ z = (Nat.card (ConjClasses G) : ℂ) := by
  have := pathConnectedSpace 2
  have h : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcard : Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} =
      Nat.card (ConjClasses G) * Nat.card G := card_comm_eq_card_conjClasses_mul_card G
  rw [isDijkgraafWittenInvariant_one_iff (isFundamentalCycle_cubeCycle 1)
    (singularChainBoundary_cubeCycle 1) 0, card_monoidHom_fundamentalGroup_two, hcard,
    Nat.cast_mul, mul_comm (Nat.card (ConjClasses G) : ℂ), inv_mul_cancel_left₀ h]

/-- **The untwisted invariant of the three-dimensional torus for a group which is not
commutative.**  For the symmetric group on three letters the invariant of the torus `ℝ³ / ℤ³`
is `8`: the fundamental group is `ℤ³`, its homomorphisms to the group are the `48` triples of
permutations which commute with each other, and the sum is divided by the order `6`. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_three_perm_three_iff (z : ℂ) :
    IsDijkgraafWittenInvariant (G := Equiv.Perm (Fin 3))
        (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle) (isMulCocycleOf_one 1 3)
        (Manifold.FlatTorus.orientation 3) z ↔ z = 8 :=
  (isDijkgraafWittenInvariant_iff_three _ z).trans
    (isDijkgraafWittenInvariant₃_one_flatTorus_three_perm_three_iff z)

/-- **The invariant of the three-dimensional torus is the dimension of the state space of the
two-dimensional torus**, in the untwisted theory of a finite commutative group.  The torus
`ℝ³ / ℤ³` is the cylinder over the torus `ℝ² / ℤ²` with its two ends glued to each other; the
gluing law along a surface which does not separate asks for the trace of the amplitude of the
cylinder, the identity: the dimension of the state space.  Both numbers are `|A|²`. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_three_iff_finrank {A : Type*} [CommGroup A]
    [Finite A] (z : ℂ) :
    IsDijkgraafWittenInvariant (G := A) (1 : (Fin 3 → A) → Circle) (isMulCocycleOf_one 1 3)
        (Manifold.FlatTorus.orientation 3) z ↔
      z = (Module.finrank ℂ (StateSpace (1 : (Fin 3 → A) → Circle) (isMulCocycleOf_one 1 3)
        BordismB.flatTorus) : ℂ) := by
  rw [StateSpace.finrank_flatTorus_of_one_of_commGroup,
    isDijkgraafWittenInvariant_one_flatTorus_three_iff, Nat.cast_pow]

/-- **The same for a group which is not commutative**: for the symmetric group on three letters
the untwisted invariant of the torus `ℝ³ / ℤ³` is the dimension of the state space of the torus
`ℝ² / ℤ²`.  Both numbers are `8`: the `48` triples of commuting permutations divided by the
order `6`, and the number of the classes of pairs of commuting permutations under
conjugation. -/
theorem isDijkgraafWittenInvariant_one_flatTorus_three_perm_three_iff_finrank (z : ℂ) :
    IsDijkgraafWittenInvariant (G := Equiv.Perm (Fin 3))
        (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle) (isMulCocycleOf_one 1 3)
        (Manifold.FlatTorus.orientation 3) z ↔
      z = (Module.finrank ℂ (StateSpace (1 : (Fin 3 → Equiv.Perm (Fin 3)) → Circle)
        (isMulCocycleOf_one 1 3) BordismB.flatTorus) : ℂ) := by
  rw [StateSpace.finrank_flatTorus_of_one_perm_three,
    isDijkgraafWittenInvariant_one_flatTorus_three_perm_three_iff, Nat.cast_ofNat]

/-- **The twisted invariant of the three-dimensional torus.**  For the group `(ℤ / 2)³` and the
cocycle `(-1) ^ (a₁ b₂ c₃)` the number `22` is a Dijkgraaf–Witten invariant of the torus
`ℝ³ / ℤ³`: of the `512` homomorphisms from `ℤ³` the `168` surjective ones have the action `-1`
on the cube and the others the action `1`, and `(344 - 168) / 8 = 22`. -/
theorem isDijkgraafWittenInvariant_flatTorus_three :
    IsDijkgraafWittenInvariant
      (fun g : Fin 3 → Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) =>
        ZMod.toCircle ((g 0).toAdd.1 * (g 1).toAdd.2.1 * (g 2).toAdd.2.2))
      TrilinearCocycle.isMulCocycle₃_cocycle.isMulCocycleOf
      (Manifold.FlatTorus.orientation 3) 22 :=
  (isDijkgraafWittenInvariant_iff_three _ _).2 isDijkgraafWittenInvariant₃_flatTorus_three

/-- The twisted invariant of the three-dimensional torus, as a bordism from the empty surface to
itself, is `22`. -/
theorem isDijkgraafWittenInvariant_closedFlatTorus :
    IsDijkgraafWittenInvariant
      (fun g : Fin 3 → Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) =>
        ZMod.toCircle ((g 0).toAdd.1 * (g 1).toAdd.2.1 * (g 2).toAdd.2.2))
      TrilinearCocycle.isMulCocycle₃_cocycle.isMulCocycleOf
      (BordismB.closedFlatTorus 2).orientation 22 :=
  (isDijkgraafWittenInvariant_iff_three _ _).2 isDijkgraafWittenInvariant₃_closedFlatTorus

/-- **The amplitude of the three-dimensional torus, twisted.**  For the group `(ℤ / 2)³` and the
cocycle `(-1) ^ (a₁ b₂ c₃)`, the multiplication by `22` is the amplitude of the torus
`ℝ³ / ℤ³`, a bordism from the empty surface to itself, and no other linear map is. -/
theorem isAmplitude_closedFlatTorus_iff
    {α : (Fin 3 → Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) → Circle}
    (hα : IsMulCocycleOf (1 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* MulAut Circle) α)
    (h : ∀ g, α g = ZMod.toCircle ((g 0).toAdd.1 * (g 1).toAdd.2.1 * (g 2).toAdd.2.2))
    (Φ : StateSpace α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace α hα (ClosedOrientedManifold.empty 2)) :
    IsAmplitude α hα (BordismB.closedFlatTorus 2) Φ ↔ Φ = (22 : ℂ) • LinearMap.id := by
  obtain rfl : α = fun g => ZMod.toCircle ((g 0).toAdd.1 * (g 1).toAdd.2.1 * (g 2).toAdd.2.2) :=
    funext h
  exact isAmplitude_iff_eq_smul isDijkgraafWittenInvariant_closedFlatTorus Φ

end Torus

section GluingDegree

variable [Finite G]

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S S' S'' : ClosedOrientedManifold d}

/-- **The gluing law in every dimension.**  If the bordism `X` is glued from `W₁` and `W₂` along
their common end, then the composite of an amplitude of `W₁` and an amplitude of `W₂` is the
amplitude of `X`: a flat bundle on `X` is a pair of flat bundles on the two pieces with the
same restriction to the seam, its action is the product of the two actions, and the integral
over the bundles on `X` is the iterated integral. -/
theorem IsAmplitude.comp_of_isGluing {W₁ : BordismB S S'} {W₂ : BordismB S' S''}
    {X : BordismB S S''} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (hX : IsGluing W₁ W₂ X j₁ j₂) {Φ₁ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    {Φ₂ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα S''} (h₁ : IsAmplitude α hα W₁ Φ₁)
    (h₂ : IsAmplitude α hα W₂ Φ₂) : IsAmplitude α hα X (Φ₂ ∘ₗ Φ₁) := by
  intro f τ w y y'' hw hy hy'' hbd
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w₁, hw₁, hb₁⟩ := W₁.exists_isFundamentalCycle_boundary_eq hy hy'
  obtain ⟨w₂, hw₂, hb₂⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy' hy''
  obtain ⟨hwX, hbX⟩ := hX.isFundamentalCycle hw₁ hw₂ hb₁ hb₂
  obtain ⟨b, hb⟩ := X.exists_boundary_eq_sub hwX hw (hbX.trans hbd.symm)
  -- the action of a bundle on the gluing is the product of the actions on the pieces
  have hphase : ∀ ρ : PathTransport X.carrier G, chainPhase (ρ.cochain α) w =
      chainPhase ((ρ.comap hX.left).cochain α) w₁ *
        chainPhase ((ρ.comap hX.right).cochain α) w₂ := by
    intro ρ
    have e : w = HAdd.hAdd (β := singularChain X.carrier (d + 1))
        (singularChainPush (d + 1) hX.left w₁ + singularChainPush (d + 1) hX.right w₂)
        (singularChainBoundary X.carrier (d + 2) b) := by
      rw [hb]
      change w = singularChainPush (d + 1) hX.left w₁ + singularChainPush (d + 1) hX.right w₂ +
        (w - (singularChainPush (d + 1) hX.left w₁ + singularChainPush (d + 1) hX.right w₂))
      abel
    have e₁ : (ρ.cochain α) ∘ singularSimplexMap (d + 1) hX.left = (ρ.comap hX.left).cochain α :=
      rfl
    have e₂ : (ρ.cochain α) ∘ singularSimplexMap (d + 1) hX.right =
        (ρ.comap hX.right).cochain α := rfl
    rw [e, chainPhase_add_right, chainPhase_add_right, chainPhase_singularChainPush,
      chainPhase_singularChainPush, e₁, e₂, chainPhase_cochain_boundary hα, mul_one]
  have hin : ∀ ρ : PathTransport X.carrier G,
      ρ.comap X.inEnd = (ρ.comap hX.left).comap W₁.inEnd := by
    intro ρ
    rw [← PathTransport.comap_comp]
    congr 1
    exact ContinuousMap.ext fun x => (hX.inCollar_zero x).symm
  -- the integrand on the two pieces
  let F : PathTransport W₁.carrier G → PathTransport W₂.carrier G → ℂ := fun ρ₁ ρ₂ =>
    (chainPhase (ρ₂.cochain α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
  have hF : ∀ (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
      (k₁ : W₁.carrier → G) (k₂ : W₂.carrier → G),
      ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd → ρ₂.comap W₂.outEnd = τ →
      (∀ y, k₁ (W₁.outEnd y) = k₂ (W₂.inEnd y)) → (∀ z, k₂ (W₂.outEnd z) = 1) →
      F (ρ₁.gauge k₁) (ρ₂.gauge k₂) = F ρ₁ ρ₂ := by
    intro ρ₁ ρ₂ k₁ k₂ h₁₂ _ hk hk₂
    have g₁ := amplitude_integrand_gauge_eq_prism_mul hα W₁ f w₁ y y' hy hb₁ ρ₁ k₁
    -- the action on the second piece
    have g₂ : (chainPhase ((ρ₂.gauge k₂).cochain α) w₂ : ℂ) =
        (chainPhase (ρ₂.cochain α) w₂ : ℂ) /
          (chainPhase ((ρ₂.comap W₂.inEnd).prism α (k₂ ∘ W₂.inEnd)) y' : ℂ) := by
      have e2 : (ρ₂.prism α k₂) ∘ singularSimplexMap d W₂.inEnd =
          (ρ₂.comap W₂.inEnd).prism α (k₂ ∘ W₂.inEnd) := rfl
      have e3 : (ρ₂.prism α k₂) ∘ singularSimplexMap d W₂.outEnd =
          (ρ₂.comap W₂.outEnd).prism α (fun _ => 1) := by
        have e : (k₂ ∘ W₂.outEnd) = fun _ => 1 := funext hk₂
        change (ρ₂.comap W₂.outEnd).prism α (k₂ ∘ W₂.outEnd) = _
        rw [e]
      rw [ρ₂.cochain_gauge hα k₂, chainPhase_add_left, chainPhase_singularCoboundary, hb₂,
        chainPhase_sub_right, chainPhase_singularChainPush, chainPhase_singularChainPush, e2,
        e3, chainPhase_prism_fun_one hα _ (Manifold.IsFundamentalCycle.boundary_eq_zero hy'')]
      simp only [one_div, Circle.coe_mul, Circle.coe_inv]
      rw [div_eq_mul_inv]
    have hk' : k₁ ∘ W₁.outEnd = k₂ ∘ W₂.inEnd := funext hk
    change (chainPhase ((ρ₂.gauge k₂).cochain α) w₂ : ℂ) *
        ((chainPhase ((ρ₁.gauge k₁).cochain α) w₁ : ℂ) *
          f ((ρ₁.gauge k₁).comap W₁.inEnd) y) = _
    rw [g₁, g₂, h₁₂, hk']
    have hne : ((chainPhase ((ρ₂.comap W₂.inEnd).prism α (k₂ ∘ W₂.inEnd)) y' : Circle) : ℂ) ≠
        0 := Circle.coe_ne_zero _
    change _ = (chainPhase (ρ₂.cochain α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
    field_simp
  have key := hX.bundleIntegral_eq_bundleIntegral_bundleIntegral τ F hF
  -- the left side
  rw [LinearMap.comp_apply, h₂ (Φ₁ f) τ w₂ y' y'' hw₂ hy' hy'' hb₂]
  have hL : ∀ ρ₂ : PathTransport W₂.carrier G,
      (chainPhase (ρ₂.cochain α) w₂ : ℂ) * (Φ₁ f) (ρ₂.comap W₂.inEnd) y' =
        bundleIntegral (Set.range W₁.outEnd) {ρ₁ | ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd}
          fun ρ₁ => F ρ₁ ρ₂ := by
    intro ρ₂
    rw [h₁ f (ρ₂.comap W₂.inEnd) w₁ y y' hw₁ hy hy' hb₁, mul_comm,
      ← bundleIntegral_mul_const]
    congr 1
    funext ρ₁
    change _ = (chainPhase (ρ₂.cochain α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
    ring
  simp only [hL]
  rw [← key]
  congr 1
  funext ρ
  change (chainPhase ((ρ.comap hX.right).cochain α) w₂ : ℂ) *
    ((chainPhase ((ρ.comap hX.left).cochain α) w₁ : ℂ) *
      f ((ρ.comap hX.left).comap W₁.inEnd) y) = _
  rw [hphase ρ, hin ρ, Circle.coe_mul]
  ring

end GluingDegree

section Closedness

variable {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- A fundamental cycle of a closed oriented manifold with a point is not the zero chain, in
every dimension, zero included. -/
theorem isEmpty_of_isFundamentalCycle_zero {S : ClosedOrientedManifold d}
    (h : Manifold.IsFundamentalCycle S.orientation (0 : singularChain S.carrier d)) :
    IsEmpty S.carrier := by
  refine ⟨fun x => ?_⟩
  cases d with
  | zero =>
    have e := linearCombination_ite_of_isFundamentalCycle S h x
    rw [map_zero] at e
    split_ifs at e
    omega
  | succ m => exact h.ne_zero (x := x) BoundarylessManifold.isInteriorPoint rfl

/-- **Only closed manifolds have an invariant: the boundary is empty.**  If a bordism, a compact
manifold whose boundary is formed by its two ends, has an invariant, then both ends are without
points: the cycles of the components have no boundary, and the boundary of a fundamental cycle
is a fundamental cycle of the outgoing end minus one of the incoming end. -/
theorem IsDijkgraafWittenInvariant.isEmpty_ends {S S' : ClosedOrientedManifold d}
    {W : BordismB S S'} {z : ℂ} (h : IsDijkgraafWittenInvariant α hα W.orientation z) :
    IsEmpty S.carrier ∧ IsEmpty S'.carrier := by
  obtain ⟨x, w, -, -, hb, hw, -⟩ := h
  have hb₀ : singularChainBoundary W.carrier (d + 1) (∑ᶠ c, w c) = 0 :=
    finsum_induction (fun v => singularChainBoundary W.carrier (d + 1) v = 0) (map_zero _)
      (fun u v hu hv => by rw [map_add, hu, hv, add_zero]) hb
  obtain ⟨y, y', hy, hy', hyy'⟩ := W.exists_isFundamentalCycle_ends hw
  have e : singularChainPush d W.outEnd y' = singularChainPush d W.inEnd y :=
    sub_eq_zero.1 (hyy'.symm.trans hb₀)
  have hinj : Function.Injective W.inEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_inCollar hab)).2
  have hinj' : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  have hdisj : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
    W.disjoint_range.mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
  rw [singularChainPush_eq_zero_of_disjoint_range hinj hdisj e.symm] at hy
  rw [singularChainPush_eq_zero_of_disjoint_range hinj' hdisj.symm e] at hy'
  exact ⟨isEmpty_of_isFundamentalCycle_zero hy, isEmpty_of_isFundamentalCycle_zero hy'⟩

/-- A manifold with non-empty boundary has no invariant, so in particular none which depends on
the choice of a relative cycle. -/
theorem not_isDijkgraafWittenInvariant_of_boundary_nonempty {S S' : ClosedOrientedManifold d}
    (W : BordismB S S') (hW : Nonempty S.carrier ∨ Nonempty S'.carrier) (z : ℂ) :
    ¬ IsDijkgraafWittenInvariant α hα W.orientation z := fun h =>
  hW.elim (fun ⟨a⟩ => h.isEmpty_ends.1.false a) (fun ⟨a⟩ => h.isEmpty_ends.2.false a)

/-- The interval, the cylinder over the positive point, is compact with non-empty boundary and
has no invariant, for any group and any cocycle. -/
theorem not_isDijkgraafWittenInvariant_cylinder_point {α : (Fin (0 + 1) → G) → Circle}
    {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} (z : ℂ) :
    ¬ IsDijkgraafWittenInvariant α hα (BordismB.cylinder point).orientation z :=
  not_isDijkgraafWittenInvariant_of_boundary_nonempty _
    (Or.inl ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩) z

/-- **A compact manifold has an invariant exactly when it is closed**, for a finite group: both
ends of the bordism are without points. -/
theorem exists_isDijkgraafWittenInvariant_iff_isEmpty_ends [Finite G]
    {S S' : ClosedOrientedManifold d} (W : BordismB S S') :
    (∃ z : ℂ, IsDijkgraafWittenInvariant α hα W.orientation z) ↔
      IsEmpty S.carrier ∧ IsEmpty S'.carrier :=
  ⟨fun ⟨_, h⟩ => h.isEmpty_ends,
    fun ⟨_, _⟩ => exists_isDijkgraafWittenInvariant_of_isEmpty W⟩

/-- **A manifold with an invariant is compact**: it has a fundamental cycle, a finite chain. -/
theorem IsDijkgraafWittenInvariant.compactSpace {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [T2Space M] {o : Manifold.Orientation I M} {z : ℂ}
    (h : IsDijkgraafWittenInvariant α hα o z) : CompactSpace M := by
  obtain ⟨x, w, -, -, -, hw, -⟩ := h
  exact hw.compactSpace

end Closedness

end FiniteGauge
