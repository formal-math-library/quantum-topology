/-
Path transports on simply connected spaces: one class under gauge transformations, without
holonomy of the prism phases.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Covering.GaugeGroup
import Canon.Lemmas.FiniteGauge.TransgressionPhase
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Path transports on simply connected spaces

On a simply connected space every path transport with values in a group `G` is a gauge
transform of the trivial one, the gauge function being unique up to a constant factor on the
left.  For a group `3`-cocycle the prism cochain of a gauge transformation that fixes a path
transport then vanishes on every singular `2`-cycle: the flat bundle on a simply connected
surface has automorphisms, but they act trivially on its line.

* `PathTransport.trivial X G`: the trivial path transport.
* `PathTransport.exists_eq_trivial_gauge`: on a simply connected space every path transport is
  a gauge transform of the trivial one.
* `PathTransport.trivial_gauge_eq_iff`: two gauge functions give the same transform of the
  trivial path transport exactly when they differ by a constant factor on the left.
* `AlgebraicTopology.linearCombination_const_eq_zero_of_boundary_eq_zero`: a constant singular
  `2`-cochain vanishes on `2`-cycles.
* `PathTransport.cocycle_one_one_one`, `PathTransport.cochain₃_trivial`: a group `3`-cocycle is
  `1` at the unit, so the cochain of the trivial path transport vanishes.
* `PathTransport.linearCombination_prism₃_mul`: on a `2`-cycle the values of the prism cochains
  of two successive gauge transformations add up to that of their product.
* `PathTransport.linearCombination_trivial_prism₃_eq`: the value of the prism cochain of the
  trivial path transport on a `2`-cycle depends only on the gauge transform.
* `PathTransport.linearCombination_prism₃_eq_zero_of_gauge_eq`: on a simply connected space
  the prism cochain of a gauge transformation that fixes a path transport vanishes on
  `2`-cycles.
-/

open AlgebraicTopology

universe u v w

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {A : Type w} [AddCommGroup A]

/-- The coboundary of a constant singular `1`-cochain is the constant `2`-cochain with the same
value: a triangle has three edges, with the signs `+`, `-`, `+`. -/
theorem singularCoboundary_one_const (k : A) :
    singularCoboundary ℤ X A 1 (fun _ => k) = fun _ => k := by
  funext s
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
  simp

/-- A constant singular `2`-cochain vanishes on every singular `2`-cycle. -/
theorem linearCombination_const_eq_zero_of_boundary_eq_zero (k : A) {z : singularChain X 2}
    (hz : singularChainBoundary X 2 z = 0) :
    Finsupp.linearCombination ℤ (fun _ => k) z = 0 := by
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 1
    (fun _ => k : singularCochain X A 1) z
  rw [singularCoboundary_one_const, hz, map_zero] at h
  exact h

end AlgebraicTopology

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

variable (X G) in
/-- The trivial path transport: every path is sent to the unit of the group. -/
def trivial : PathTransport X G where
  toFun _ := 1
  map_trans _ _ := (mul_one 1).symm
  map_homotopic _ := rfl

/-- The trivial path transport sends every path to the unit. -/
@[simp]
theorem trivial_toFun {x y : X} (γ : Path x y) : (trivial X G).toFun γ = 1 :=
  rfl

/-- The gauge transform of the trivial path transport by `h` sends a path from `x` to `y` to
`(h x)⁻¹ * h y`. -/
theorem trivial_gauge_toFun (h : X → G) {x y : X} (γ : Path x y) :
    ((trivial X G).gauge h).toFun γ = (h x)⁻¹ * h y := by
  rw [gauge_toFun, trivial_toFun, mul_one]

/-- A constant gauge transformation does not change the trivial path transport. -/
theorem trivial_gauge_const (c : G) : (trivial X G).gauge (fun _ => c) = trivial X G :=
  ext' fun γ => by rw [trivial_gauge_toFun, inv_mul_cancel, trivial_toFun]

/-- On a simply connected space every path transport is a gauge transform of the trivial one:
there is a function `h` to the group such that the transport of every path from `x` to `y` is
`(h x)⁻¹ * h y`. -/
theorem exists_eq_trivial_gauge [SimplyConnectedSpace X] (τ : PathTransport X G) :
    ∃ h : X → G, τ = (trivial X G).gauge h := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨fun y => τ.toFun (PathConnectedSpace.somePath x₀ y), ext' fun {x y} γ => ?_⟩
  rw [trivial_gauge_toFun, eq_inv_mul_iff_mul_eq, ← τ.map_trans]
  exact τ.map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)

/-- Two gauge transforms of the trivial path transport on a path-connected space agree exactly
when the two gauge functions differ by a constant factor on the left. -/
theorem trivial_gauge_eq_iff [PathConnectedSpace X] (h h' : X → G) :
    (trivial X G).gauge h = (trivial X G).gauge h' ↔ ∃ c : G, ∀ x, h' x = c * h x := by
  constructor
  · intro e
    obtain ⟨x₀⟩ : Nonempty X := inferInstance
    refine ⟨h' x₀ * (h x₀)⁻¹, fun x => ?_⟩
    have := congrArg (fun ρ : PathTransport X G => ρ.toFun (PathConnectedSpace.somePath x₀ x)) e
    simp only [trivial_gauge_toFun] at this
    rw [mul_assoc, this, mul_inv_cancel_left]
  · rintro ⟨c, hc⟩
    refine ext' fun {x y} γ => ?_
    rw [trivial_gauge_toFun, trivial_gauge_toFun, hc x, hc y]
    group

/-- On a path-connected space the gauge transformations that fix the trivial path transport
are the constant functions. -/
theorem trivial_gauge_eq_self_iff [PathConnectedSpace X] (k : X → G) :
    (trivial X G).gauge k = trivial X G ↔ ∃ c : G, k = fun _ => c := by
  have h1 : (trivial X G).gauge k = trivial X G ↔
      (trivial X G).gauge (fun _ => 1) = (trivial X G).gauge k := by
    rw [(trivial X G).gauge_one]
    exact eq_comm
  rw [h1, trivial_gauge_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun x => by rw [hc x, mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun _ => (mul_one c).symm⟩

section Prism

variable {A : Type w} [CommGroup A]

/-- A group `3`-cocycle has the value `1` at the unit. -/
theorem cocycle_one_one_one {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) : ω 1 1 1 = 1 := by
  have h := hω 1 1 1 1
  simp only [mul_one] at h
  exact mul_eq_left.1 h.symm

/-- For a group `3`-cocycle the singular cochain of the trivial path transport vanishes. -/
theorem cochain₃_trivial {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) :
    (trivial X G).cochain₃ ω = 0 := by
  funext s
  change Additive.ofMul (ω 1 1 1) = 0
  rw [cocycle_one_one_one hω, ofMul_one]

/-- The prism cochain between the trivial path transport and its transform by a constant gauge
function is constant. -/
theorem trivial_prism₃_const (ω : G → G → G → A) (c : G) :
    (trivial X G).prism₃ ω (fun _ => c) = fun _ => prismTerm ω 1 1 c c c :=
  rfl

/-- The values on a singular `2`-cycle `z` of the prism cochains of two successive gauge
transformations add up to the value of the prism cochain of their product, for a group
`3`-cocycle. -/
theorem linearCombination_prism₃_mul (τ : PathTransport X G) {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (h k : X → G) {z : singularChain X 2} (hz : singularChainBoundary X 2 z = 0) :
    Finsupp.linearCombination ℤ (τ.prism₃ ω fun x => h x * k x) z =
      Finsupp.linearCombination ℤ (τ.prism₃ ω h) z +
        Finsupp.linearCombination ℤ ((τ.gauge h).prism₃ ω k) z := by
  have key := congrArg (fun φ : singularCochain X (Additive A) 2 =>
    Finsupp.linearCombination ℤ φ z) (τ.prism₃_add_prism₃_gauge hω h k)
  simp only [Finsupp.linearCombination_apply, Pi.add_apply, Pi.sub_apply, smul_add, smul_sub,
    Finsupp.sum_add, Finsupp.sum_sub] at key
  simp only [← Finsupp.linearCombination_apply] at key
  rw [linearCombination_singularCoboundary_eq, hz, map_zero, sub_zero] at key
  exact key.symm

/-- On a path-connected space, the prism cochains between the trivial path transport and one of
its gauge transforms, written with two gauge functions, take the same value on every singular
`2`-cycle, for a group `3`-cocycle. -/
theorem linearCombination_trivial_prism₃_eq [PathConnectedSpace X] {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    {h h' : X → G} (e : (trivial X G).gauge h = (trivial X G).gauge h')
    {z : singularChain X 2} (hz : singularChainBoundary X 2 z = 0) :
    Finsupp.linearCombination ℤ ((trivial X G).prism₃ ω h) z =
      Finsupp.linearCombination ℤ ((trivial X G).prism₃ ω h') z := by
  obtain ⟨c, hc⟩ := (trivial_gauge_eq_iff h h').1 e
  obtain rfl : h' = fun x => c * h x := funext hc
  rw [linearCombination_prism₃_mul _ hω _ _ hz, trivial_gauge_const, trivial_prism₃_const,
    linearCombination_const_eq_zero_of_boundary_eq_zero _ hz, zero_add]

/-- On a simply connected space, the prism cochain of a gauge transformation that fixes a path
transport vanishes on every singular `2`-cycle, for every group `3`-cocycle. -/
theorem linearCombination_prism₃_eq_zero_of_gauge_eq [SimplyConnectedSpace X]
    (τ : PathTransport X G) {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    {k : X → G} (e : τ.gauge k = τ) {z : singularChain X 2}
    (hz : singularChainBoundary X 2 z = 0) :
    Finsupp.linearCombination ℤ (τ.prism₃ ω k) z = 0 := by
  obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
  rw [gauge_gauge] at e
  have h1 := linearCombination_trivial_prism₃_eq hω e.symm hz
  rw [linearCombination_prism₃_mul _ hω _ _ hz] at h1
  exact add_eq_left.1 h1.symm

end Prism

end PathTransport
