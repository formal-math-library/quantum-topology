/-
The choices in the state spaces and the amplitudes of Dijkgraaf–Witten theory are harmless.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.FiniteGauge.StateSpaceThree
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.TransgressionPhase
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# The choices in the amplitudes of Dijkgraaf–Witten theory

The state spaces and the amplitudes of the gauge theory twisted by a `3`-cocycle are given by
sums over classes of path transports and by values on fundamental cycles.  This file proves that
the terms do not depend on the choices.

* `Manifold.IsFundamentalCycle.add_boundary`, `Manifold.IsFundamentalCycle.neg`: a fundamental
  cycle plus a boundary is a fundamental cycle, and its negative is one for the opposite
  orientation.
* `FiniteGauge.chainPhase_singularCoboundary`: Stokes' formula `⟨δφ, a⟩ = ⟨φ, ∂a⟩`.
* `FiniteGauge.chainPhase_prism₃_one`: for a cocycle, the prism cochain of the trivial gauge
  transformation has the value `1` on cycles.
* `FiniteGauge.bundleIntegral_eq_finsum_of_rep`: the integral over bundles of a gauge invariant
  function may be computed on any path transports that represent the classes.
* `FiniteGauge.amplitude_integrand_gauge`: the integrand of the amplitude of a bordism is
  invariant under the gauge transformations that are trivial on the outgoing end.
* `FiniteGauge.amplitude_integrand_filling`, `FiniteGauge.amplitude_integrand_out`: its behaviour
  under a change of the fundamental cycles by boundaries.
-/

open AlgebraicTopology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Adding the boundary of a chain to a fundamental cycle gives a fundamental cycle. -/
theorem IsFundamentalCycle.add_boundary {o : Orientation I M} {n : ℕ}
    {z : singularChain M (n + 1)} (hz : IsFundamentalCycle o z) (a : singularChain M (n + 2))
    {b : singularChain M (n + 1)} (hb : b = singularChainBoundary M (n + 2) a) :
    IsFundamentalCycle o (z + b) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · rw [map_add, hb, singularChainBoundary_singularChainBoundary, add_zero]
    exact h2
  · by_contra hG
    obtain ⟨p, e, t₀, τ, w, u, c, h4, h5, h6, h7, h8, h9, h10⟩ := h3 x hx
    refine hG ⟨p, e, t₀, τ, w + a, u, c, h4, h5, h6, h7, h8, h9, ?_⟩
    rw [map_add, h10, hb]
    abel

/-- The negative of a fundamental cycle is a fundamental cycle for the opposite orientation. -/
theorem IsFundamentalCycle.neg {o : Orientation I M} {n : ℕ} {z : singularChain M n}
    (hz : IsFundamentalCycle o z) : IsFundamentalCycle (-o) (-z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ h2
  · by_contra hG
    obtain ⟨p, b, t₀, τ, w, u, c, h4, h5, h6, h7, h8, h9, h10⟩ := h3 x hx
    refine hG ⟨p, b, t₀, τ, -w, -u, -c, h4, ?_, h6, h7, h8, Submodule.neg_mem _ h9, ?_⟩
    · rcases h5 with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact Or.inr ⟨hb.trans (neg_neg (o.toFun x)).symm, by rw [hc]⟩
      · exact Or.inl ⟨hb, by rw [hc, neg_neg]⟩
    · rw [map_neg, h10, Finsupp.single_neg]
      abel

end Manifold

namespace FiniteGauge

variable {G : Type*} [Group G]

section Phase

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The value of a cochain on a sum of chains is the product of the values. -/
theorem chainPhase_add_right (φ : singularCochain X (Additive Circle) n)
    (z z' : singularChain X n) : chainPhase φ (z + z') = chainPhase φ z * chainPhase φ z' := by
  unfold chainPhase
  rw [map_add, toMul_add]

/-- The value of a cochain on the zero chain is `1`. -/
theorem chainPhase_zero_right (φ : singularCochain X (Additive Circle) n) :
    chainPhase φ 0 = 1 := by
  unfold chainPhase
  rw [map_zero, toMul_zero]

/-- The value of a cochain on the negative of a chain is the inverse of the value. -/
theorem chainPhase_neg_right (φ : singularCochain X (Additive Circle) n)
    (z : singularChain X n) : chainPhase φ (-z) = (chainPhase φ z)⁻¹ := by
  unfold chainPhase
  rw [map_neg, toMul_neg]

/-- The value of a cochain on a difference of chains is the quotient of the values. -/
theorem chainPhase_sub_right (φ : singularCochain X (Additive Circle) n)
    (z z' : singularChain X n) : chainPhase φ (z - z') = chainPhase φ z / chainPhase φ z' := by
  unfold chainPhase
  rw [map_sub, toMul_sub]

/-- The value of a sum of cochains on a chain is the product of the values. -/
theorem chainPhase_add_left (φ ψ : singularCochain X (Additive Circle) n)
    (z : singularChain X n) : chainPhase (φ + ψ) z = chainPhase φ z * chainPhase ψ z := by
  unfold chainPhase
  rw [← toMul_add]
  congr 1
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    abel
  | single s c => simp [smul_add]

/-- The value of the zero cochain on a chain is `1`. -/
theorem chainPhase_zero_left (z : singularChain X n) :
    chainPhase (0 : singularCochain X (Additive Circle) n) z = 1 := by
  unfold chainPhase
  have h : Finsupp.linearCombination ℤ (0 : singularCochain X (Additive Circle) n) z = 0 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | single s c => simp
  rw [h, toMul_zero]

/-- The value of the negative of a cochain on a chain is the inverse of the value. -/
theorem chainPhase_neg_left (φ : singularCochain X (Additive Circle) n)
    (z : singularChain X n) : chainPhase (-φ) z = (chainPhase φ z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← chainPhase_add_left, neg_add_cancel, chainPhase_zero_left]

/-- Stokes' formula: the value of the coboundary of a cochain on a chain is the value of the
cochain on the boundary of the chain. -/
theorem chainPhase_singularCoboundary (φ : singularCochain X (Additive Circle) n)
    (a : singularChain X (n + 1)) :
    chainPhase (singularCoboundary ℤ X (Additive Circle) n φ) a =
      chainPhase φ (singularChainBoundary X (n + 1) a) := by
  unfold chainPhase
  congr 1
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single s c =>
    rw [Finsupp.linearCombination_single, singularCoboundary_apply_eq_sum]
    simp only [singularChainBoundary, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_smul,
      Finsupp.linearCombination_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]

/-- The value of a cochain on the image of a chain under a continuous map is the value of the
pulled back cochain on the chain. -/
theorem chainPhase_singularChainPush {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (φ : singularCochain Y (Additive Circle) n) (z : singularChain X n) :
    chainPhase φ (singularChainPush n f z) = chainPhase (φ ∘ singularSimplexMap n f) z := by
  unfold chainPhase
  rw [linearCombination_singularChainPush]

/-- For a `3`-cocycle, the prism cochain of the trivial gauge transformation has the value `1`
on every cycle. -/
theorem chainPhase_prism₃_one {α : G → G → G → Circle} (hα : groupCohomology.IsMulCocycle₃B α)
    (τ : PathTransport X G) (y : singularChain X 2) (hy : singularChainBoundary X 2 y = 0) :
    chainPhase (τ.prism₃ α fun _ => 1) y = 1 := by
  have h := τ.prism₃_add_prism₃_gauge hα (fun _ => 1) (fun _ => 1)
  rw [τ.gauge_one] at h
  simp only [mul_one] at h
  have h2 : τ.prism₃ α (fun _ => 1) =
      -singularCoboundary ℤ X (Additive Circle) 1 (τ.prismEdge₃ α (fun _ => 1) fun _ => 1) := by
    have h3 := congrArg (fun p => p - τ.prism₃ α (fun _ => 1)) h
    simp only [add_sub_cancel_right] at h3
    rw [h3]
    abel
  rw [h2, chainPhase_neg_left, chainPhase_singularCoboundary, hy, chainPhase_zero_right, inv_one]

end Phase

section Integral

variable {X : Type} [TopologicalSpace X]

/-- The gauge transformations that are `1` on `B` and leave `ρ` unchanged correspond, by
conjugation with `k`, to those that leave the gauge transform of `ρ` by `k` unchanged. -/
def stabilizerEquivGauge (B : Set X) (ρ : PathTransport X G) (k : X → G)
    (hk : ∀ x ∈ B, k x = 1) :
    {h : X → G // (∀ x ∈ B, h x = 1) ∧ ρ.gauge h = ρ} ≃
      {h : X → G // (∀ x ∈ B, h x = 1) ∧ (ρ.gauge k).gauge h = ρ.gauge k} where
  toFun h := ⟨fun x => (k x)⁻¹ * h.1 x * k x, fun x hx => by
      simp only [hk x hx, h.2.1 x hx, inv_one, mul_one], by
      rw [PathTransport.gauge_gauge]
      have e : (fun x => k x * ((k x)⁻¹ * h.1 x * k x)) = fun x => h.1 x * k x := by
        funext x
        group
      rw [e, ← PathTransport.gauge_gauge, h.2.2]⟩
  invFun h := ⟨fun x => k x * h.1 x * (k x)⁻¹, fun x hx => by
      simp only [hk x hx, h.2.1 x hx, inv_one, mul_one], by
      have h2 := h.2.2
      rw [PathTransport.gauge_gauge] at h2
      have e : ρ.gauge (fun x => k x * h.1 x * (k x)⁻¹) =
          ((ρ.gauge fun x => k x * h.1 x).gauge fun x => (k x)⁻¹) := by
        rw [PathTransport.gauge_gauge]
      rw [e, h2, PathTransport.gauge_gauge]
      simp only [mul_inv_cancel]
      exact ρ.gauge_one⟩
  left_inv h := by
    apply Subtype.ext
    funext x
    simp only
    group
  right_inv h := by
    apply Subtype.ext
    funext x
    simp only
    group

/-- The integral over bundles of a function that takes the same value on gauge equivalent path
transports does not depend on the path transports taken in the classes. -/
theorem bundleIntegral_eq_finsum_of_rep (B : Set X) (C : Set (PathTransport X G))
    (F : PathTransport X G → ℂ)
    (hF : ∀ (ρ : PathTransport X G) (k : X → G), ρ ∈ C → ρ.gauge k ∈ C → (∀ x ∈ B, k x = 1) →
      F (ρ.gauge k) = F ρ)
    (r : Quotient (gaugeSetoid B C) → C) (hr : ∀ c, Quotient.mk (gaugeSetoid B C) (r c) = c) :
    bundleIntegral B C F =
      ∑ᶠ c : Quotient (gaugeSetoid B C), F (r c).1 /
        (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ (r c).1.gauge k = (r c).1} : ℂ) := by
  unfold bundleIntegral
  refine finsum_congr fun c => ?_
  obtain ⟨k, hk, hρ⟩ : (gaugeSetoid B C).r c.out (r c) :=
    Quotient.exact ((Quotient.out_eq c).trans (hr c).symm)
  have e := Nat.card_congr (stabilizerEquivGauge B c.out.1 k hk)
  rw [← hρ] at e
  rw [e, hρ, hF c.out.1 k c.out.2 (hρ ▸ (r c).2) hk]

end Integral

section Amplitude

open BordismB

variable {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

/-- The integrand of the amplitude of a bordism is invariant under the gauge transformations
that are trivial on the outgoing end: the action changes by the values of the prism cochain on
the two ends, the state by its value on the incoming end, and on the outgoing end the value is
`1`. -/
theorem amplitude_integrand_gauge (hα : groupCohomology.IsMulCocycle₃B α) (W : BordismB S S')
    (f : StateSpace₃ α hα S) (w : singularChain W.carrier 3) (y : singularChain S.carrier 2)
    (y' : singularChain S'.carrier 2) (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hw : singularChainBoundary W.carrier 3 w =
      singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y)
    (ρ : PathTransport W.carrier G) (k : W.carrier → G)
    (hk : ∀ x ∈ Set.range W.outEnd, k x = 1) :
    (chainPhase ((ρ.gauge k).cochain₃ α) w : ℂ) * f ((ρ.gauge k).comap W.inEnd) y =
      (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y := by
  have e1 : (ρ.gauge k).comap W.inEnd = (ρ.comap W.inEnd).gauge (k ∘ W.inEnd) :=
    PathTransport.ext' fun γ => rfl
  have e2 : (ρ.prism₃ α k) ∘ singularSimplexMap 2 W.inEnd =
      (ρ.comap W.inEnd).prism₃ α (k ∘ W.inEnd) := rfl
  have e3 : (ρ.prism₃ α k) ∘ singularSimplexMap 2 W.outEnd =
      (ρ.comap W.outEnd).prism₃ α (fun _ => 1) := by
    have e : (k ∘ W.outEnd) = fun _ => 1 := funext fun x => hk _ ⟨x, rfl⟩
    change (ρ.comap W.outEnd).prism₃ α (k ∘ W.outEnd) = _
    rw [e]
  rw [e1, f.2.2.1 _ _ y hy, ρ.cochain₃_gauge hα k, chainPhase_add_left,
    chainPhase_singularCoboundary, hw, chainPhase_sub_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush, e2, e3,
    chainPhase_prism₃_one hα _ y' (Manifold.IsFundamentalCycle.boundary_eq_zero hy')]
  have hne : ((chainPhase ((ρ.comap W.inEnd).prism₃ α (k ∘ W.inEnd)) y : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [one_div, Circle.coe_mul, Circle.coe_inv]
  field_simp

/-- The integrand of the amplitude does not change when the fundamental cycle of the incoming
surface is changed by a boundary and the fundamental cycle of the bordism accordingly. -/
theorem amplitude_integrand_filling (W : BordismB S S') (f : StateSpace₃ α hα S)
    (w : singularChain W.carrier 3) (y : singularChain S.carrier 2)
    (hy : Manifold.IsFundamentalCycle S.orientation y) (a : singularChain S.carrier 3)
    (ρ : PathTransport W.carrier G) :
    (chainPhase (ρ.cochain₃ α) (w - singularChainPush 3 W.inEnd a) : ℂ) *
        f (ρ.comap W.inEnd) (y + singularChainBoundary S.carrier 3 a) =
      (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y := by
  have e : (ρ.cochain₃ α) ∘ singularSimplexMap 3 W.inEnd = (ρ.comap W.inEnd).cochain₃ α := rfl
  rw [f.2.2.2 _ y a hy, chainPhase_sub_right, chainPhase_singularChainPush, e]
  have hne : ((chainPhase ((ρ.comap W.inEnd).cochain₃ α) a : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [Circle.coe_div]
  field_simp

/-- The integrand of the amplitude, as a function of the fundamental cycle of the outgoing
surface, transforms as a state of the outgoing surface: when the cycle is changed by a boundary,
the integrand is multiplied by the value of the cochain of the restricted path transport. -/
theorem amplitude_integrand_out (W : BordismB S S') (f : StateSpace₃ α hα S)
    (w : singularChain W.carrier 3) (y : singularChain S.carrier 2)
    (a' : singularChain S'.carrier 3) (ρ : PathTransport W.carrier G) :
    (chainPhase (ρ.cochain₃ α) (w + singularChainPush 3 W.outEnd a') : ℂ) *
        f (ρ.comap W.inEnd) y =
      (chainPhase ((ρ.comap W.outEnd).cochain₃ α) a' : ℂ) *
        ((chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  have e : (ρ.cochain₃ α) ∘ singularSimplexMap 3 W.outEnd = (ρ.comap W.outEnd).cochain₃ α := rfl
  rw [chainPhase_add_right, chainPhase_singularChainPush, e, Circle.coe_mul]
  ring

end Amplitude

end FiniteGauge
