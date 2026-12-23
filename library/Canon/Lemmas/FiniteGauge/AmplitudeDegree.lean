/-
The integrand of the amplitude of a bordism in every dimension: gauge invariance, and the
integral as a sum over a transversal of the flat bundles.
-/
import Canon.FiniteGauge.Amplitude
import Canon.Lemmas.Covering.TransportPrismDegree
import Canon.Lemmas.Covering.TransportPrismMul
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.BundleIntegralGauge
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteGauge.HolonomyExists
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.HalfLine

/-!
# The integrand of the amplitude in every dimension

Let `α` be a cocycle of degree `d + 1` of a finite group `G` and `W` a bordism of dimension
`d + 1` from `S` to `S'`.  The integrand of the amplitude of `W`, the action of a flat bundle on
a fundamental cycle of `W` times a state of `S` at the restriction of the bundle, is invariant
under the gauge transformations that are trivial on the outgoing end.  So the integral of the
definition of `FiniteGauge.IsAmplitude` is the sum of the integrand, divided by the number of
the automorphisms, over any transversal of the classes of flat bundles.

## Main results

* `FiniteGauge.amplitude_integrand_gauge_of_eq_one`: the integrand is gauge invariant.
* `FiniteGauge.exists_transversal_comap_outEnd`: transversals of the flat bundles with a given
  restriction exist.
* `FiniteGauge.bundleIntegral_amplitude_eq_finsum_transversal`: the integral is the sum over a
  transversal.
* `FiniteGauge.bundleIntegral_amplitude_eq_finsum_holonomy`: for an empty outgoing end and a
  path-connected bordism, the integral is a sum over the homomorphisms of the fundamental
  group.
-/

open AlgebraicTopology BordismB groupCohomology
open scoped Manifold

namespace FiniteGauge

variable {G : Type*} [Group G]

/-- For a cocycle, the prism cochain of the trivial gauge transformation has the value `1` on
every cycle. -/
theorem chainPhase_prism_fun_one {X : Type} [TopologicalSpace X] {n : ℕ}
    {α : (Fin (n + 1) → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (τ : PathTransport X G) {y : singularChain X n} (hy : singularChainBoundary X n y = 0) :
    chainPhase (τ.prism α fun _ => 1) y = 1 := by
  unfold chainPhase
  rw [τ.linearCombination_prism_one hα hy, toMul_zero]

variable [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S S' : ClosedOrientedManifold d}

/-- **The integrand of the amplitude is gauge invariant**, in every dimension: it does not
change under a gauge transformation which is trivial on the outgoing end. -/
theorem amplitude_integrand_gauge_of_eq_one (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (W : BordismB S S') (f : StateSpace α hα S) (w : singularChain W.carrier (d + 1))
    (y : singularChain S.carrier d) (y' : singularChain S'.carrier d)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hw : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y)
    (ρ : PathTransport W.carrier G) (k : W.carrier → G)
    (hk : ∀ x ∈ Set.range W.outEnd, k x = 1) :
    (chainPhase ((ρ.gauge k).cochain α) w : ℂ) * f ((ρ.gauge k).comap W.inEnd) y =
      (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y := by
  have e1 : (ρ.gauge k).comap W.inEnd = (ρ.comap W.inEnd).gauge (k ∘ W.inEnd) :=
    PathTransport.ext' fun γ => rfl
  have e2 : (ρ.prism α k) ∘ singularSimplexMap d W.inEnd =
      (ρ.comap W.inEnd).prism α (k ∘ W.inEnd) := rfl
  have e3 : (ρ.prism α k) ∘ singularSimplexMap d W.outEnd =
      (ρ.comap W.outEnd).prism α (fun _ => 1) := by
    have e : (k ∘ W.outEnd) = fun _ => 1 := funext fun x => hk _ ⟨x, rfl⟩
    change (ρ.comap W.outEnd).prism α (k ∘ W.outEnd) = _
    rw [e]
  rw [e1, f.2.2.1 _ _ y hy, ρ.cochain_gauge hα k, chainPhase_add_left,
    chainPhase_singularCoboundary, hw, chainPhase_sub_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush, e2, e3,
    chainPhase_prism_fun_one hα _ (Manifold.IsFundamentalCycle.boundary_eq_zero hy')]
  have hne : ((chainPhase ((ρ.comap W.inEnd).prism α (k ∘ W.inEnd)) y : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [one_div, Circle.coe_mul, Circle.coe_inv]
  field_simp

omit [Finite G] in
/-- **Transversals exist.**  For every path transport `τ'` on the outgoing end of a bordism
there is a set `R` of path transports on the bordism with restriction `τ'` such that every path
transport with restriction `τ'` is the gauge transform of exactly one member of `R` by a gauge
transformation which is `1` on the outgoing end. -/
theorem exists_transversal_comap_outEnd (W : BordismB S S') (τ' : PathTransport S'.carrier G) :
    ∃ R : Set (PathTransport W.carrier G), (∀ r ∈ R, r.comap W.outEnd = τ') ∧
      ∀ ρ : PathTransport W.carrier G, ρ.comap W.outEnd = τ' →
        ∃! r, r ∈ R ∧ ∃ k : W.carrier → G, (∀ x ∈ Set.range W.outEnd, k x = 1) ∧
          ρ = r.gauge k := by
  let C : Set (PathTransport W.carrier G) := {ρ | ρ.comap W.outEnd = τ'}
  refine ⟨Set.range fun c : Quotient (gaugeSetoid (Set.range W.outEnd) C) => c.out.1, ?_,
    fun ρ hρ => ?_⟩
  · rintro r ⟨c, rfl⟩
    exact c.out.2
  · let c : Quotient (gaugeSetoid (Set.range W.outEnd) C) := Quotient.mk _ ⟨ρ, hρ⟩
    obtain ⟨k, hk, e⟩ : (gaugeSetoid (Set.range W.outEnd) C).r c.out ⟨ρ, hρ⟩ :=
      Quotient.exact (Quotient.out_eq c)
    refine ⟨c.out.1, ⟨⟨c, rfl⟩, k, hk, e⟩, ?_⟩
    rintro r ⟨⟨c', rfl⟩, k', hk', e'⟩
    have hc : c' = c := by
      rw [← Quotient.out_eq c']
      exact Quotient.sound ⟨k', hk', e'⟩
    rw [hc]

/-- **The integral of the amplitude is the sum over a transversal**, in every dimension: for
fundamental cycles with `∂w = y' - y` and a set `R` of path transports which has exactly one
member in every class of the flat bundles with restriction `τ'` to the outgoing end, the
integral is the sum over `R` of the action times the state divided by the number of the
automorphisms. -/
theorem bundleIntegral_amplitude_eq_finsum_transversal
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (W : BordismB S S')
    (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
    (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
    (y' : singularChain S'.carrier d) (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hb : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y)
    (R : Set (PathTransport W.carrier G)) (hR : ∀ r ∈ R, r.comap W.outEnd = τ')
    (hR' : ∀ ρ : PathTransport W.carrier G, ρ.comap W.outEnd = τ' →
      ∃! r, r ∈ R ∧ ∃ k : W.carrier → G, (∀ x ∈ Set.range W.outEnd, k x = 1) ∧
        ρ = r.gauge k) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      ∑ᶠ r : R, (chainPhase (r.1.cochain α) w : ℂ) * f (r.1.comap W.inEnd) y /
        (Nat.card {k : W.carrier → G //
          (∀ x ∈ Set.range W.outEnd, k x = 1) ∧ r.1.gauge k = r.1} : ℂ) := by
  let C : Set (PathTransport W.carrier G) := {ρ | ρ.comap W.outEnd = τ'}
  let r : R → C := fun r => ⟨r.1, hR r.1 r.2⟩
  have hbij : Function.Bijective fun i : R =>
      Quotient.mk (gaugeSetoid (Set.range W.outEnd) C) (r i) := by
    refine ⟨fun i j h => ?_, fun c => ?_⟩
    · obtain ⟨k, hk, e⟩ : (gaugeSetoid (Set.range W.outEnd) C).r (r i) (r j) :=
        Quotient.exact h
      obtain ⟨r₀, -, hu⟩ := hR' j.1 (hR j.1 j.2)
      exact Subtype.ext ((hu i.1 ⟨i.2, k, hk, e⟩).trans
        (hu j.1 ⟨j.2, fun _ => 1, fun _ _ => rfl, j.1.gauge_one.symm⟩).symm)
    · induction c using Quotient.inductionOn with
      | _ ρ =>
        obtain ⟨r₀, ⟨hr₀, k, hk, e⟩, -⟩ := hR' ρ.1 ρ.2
        exact ⟨⟨r₀, hr₀⟩, Quotient.sound ⟨k, hk, e⟩⟩
  let e : R ≃ Quotient (gaugeSetoid (Set.range W.outEnd) C) := Equiv.ofBijective _ hbij
  rw [bundleIntegral_eq_finsum_of_rep (Set.range W.outEnd) C
    (fun ρ => (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y)
    (fun ρ k _ _ hk => amplitude_integrand_gauge_of_eq_one hα W f w y y' hy hy' hb ρ k hk)
    (fun c => r (e.symm c)) fun c => e.apply_symm_apply c]
  exact finsum_comp_equiv e.symm (f := fun i : R =>
    (chainPhase (i.1.cochain α) w : ℂ) * f (i.1.comap W.inEnd) y /
      (Nat.card {k : W.carrier → G //
        (∀ x ∈ Set.range W.outEnd, k x = 1) ∧ i.1.gauge k = i.1} : ℂ))

/-- **An empty outgoing end**, in every dimension: for a path-connected bordism `W` from `S` to
a manifold without points, the integral of the amplitude is `|G|⁻¹` times the sum, over the
homomorphisms `γ` from the fundamental group of `W` to `G`, of the action times the state at a
path transport with holonomy `γ`. -/
theorem bundleIntegral_amplitude_eq_finsum_holonomy [IsEmpty S'.carrier]
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (W : BordismB S S')
    [PathConnectedSpace W.carrier] (x : W.carrier)
    (τ : (FundamentalGroup W.carrier x →* G) → PathTransport W.carrier G)
    (hτ : ∀ γ (p : Path x x),
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = ((τ γ).toFun p)⁻¹)
    (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
    (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hb : singularChainBoundary W.carrier (d + 1) w = -singularChainPush d W.inEnd y) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      (Nat.card G : ℂ)⁻¹ * ∑ᶠ γ : FundamentalGroup W.carrier x →* G,
        (chainPhase ((τ γ).cochain α) w : ℂ) * f ((τ γ).comap W.inEnd) y := by
  have hloc : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have hfin : Finite (FundamentalGroup W.carrier x →* G) :=
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier) x
  have hτ' : ∀ γ, (τ γ).holonomyHom x = γ := fun γ => MonoidHom.ext fun c => by
    induction c using Quotient.inductionOn with
    | _ p => exact (hτ γ p).symm
  have hrange : Set.range W.outEnd = ∅ := Set.range_eq_empty _
  have hC : ({ρ | ρ.comap W.outEnd = τ'} : Set (PathTransport W.carrier G)) = Set.univ :=
    Set.eq_univ_of_forall fun ρ => PathTransport.eq_of_isEmpty _ _
  have h0 : Manifold.IsFundamentalCycle S'.orientation (0 : singularChain S'.carrier d) :=
    ⟨finrank_euclideanSpace_fin, by rw [map_zero]; exact Submodule.zero_mem _,
      fun x => isEmptyElim x⟩
  rw [hrange, hC]
  refine bundleIntegral_univ_eq_finsum_holonomy x _ (fun ρ k => ?_) τ hτ'
  exact amplitude_integrand_gauge_of_eq_one hα W f w y 0 hy h0
    (by rw [hb, map_zero, zero_sub]) ρ k fun a ha => absurd (hrange ▸ ha) (Set.notMem_empty a)

/-- The integrand of the amplitude does not change when the fundamental cycle of the incoming
end is changed by a boundary and the fundamental cycle of the bordism accordingly. -/
theorem amplitude_integrand_sub_push (W : BordismB S S') (f : StateSpace α hα S)
    (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
    (hy : Manifold.IsFundamentalCycle S.orientation y) (a : singularChain S.carrier (d + 1))
    (ρ : PathTransport W.carrier G) :
    (chainPhase (ρ.cochain α) (w - singularChainPush (d + 1) W.inEnd a) : ℂ) *
        f (ρ.comap W.inEnd) (HAdd.hAdd (β := singularChain S.carrier d) y
          (singularChainBoundary S.carrier (d + 1) a)) =
      (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y := by
  have e : (ρ.cochain α) ∘ singularSimplexMap (d + 1) W.inEnd = (ρ.comap W.inEnd).cochain α :=
    rfl
  rw [f.2.2.2 _ y a hy, chainPhase_sub_right, chainPhase_singularChainPush, e]
  have hne : ((chainPhase ((ρ.comap W.inEnd).cochain α) a : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [Circle.coe_div]
  field_simp

/-- The integrand of the amplitude of a bordism under any gauge transformation: the action
changes by the values of the prism cochain on the two ends, the state by its value on the
incoming end; the value of the prism cochain on the outgoing end remains. -/
theorem amplitude_integrand_gauge_eq_prism_mul (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (W : BordismB S S') (f : StateSpace α hα S) (w : singularChain W.carrier (d + 1))
    (y : singularChain S.carrier d) (y' : singularChain S'.carrier d)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hw : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y)
    (ρ : PathTransport W.carrier G) (k : W.carrier → G) :
    (chainPhase ((ρ.gauge k).cochain α) w : ℂ) * f ((ρ.gauge k).comap W.inEnd) y =
      (chainPhase ((ρ.comap W.outEnd).prism α (k ∘ W.outEnd)) y' : ℂ) *
        ((chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  have e1 : (ρ.gauge k).comap W.inEnd = (ρ.comap W.inEnd).gauge (k ∘ W.inEnd) :=
    PathTransport.ext' fun γ => rfl
  have e2 : (ρ.prism α k) ∘ singularSimplexMap d W.inEnd =
      (ρ.comap W.inEnd).prism α (k ∘ W.inEnd) := rfl
  have e3 : (ρ.prism α k) ∘ singularSimplexMap d W.outEnd =
      (ρ.comap W.outEnd).prism α (k ∘ W.outEnd) := rfl
  rw [e1, f.2.2.1 _ _ y hy, ρ.cochain_gauge hα k, chainPhase_add_left,
    chainPhase_singularCoboundary, hw, chainPhase_sub_right, chainPhase_singularChainPush,
    chainPhase_singularChainPush, e2, e3]
  have hne : ((chainPhase ((ρ.comap W.inEnd).prism α (k ∘ W.inEnd)) y : Circle) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [Circle.coe_mul, Circle.coe_div]
  field_simp

/-- **The path integral does not depend on the fundamental cycles** of the bordism and of its
incoming end, for a given cycle `y'` of the outgoing end, in every dimension. -/
theorem bundleIntegral_amplitude_eq_of_isFundamentalCycle
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (W : BordismB S S')
    (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
    {w w₁ : singularChain W.carrier (d + 1)} {y y₁ : singularChain S.carrier d}
    {y' : singularChain S'.carrier d} (hw : Manifold.IsFundamentalCycle W.orientation w)
    (hw₁ : Manifold.IsFundamentalCycle W.orientation w₁)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy₁ : Manifold.IsFundamentalCycle S.orientation y₁)
    (hb : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y)
    (hb₁ : singularChainBoundary W.carrier (d + 1) w₁ =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y₁) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain α) w₁ : ℂ) * f (ρ.comap W.inEnd) y₁) := by
  -- the two cycles of the incoming end differ by the boundary of a chain `a`
  obtain ⟨a, ha⟩ := S.exists_boundary_eq_sub hy hy₁
  -- `w₁` plus the image of `a` is a fundamental cycle of `W` with the boundary of `w`
  have hin : Set.range W.inEnd = W.inCollar '' {p | p.1.1 0 = 0} := W.image_inCollar_zero.symm
  have hout : Set.range W.outEnd = W.outCollar '' {p | p.1.1 0 = 0} :=
    W.image_outCollar_zero.symm
  have hbd : (𝓡∂ (d + 1)).boundary W.carrier = Set.range W.inEnd ∪ Set.range W.outEnd := by
    rw [W.boundary_eq, hin, hout]
  have hw₂ : Manifold.IsFundamentalCycle W.orientation
      (w₁ + singularChainPush (d + 1) W.inEnd a) :=
    hw₁.add_of_mem_boundary (singularChainPush_mem_singularChainsIn_of_forall (d + 1) W.inEnd
      (fun x => hbd ▸ Or.inl ⟨x, rfl⟩) a)
  have hbw : singularChainBoundary W.carrier (d + 1) w =
      singularChainBoundary W.carrier (d + 1) (w₁ + singularChainPush (d + 1) W.inEnd a) := by
    have e := singularChainBoundary_singularChainPush (d + 1) W.inEnd a
    rw [map_add, e, hb, hb₁]
    change _ = _ + singularChainPush d W.inEnd (singularChainBoundary S.carrier (d + 1) a)
    rw [ha, map_sub]
    abel
  -- so the two cycles of `W` differ by the boundary of a chain `b` and the image of `a`
  obtain ⟨b, hb'⟩ := W.exists_boundary_eq_sub hw hw₂ hbw
  have hw₁eq : w₁ = (w + (w₁ + singularChainPush (d + 1) W.inEnd a - w)) -
      singularChainPush (d + 1) W.inEnd a := by
    abel
  have hy₁eq : y₁ = HAdd.hAdd (β := singularChain S.carrier d) y
      (singularChainBoundary S.carrier (d + 1) a) := by
    rw [ha]
    abel
  have hone : ∀ ρ : PathTransport W.carrier G,
      chainPhase (ρ.cochain α) (w₁ + singularChainPush (d + 1) W.inEnd a - w) = 1 := by
    intro ρ
    rw [← hb']
    exact chainPhase_cochain_boundary hα ρ b
  -- the integrands are equal: the state absorbs `a`, and the cocycle is `1` on boundaries
  refine congrArg _ (funext fun ρ => ?_)
  rw [hw₁eq, hy₁eq, amplitude_integrand_sub_push W f _ y hy a ρ, chainPhase_add_right, hone ρ,
    mul_one]

/-- **The gauge law of the path integral**, in every dimension.  As a function of the path
transport `τ'` of the outgoing end, the path integral of a bordism is multiplied, under a gauge
transformation `h` of the outgoing end, by the value of the prism cochain of `h` on the cycle
of the outgoing end. -/
theorem bundleIntegral_amplitude_comap_gauge (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (W : BordismB S S') (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
    (h : S'.carrier → G) {w : singularChain W.carrier (d + 1)} {y : singularChain S.carrier d}
    {y' : singularChain S'.carrier d} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hb : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'.gauge h} (fun ρ =>
        (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      (chainPhase (τ'.prism α h) y' : ℂ) *
        bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
          (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  have hinj : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  let k : W.carrier → G := Function.extend W.outEnd h 1
  have hk : ∀ x, k (W.outEnd x) = h x := fun x => hinj.extend_apply h 1 x
  rw [bundleIntegral_comap_eq_gauge W.outEnd τ' h k hk _
    (fun ρ m _ hm => amplitude_integrand_gauge_of_eq_one hα W f w y y' hy hy' hb ρ m hm),
    mul_comm, ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  have hρ' : ρ.comap W.outEnd = τ' := hρ
  have hko : k ∘ W.outEnd = h := funext hk
  rw [amplitude_integrand_gauge_eq_prism_mul hα W f w y y' hy hb ρ k, hρ', hko, mul_comm]

/-- **The boundary law of the path integral**, in every dimension.  Adding to the fundamental
cycle of a bordism a chain `a` of the outgoing end multiplies the path integral, for the path
transport `τ'` of the outgoing end, by the value of the cochain of `τ'` on `a`. -/
theorem bundleIntegral_amplitude_add_push_outEnd (W : BordismB S S') (f : StateSpace α hα S)
    (τ' : PathTransport S'.carrier G) (w : singularChain W.carrier (d + 1))
    (y : singularChain S.carrier d) (a : singularChain S'.carrier (d + 1)) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain α) (w + singularChainPush (d + 1) W.outEnd a) : ℂ) *
          f (ρ.comap W.inEnd) y) =
      (chainPhase (τ'.cochain α) a : ℂ) *
        bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
          (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  rw [mul_comm, ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  have hρ' : ρ.comap W.outEnd = τ' := hρ
  have e : (ρ.cochain α) ∘ singularSimplexMap (d + 1) W.outEnd =
      (ρ.comap W.outEnd).cochain α := rfl
  rw [chainPhase_add_right, chainPhase_singularChainPush, e, hρ', Circle.coe_mul]
  ring

/-- **Every bordism has an amplitude**, in every dimension: the path integral over the flat
bundles on the bordism with a given restriction to the outgoing end is a state of the outgoing
end, it is linear in the incoming state, and it does not depend on the fundamental cycles. -/
theorem exists_isAmplitude_bordism (W : BordismB S S') :
    ∃ Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S', IsAmplitude α hα W Φ := by
  classical
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  -- a fundamental cycle of the bordism for each fundamental cycle of the outgoing end
  have hex : ∀ y' : singularChain S'.carrier d, Manifold.IsFundamentalCycle S'.orientation y' →
      ∃ w : singularChain W.carrier (d + 1), Manifold.IsFundamentalCycle W.orientation w ∧
        singularChainBoundary W.carrier (d + 1) w =
          singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y₀ :=
    fun y' hy' => W.exists_isFundamentalCycle_boundary_eq hy₀ hy'
  -- the path integral, and the function of the outgoing data which it defines
  let J : StateSpace α hα S → PathTransport S'.carrier G → singularChain W.carrier (d + 1) → ℂ :=
    fun f τ' w => bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} fun ρ =>
      (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap W.inEnd) y₀
  let Φ₀ : StateSpace α hα S → PathTransport S'.carrier G → singularChain S'.carrier d → ℂ :=
    fun f τ' y' => if hy' : Manifold.IsFundamentalCycle S'.orientation y' then
      J f τ' (hex y' hy').choose else 0
  have hΦ₀ : ∀ (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
      (y' : singularChain S'.carrier d) (w : singularChain W.carrier (d + 1)),
      Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle W.orientation w →
      singularChainBoundary W.carrier (d + 1) w =
        singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y₀ →
      Φ₀ f τ' y' = J f τ' w := by
    intro f τ' y' w hy' hw hb
    change dite _ _ _ = _
    rw [dif_pos hy']
    exact bundleIntegral_amplitude_eq_of_isFundamentalCycle hα W f τ'
      (hex y' hy').choose_spec.1 hw hy₀ hy₀ (hex y' hy').choose_spec.2 hb
  have hΦ₀' : ∀ (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G)
      (y' : singularChain S'.carrier d), ¬ Manifold.IsFundamentalCycle S'.orientation y' →
      Φ₀ f τ' y' = 0 := fun f τ' y' hy' => dif_neg hy'
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have h := Manifold.halfLineCoord_mk 0
    rwa [max_self] at h
  have hmem : ∀ f : StateSpace α hα S, Φ₀ f ∈ stateSubmodule α S' := by
    intro f
    refine ⟨hΦ₀' f, fun τ' h y' hy' => ?_, fun τ' y' a hy' => ?_⟩
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      rw [hΦ₀ f _ y' w hy' hw hb, hΦ₀ f _ y' w hy' hw hb]
      exact bundleIntegral_amplitude_comap_gauge hα W f τ' h hy₀ hy' hb
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      have hy'' : Manifold.IsFundamentalCycle S'.orientation
          (HAdd.hAdd (β := singularChain S'.carrier d) y'
            (singularChainBoundary S'.carrier (d + 1) a)) :=
        hy'.add_singularChainBoundary a rfl
      have hw' : Manifold.IsFundamentalCycle W.orientation
          (w + singularChainPush (d + 1) W.outEnd a) :=
        hw.add_of_mem_boundary (singularChainPush_mem_singularChainsIn_of_forall (d + 1) W.outEnd
          (fun x => W.boundary_eq ▸ Or.inr ⟨(Manifold.halfLineMk 0, x), h0, rfl⟩) a)
      have hb' : singularChainBoundary W.carrier (d + 1)
          (w + singularChainPush (d + 1) W.outEnd a) =
          singularChainPush d W.outEnd (HAdd.hAdd (β := singularChain S'.carrier d) y'
            (singularChainBoundary S'.carrier (d + 1) a)) -
            singularChainPush d W.inEnd y₀ := by
        have e := singularChainBoundary_singularChainPush (d + 1) W.outEnd a
        rw [map_add, hb, e, map_add]
        change _ + singularChainPush d W.outEnd (singularChainBoundary S'.carrier (d + 1) a) = _
        abel
      rw [hΦ₀ f τ' _ _ hy'' hw' hb', hΦ₀ f τ' y' w hy' hw hb]
      exact bundleIntegral_amplitude_add_push_outEnd W f τ' w y₀ a
  refine ⟨
    { toFun := fun f => (⟨Φ₀ f, hmem f⟩ : stateSubmodule α S')
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ }, fun f τ' w y y' hw hy hy' hb => ?_⟩
  · refine Subtype.ext (funext fun τ' => funext fun y' => ?_)
    change Φ₀ (f + g) τ' y' = Φ₀ f τ' y' + Φ₀ g τ' y'
    by_cases hy' : Manifold.IsFundamentalCycle S'.orientation y'
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      have := W.finite_quotient_gaugeSetoid_outEnd (G := G) τ'
      rw [hΦ₀ _ τ' y' w hy' hw hb, hΦ₀ f τ' y' w hy' hw hb, hΦ₀ g τ' y' w hy' hw hb,
        ← bundleIntegral_add]
      refine bundleIntegral_congr_of_mem _ _ fun ρ _ => ?_
      change _ * (f (ρ.comap W.inEnd) y₀ + g (ρ.comap W.inEnd) y₀) = _
      ring
    · rw [hΦ₀' _ τ' y' hy', hΦ₀' f τ' y' hy', hΦ₀' g τ' y' hy', add_zero]
  · refine Subtype.ext (funext fun τ' => funext fun y' => ?_)
    change Φ₀ (c • f) τ' y' = c * Φ₀ f τ' y'
    by_cases hy' : Manifold.IsFundamentalCycle S'.orientation y'
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      rw [hΦ₀ _ τ' y' w hy' hw hb, hΦ₀ f τ' y' w hy' hw hb, mul_comm,
        ← bundleIntegral_mul_const]
      refine bundleIntegral_congr_of_mem _ _ fun ρ _ => ?_
      change _ * (c * f (ρ.comap W.inEnd) y₀) = _
      ring
    · rw [hΦ₀' _ τ' y' hy', hΦ₀' f τ' y' hy', mul_zero]
  · obtain ⟨w₀, hw₀, hb₀⟩ := hex y' hy'
    change Φ₀ f τ' y' = _
    rw [hΦ₀ f τ' y' w₀ hy' hw₀ hb₀]
    exact bundleIntegral_amplitude_eq_of_isFundamentalCycle hα W f τ' hw₀ hw hy₀ hy hb₀ hb

end FiniteGauge
