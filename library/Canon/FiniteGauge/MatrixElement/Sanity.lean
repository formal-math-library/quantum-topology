/-
Tests for the values of states and the matrix elements of bordisms in gauge theory with a
finite gauge group twisted by a group cocycle.
-/
import Canon.FiniteGauge.Amplitude.Sanity
import Canon.FiniteGauge.MatrixElement
import Canon.Lemmas.FiniteGauge.BundleIntegralBijective
import Canon.Lemmas.FiniteGauge.BundleIntegralSlice
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.FiniteGauge.RelativeHolonomyCount

/-!
# Tests for `FiniteGauge.StateSpace.value` and `FiniteGauge.matrixElement`

* The values of a state: the gauge law and the law of a change of cycle, a state is determined
  by its values at one cycle, the inner product in terms of values; the empty manifold, the
  sphere, the torus.
* Closed manifolds: the matrix element is the Dijkgraaf–Witten invariant; the sphere, the
  circle, the twisted three-dimensional torus.
* An empty incoming end: the matrix element is the boundary value of the path integral, and in
  the untwisted theory the number of extensions of a homomorphism of the fundamental group.
* A connected incoming end: an amplitude is `|G|⁻¹` times the matrix of the matrix elements.
* Cylinders in the untwisted theory: the number of isomorphisms between the two bundles; the
  interval has `|G|`.
* The chain does not matter beyond its boundary, the gauge laws at the two ends, and the
  opposite orientation conjugates.
-/

namespace FiniteGauge

open AlgebraicTopology BordismB groupCohomology
open scoped ComplexConjugate InnerProductSpace Manifold

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S S' : ClosedOrientedManifold d}

section Value

/-- Evaluation of a state obeys the gauge law. -/
theorem StateSpace.value_gauge (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
    (h : S.carrier → G) (y : FundamentalCycle S) :
    StateSpace.value (τ.gauge h) y f =
      (chainPhase (τ.prism α h) y.chain : ℂ) * StateSpace.value τ y f :=
  StateSpace.apply_gauge f τ h y.isFundamentalCycle

/-- Evaluation at another fundamental cycle differs by the phase of a connecting chain. -/
theorem StateSpace.value_of_boundary_eq_sub (f : StateSpace α hα S)
    (τ : PathTransport S.carrier G) (y y' : FundamentalCycle S)
    {a : singularChain S.carrier (d + 1)}
    (ha : singularChainBoundary S.carrier (d + 1) a = y'.chain - y.chain) :
    StateSpace.value τ y' f = (chainPhase (τ.cochain α) a : ℂ) * StateSpace.value τ y f := by
  have h := f.2.2.2 τ y.chain a y.isFundamentalCycle
  rw [ha, add_sub_cancel] at h
  exact h

/-- A state whose values at one fundamental cycle vanish on every flat bundle is zero. -/
theorem StateSpace.eq_zero_iff_forall_value (f : StateSpace α hα S) (y : FundamentalCycle S) :
    f = 0 ↔ ∀ τ, StateSpace.value τ y f = 0 :=
  ⟨fun h τ => by rw [h, map_zero], fun h =>
    eq_zero_of_forall_out_apply_eq_zero y.isFundamentalCycle fun _ => h _⟩

/-- The inner product integrates the values over the flat bundles with mass `1 / #Aut`. -/
theorem StateSpace.inner_eq_bundleIntegral_value (f g : StateSpace α hα S)
    (y : FundamentalCycle S) :
    ⟪f, g⟫_ℂ = bundleIntegral ∅ Set.univ fun τ =>
      conj (StateSpace.value τ y f) * StateSpace.value τ y g :=
  StateSpace.inner_eq_bundleIntegral y.isFundamentalCycle f g

/-- Every number is the value of a state of the manifold without points. -/
theorem StateSpace.exists_value_eq_of_isEmpty [IsEmpty S.carrier] (c : ℂ) :
    ∃ f : StateSpace α hα S, ∀ τ y, StateSpace.value τ y f = c := by
  obtain ⟨f, hf⟩ := StateSpace.exists_apply_eq_of_isEmpty α hα S c
  exact ⟨f, fun τ y => hf τ y.chain⟩

/-- The sphere `S²` has, for every cocycle, a state with the value `1` at the trivial bundle. -/
theorem StateSpace.exists_value_eq_one_unitSphere {β : (Fin 3 → G) → Circle}
    (hβ : IsMulCocycleOf (1 : G →* MulAut Circle) β) :
    ∃ (y : FundamentalCycle (unitSphere 2)) (f : StateSpace β hβ (unitSphere 2)),
      StateSpace.value (PathTransport.trivial (unitSphere 2).carrier G) y f = 1 := by
  obtain ⟨f, hf, -⟩ := StateSpace.exists_apply_trivial_eq_one_unitSphere (hα := hβ)
  exact ⟨⟨_, Manifold.isFundamentalCycle_sphereTriangulation 2⟩, f, hf⟩

/-- In the untwisted theory every function of the isomorphism classes of flat bundles is the
function of the values of a state. -/
theorem StateSpace.exists_forall_value_eq_of_one (F : PathTransport S.carrier G → ℂ)
    (hF : ∀ τ (h : S.carrier → G), F (τ.gauge h) = F τ) :
    ∃ f : StateSpace (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) S,
      ∀ τ y, StateSpace.value τ y f = F τ := by
  obtain ⟨f, hf⟩ := StateSpace.exists_apply_eq_of_one F hF
  exact ⟨f, fun τ y => hf τ y.chain y.isFundamentalCycle⟩

/-- On the torus `ℝ² / ℤ²` a state separates the trivial bundle from the other ones. -/
theorem StateSpace.exists_value_flatTorus [Nontrivial G] :
    ∃ (y : FundamentalCycle flatTorus)
      (f : StateSpace (1 : (Fin 3 → G) → Circle) (isMulCocycleOf_one 1 3) flatTorus),
      StateSpace.value (PathTransport.trivial flatTorus.carrier G) y f = 1 ∧
        ∀ τ : PathTransport flatTorus.carrier G,
          (∀ h : flatTorus.carrier → G, τ ≠ (PathTransport.trivial _ G).gauge h) →
            StateSpace.value τ y f = 0 := by
  obtain ⟨-, f, -, h1, h2, -⟩ := StateSpace.exists_linearIndependent_flatTorus (G := G)
  refine ⟨⟨_, Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle⟩, f, ?_, h2⟩
  have h := h1 fun _ => 1
  rwa [PathTransport.gauge_one] at h

end Value

section Ends

variable (W : BordismB S S')

omit [Group G] [Finite G] in
/-- The images of the two ends are disjoint. -/
theorem disjoint_range_inEnd_outEnd : Disjoint (Set.range W.inEnd) (Set.range W.outEnd) :=
  W.disjoint_range.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)

omit [Group G] [Finite G] in
/-- Every pair of fundamental cycles of the ends is joined by a fundamental chain, so matrix
elements exist for all bordisms. -/
theorem nonempty_fundamentalChain (y : FundamentalCycle S) (y' : FundamentalCycle S') :
    Nonempty (W.FundamentalChain y y') := by
  obtain ⟨w, hw, hb⟩ :=
    W.exists_isFundamentalCycle_boundary_eq y.isFundamentalCycle y'.isFundamentalCycle
  exact ⟨{ chain := w, boundary_eq := hb, isFundamentalCycle := hw }⟩

end Ends

section Laws

variable {W : BordismB S S'} {y : FundamentalCycle S} {y' : FundamentalCycle S'}

omit [Finite G] in
/-- The action on a fundamental chain under a gauge transformation of the bordism changes by
the phases of the two ends, inversely at the incoming one. -/
theorem chainPhase_gauge_fundamentalChain (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (w : W.FundamentalChain y y') (ρ : PathTransport W.carrier G) (k : W.carrier → G) :
    chainPhase ((ρ.gauge k).cochain α) w.chain = chainPhase (ρ.cochain α) w.chain *
      (chainPhase ((ρ.comap W.outEnd).prism α (k ∘ W.outEnd)) y'.chain /
        chainPhase ((ρ.comap W.inEnd).prism α (k ∘ W.inEnd)) y.chain) := by
  have e2 : (ρ.prism α k) ∘ singularSimplexMap d W.inEnd =
      (ρ.comap W.inEnd).prism α (k ∘ W.inEnd) := rfl
  have e3 : (ρ.prism α k) ∘ singularSimplexMap d W.outEnd =
      (ρ.comap W.outEnd).prism α (k ∘ W.outEnd) := rfl
  have hb : singularChainBoundary W.carrier (d + 1) w.chain =
      singularChainPush d W.outEnd y'.chain - singularChainPush d W.inEnd y.chain :=
    w.boundary_eq
  rw [ρ.cochain_gauge hα k, chainPhase_add_left, chainPhase_singularCoboundary, hb,
    chainPhase_sub_right, chainPhase_singularChainPush, chainPhase_singularChainPush, e2, e3]

omit [Finite G] in
/-- The summand of a matrix element is the same on gauge equivalent bundles of the sum. -/
theorem chainPhase_gauge_of_forall_eq_one (w : W.FundamentalChain y y')
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (ρ : PathTransport W.carrier G)
    (k : W.carrier → G) (hk : ∀ x ∈ Set.range W.inEnd ∪ Set.range W.outEnd, k x = 1) :
    chainPhase ((ρ.gauge k).cochain α) w.chain = chainPhase (ρ.cochain α) w.chain := by
  have h0 : k ∘ W.inEnd = fun _ => 1 := funext fun x => hk _ (Or.inl ⟨x, rfl⟩)
  have h1 : k ∘ W.outEnd = fun _ => 1 := funext fun x => hk _ (Or.inr ⟨x, rfl⟩)
  rw [chainPhase_gauge_fundamentalChain hα w ρ k, h0, h1,
    chainPhase_prism_fun_one hα _ y'.isFundamentalCycle.boundary_eq_zero,
    chainPhase_prism_fun_one hα _ y.isFundamentalCycle.boundary_eq_zero, div_one, mul_one]

/-- The matrix element depends on the fundamental chain only through its boundary. -/
theorem matrixElement_eq_matrixElement (w w' : W.FundamentalChain y y')
    (τ : PathTransport S.carrier G) (τ' : PathTransport S'.carrier G) :
    matrixElement α hα w τ τ' = matrixElement α hα w' τ τ' := by
  have hb : singularChainBoundary W.carrier (d + 1) w.chain =
      singularChainBoundary W.carrier (d + 1) w'.chain := w.boundary_eq.trans w'.boundary_eq.symm
  obtain ⟨b, hb'⟩ := W.exists_boundary_eq_sub w.isFundamentalCycle w'.isFundamentalCycle hb
  unfold matrixElement
  refine congrArg _ (funext fun ρ => ?_)
  have e : w'.chain = HAdd.hAdd (β := singularChain W.carrier (d + 1)) w.chain
      (singularChainBoundary W.carrier (d + 2) b) := by
    rw [hb']
    exact (add_sub_cancel _ _).symm
  rw [e, chainPhase_add_right, chainPhase_cochain_boundary hα ρ b, mul_one]

/-- **The boundary value is a section of the line of the boundary**: a gauge transformation of
the boundary values multiplies the matrix element by the phase at the outgoing end and by the
inverse phase at the incoming end. -/
theorem matrixElement_gauge (w : W.FundamentalChain y y') (τ : PathTransport S.carrier G)
    (τ' : PathTransport S'.carrier G) (h : S.carrier → G) (h' : S'.carrier → G) :
    matrixElement α hα w (τ.gauge h) (τ'.gauge h') =
      matrixElement α hα w τ τ' *
        ((chainPhase (τ'.prism α h') y'.chain / chainPhase (τ.prism α h) y.chain : Circle) :
          ℂ) := by
  classical
  let k : W.carrier → G := fun x =>
    if hx : x ∈ Set.range W.inEnd then h hx.choose
    else if hx' : x ∈ Set.range W.outEnd then h' hx'.choose else 1
  have hin : Function.Injective W.inEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_inCollar hab)).2
  have hout : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  have hki : k ∘ W.inEnd = h := funext fun x => by
    have hx : W.inEnd x ∈ Set.range W.inEnd := ⟨x, rfl⟩
    simp only [Function.comp_apply, k, dif_pos hx]
    rw [hin hx.choose_spec]
  have hko : k ∘ W.outEnd = h' := funext fun x => by
    have hx : W.outEnd x ∈ Set.range W.outEnd := ⟨x, rfl⟩
    have hx' : W.outEnd x ∉ Set.range W.inEnd := fun hc =>
      Set.disjoint_left.1 (disjoint_range_inEnd_outEnd W) hc hx
    simp only [Function.comp_apply, k, dif_neg hx', dif_pos hx]
    rw [hout hx.choose_spec]
  let C : Set (PathTransport W.carrier G) :=
    {ρ | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'}
  let C' : Set (PathTransport W.carrier G) :=
    {ρ | ρ.comap W.inEnd = τ.gauge h ∧ ρ.comap W.outEnd = τ'.gauge h'}
  have hC : C' = (fun ρ : PathTransport W.carrier G => ρ.gauge k) '' C := by
    ext ρ
    constructor
    · rintro ⟨e, e'⟩
      refine ⟨ρ.gauge fun x => (k x)⁻¹, ⟨?_, ?_⟩, ?_⟩
      · rw [PathTransport.comap_gauge, e, PathTransport.gauge_gauge]
        rw [show (fun x => h x * ((fun x => (k x)⁻¹) ∘ W.inEnd) x) = fun _ => 1 from
          funext fun x => by simp only [Function.comp_apply, ← congrFun hki x, mul_inv_cancel]]
        exact τ.gauge_one
      · rw [PathTransport.comap_gauge, e', PathTransport.gauge_gauge]
        rw [show (fun x => h' x * ((fun x => (k x)⁻¹) ∘ W.outEnd) x) = fun _ => 1 from
          funext fun x => by simp only [Function.comp_apply, ← congrFun hko x, mul_inv_cancel]]
        exact τ'.gauge_one
      · change (ρ.gauge fun x => (k x)⁻¹).gauge k = ρ
        rw [PathTransport.gauge_gauge]
        simp only [inv_mul_cancel]
        exact ρ.gauge_one
    · rintro ⟨σ, ⟨e, e'⟩, rfl⟩
      exact ⟨by rw [PathTransport.comap_gauge, e, hki], by rw [PathTransport.comap_gauge, e', hko]⟩
  change bundleIntegral _ C' _ = bundleIntegral _ C _ * _
  rw [hC, bundleIntegral_image_gauge _ _ _ _ fun ρ m _ _ hm => by
    rw [chainPhase_gauge_of_forall_eq_one w hα ρ m hm], ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  rw [chainPhase_gauge_fundamentalChain hα w ρ k, hρ.1, hρ.2, hki, hko, Circle.coe_mul]

/-- **Reversing the bordism conjugates and transposes the matrix elements.** -/
theorem matrixElement_reverse (w : W.FundamentalChain y y')
    (w' : W.reverse.FundamentalChain y' y) (hw : w'.chain = -w.chain)
    (τ : PathTransport S.carrier G) (τ' : PathTransport S'.carrier G) :
    matrixElement α hα w' τ' τ = conj (matrixElement α hα w τ τ') := by
  unfold matrixElement bundleIntegral
  have hset : ({ρ : PathTransport W.carrier G |
      ρ.comap W.outEnd = τ' ∧ ρ.comap W.inEnd = τ} : Set (PathTransport W.carrier G)) =
      {ρ | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'} := Set.ext fun ρ => and_comm
  change bundleIntegral (X := W.carrier) (Set.range W.outEnd ∪ Set.range W.inEnd)
    {ρ : PathTransport W.carrier G | ρ.comap W.outEnd = τ' ∧ ρ.comap W.inEnd = τ}
    (fun ρ => (chainPhase (ρ.cochain α) w'.chain : ℂ)) = conj _
  rw [Set.union_comm, hset, hw]
  refine Eq.trans (finsum_congr fun c => ?_)
    ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective (starRingEnd ℂ).injective _).symm
  change (chainPhase _ (-w.chain) : ℂ) / _ = conj ((chainPhase _ w.chain : ℂ) / _)
  rw [map_div₀, Complex.conj_natCast, chainPhase_neg_right, Circle.coe_inv_eq_conj]

end Laws

section Closed

/-- **A closed manifold**: its one matrix element is its Dijkgraaf–Witten invariant. -/
theorem isDijkgraafWittenInvariant_iff_eq_matrixElement
    {W : BordismB (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d)}
    {y y' : FundamentalCycle (ClosedOrientedManifold.empty d)} (w : W.FundamentalChain y y')
    (τ τ' : PathTransport (ClosedOrientedManifold.empty d).carrier G) (z : ℂ) :
    IsDijkgraafWittenInvariant α hα W.orientation z ↔ z = matrixElement α hα w τ τ' := by
  rw [isDijkgraafWittenInvariant_iff_eq_bundleIntegral W w.isFundamentalCycle
    (singularChainBoundary_eq_zero_of_isEmpty W w.isFundamentalCycle)]
  refine Eq.congr_right ?_
  unfold matrixElement
  rw [show Set.range W.inEnd ∪ Set.range W.outEnd = ∅ by
      rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_empty],
    show {ρ : PathTransport W.carrier G | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'} =
      Set.univ from Set.eq_univ_of_forall fun ρ =>
        ⟨PathTransport.eq_of_isEmpty _ _, PathTransport.eq_of_isEmpty _ _⟩]

/-- **The three-sphere**: the matrix element is `1 / |G|` for every cocycle. -/
theorem matrixElement_sphere_two {β : (Fin 3 → G) → Circle}
    (hβ : IsMulCocycleOf (1 : G →* MulAut Circle) β)
    {y y' : FundamentalCycle (ClosedOrientedManifold.empty 2)}
    (w : (BordismB.sphere 2).FundamentalChain y y')
    (τ τ' : PathTransport (ClosedOrientedManifold.empty 2).carrier G) :
    matrixElement β hβ w τ τ' = (Nat.card G : ℂ)⁻¹ :=
  ((isDijkgraafWittenInvariant_iff_eq_matrixElement w τ τ' _).1
    ((isDijkgraafWittenInvariant_sphere_iff hβ _).2 rfl)).symm

/-- The matrix element of the three-sphere is not `1` for a group with two elements or more. -/
theorem matrixElement_sphere_two_ne_one [Nontrivial G] {β : (Fin 3 → G) → Circle}
    (hβ : IsMulCocycleOf (1 : G →* MulAut Circle) β)
    {y y' : FundamentalCycle (ClosedOrientedManifold.empty 2)}
    (w : (BordismB.sphere 2).FundamentalChain y y')
    (τ τ' : PathTransport (ClosedOrientedManifold.empty 2).carrier G) :
    matrixElement β hβ w τ τ' ≠ 1 := by
  rw [matrixElement_sphere_two hβ w τ τ', ne_eq, inv_eq_one, Nat.cast_eq_one]
  exact Nat.ne_of_gt Finite.one_lt_card

/-- **The circle**: the matrix element is `|G|⁻¹ ∑ α g`. -/
theorem matrixElement_circle {β : (Fin 1 → G) → Circle}
    (hβ : IsMulCocycleOf (1 : G →* MulAut Circle) β)
    {y y' : FundamentalCycle (ClosedOrientedManifold.empty 0)}
    (w : (BordismB.closedFlatTorus 0).FundamentalChain y y')
    (τ τ' : PathTransport (ClosedOrientedManifold.empty 0).carrier G) :
    matrixElement β hβ w τ τ' = (Nat.card G : ℂ)⁻¹ * ∑ᶠ g : G, (β (fun _ => g) : ℂ) :=
  ((isDijkgraafWittenInvariant_iff_eq_matrixElement w τ τ' _).1
    ((isDijkgraafWittenInvariant_circle_iff hβ _).2 rfl)).symm

/-- **The twisted three-dimensional torus**: for `(ℤ / 2)³` and `(-1) ^ (a₁ b₂ c₃)` the matrix
element is `22`. -/
theorem matrixElement_closedFlatTorus
    {β : (Fin 3 → Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) → Circle}
    (hβ : IsMulCocycleOf (1 : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* MulAut Circle) β)
    (h : ∀ g, β g = ZMod.toCircle ((g 0).toAdd.1 * (g 1).toAdd.2.1 * (g 2).toAdd.2.2))
    {y y' : FundamentalCycle (ClosedOrientedManifold.empty 2)}
    (w : (BordismB.closedFlatTorus 2).FundamentalChain y y')
    (τ τ' : PathTransport (ClosedOrientedManifold.empty 2).carrier
      (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))) :
    matrixElement β hβ w τ τ' = 22 := by
  obtain rfl : β = fun g =>
      ZMod.toCircle ((g 0).toAdd.1 * (g 1).toAdd.2.1 * (g 2).toAdd.2.2) := funext h
  exact ((isDijkgraafWittenInvariant_iff_eq_matrixElement w τ τ' _).1
    isDijkgraafWittenInvariant_closedFlatTorus).symm

end Closed

section EmptyIncoming

/-- **An empty incoming end**: the amplitude of a state, a number, is this number times the
matrix element, the boundary value of the path integral. -/
theorem isAmplitude_iff_matrixElement_of_isEmpty [IsEmpty S.carrier] (W : BordismB S S')
    (Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S') :
    IsAmplitude α hα W Φ ↔
      ∀ (y : FundamentalCycle S) (y' : FundamentalCycle S') (w : W.FundamentalChain y y')
        (f : StateSpace α hα S) (τ : PathTransport S.carrier G)
        (τ' : PathTransport S'.carrier G),
        StateSpace.value τ' y' (Φ f) = StateSpace.value τ y f * matrixElement α hα w τ τ' := by
  have key : ∀ (τ : PathTransport S.carrier G) (τ' : PathTransport S'.carrier G)
      (w : singularChain W.carrier (d + 1)),
      bundleIntegral (Set.range W.inEnd ∪ Set.range W.outEnd)
          {ρ | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'}
          (fun ρ => (chainPhase (ρ.cochain α) w : ℂ)) =
        bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'}
          (fun ρ => (chainPhase (ρ.cochain α) w : ℂ)) := by
    intro τ τ' w
    rw [Set.range_eq_empty W.inEnd, Set.empty_union,
      show {ρ : PathTransport W.carrier G | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'} =
        {ρ | ρ.comap W.outEnd = τ'} from
          Set.ext fun ρ => and_iff_right (PathTransport.eq_of_isEmpty _ _)]
  rw [isAmplitude_iff_of_isEmpty]
  constructor
  · intro h y y' w f τ τ'
    have hb : singularChainBoundary W.carrier (d + 1) w.chain =
        singularChainPush d W.outEnd y'.chain := by
      have hb' : singularChainBoundary W.carrier (d + 1) w.chain =
          singularChainPush d W.outEnd y'.chain - singularChainPush d W.inEnd y.chain :=
        w.boundary_eq
      rw [hb', singularChain_eq_zero_of_isEmpty y.chain, map_zero, sub_zero]
    change Φ f τ' y'.chain = f τ y.chain * bundleIntegral _ _ _
    rw [key, h f τ' w.chain y'.chain w.isFundamentalCycle y'.isFundamentalCycle hb,
      singularChain_eq_zero_of_isEmpty y.chain,
      PathTransport.eq_of_isEmpty τ (PathTransport.trivial _ G)]
  · intro h f τ' w y' hw hy' hb
    have hb' : singularChainBoundary W.carrier (d + 1) w =
        singularChainPush d W.outEnd y' - singularChainPush d W.inEnd 0 := by
      rw [hb, map_zero, sub_zero]
    have e := h ⟨0, StateSpace.isFundamentalCycle_of_isEmpty 0⟩ ⟨y', hy'⟩
      { chain := w, boundary_eq := hb', isFundamentalCycle := hw } f
      (PathTransport.trivial _ G) τ'
    unfold matrixElement at e
    rw [key] at e
    exact e

/-- **The source's count `#(ι^*)⁻¹(γ)`**: untwisted, for a connected bordism whose boundary is
one connected outgoing end, the matrix element is the number of the homomorphisms of the
fundamental group of the bordism which extend the holonomy on the end. -/
theorem matrixElement_one_eq_card [IsEmpty S.carrier] [PathConnectedSpace S'.carrier]
    {W : BordismB S S'} [PathConnectedSpace W.carrier] {y : FundamentalCycle S}
    {y' : FundamentalCycle S'} (w : W.FundamentalChain y y') (x₀ : S'.carrier)
    (τ : PathTransport S.carrier G) (τ' : PathTransport S'.carrier G) :
    matrixElement (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) w τ τ' =
      (Nat.card {β : FundamentalGroup W.carrier (W.outEnd x₀) →* G // ∀ p : Path x₀ x₀,
        β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map W.outEnd.continuous))) =
          (τ'.toFun p)⁻¹} : ℂ) := by
  rw [← bundleIntegral_one_eq_card_extensions W.outEnd
    (fun a b hab => (Prod.ext_iff.1 (W.injective_outCollar hab)).2) x₀ τ']
  unfold matrixElement
  rw [Set.range_eq_empty W.inEnd, Set.empty_union,
    show {ρ : PathTransport W.carrier G | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'} =
      {ρ | ρ.comap W.outEnd = τ'} from
        Set.ext fun ρ => and_iff_right (PathTransport.eq_of_isEmpty _ _)]
  refine congrArg _ (funext fun ρ => ?_)
  rw [PathTransport.cochain_one, chainPhase_zero_left, Circle.coe_one]

end EmptyIncoming

section ConnectedIncoming

/-- **A connected incoming end with a point**: in terms of one flat bundle for every
homomorphism of the fundamental group an amplitude is the matrix of the matrix elements,
divided by the order of the group. -/
theorem IsAmplitude.value_eq_finsum_matrixElement [PathConnectedSpace S.carrier]
    {W : BordismB S S'} {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    (hΦ : IsAmplitude α hα W Φ) (x : S.carrier)
    (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
    (hτ : ∀ γ (p : Path x x),
      γ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = ((τ γ).toFun p)⁻¹)
    {y : FundamentalCycle S} {y' : FundamentalCycle S'} (w : W.FundamentalChain y y')
    (f : StateSpace α hα S) (τ' : PathTransport S'.carrier G) :
    StateSpace.value τ' y' (Φ f) = (Nat.card G : ℂ)⁻¹ *
      ∑ᶠ γ, matrixElement α hα w (τ γ) τ' * StateSpace.value (τ γ) y f := by
  have hτ' : ∀ γ, (τ γ).holonomyHom x = γ := fun γ => MonoidHom.ext fun c => by
    induction c using Quotient.inductionOn with
    | _ p => exact (hτ γ p).symm
  change Φ f τ' y'.chain = _
  rw [hΦ f τ' w.chain y.chain y'.chain w.isFundamentalCycle y.isFundamentalCycle
    y'.isFundamentalCycle w.boundary_eq]
  exact bundleIntegral_amplitude_eq_finsum_matrix W x τ hτ' f τ' w.chain y.chain y'.chain
    y.isFundamentalCycle y'.isFundamentalCycle w.boundary_eq

end ConnectedIncoming

section Cylinder

omit [Finite G] in
/-- The gauge transformations of the cylinder that are `1` on both ends leave no flat bundle
unchanged, the transformation `1` apart. -/
theorem card_stabilizer_cylinder_eq_one (ρ : PathTransport (BordismB.cylinder S).carrier G) :
    Nat.card {k : (BordismB.cylinder S).carrier → G //
      (∀ x ∈ Set.range (BordismB.cylinder S).inEnd ∪ Set.range (BordismB.cylinder S).outEnd,
        k x = 1) ∧ ρ.gauge k = ρ} = 1 := by
  have h := (Nat.card_eq_one_iff_unique.1 (card_stabilizer_eq_one_of_deformation
    (BordismB.cylinder S).outEnd (cylinderProj S) (cylinderDeformation S) ρ)).1
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun k k' => Subtype.ext ?_⟩, ⟨⟨fun _ => 1, fun _ _ => rfl, ρ.gauge_one⟩⟩⟩
  have h' := h.elim ⟨k.1, fun x hx => k.2.1 x (Or.inr hx), k.2.2⟩
    ⟨k'.1, fun x hx => k'.2.1 x (Or.inr hx), k'.2.2⟩
  exact Subtype.mk.inj h'

/-- **The cylinder in the untwisted theory**: the matrix element between two flat bundles is
the number of the gauge transformations from the outgoing one to the incoming one, that is of
the isomorphisms of the two bundles. -/
theorem matrixElement_cylinder_one {y y' : FundamentalCycle S}
    (w : (BordismB.cylinder S).FundamentalChain y y') (τ τ' : PathTransport S.carrier G) :
    matrixElement (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) w τ τ' =
      (Nat.card {k : S.carrier → G // τ'.gauge k = τ} : ℂ) := by
  classical
  let W := BordismB.cylinder S
  let P : C(W.carrier, S.carrier) := cylinderProj S
  have hPin : ∀ a, P (W.inEnd a) = a := fun a =>
    congrArg (fun f : C(S.carrier, S.carrier) => f a) (cylinderProj_comp_inEnd S)
  let ext : (S.carrier → G) → W.carrier → G := fun k x =>
    if x ∈ Set.range W.inEnd then k (P x) else 1
  have hext_in : ∀ k, ext k ∘ W.inEnd = k := fun k => funext fun a => by
    change (if W.inEnd a ∈ Set.range W.inEnd then k (P (W.inEnd a)) else 1) = k a
    rw [if_pos ⟨a, rfl⟩, hPin]
  have hext_out : ∀ k, ∀ x ∈ Set.range W.outEnd, ext k x = 1 := fun k x hx =>
    if_neg fun hc => Set.disjoint_left.1 (disjoint_range_inEnd_outEnd W) hc hx
  let C : Set (PathTransport W.carrier G) :=
    {ρ | ρ.comap W.inEnd = τ ∧ ρ.comap W.outEnd = τ'}
  have hbase_in : (τ'.comap P).comap W.inEnd = τ' := by
    rw [PathTransport.comap_comap, cylinderProj_comp_inEnd, PathTransport.comap_id]
  have hbase_out : (τ'.comap P).comap W.outEnd = τ' := by
    rw [PathTransport.comap_comap, cylinderProj_comp_outEnd, PathTransport.comap_id]
  let r : {k : S.carrier → G // τ'.gauge k = τ} → C := fun k =>
    ⟨(τ'.comap P).gauge (ext k.1),
      by rw [PathTransport.comap_gauge, hbase_in, hext_in, k.2], by
        rw [PathTransport.comap_gauge, hbase_out,
          show ext k.1 ∘ W.outEnd = fun _ => 1 from funext fun a => hext_out _ _ ⟨a, rfl⟩]
        exact τ'.gauge_one⟩
  have hbij : Function.Bijective fun k =>
      Quotient.mk (gaugeSetoid (Set.range W.inEnd ∪ Set.range W.outEnd) C) (r k) := by
    constructor
    · intro k k' hkk
      obtain ⟨l, hl, e⟩ := Quotient.exact hkk
      have e' : (τ'.comap P).gauge (ext k'.1) =
          (τ'.comap P).gauge fun x => ext k.1 x * l x := e.trans (PathTransport.gauge_gauge _ _ _)
      have hfix : (τ'.comap P).gauge (fun x => ext k.1 x * l x * (ext k'.1 x)⁻¹) =
          τ'.comap P := by
        rw [← PathTransport.gauge_gauge _ (fun x => ext k.1 x * l x) fun x => (ext k'.1 x)⁻¹,
          ← e', PathTransport.gauge_gauge]
        simp only [mul_inv_cancel]
        exact PathTransport.gauge_one _
      have h := (Nat.card_eq_one_iff_unique.1 (card_stabilizer_eq_one_of_deformation
        W.outEnd P (cylinderDeformation S) (τ'.comap P))).1
      have h1 := congrArg Subtype.val (h.elim
        ⟨fun x => ext k.1 x * l x * (ext k'.1 x)⁻¹, fun x hx => by
          simp only [hext_out _ x hx, hl x (Or.inr hx), mul_one, inv_one], hfix⟩
        ⟨fun _ => 1, fun _ _ => rfl, PathTransport.gauge_one _⟩)
      refine Subtype.ext (funext fun a => ?_)
      have h2 := congrFun h1 (W.inEnd a)
      simp only [hl _ (Or.inl ⟨a, rfl⟩), mul_one, mul_inv_eq_one] at h2
      exact ((congrFun (hext_in k.1) a).symm.trans h2).trans (congrFun (hext_in k'.1) a)
    · intro c
      induction c using Quotient.inductionOn with | _ ρ => ?_
      obtain ⟨m, hm, e⟩ := ρ.1.exists_eq_comap_comap_gauge W.outEnd P (cylinderDeformation S)
        (cylinderDeformation_outEnd S)
      rw [ρ.2.2] at e
      have hk : τ'.gauge (m ∘ W.inEnd) = τ := by
        conv_rhs => rw [← ρ.2.1, e]
        rw [PathTransport.comap_gauge, hbase_in]
      refine ⟨⟨m ∘ W.inEnd, hk⟩, Quotient.sound ⟨fun x => (ext (m ∘ W.inEnd) x)⁻¹ * m x, ?_, ?_⟩⟩
      · rintro x (⟨a, rfl⟩ | hx)
        · have h3 : ext (m ∘ W.inEnd) (W.inEnd a) = m (W.inEnd a) :=
            congrFun (hext_in (m ∘ W.inEnd)) a
          simp only [h3, inv_mul_cancel]
        · simp only [hext_out _ x hx, hm x hx, inv_one, mul_one]
      · change ρ.1 = ((τ'.comap P).gauge (ext (m ∘ W.inEnd))).gauge _
        rw [PathTransport.gauge_gauge]
        simp only [mul_inv_cancel_left]
        exact e
  unfold matrixElement
  refine (bundleIntegral_eq_finsum_of_bijective (Set.range W.inEnd ∪ Set.range W.outEnd) C _
    (fun ρ k _ _ _ => ?_) r hbij).trans ?_
  · simp only [PathTransport.cochain_one, chainPhase_zero_left]
  · rw [← finsum_one_eq_natCard]
    refine finsum_congr fun k => ?_
    rw [card_stabilizer_cylinder_eq_one, PathTransport.cochain_one, chainPhase_zero_left,
      Circle.coe_one, Nat.cast_one, div_one]

/-- **The interval, and every cylinder over a connected manifold**: untwisted, the matrix
element between two trivial bundles is the number of the elements of the group. -/
theorem matrixElement_cylinder_trivial [PathConnectedSpace S.carrier] {y y' : FundamentalCycle S}
    (w : (BordismB.cylinder S).FundamentalChain y y') :
    matrixElement (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) w
        (PathTransport.trivial S.carrier G) (PathTransport.trivial S.carrier G) =
      (Nat.card G : ℂ) := by
  rw [matrixElement_cylinder_one, ← card_stabilizer_trivial (G := G) (X := S.carrier)]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun k =>
    (and_iff_right fun x hx => absurd hx (Set.notMem_empty x)).symm))

/-- Untwisted, the matrix element of the cylinder between flat bundles which are not isomorphic
is `0`. -/
theorem matrixElement_cylinder_eq_zero {y y' : FundamentalCycle S}
    (w : (BordismB.cylinder S).FundamentalChain y y') (τ τ' : PathTransport S.carrier G)
    (h : ∀ k : S.carrier → G, τ'.gauge k ≠ τ) :
    matrixElement (1 : (Fin (d + 1) → G) → Circle) (isMulCocycleOf_one 1 (d + 1)) w τ τ' = 0 := by
  have : IsEmpty {k : S.carrier → G // τ'.gauge k = τ} := ⟨fun k => h k.1 k.2⟩
  rw [matrixElement_cylinder_one, Nat.card_of_isEmpty, Nat.cast_zero]

end Cylinder

end FiniteGauge
