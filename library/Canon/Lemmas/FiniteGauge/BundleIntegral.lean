/-
Path transports with the same holonomy, their actions on cycles, and integrals over one class of
flat bundles.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport

/-!
# Path transports with the same holonomy and integrals over one class of bundles

Lemmas for the amplitudes and the invariant of finite gauge theory in singular terms
(`FiniteGauge.bundleIntegral`, `FiniteGauge.holonomyAction₃`).

## Main results

* `PathTransport.exists_eq_gauge_of_forall_loop`: on a path-connected space, two path transports
  with the same values on the loops at one point differ by a gauge transformation that is `1` at
  this point.
* `FiniteGauge.chainPhase_cochain₃_gauge`: a gauge transformation multiplies the action of a
  path transport on a chain by the phase of the prism cochain on the boundary of the chain;
  `FiniteGauge.chainPhase_cochain₃_eq_of_forall_loop`: on chains without boundary the action
  depends on the holonomy only;
  `FiniteGauge.chainPhase_cochain₃_eq_one_of_simplyConnectedSpace`: on a simply connected space
  it is `1`.
* `FiniteGauge.chainPhase_cochain₃_eq_of_forall_loop_of_mem`: the same for the chains carried by
  a path-connected set, on any space.
* `FiniteGauge.card_stabilizer_trivial`: on a path-connected space the trivial path transport
  has as many automorphisms as the group has elements.
* `FiniteGauge.bundleIntegral_eq_of_forall_gauge`: the integral over a set of path transports
  that are all gauge equivalent; `FiniteGauge.bundleIntegral_empty`: over the empty set.
* `FiniteGauge.homotopic_refl_of_retract`, `FiniteGauge.subsingleton_fundamentalGroup_of_retract`,
  `FiniteGauge.chainPhase_cochain₃_eq_one_of_retract`: loops and cycles in a part of a space
  which is a retract image of a simply connected space, such as a summand of a disjoint union.
* `AlgebraicTopology.mem_singularChainsIn_univ`: every chain is carried by the whole space;
  `AlgebraicTopology.singularChain_eq_zero_of_isEmpty`, `PathTransport.eq_of_isEmpty`: spaces
  without points.
-/

open AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- Every singular chain is carried by the whole space. -/
theorem mem_singularChainsIn_univ {n : ℕ} (c : singularChain X n) :
    c ∈ singularChainsIn X Set.univ n := by
  induction c using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | single σ a => exact single_mem_singularChainsIn_of_forall_mem σ (fun _ => Set.mem_univ _) a

/-- A space without points has only the zero chain. -/
theorem singularChain_eq_zero_of_isEmpty [IsEmpty X] {n : ℕ} (z : singularChain X n) : z = 0 :=
  have := isEmpty_singularSimplex (X := X) n
  Subsingleton.elim _ _

/-- A chain carried by the empty set is zero. -/
theorem eq_zero_of_mem_singularChainsIn_empty {n : ℕ} {S : Set X} (hS : S = ∅)
    {c : singularChain X n} (hc : c ∈ singularChainsIn X S n) : c = 0 := by
  subst hS
  obtain ⟨c', rfl⟩ := hc
  have : IsEmpty (∅ : Set X) := Set.isEmpty_coe_sort.2 rfl
  rw [singularChain_eq_zero_of_isEmpty c', map_zero]

end AlgebraicTopology

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Two path transports on a path-connected space which agree on the loops at one point differ
by a gauge transformation that is `1` at this point. -/
theorem exists_eq_gauge_of_forall_loop [PathConnectedSpace X] (τ τ' : PathTransport X G)
    (x₀ : X) (hl : ∀ p : Path x₀ x₀, τ'.toFun p = τ.toFun p) :
    ∃ h : X → G, h x₀ = 1 ∧ τ' = τ.gauge h := by
  let p : ∀ x : X, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  refine ⟨fun x => (τ.toFun (p x))⁻¹ * τ'.toFun (p x), ?_, ext' fun {x y} γ => ?_⟩
  · change (τ.toFun (p x₀))⁻¹ * τ'.toFun (p x₀) = 1
    rw [hl, inv_mul_cancel]
  · rw [gauge_toFun]
    have h := hl (((p x).trans γ).trans (p y).symm)
    rw [τ'.map_trans, τ'.map_trans, τ.map_trans, τ.map_trans, toFun_symm, toFun_symm] at h
    have h' : τ'.toFun γ =
        (τ'.toFun (p x))⁻¹ * τ.toFun (p x) * τ.toFun γ * (τ.toFun (p y))⁻¹ * τ'.toFun (p y) := by
      have e : τ'.toFun γ = (τ'.toFun (p x))⁻¹ * (τ'.toFun (p x) * τ'.toFun γ *
          (τ'.toFun (p y))⁻¹) * τ'.toFun (p y) := by group
      rw [e, h]
      group
    rw [h']
    group

/-- Two path transports on a space without points are equal. -/
theorem eq_of_isEmpty [IsEmpty X] (τ τ' : PathTransport X G) : τ = τ' :=
  ext' fun {x} => isEmptyElim x

end PathTransport

namespace FiniteGauge

variable {G : Type*} [Group G]

section Phase

variable {X : Type} [TopologicalSpace X]

/-- The action of the trivial path transport, for a group `3`-cocycle, is `1` on every chain. -/
theorem chainPhase_cochain₃_trivial {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (w : singularChain X 3) :
    chainPhase ((PathTransport.trivial X G).cochain₃ α) w = 1 := by
  rw [PathTransport.cochain₃_trivial hα, chainPhase_zero_left]

/-- A gauge transformation multiplies the action of a path transport, for a group `3`-cocycle,
by the phase of the prism cochain on the boundary of the chain. -/
theorem chainPhase_cochain₃_gauge {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (τ : PathTransport X G) (h : X → G)
    (w : singularChain X 3) :
    chainPhase ((τ.gauge h).cochain₃ α) w =
      chainPhase (τ.cochain₃ α) w *
        chainPhase (τ.prism₃ α h) (singularChainBoundary X 3 w) := by
  rw [τ.cochain₃_gauge hα h, chainPhase_add_left, chainPhase_singularCoboundary]

/-- The action of a path transport, for a group `3`-cocycle, on a chain without boundary is
invariant under gauge transformations. -/
theorem chainPhase_cochain₃_gauge_of_boundary_eq_zero {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (τ : PathTransport X G) (h : X → G)
    {w : singularChain X 3} (hw : singularChainBoundary X 3 w = 0) :
    chainPhase ((τ.gauge h).cochain₃ α) w = chainPhase (τ.cochain₃ α) w := by
  rw [chainPhase_cochain₃_gauge hα, hw, chainPhase_zero_right, mul_one]

/-- On a path-connected space, two path transports with the same values on the loops at one
point have the same action, for a group `3`-cocycle, on every chain without boundary. -/
theorem chainPhase_cochain₃_eq_of_forall_loop [PathConnectedSpace X] {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (τ τ' : PathTransport X G) (x₀ : X)
    (hl : ∀ p : Path x₀ x₀, τ'.toFun p = τ.toFun p) {w : singularChain X 3}
    (hw : singularChainBoundary X 3 w = 0) :
    chainPhase (τ'.cochain₃ α) w = chainPhase (τ.cochain₃ α) w := by
  obtain ⟨h, -, rfl⟩ := PathTransport.exists_eq_gauge_of_forall_loop τ τ' x₀ hl
  exact chainPhase_cochain₃_gauge_of_boundary_eq_zero hα τ h hw

/-- Two path transports with the same values on the loops at a point of a path-connected set
`S` have the same action, for a group `3`-cocycle, on every chain without boundary carried by
`S`. -/
theorem chainPhase_cochain₃_eq_of_forall_loop_of_mem {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (τ τ' : PathTransport X G) {S : Set X}
    (hS : IsPathConnected S) {x₀ : X} (hx₀ : x₀ ∈ S)
    (hl : ∀ p : Path x₀ x₀, τ'.toFun p = τ.toFun p) {w : singularChain X 3}
    (hwS : w ∈ singularChainsIn X S 3) (hw : singularChainBoundary X 3 w = 0) :
    chainPhase (τ'.cochain₃ α) w = chainPhase (τ.cochain₃ α) w := by
  obtain ⟨w₀, rfl⟩ := hwS
  let ι : C(S, X) := (ContinuousMap.id X).restrict S
  change chainPhase (τ'.cochain₃ α) (singularChainPush 3 ι w₀) =
    chainPhase (τ.cochain₃ α) (singularChainPush 3 ι w₀)
  have hw₀ : singularChainBoundary S 3 w₀ = 0 := by
    have h : singularChainBoundary X 3 (singularChainPush 3 ι w₀) = 0 := hw
    rw [singularChainBoundary_singularChainPush] at h
    exact Finsupp.mapDomain_injective (singularSimplexMap_injective 2 Subtype.val_injective)
      (h.trans (map_zero (singularChainPush 2 ι)).symm)
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 hS
  rw [chainPhase_singularChainPush, chainPhase_singularChainPush]
  exact chainPhase_cochain₃_eq_of_forall_loop hα (τ.comap ι) (τ'.comap ι) ⟨x₀, hx₀⟩
    (fun p => hl (p.map ι.continuous)) hw₀

/-- On a simply connected space the action of every path transport, for a group `3`-cocycle, on
a chain without boundary is `1`: every flat bundle is trivial. -/
theorem chainPhase_cochain₃_eq_one_of_simplyConnectedSpace [SimplyConnectedSpace X]
    {α : G → G → G → Circle} (hα : groupCohomology.IsMulCocycle₃B α) (τ : PathTransport X G)
    {w : singularChain X 3} (hw : singularChainBoundary X 3 w = 0) :
    chainPhase (τ.cochain₃ α) w = 1 := by
  obtain ⟨h, rfl⟩ := τ.exists_eq_trivial_gauge
  rw [chainPhase_cochain₃_gauge_of_boundary_eq_zero hα _ h hw, chainPhase_cochain₃_trivial hα]

end Phase

section Retract

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- If a set `S` of `X` is fixed by `i ∘ r`, for continuous maps `i` from `Y` to `X` and `r` from
`X` to `Y`, and `Y` is simply connected, then every loop of `X` which stays in `S` is homotopic to
the constant loop. -/
theorem homotopic_refl_of_retract [SimplyConnectedSpace Y] (i : C(Y, X)) (r : C(X, Y))
    {S : Set X} (hS : ∀ x ∈ S, i (r x) = x) {x : X} (p : Path x x) (hp : ∀ t, p t ∈ S) :
    p.Homotopic (Path.refl x) := by
  have hx : i (r x) = x := by
    have h := hS _ (hp 0)
    rwa [p.source] at h
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p.map r.continuous) (Path.refl (r x))
  refine ⟨{ toFun := fun ts => i (F ts)
            continuous_toFun := i.continuous.comp F.continuous
            map_zero_left := fun s => ?_
            map_one_left := fun s => ?_
            prop' := fun t s hs => ?_ }⟩
  · simp only [ContinuousMap.HomotopyWith.apply_zero, Path.coe_toContinuousMap, Path.map_coe,
      Function.comp_apply]
    exact hS _ (hp s)
  · simp only [ContinuousMap.HomotopyWith.apply_one, Path.coe_toContinuousMap, Path.refl_apply]
    exact hx
  · rcases hs with rfl | rfl
    · change i (F (t, 0)) = p 0
      rw [F.source, p.source]
      exact hx
    · change i (F (t, 1)) = p 1
      rw [F.target, p.target]
      exact hx

/-- In the situation of `homotopic_refl_of_retract`, if all loops at `x` stay in `S`, the
fundamental group at `x` is trivial. -/
theorem subsingleton_fundamentalGroup_of_retract [SimplyConnectedSpace Y] (i : C(Y, X))
    (r : C(X, Y)) {S : Set X} (hS : ∀ x ∈ S, i (r x) = x) (x : X)
    (hx : ∀ (p : Path x x) (t : unitInterval), p t ∈ S) :
    Subsingleton (FundamentalGroup X x) := by
  have h : ∀ c : FundamentalGroup X x, c = 1 := by
    intro c
    induction c using Quotient.inductionOn with
    | _ p => exact Quotient.sound (homotopic_refl_of_retract i r hS p (hx p))
  exact ⟨fun a b => by rw [h a, h b]⟩

/-- In the situation of `homotopic_refl_of_retract`, for an injective map `i`, the action of
every path transport of `X`, for a group `3`-cocycle, is `1` on every chain without boundary
carried by `S`. -/
theorem chainPhase_cochain₃_eq_one_of_retract [SimplyConnectedSpace Y] {α : G → G → G → Circle}
    (hα : groupCohomology.IsMulCocycle₃B α) (i : C(Y, X)) (r : C(X, Y))
    (hi : Function.Injective i) {S : Set X} (hS : ∀ x ∈ S, i (r x) = x)
    (τ : PathTransport X G) {w : singularChain X 3} (hwS : w ∈ singularChainsIn X S 3)
    (hw : singularChainBoundary X 3 w = 0) : chainPhase (τ.cochain₃ α) w = 1 := by
  obtain ⟨v, rfl⟩ := hwS
  let ι : C(S, X) := (ContinuousMap.id X).restrict S
  have hι : ι = i.comp (r.comp ι) := ContinuousMap.ext fun x => (hS _ x.2).symm
  have e : singularChainPush 3 ι v = singularChainPush 3 i (singularChainPush 3 (r.comp ι) v) := by
    rw [← singularChainPush_comp, ← hι]
  change chainPhase (τ.cochain₃ α) (singularChainPush 3 ι v) = 1
  have hw' : singularChainBoundary X 3 (singularChainPush 3 ι v) = 0 := hw
  rw [e] at hw' ⊢
  rw [singularChainBoundary_singularChainPush] at hw'
  have hw₀ : singularChainBoundary Y 3 (singularChainPush 3 (r.comp ι) v) = 0 :=
    Finsupp.mapDomain_injective (singularSimplexMap_injective 2 hi)
      (hw'.trans (map_zero (singularChainPush 2 i)).symm)
  rw [chainPhase_singularChainPush]
  exact chainPhase_cochain₃_eq_one_of_simplyConnectedSpace hα (τ.comap i) hw₀

end Retract

section Integral

variable {X : Type} [TopologicalSpace X]

/-- On a path-connected space the trivial path transport is left unchanged by as many gauge
transformations as the group has elements: the constant functions. -/
theorem card_stabilizer_trivial [PathConnectedSpace X] :
    Nat.card {k : X → G // (∀ x ∈ (∅ : Set X), k x = 1) ∧
      (PathTransport.trivial X G).gauge k = PathTransport.trivial X G} = Nat.card G := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine Nat.card_congr
    { toFun := fun k => k.1 x₀
      invFun := fun g => ⟨fun _ => g, fun _ hx => absurd hx (Set.notMem_empty _),
        PathTransport.trivial_gauge_const g⟩
      left_inv := fun k => ?_
      right_inv := fun g => rfl }
  obtain ⟨c, hc⟩ := (PathTransport.trivial_gauge_eq_self_iff k.1).1 k.2.2
  refine Subtype.ext ?_
  change (fun _ => k.1 x₀) = k.1
  rw [hc]

/-- On a space without points every path transport has exactly one automorphism. -/
theorem card_stabilizer_of_isEmpty [IsEmpty X] (B : Set X) (ρ : PathTransport X G) :
    Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun k k' => Subtype.ext (funext fun x => isEmptyElim x)⟩,
    ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x, PathTransport.eq_of_isEmpty _ _⟩⟩⟩

/-- The sum of ones over a type is the number of its elements, `0` for an infinite type. -/
theorem finsum_one_eq_natCard (ι : Type*) : ∑ᶠ _ : ι, (1 : ℂ) = (Nat.card ι : ℂ) := by
  rcases finite_or_infinite ι with h | h
  · have := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      nsmul_eq_mul, mul_one]
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]
    refine finsum_of_infinite_support ?_
    rw [Function.support_const one_ne_zero]
    exact Set.infinite_univ

/-- The integral over an empty set of flat bundles is `0`. -/
theorem bundleIntegral_empty (B : Set X) (F : PathTransport X G → ℂ) :
    bundleIntegral B (∅ : Set (PathTransport X G)) F = 0 := by
  have : IsEmpty (Quotient (gaugeSetoid B (∅ : Set (PathTransport X G)))) :=
    ⟨fun c => Quotient.inductionOn c fun ρ => ρ.2⟩
  exact finsum_of_isEmpty _

/-- **The integral over one class.**  If all path transports of the set `C` are gauge
transforms of `ρ₀` by gauge transformations that are `1` on `B`, and `F` takes the value
`F ρ₀` on all of them, then the integral of `F` over `C` is `F ρ₀` divided by the number of
the gauge transformations, `1` on `B`, that leave `ρ₀` unchanged. -/
theorem bundleIntegral_eq_of_forall_gauge (B : Set X) {C : Set (PathTransport X G)}
    (F : PathTransport X G → ℂ) {ρ₀ : PathTransport X G} (h₀ : ρ₀ ∈ C)
    (hC : ∀ ρ ∈ C, ∃ k : X → G, (∀ x ∈ B, k x = 1) ∧ ρ = ρ₀.gauge k)
    (hF : ∀ ρ ∈ C, F ρ = F ρ₀) :
    bundleIntegral B C F =
      F ρ₀ / (Nat.card {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ₀.gauge k = ρ₀} : ℂ) := by
  have hsub : Subsingleton (Quotient (gaugeSetoid B C)) := by
    refine ⟨fun c c' => ?_⟩
    induction c using Quotient.inductionOn with | _ ρ => ?_
    induction c' using Quotient.inductionOn with | _ ρ' => ?_
    refine Quotient.sound ?_
    obtain ⟨k, hk, e⟩ := hC ρ.1 ρ.2
    obtain ⟨k', hk', e'⟩ := hC ρ'.1 ρ'.2
    refine ⟨fun x => (k x)⁻¹ * k' x, fun x hx => ?_, ?_⟩
    · change (k x)⁻¹ * k' x = 1
      rw [hk x hx, hk' x hx, inv_one, one_mul]
    · rw [e', e, PathTransport.gauge_gauge]
      congr 1
      funext x
      group
  let c₀ : Quotient (gaugeSetoid B C) := Quotient.mk _ ⟨ρ₀, h₀⟩
  have huniq : Unique (Quotient (gaugeSetoid B C)) :=
    ⟨⟨c₀⟩, fun c => Subsingleton.elim _ _⟩
  rw [bundleIntegral, finsum_unique]
  obtain ⟨k, hk, e⟩ := hC _ (default : Quotient (gaugeSetoid B C)).out.2
  rw [hF _ (default : Quotient (gaugeSetoid B C)).out.2]
  congr 2
  rw [e]
  exact (Nat.card_congr (stabilizerEquivGauge B ρ₀ k hk)).symm

/-- The integral over flat bundles of a function times a constant is the integral of the
function times the constant. -/
theorem bundleIntegral_mul_const (B : Set X) (C : Set (PathTransport X G))
    (F : PathTransport X G → ℂ) (c : ℂ) :
    bundleIntegral B C (fun ρ => F ρ * c) = bundleIntegral B C F * c := by
  unfold bundleIntegral
  rw [finsum_mul]
  exact finsum_congr fun q => by rw [mul_div_right_comm]

/-- On a space without points there is one path transport, with one automorphism: the integral
over a set of path transports which is not empty is the value at its element. -/
theorem bundleIntegral_eq_of_isEmpty [IsEmpty X] (B : Set X) {C : Set (PathTransport X G)}
    (F : PathTransport X G → ℂ) {ρ₀ : PathTransport X G} (h₀ : ρ₀ ∈ C) :
    bundleIntegral B C F = F ρ₀ := by
  rw [bundleIntegral_eq_of_forall_gauge B F h₀
    (fun ρ _ => ⟨fun x => isEmptyElim x, fun x => isEmptyElim x,
      PathTransport.eq_of_isEmpty _ _⟩)
    (fun ρ _ => by rw [PathTransport.eq_of_isEmpty ρ ρ₀]), card_stabilizer_of_isEmpty,
    Nat.cast_one, div_one]

end Integral

end FiniteGauge
