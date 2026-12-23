import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuation of local maps over a simply connected space

Let a group `G` act on a set `Y`, and let `f i : B → Y` be maps given on the members `U i` of an
open cover of a space `B`, any two of which differ near each common point by an element of `G`,
an element of `G` being determined by its action on the values of any `f i` near a point (a
rigidity condition). If `B` is simply connected and locally path connected, the maps can be
continued to a single map `dev : B → Y` that differs from each `f i` near each point of `U i`
by an element of `G`.

The germs of the maps `g • f i` form a covering space of `B` with the discrete fibre `G`, which is
built here as a fibre bundle from its coordinate changes; a covering of a simply connected, locally
path connected space has a continuous section, and `dev` evaluates the germs of a section.

Two continuations over a preconnected space differ by one element of `G`, and a group acting on
`B` so that it permutes the continuations acts on the values of a continuation through a
homomorphism to `G`, the holonomy.

## Main results

* `exists_forall_eventually_eq_smul`: the continuation `dev`.
* `exists_forall_eq_smul_of_eventually_eq_smul`: two continuations differ by an element of `G`.
* `existsUnique_forall_eventually_eq_smul`: the continuation with a prescribed germ at a point.
* `exists_monoidHom_forall_smul_eq`: the holonomy homomorphism.
-/

open Set Filter Topology Bundle

section

variable {B Y G ι : Type*} [TopologicalSpace B] [Group G] [MulAction G Y] {U : ι → Set B}
  {f : ι → B → Y}

/-- The element of `G` by which `f j` differs from `f i` near `x`, and `1` if there is none. -/
private noncomputable def transition (f : ι → B → Y) (G : Type*) [Group G] [MulAction G Y]
    (i j : ι) (x : B) : G :=
  open Classical in if h : ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y then h.choose else 1

/-- If near each point of `U i ∩ U j` the map `f j` is the map `f i` followed by an element of `G`,
then near a point `x` of `U i ∩ U j` the map `f j` is `f i` followed by `transition f G i j x`. -/
private theorem transition_spec
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    {i j : ι} {x : B} (hx : x ∈ U i ∩ U j) :
    ∀ᶠ y in 𝓝 x, f j y = transition f G i j x • f i y := by
  rw [transition, dif_pos (hcompat i j x hx)]
  exact (hcompat i j x hx).choose_spec

/-- If an element of `G` that fixes `f i` near a point of `U i` is `1`, then an element `g` such
that `f j` is `f i` followed by `g` near a point `x` of `U i ∩ U j` is `transition f G i j x`. -/
private theorem transition_unique
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {i j : ι} {x : B} (hx : x ∈ U i ∩ U j) {g : G} (hg : ∀ᶠ y in 𝓝 x, f j y = g • f i y) :
    transition f G i j x = g := by
  have h : (transition f G i j x)⁻¹ * g = 1 := by
    refine hrigid i x hx.1 _ ?_
    filter_upwards [hg, transition_spec hcompat hx] with y h1 h2
    rw [mul_smul, ← h1, h2, inv_smul_smul]
  rw [← mul_one (transition f G i j x), ← h, mul_inv_cancel_left]

/-- For open sets `U i`, the element `transition f G i j y` does not depend on `y` near a point `x`
of `U i ∩ U j`. -/
private theorem transition_eventually_eq (hU : ∀ i, IsOpen (U i))
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {i j : ι} {x : B} (hx : x ∈ U i ∩ U j) :
    ∀ᶠ y in 𝓝 x, transition f G i j y = transition f G i j x := by
  filter_upwards [((hU i).inter (hU j)).mem_nhds hx,
    eventually_eventually_nhds.2 (transition_spec hcompat hx)] with y hy h
  exact transition_unique hcompat hrigid hy h

/-- The transition element from `f i` to itself at a point of `U i` is `1`. -/
private theorem transition_self
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {i : ι} {x : B} (hx : x ∈ U i) : transition f G i i x = 1 :=
  transition_unique hcompat hrigid ⟨hx, hx⟩ (Eventually.of_forall fun _ => (one_smul G _).symm)

/-- The transition elements satisfy the cocycle law at a point `x` of `U i`, `U j` and `U k`:
`transition f G i k x = transition f G j k x * transition f G i j x`. -/
private theorem transition_mul
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {i j k : ι} {x : B} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    transition f G i k x = transition f G j k x * transition f G i j x := by
  refine transition_unique hcompat hrigid ⟨hi, hk⟩ ?_
  filter_upwards [transition_spec hcompat ⟨hi, hj⟩, transition_spec hcompat ⟨hj, hk⟩] with y h1 h2
  rw [h2, h1, mul_smul]

/-- The covering space of the germs of the maps `g • f i`, as a fibre bundle with the discrete
fibre `G`: over `U i` the germ of `g • f i` has the coordinate `g`. -/
private noncomputable def germCore [TopologicalSpace G] [DiscreteTopology G]
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1) :
    FiberBundleCore ι B G where
  baseSet := U
  isOpen_baseSet := hU
  indexAt x := (hcov x).choose
  mem_baseSet_at x := (hcov x).choose_spec
  coordChange i j x g := g * (transition f G i j x)⁻¹
  coordChange_self i x hx g := by
    rw [transition_self hcompat hrigid hx, inv_one, mul_one]
  continuousOn_coordChange i j := by
    rintro ⟨x, g⟩ ⟨hx, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ∀ᶠ q : B × G in 𝓝 (x, g), transition f G i j q.1 = transition f G i j x :=
      continuous_fst.continuousAt.eventually (transition_eventually_eq hU hcompat hrigid hx)
    have h2 : ∀ᶠ q : B × G in 𝓝 (x, g), q.2 = g :=
      continuous_snd.continuousAt.eventually ((isOpen_discrete {g}).mem_nhds (mem_singleton g))
    refine (continuousAt_const (y := g * (transition f G i j x)⁻¹)).congr ?_
    filter_upwards [h1, h2] with q hq1 hq2
    rw [hq1, hq2]
  coordChange_comp i j k x hx g := by
    rw [transition_mul hcompat hrigid hx.1.1 hx.1.2 hx.2, mul_inv_rev, mul_assoc]

/-- **Continuation over a simply connected space.** Let `f i : B → Y` be maps given on the members
`U i` of an open cover of a simply connected, locally path connected space `B`, and let a group `G`
act on `Y` so that near each point of `U i ∩ U j` the map `f j` is `g • f i` for an element `g` of
`G`, and so that only the unit of `G` fixes the values of `f i` near a point of `U i`. Then there
is a map `dev : B → Y` that near each point of each `U i` is `g • f i` for an element `g` of
`G`. -/
theorem exists_forall_eventually_eq_smul [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1) :
    ∃ dev : B → Y, ∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev y = g • f i y := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let Z : FiberBundleCore ι B G := germCore hU hcov hcompat hrigid
  have hcover : IsCoveringMap (π G Z.Fiber) := FiberBundle.isCoveringMap
  obtain ⟨x₀⟩ : Nonempty B := PathConnectedSpace.nonempty
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcover.existsUnique_continuousMap_lifts (ContinuousMap.id B) x₀
    (⟨x₀, (1 : G)⟩ : Z.TotalSpace) rfl
  have hs' : ∀ y, (s y).1 = y := fun y => congrFun hs y
  -- the coordinate of a germ in the trivialisation over `U i`
  have hcoord : ∀ (i : ι) (p : Z.TotalSpace), (Z.localTriv i p).2 =
      (id p.2 : G) * (transition f G (Z.indexAt p.1) i p.1)⁻¹ := fun i p => rfl
  refine ⟨fun y => (id (s y).2 : G) • f (Z.indexAt (s y).1) (s y).1, fun i x hx => ?_⟩
  refine ⟨(Z.localTriv i (s x)).2, ?_⟩
  have hsx : s x ∈ (Z.localTriv i).source := by
    rw [Z.mem_localTriv_source]
    change (s x).1 ∈ U i
    rwa [hs' x]
  have hcont : ContinuousAt (fun y => (Z.localTriv i (s y)).2) x :=
    continuous_snd.continuousAt.comp
      (((Z.localTriv i).continuousOn.continuousAt
        ((Z.localTriv i).open_source.mem_nhds hsx)).comp s.continuous.continuousAt)
  have hconst : ∀ᶠ y in 𝓝 x, (Z.localTriv i (s y)).2 = (Z.localTriv i (s x)).2 :=
    hcont.eventually ((isOpen_discrete {(Z.localTriv i (s x)).2}).mem_nhds (mem_singleton _))
  filter_upwards [hconst, (hU i).mem_nhds hx] with y hy hyU
  have hyU' : (s y).1 ∈ U i := by rwa [hs' y]
  have hidx : (s y).1 ∈ U (Z.indexAt (s y).1) := Z.mem_baseSet_at _
  have h1 := (transition_spec hcompat (i := Z.indexAt (s y).1) (j := i) ⟨hidx, hyU'⟩).self_of_nhds
  have h2 : f i y = f i (s y).1 := by rw [hs' y]
  rw [← hy, hcoord, h2, h1, ← mul_smul, inv_mul_cancel_right]

/-- An element of `G` is determined by its action on the values of a continuation near a
point. -/
theorem eq_of_eventually_smul_eq_smul (hcov : ∀ x, ∃ i, x ∈ U i)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {dev : B → Y} (hdev : ∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev y = g • f i y)
    {k k' : G} {x : B} (h : ∀ᶠ y in 𝓝 x, k • dev y = k' • dev y) : k = k' := by
  obtain ⟨i, hi⟩ := hcov x
  obtain ⟨g, hg⟩ := hdev i x hi
  have h1 : g⁻¹ * k'⁻¹ * k * g = 1 := by
    refine hrigid i x hi _ ?_
    filter_upwards [h, hg] with y hy hgy
    rw [mul_smul, mul_smul, mul_smul, ← hgy, hy, inv_smul_smul, hgy, inv_smul_smul]
  have h2 : k'⁻¹ * k = 1 := by
    have := congrArg (fun a => g * a * g⁻¹) h1
    simpa [mul_assoc] using this
  exact (inv_mul_eq_one.1 h2).symm

/-- **Uniqueness of continuations.** Two continuations over a preconnected space differ by an
element of `G`. -/
theorem exists_forall_eq_smul_of_eventually_eq_smul [PreconnectedSpace B]
    (hcov : ∀ x, ∃ i, x ∈ U i)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {dev dev' : B → Y} (hdev : ∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev y = g • f i y)
    (hdev' : ∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev' y = g • f i y) :
    ∃ g : G, ∀ x, dev' x = g • dev x := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x⟩
  have hloc : ∀ x : B, ∃ k : G, ∀ᶠ y in 𝓝 x, dev' y = k • dev y := fun x => by
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨g, hg⟩ := hdev i x hi
    obtain ⟨g', hg'⟩ := hdev' i x hi
    refine ⟨g' * g⁻¹, ?_⟩
    filter_upwards [hg, hg'] with y h h'
    rw [h, h', mul_smul, inv_smul_smul]
  choose k hk using hloc
  have hconst : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq k).2 fun x => ?_
    filter_upwards [eventually_eventually_nhds.2 (hk x)] with y hy
    refine eq_of_eventually_smul_eq_smul hcov hrigid hdev (x := y) ?_
    filter_upwards [hy, hk y] with z h h'
    rw [← h, h']
  refine ⟨k x₀, fun x => ?_⟩
  rw [← hconst.apply_eq_of_preconnectedSpace x x₀]
  exact (hk x).self_of_nhds

/-- **Continuation with a prescribed germ.** Over a simply connected, locally path connected
space there is exactly one continuation that agrees with `f i₀` near a given point of `U i₀`. -/
theorem existsUnique_forall_eventually_eq_smul [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {i₀ : ι} {x₀ : B} (hx₀ : x₀ ∈ U i₀) :
    ∃! dev : B → Y, (∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev y = g • f i y) ∧
      ∀ᶠ y in 𝓝 x₀, dev y = f i₀ y := by
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul hU hcov hcompat hrigid
  obtain ⟨g₀, hg₀⟩ := hdev i₀ x₀ hx₀
  refine ⟨fun y => g₀⁻¹ • dev y, ⟨fun i x hx => ?_, ?_⟩, fun dev' hdev' => ?_⟩
  · obtain ⟨g, hg⟩ := hdev i x hx
    refine ⟨g₀⁻¹ * g, ?_⟩
    filter_upwards [hg] with y hy
    rw [hy, mul_smul]
  · filter_upwards [hg₀] with y hy
    rw [hy, inv_smul_smul]
  · obtain ⟨g, hg⟩ := exists_forall_eq_smul_of_eventually_eq_smul hcov hrigid hdev hdev'.1
    have h1 : g * g₀ = 1 := by
      refine hrigid i₀ x₀ hx₀ _ ?_
      filter_upwards [hg₀, hdev'.2] with y hy hy'
      rw [mul_smul, ← hy, ← hg, hy']
    funext y
    rw [hg y, eq_inv_of_mul_eq_one_left h1]

/-- **Holonomy of a continuation.** Let a group `Γ` act on a connected space `B` so that every
translate `x ↦ dev (γ • x)` of a continuation `dev` is again a continuation. Then there is a
homomorphism `hol : Γ →* G` with `dev (γ • x) = hol γ • dev x`. -/
theorem exists_monoidHom_forall_smul_eq {Γ : Type*} [Group Γ] [MulAction Γ B] [ConnectedSpace B]
    (hcov : ∀ x, ∃ i, x ∈ U i)
    (hrigid : ∀ i, ∀ x ∈ U i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1)
    {dev : B → Y} (hdev : ∀ i, ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev y = g • f i y)
    (hΓ : ∀ (γ : Γ) (i : ι), ∀ x ∈ U i, ∃ g : G, ∀ᶠ y in 𝓝 x, dev (γ • y) = g • f i y) :
    ∃ hol : Γ →* G, ∀ (γ : Γ) (x : B), dev (γ • x) = hol γ • dev x := by
  have hex : ∀ γ : Γ, ∃ g : G, ∀ x, dev (γ • x) = g • dev x := fun γ =>
    exists_forall_eq_smul_of_eventually_eq_smul hcov hrigid hdev (hΓ γ)
  choose hol hhol using hex
  obtain ⟨x₀⟩ : Nonempty B := inferInstance
  have huniq : ∀ {k k' : G}, (∀ x, k • dev x = k' • dev x) → k = k' := fun h =>
    eq_of_eventually_smul_eq_smul hcov hrigid hdev (x := x₀) (Eventually.of_forall h)
  refine ⟨⟨⟨hol, ?_⟩, fun γ γ' => ?_⟩, hhol⟩
  · refine huniq fun x => ?_
    rw [← hhol, one_smul, one_smul]
  · refine huniq fun x => ?_
    rw [← hhol, mul_smul, hhol, hhol, mul_smul]

end
