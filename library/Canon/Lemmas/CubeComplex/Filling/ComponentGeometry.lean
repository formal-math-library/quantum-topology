/-
The geometry of the components of a class.
-/
import Canon.Lemmas.CubeComplex.Filling.Component
import Canon.Lemmas.CubeComplex.Filling.Gates
import Canon.Lemmas.CubeComplex.Filling.LinkedGates

/-!
# The geometry of components

In a prepared system the union of the carriers and absorbed cores of a component is quasiconvex,
projects boundedly on the cores that it does not absorb and fellow-travels boundedly with any
other component of its class.  All constants are linear in `δ + B + 1`.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.exists_mem_componentSet_near`: quasiconvexity.
* `CubeComplex.Filling.Setting.IsPrepared.dist_gate_le_of_not_absorbs`: bounded projection.
* `CubeComplex.Filling.Setting.IsPrepared.exists_bound_of_ne`: bounded fellow-travelling.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R n s : ℕ}

/-- An edge of the crossing graph. -/
theorem crossingGraph_adj {q : P} {j : ι} (hn : S.cls q = n) (h : S.CutsCore q j) :
    (S.crossingGraph n).Adj (.inl q) (.inr j) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inl_ne_inr, Or.inl ⟨q, j, hn, h, rfl, rfl⟩⟩

/-- The hyperplanes of a component are connected in the crossing graph. -/
theorem InComponent.reachable {κ : S.ClassComponent n} {p q : P} (hp : InComponent κ p)
    (hq : InComponent κ q) : (S.crossingGraph n).Reachable (.inl p) (.inl q) := by
  obtain ⟨hp, rfl⟩ := hp
  obtain ⟨hq, he⟩ := hq
  suffices ∀ x y : S.X.RegionEdge (S.classSet n), Relation.EqvGen (CrossedTogether S.core) x y →
      (S.crossingGraph n).Reachable (.inl x.1) (.inl y.1) from
    this ⟨p, hp⟩ ⟨q, hq⟩ (Quot.eqvGen_exact he.symm)
  intro x y hxy
  induction hxy with
  | rel x y h =>
    obtain ⟨i, hx, hy⟩ := h
    exact (crossingGraph_adj x.2.1 hx).reachable.trans (crossingGraph_adj y.2.1 hy).reachable.symm
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two hyperplanes of a component are joined by a chain. -/
theorem InComponent.exists_isChain {κ : S.ClassComponent n} {p q : P} (hp : InComponent κ p)
    (hq : InComponent κ q) (hne : p ≠ q) : ∃ (s : ℕ) (P' : ℕ → P) (I : ℕ → ι),
      0 < s ∧ S.IsChain n P' I s ∧ P' 0 = p ∧ P' s = q := by
  classical
  obtain ⟨c, hc⟩ := (hp.reachable hq).some.toPath
  obtain ⟨s, P', I, hs, h, h0, h1, -⟩ := exists_isChain_of_walk c
    (SimpleGraph.Walk.not_nil_of_ne fun e => hne (Sum.inl_injective e)) fun m hm e => by
      have hm' : m ∈ {l | l ≤ c.length} := by simp only [Set.mem_ofPred_eq]; omega
      have := hc.getVert_injOn hm' (x₂ := m + 2) (by simp only [Set.mem_ofPred_eq]; omega) e
      omega
  exact ⟨s, P', I, hs, h, h0, h1⟩

/-- A chain from a hyperplane of a component stays in it. -/
theorem IsChain.inComponent {p : ℕ → P} {i : ℕ → ι} (h : S.IsChain n p i s)
    (hS : S.IsPrepared G δ B R) {κ : S.ClassComponent n} (h0 : InComponent κ (p 0)) {k : ℕ}
    (hk : k ≤ s) : InComponent κ (p k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨a, -, a', ha⟩ := hS.exists_step_of_cutsCore (h.cutsCore_succ k hk)
    exact Absorbs.inComponent ⟨p k, ih (by omega), h.cutsCore k hk⟩ (h.cls (k + 1) hk)
      ⟨a, a', ha⟩ (h.cutsCore_succ k hk)

namespace IsPrepared

variable (hS : S.IsPrepared G δ B R) {κ κ' : S.ClassComponent n}
include hS

omit hS in
/-- The linear size of the radius. -/
private theorem le_radius (hR : IsRadius δ B R) : 1000 * (δ + B + 1) ≤ R :=
  hR

/-- The hyperplanes of a component form a linked set. -/
theorem isLinkedSet_component (κ : S.ClassComponent n) :
    S.X.IsLinkedSet S.core R {p | InComponent κ p} := by
  intro p hp q hq hpq
  obtain ⟨s, P', I, -, hch, h0, h1⟩ := InComponent.exists_isChain hp hq hpq
  exact ⟨s, P', I, hch.isLinkedPath hS, fun k hk => hch.inComponent hS (h0 ▸ hp) hk, h0, h1⟩

omit hS in
/-- The set of a component is the linked hull of its hyperplanes. -/
theorem componentSet_eq_linkedHull (κ : S.ClassComponent n) :
    componentSet κ = S.X.linkedHull S.core {p | InComponent κ p} :=
  rfl

/-- C1: what lies between two vertices of a component is near it. -/
theorem exists_mem_componentSet_near (hR : IsRadius δ B R) {a b u : V}
    (ha : a ∈ componentSet κ) (hb : b ∈ componentSet κ) (hu : S.X.Between a u b) :
    ∃ z ∈ componentSet κ, S.X.graph.dist u z ≤ 40 * (δ + B + 1) := by
  rw [componentSet_eq_linkedHull] at ha hb ⊢
  exact (hS.isLinkedSet_component κ).exists_mem_linkedHull_near hS.hasBoundedOverlaps hR ha hb hu

/-- A convex set on which each carrier and each core of a component has gates within `E` has
boundedly many gates of the whole component. -/
theorem dist_gate_le_of_forall (hR : IsRadius δ B R) {Y : Set V} (hY : S.X.IsConvex Y)
    (hne : Y.Nonempty) {E : ℕ} (hE : 6 * δ + 2 * B + 2 * E < R)
    (hcar : ∀ p, InComponent κ p → ∀ x x' y y', S.X.Step x p x' → S.X.Step y p y' →
      ∀ g g', S.X.IsGate Y x g → S.X.IsGate Y y g' → S.X.graph.dist g g' ≤ E)
    (hcore : ∀ i, Absorbs κ i → ∀ x ∈ S.core i, ∀ y ∈ S.core i,
      ∀ g g', S.X.IsGate Y x g → S.X.IsGate Y y g' → S.X.graph.dist g g' ≤ E)
    {a b ga gb : V} (ha : a ∈ componentSet κ) (hb : b ∈ componentSet κ)
    (hga : S.X.IsGate Y a ga) (hgb : S.X.IsGate Y b gb) :
    S.X.graph.dist ga gb ≤ 2 * δ + 8 * E := by
  rw [componentSet_eq_linkedHull] at ha hb
  exact (hS.isLinkedSet_component κ).dist_gate_le_of_forall hS.hasBoundedOverlaps hR hY hne hE
    hcar hcore ha hb hga hgb

/-- C2: a component projects boundedly on a core that it does not absorb. -/
theorem dist_gate_le_of_not_absorbs (hR : IsRadius δ B R) {i : ι} (hi : ¬Absorbs κ i)
    {a b g g' : V} (ha : a ∈ componentSet κ) (hb : b ∈ componentSet κ)
    (hg : S.X.IsGate (S.core i) a g)
    (hg' : S.X.IsGate (S.core i) b g') : S.X.graph.dist g g' ≤ 40 * (δ + B + 1) := by
  have := le_radius hR
  refine (hS.dist_gate_le_of_forall hR (hS.convex_core i) (hS.core_nonempty i) (E := B) (by omega)
    (fun p hp x x' y y' hx hy =>
      hS.overlap_carrier i p (fun h => hi ⟨p, hp, h⟩) x x' y y' hx hy)
    (fun j hj x hx y hy => hS.overlap_core i j (fun h => hi (h ▸ hj)) x hx y hy) ha hb hg
    hg').trans (by omega)

/-- The carrier of a hyperplane of another component of the class receives bounded gates. -/
theorem dist_gate_carrier_le (hR : IsRadius δ B R) (hne : κ ≠ κ') {p : P}
    (hp : InComponent κ p) {a b g g' : V} (ha : a ∈ componentSet κ') (hb : b ∈ componentSet κ')
    (hg : S.X.IsGate {v | ∃ w, S.X.Step v p w} a g)
    (hg' : S.X.IsGate {v | ∃ w, S.X.Step v p w} b g') :
    S.X.graph.dist g g' ≤ 40 * (δ + B + 1) := by
  have : Nonempty V := hS.nonempty
  have hc := connected_graph (X := S.X)
  have := le_radius hR
  refine (hS.dist_gate_le_of_forall hR (isConvex_carrier p) ⟨g, hg.1⟩ (E := B + 4 * δ)
    (by omega)
    (fun q hq x x' y y' hx hy u u' hu hu' => ?_)
    (fun j hj x hx y hy u u' hu hu' => ?_) ha hb hg hg').trans (by omega)
  · by_contra hlt
    obtain ⟨z, ⟨z', hz⟩, huz⟩ := hu.exists_dist_le hS.fourPoint (isConvex_carrier q)
      ⟨x', hx⟩ ⟨y', hy⟩ hu' (by omega)
    obtain ⟨u₀, hu₀⟩ := hu.1
    have := hS.far p q (fun e => hne (hp.unique (e ▸ hq))) (hp.1.1.trans hq.1.1.symm) u u₀ z z'
      hu₀ hz
    omega
  · by_contra hlt
    obtain ⟨z, hz, huz⟩ :=
      hu.exists_dist_le hS.fourPoint (hS.convex_core j) hx hy hu' (by omega)
    obtain ⟨w, hw, huw⟩ := hu'.exists_dist_le hS.fourPoint (hS.convex_core j) hy hx hu
      (by rw [SimpleGraph.dist_comm]; omega)
    obtain ⟨c, hc₁⟩ := (hS.convex_core j).exists_isGate (hS.core_nonempty j) u
    obtain ⟨c', hc₂⟩ := (hS.convex_core j).exists_isGate (hS.core_nonempty j) u'
    obtain ⟨u₀, hu₀⟩ := hu.1
    obtain ⟨u₁, hu₁⟩ := hu'.1
    have h1 := hS.overlap_carrier j p (fun h => hne (Absorbs.unique ⟨p, hp, h⟩ hj))
      u u₀ u' u₁
      hu₀ hu₁ c c' hc₁ hc₂
    have h2 := hc₁.dist_eq hz
    have h3 := hc₂.dist_eq hw
    have h4 := hc.dist_triangle (u := u) (v := c) (w := u')
    have h5 := hc.dist_triangle (u := c) (v := c') (w := u')
    rw [SimpleGraph.dist_comm (u := c') (v := u')] at h5
    omega

/-- C3: two components of one class fellow-travel boundedly. -/
theorem exists_bound_of_ne (hR : IsRadius δ B R) (hne : κ ≠ κ') (ρ : ℕ) :
    ∃ D : ℕ, ∀ a ∈ componentSet κ, ∀ b ∈ componentSet κ, ∀ a' ∈ componentSet κ',
      ∀ b' ∈ componentSet κ', S.X.graph.dist a a' ≤ ρ → S.X.graph.dist b b' ≤ ρ →
        S.X.graph.dist a b ≤ D := by
  have : Nonempty V := hS.nonempty
  have hc := connected_graph (X := S.X)
  have hr := le_radius hR
  refine ⟨2 * (ρ + 2 * δ + 1) + (2 * δ + 8 * (132 * (δ + B + 1))),
    fun a ha b hb a' ha' b' hb' haa hbb => ?_⟩
  by_contra hlt
  set T := ρ + 2 * δ + 1
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨ham, hmb⟩ := q.dist_getVert_of_length_eq_dist hq hc (i := T) (by omega)
  obtain ⟨ham', hmb'⟩ := q.dist_getVert_of_length_eq_dist hq hc (i := q.length - T) (by omega)
  have hmm : S.X.graph.dist (q.getVert T) (q.getVert (q.length - T)) = q.length - T - T :=
    q.dist_getVert_getVert_of_length_eq_dist hq hc (by omega) (by omega)
  set m := q.getVert T
  set m' := q.getVert (q.length - T)
  have hb₁ : S.X.Between a m m' := between_of_dist_add (by omega)
  have hb₂ : S.X.Between m m' b := between_of_dist_add (by omega)
  have hbm : S.X.Between a m b := between_of_dist_add (by omega)
  have hbm' : S.X.Between a m' b := between_of_dist_add (by omega)
  -- all of the middle interval is near the other component
  have hnear : ∀ u, S.X.Between m u m' →
      ∃ z ∈ componentSet κ', S.X.graph.dist u z ≤ 42 * (δ + B + 1) := by
    intro u hu
    have hu₁ : S.X.graph.dist a m ≤ S.X.graph.dist a u :=
      (hb₁.trans_left hu).dist_add ▸ Nat.le_add_right _ _
    have hu₂ : S.X.graph.dist m' b ≤ S.X.graph.dist u b :=
      (hb₂.symm.trans_left hu.symm).symm.dist_add ▸ Nat.le_add_left _ _
    have hau : S.X.Between a u b := isConvex_interval a b m hbm m' hbm' u hu
    obtain ⟨u₁, hd₁, h₁ | h₁⟩ := exists_between_dist_le hS.fourPoint hau a'
    · have h2 := h₁.dist_add
      have h3 := hc.dist_triangle (u := a) (v := u₁) (w := u)
      rw [SimpleGraph.dist_comm (u := u₁) (v := u)] at h3
      omega
    obtain ⟨u₂, hd₂, h₂ | h₂⟩ := exists_between_dist_le hS.fourPoint h₁ b'
    swap
    · have h2 := h₂.dist_add
      have h3 := hc.dist_triangle (u := u) (v := u₁) (w := b)
      have h4 := hc.dist_triangle (u := u₁) (v := u₂) (w := b)
      rw [SimpleGraph.dist_comm (u := b') (v := b)] at h2
      omega
    obtain ⟨z, hz, hdz⟩ := hS.exists_mem_componentSet_near hR ha' hb' h₂
    have h3 := hc.dist_triangle (u := u) (v := u₁) (w := z)
    have h4 := hc.dist_triangle (u := u₁) (v := u₂) (w := z)
    exact ⟨z, hz, by omega⟩
  -- so the pieces of the first component have bounded gates on it
  have hpiece : ∀ {Q : Set V}, S.X.IsConvex Q → Q.Nonempty →
      (∀ z ∈ componentSet κ', ∀ z' ∈ componentSet κ', ∀ g g', S.X.IsGate Q z g →
        S.X.IsGate Q z' g' → S.X.graph.dist g g' ≤ 40 * (δ + B + 1)) →
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ g g', S.X.IsGate {u | S.X.Between m u m'} x g →
        S.X.IsGate {u | S.X.Between m u m'} y g' →
          S.X.graph.dist g g' ≤ 132 * (δ + B + 1) := by
    intro Q hQ hQne hb x hx y hy g g' hg hg'
    by_contra hlt
    obtain ⟨w, hw, hgw⟩ := hg.exists_dist_le hS.fourPoint hQ hx hy hg' (by omega)
    obtain ⟨w', hw', hgw'⟩ := hg'.exists_dist_le hS.fourPoint hQ hy hx hg
      (by rw [SimpleGraph.dist_comm]; omega)
    obtain ⟨z, hz, hgz⟩ := hnear g hg.1
    obtain ⟨z', hz', hgz'⟩ := hnear g' hg'.1
    obtain ⟨c, hc₁⟩ := hQ.exists_isGate hQne z
    obtain ⟨c', hc₂⟩ := hQ.exists_isGate hQne z'
    have h1 := hb z hz z' hz' c c' hc₁ hc₂
    have h2 := (isGate_self hw).dist_le hc₁
    have h3 := (isGate_self hw').dist_le hc₂
    have h4 := hc.dist_triangle (u := w) (v := g) (w := z)
    have h5 := hc.dist_triangle (u := w') (v := g') (w := z')
    have h6 := hc.dist_triangle (u := g) (v := w) (w := c)
    have h7 := hc.dist_triangle (u := g') (v := w') (w := c')
    have h8 := hc.dist_triangle (u := g) (v := c) (w := g')
    have h9 := hc.dist_triangle (u := c) (v := c') (w := g')
    rw [SimpleGraph.dist_comm (u := w) (v := g)] at h4
    rw [SimpleGraph.dist_comm (u := w') (v := g')] at h5
    rw [SimpleGraph.dist_comm (u := c') (v := g')] at h9
    omega
  have hgm : S.X.IsGate {u | S.X.Between m u m'} a m :=
    isGate_of_forall_between (between_self_left m m') fun u hu => hb₁.trans_left hu
  have hgm' : S.X.IsGate {u | S.X.Between m u m'} b m' :=
    isGate_of_forall_between (between_self_right m m') fun u hu =>
      hb₂.symm.trans_left hu.symm
  have := hS.dist_gate_le_of_forall hR (isConvex_interval m m') ⟨m, between_self_left m m'⟩
    (E := 132 * (δ + B + 1)) (by omega)
    (fun p hp x x' y y' hx hy =>
      hpiece (isConvex_carrier p) ⟨x, x', hx⟩
        (fun z hz z' hz' g g' => hS.dist_gate_carrier_le hR hne hp hz hz')
        x ⟨x', hx⟩ y ⟨y', hy⟩)
    (fun i hi => hpiece (hS.convex_core i) (hS.core_nonempty i)
      fun z hz z' hz' g g' =>
        hS.dist_gate_le_of_not_absorbs hR (fun h => hne (hi.unique h)) hz hz') ha hb hgm hgm'
  omega

end IsPrepared

end CubeComplex.Filling.Setting
