/-
Sets of hyperplanes joined by linked paths.
-/
import Canon.Lemmas.CubeComplex.Filling.Gates
import Canon.Lemmas.CubeComplex.Filling.LinkedPath

/-!
# Linked sets

A set of hyperplanes is linked when any two of its members are joined by a linked path inside it.
The union of their carriers and of the sets that they cut is quasiconvex and projects boundedly
on every set that they miss. Two members cutting one set are the ends of a path through that set
alone, and all members see a vertex as its gate on that set does when the gate is away from them.

## Main definitions

* `CubeComplex.HalfspaceSystem.IsLinkedSet`, `CubeComplex.HalfspaceSystem.linkedHull`.

## Main results

* `CubeComplex.HalfspaceSystem.IsLinkedSet.exists_mem_linkedHull_near`: quasiconvexity.
* `CubeComplex.HalfspaceSystem.IsLinkedSet.dist_gate_le_of_not_cuts`: bounded projections.
* `CubeComplex.HalfspaceSystem.IsLinkedSet.side_eq_side_gate`: sides read at a gate.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P ι : Type*} {X : HalfspaceSystem V P} {C : ι → Set V} {δ B R : ℕ} {O : Set P}

variable (X) in
/-- Any two different members are joined by a linked path inside the set. -/
def IsLinkedSet (C : ι → Set V) (R : ℕ) (O : Set P) : Prop :=
  ∀ p ∈ O, ∀ q ∈ O, p ≠ q → ∃ (s : ℕ) (p' : ℕ → P) (i : ℕ → ι),
    X.IsLinkedPath C R p' i s ∧ (∀ k ≤ s, p' k ∈ O) ∧ p' 0 = p ∧ p' s = q

variable (X) in
/-- The carriers of the members with the sets that they cut. -/
def linkedHull (C : ι → Set V) (O : Set P) : Set V :=
  {v | (∃ p w, p ∈ O ∧ X.Step v p w) ∨ ∃ i, (∃ q ∈ O, X.CutsSet (C i) q) ∧ v ∈ C i}

/-- A vertex of a linked hull is in a carrier or shares a cut set with a vertex of one. -/
theorem HasBoundedOverlaps.exists_carrier_anchor (hP : X.HasBoundedOverlaps C δ B) {a : V}
    (ha : a ∈ X.linkedHull C O) :
    ∃ p a' a'', p ∈ O ∧ X.Step a' p a'' ∧
      (a = a' ∨ ∃ i, (∃ q ∈ O, X.CutsSet (C i) q) ∧ a ∈ C i ∧ a' ∈ C i) := by
  rcases ha with ⟨p, w, hp, hs⟩ | ⟨i, ⟨p, hp, hpi⟩, hi⟩
  · exact ⟨p, a, w, hp, hs, Or.inl rfl⟩
  · obtain ⟨a', ha', a'', hs⟩ := hpi.exists_mem_carrier (hP.convex i)
    exact ⟨p, a', a'', hp, hs, Or.inr ⟨i, ⟨p, hp, hpi⟩, hi, ha'⟩⟩

/-- What lies between two vertices of a linked hull is near it. -/
theorem IsLinkedSet.exists_mem_linkedHull_near (hO : X.IsLinkedSet C R O)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) {a b u : V}
    (ha : a ∈ X.linkedHull C O) (hb : b ∈ X.linkedHull C O) (hu : X.Between a u b) :
    ∃ z ∈ X.linkedHull C O, X.graph.dist u z ≤ 40 * (δ + B + 1) := by
  obtain ⟨p, a', a'', hp, hsa, hca⟩ := hP.exists_carrier_anchor ha
  obtain ⟨q, b', b'', hq, hsb, hcb⟩ := hP.exists_carrier_anchor hb
  have : Nonempty V := ⟨a⟩
  have hc := connected_graph (X := X)
  have hside : ∀ {a a' : V}, (a = a' ∨ ∃ i, (∃ q ∈ O, X.CutsSet (C i) q) ∧ a ∈ C i ∧ a' ∈ C i) →
      a ∈ X.linkedHull C O → ∀ m, X.Between a m a' → m ∈ X.linkedHull C O := by
    rintro a a' (rfl | ⟨i, hi, h, h'⟩) ha m hm
    · exact hm.eq_of_self ▸ ha
    · exact Or.inr ⟨i, hi, hP.convex i a h a' h' m hm⟩
  obtain ⟨m₁, hum, hm₁ | hm₁⟩ := exists_between_dist_le hP.fourPoint hu a'
  · exact ⟨m₁, hside hca ha m₁ hm₁, by omega⟩
  obtain ⟨m₂, hmm, hm₂ | hm₂⟩ := exists_between_dist_le hP.fourPoint hm₁ b'
  swap
  · exact ⟨m₂, hside hcb hb m₂ hm₂.symm,
      (hc.dist_triangle (v := m₁)).trans (by omega)⟩
  have h2 : X.graph.dist u m₂ ≤ 2 * δ := (hc.dist_triangle (v := m₁)).trans (by omega)
  rcases eq_or_ne p q with rfl | hpq
  · have hz := isConvex_carrier (X := X) p a' ⟨a'', hsa⟩ b' ⟨b'', hsb⟩ m₂ hm₂
    exact ⟨m₂, Or.inl ⟨p, hz.choose, hp, hz.choose_spec⟩, by omega⟩
  obtain ⟨s, P', I, hch, hmem, h0, h1⟩ := hO p hp q hq hpq
  obtain ⟨z, hz, hz'⟩ :=
    hch.exists_near_of_between hP hR (h0 ▸ hsa) (h1 ▸ hsb) hm₂
  refine ⟨z, ?_, (hc.dist_triangle (v := m₂)).trans (by omega)⟩
  rcases hz' with ⟨k, hk, z', hs'⟩ | ⟨k, hk, hzk⟩
  · exact Or.inl ⟨_, z', hmem k hk, hs'⟩
  · exact Or.inr ⟨_, ⟨_, hmem k hk.le, hch.cuts k hk⟩, hzk⟩

/-- A convex set on which each carrier and each cut set of a linked set has gates within `E` has
boundedly many gates of the whole linked hull. -/
theorem IsLinkedSet.dist_gate_le_of_forall (hO : X.IsLinkedSet C R O)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) {Y : Set V} (hY : X.IsConvex Y)
    (hne : Y.Nonempty) {E : ℕ} (hE : 6 * δ + 2 * B + 2 * E < R)
    (hcar : ∀ p, p ∈ O → ∀ x x' y y', X.Step x p x' → X.Step y p y' →
      ∀ g g', X.IsGate Y x g → X.IsGate Y y g' → X.graph.dist g g' ≤ E)
    (hcore : ∀ i, (∃ q ∈ O, X.CutsSet (C i) q) → ∀ x ∈ C i, ∀ y ∈ C i,
      ∀ g g', X.IsGate Y x g → X.IsGate Y y g' → X.graph.dist g g' ≤ E)
    {a b ga gb : V} (ha : a ∈ X.linkedHull C O) (hb : b ∈ X.linkedHull C O)
    (hga : X.IsGate Y a ga) (hgb : X.IsGate Y b gb) :
    X.graph.dist ga gb ≤ 2 * δ + 8 * E := by
  classical
  have : Nonempty V := ⟨a⟩
  have hc := connected_graph (X := X)
  choose gate hgate using fun x => hY.exists_isGate hne x
  obtain rfl := hga.unique (hgate a)
  obtain rfl := hgb.unique (hgate b)
  obtain ⟨p, a', a'', hp, hsa, hca⟩ := hP.exists_carrier_anchor ha
  obtain ⟨q, b', b'', hq, hsb, hcb⟩ := hP.exists_carrier_anchor hb
  have hend : ∀ {x x' : V}, (x = x' ∨ ∃ i, (∃ q ∈ O, X.CutsSet (C i) q) ∧ x ∈ C i ∧ x' ∈ C i) →
      X.graph.dist (gate x) (gate x') ≤ E := by
    rintro x x' (rfl | ⟨i, hi, h, h'⟩)
    · simp
    · exact hcore i hi x h x' h' _ _ (hgate x) (hgate x')
  suffices X.graph.dist (gate a') (gate b') ≤ 2 * δ + 6 * E by
    have h1 := hc.dist_triangle (u := gate a) (v := gate a') (w := gate b)
    have h2 := hc.dist_triangle (u := gate a') (v := gate b') (w := gate b)
    have h3 := hend hca
    have h4 := hend hcb
    rw [SimpleGraph.dist_comm (u := gate b) (v := gate b')] at h4
    omega
  rcases eq_or_ne p q with rfl | hpq
  · exact (hcar p hp _ _ _ _ hsa hsb _ _ (hgate a') (hgate b')).trans (by omega)
  obtain ⟨s, P', I, hch, hmem, h0, h1⟩ := hO p hp q hq hpq
  obtain ⟨y, hy0, hy1, hyc, hyi, -, hmid, hlong⟩ :=
    hch.exists_corners hP hR (h0 ▸ hsa) (h1 ▸ hsb)
  have hstep : ∀ k < s, X.graph.dist (gate (y k)) (gate (y (k + 1))) ≤ 2 * E := fun k hk => by
    obtain ⟨u, hu⟩ := hyc k hk.le
    obtain ⟨c, hci, c', hcs⟩ := (hch.cuts k hk).exists_mem_carrier (hP.convex _)
    obtain ⟨x, hx⟩ := (hP.convex (I k)).exists_isGate ⟨c, hci⟩ (y k)
    obtain ⟨x', hx'⟩ := hx.mem_of_mem (isConvex_carrier _) ⟨u, hu⟩ hci ⟨c', hcs⟩
    have hk' := hmem k hk.le
    have h1 := hcar _ hk' _ _ _ _ hu hx' _ _ (hgate (y k)) (hgate x)
    have h2 := hcore _ ⟨_, hk', hch.cuts k hk⟩ x hx.1 _ (hyi k hk) _ _ (hgate x)
      (hgate (y (k + 1)))
    have h3 := hc.dist_triangle (u := gate (y k)) (v := gate x) (w := gate (y (k + 1)))
    omega
  have hlast : X.graph.dist (gate (y s)) (gate b') ≤ E := by
    obtain ⟨u, hu⟩ := hyc s le_rfl
    exact hcar _ (hmem s le_rfl) _ _ _ _ hu (h1 ▸ hsb) _ _ (hgate _)
      (hgate b')
  -- corners whose gates are far from both ends are near `Y`
  have hnear : ∀ k ≤ s + 1, δ < X.graph.dist (gate a') (gate (y k)) →
      δ < X.graph.dist (gate (y k)) (gate b') →
      2 * X.graph.dist (y k) (gate (y k)) ≤ 2 * B + 5 * δ := by
    intro k hk hl hl'
    have h1 := ((hgate a').contracting hP.fourPoint (hgate (y k))).resolve_left (by omega)
    have h2 := ((hgate (y k)).contracting hP.fourPoint (hgate b')).resolve_left (by omega)
    have h3 := hc.dist_triangle (u := a') (v := gate a') (w := b')
    have h4 := hc.dist_triangle (u := gate a') (v := gate (y k)) (w := b')
    have h5 := hc.dist_triangle (u := gate (y k)) (v := gate b') (w := b')
    have h6 := hmid k hk
    rw [SimpleGraph.dist_comm (u := gate (y k)) (v := y k)] at h1
    omega
  by_contra hlt
  push Not at hlt
  have hex : ∃ k, δ + 2 * E < X.graph.dist (gate a') (gate (y k)) :=
    ⟨s + 1, by rw [hy1]; omega⟩
  have hk := Nat.find_spec hex
  set k := Nat.find hex
  have hk1 : k ≤ s + 1 := Nat.find_min' hex (by rw [hy1]; omega)
  have hk0 : k ≠ 0 := fun e => by
    rw [e, hy0, SimpleGraph.dist_self] at hk
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev := Nat.find_min hex (show j < k by omega)
  push Not at hprev
  rw [hj, Nat.succ_eq_add_one] at hk hk1
  have hupper : X.graph.dist (gate a') (gate (y (j + 1))) ≤ δ + 4 * E := by
    have ht := hc.dist_triangle (u := gate a') (v := gate (y j)) (w := gate (y (j + 1)))
    by_cases hjs : j < s
    · have := hstep j hjs
      omega
    · obtain rfl : j = s := by omega
      rw [hy1] at ht ⊢
      omega
  have hrest := hc.dist_triangle (u := gate a') (v := gate (y (j + 1))) (w := gate b')
  have hjs : j + 1 < s := by
    by_contra hjs
    rcases (show j + 1 = s ∨ j + 1 = s + 1 by omega) with e | e <;> rw [e] at hrest hupper
    · omega
    · rw [hy1] at hupper
      omega
  have hs' := hstep (j + 1) hjs
  have ht₁ := hc.dist_triangle (u := gate a') (v := gate (y (j + 1 + 1)))
    (w := gate (y (j + 1)))
  have ht₂ := hc.dist_triangle (u := gate (y (j + 1))) (v := gate (y (j + 1 + 1))) (w := gate b')
  rw [SimpleGraph.dist_comm (u := gate (y (j + 1 + 1))) (v := gate (y (j + 1)))] at ht₁
  have hn₁ := hnear (j + 1) (by omega) (by omega) (by omega)
  have hn₂ := hnear (j + 1 + 1) (by omega) (by omega) (by omega)
  have hl := hlong (j + 1) hjs
  have ht₃ := hc.dist_triangle (u := y (j + 1)) (v := gate (y (j + 1))) (w := y (j + 1 + 1))
  have ht₄ := hc.dist_triangle (u := gate (y (j + 1))) (v := gate (y (j + 1 + 1)))
    (w := y (j + 1 + 1))
  rw [SimpleGraph.dist_comm (u := gate (y (j + 1 + 1))) (v := y (j + 1 + 1))] at ht₄
  omega

/-- A linked hull projects boundedly on a set that its members miss. -/
theorem IsLinkedSet.dist_gate_le_of_not_cuts (hO : X.IsLinkedSet C R O)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) {i : ι}
    (hi : ∀ q ∈ O, ¬X.CutsSet (C i) q) {a b g g' : V} (ha : a ∈ X.linkedHull C O)
    (hb : b ∈ X.linkedHull C O) (hg : X.IsGate (C i) a g) (hg' : X.IsGate (C i) b g') :
    X.graph.dist g g' ≤ 40 * (δ + B + 1) :=
  (hO.dist_gate_le_of_forall hP hR (hP.convex i) (hP.nonempty i) (E := B) (by omega)
    (fun p hp x x' y y' hx hy => hP.overlap_carrier i p (hi p hp) x x' y y' hx hy)
    (fun j hj x hx y hy => hP.overlap i j (fun h => hi _ hj.choose_spec.1 (h ▸ hj.choose_spec.2))
      x hx y hy) ha hb hg hg').trans (by omega)

/-- A member not cutting a set is joined to some member cutting it by a linked path that starts
with another set. -/
theorem IsLinkedSet.exists_isLinkedPath_avoiding (hO : X.IsLinkedSet C R O) {j : ι} {p q : P}
    (hp : p ∈ O) (hq : q ∈ O) (hpj : X.CutsSet (C j) p) (hqj : ¬X.CutsSet (C j) q) :
    ∃ (s : ℕ) (p' : ℕ → P) (i : ℕ → ι), 0 < s ∧ X.IsLinkedPath C R p' i s ∧
      (∀ k ≤ s, p' k ∈ O) ∧ X.CutsSet (C j) (p' 0) ∧ i 0 ≠ j ∧ p' s = q := by
  obtain ⟨s, p', i, h, hmem, h0, h1⟩ := hO p hp q hq fun e => hqj (e ▸ hpj)
  induction s generalizing p p' i with
  | zero => exact absurd (h1 ▸ h0 ▸ hpj) hqj
  | succ s ih =>
    by_cases he : i 0 = j
    · exact ih (hmem 1 (by omega)) (he ▸ h.cuts_succ 0 (by omega)) (fun k => p' (k + 1))
        (fun k => i (k + 1)) h.tail (fun k hk => hmem (k + 1) (by omega)) rfl h1
    · exact ⟨s + 1, p', i, by omega, h, hmem, h0 ▸ hpj, he, h1⟩

/-- A vertex whose gate on a cut set is away from the members cutting that set is seen by every
member as that gate is. -/
theorem IsLinkedSet.side_eq_side_gate (hO : X.IsLinkedSet C R O)
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R) {i : ι}
    (hi : ∃ q ∈ O, X.CutsSet (C i) q) {x u : V} (hu : X.IsGate (C i) x u)
    (hfar : ∀ q ∈ O, X.CutsSet (C i) q → ∀ z z', X.Step z q z' →
      40 * (δ + B + 1) < X.graph.dist z u) {p : P} (hp : p ∈ O) :
    X.side p x = X.side p u := by
  by_contra hxu
  have : Nonempty V := ⟨x⟩
  have hc := connected_graph (X := X)
  have hcut : ¬X.CutsSet (C i) p := fun ⟨a, ha, b, hb, hne⟩ =>
    hxu (hu.side_eq_of_cuts ha hb hne).symm
  obtain ⟨z, z', hz, hzb, -⟩ := exists_step_between (Ne.symm hxu)
  have hgz : X.IsGate (C i) z u := isGate_of_forall_between hu.1 fun c hc r hr => by
    have h₁ := hu.between hc r
    have h₂ := hzb r
    revert hr h₁ h₂
    cases X.side r z <;> cases X.side r u <;> cases X.side r x <;>
      cases X.side r c <;> simp
  obtain ⟨q₀, hq₀, hq₀i⟩ := hi
  obtain ⟨s, P', I, hs, hch, hmem, hqi, hne, h1⟩ :=
    hO.exists_isLinkedPath_avoiding hq₀ hp hq₀i hcut
  -- the gate of the next set on this one is in the carrier of the first hyperplane
  obtain ⟨a₁, ha₁, a₁', ha₁'⟩ := (hch.cuts 0 hs).exists_mem_carrier (hP.convex _)
  obtain ⟨a, ha⟩ := (hP.convex i).exists_isGate (hP.nonempty i) a₁
  obtain ⟨c₀, hc₀, c₀', hc₀'⟩ := hqi.exists_mem_carrier (hP.convex _)
  obtain ⟨a'', haq⟩ := ha.mem_of_mem (isConvex_carrier _) ⟨a₁', ha₁'⟩ hc₀ ⟨c₀', hc₀'⟩
  obtain ⟨y, hy0, hy1, -, hyi, -, hmid, hlong⟩ := hch.exists_corners hP hR haq (h1 ▸ hz)
  obtain ⟨g, hg⟩ := (hP.convex i).exists_isGate (hP.nonempty i) (y 1)
  have e1 := hP.overlap i (I 0) (Ne.symm hne) a₁ ha₁ (y 1) (hyi 0 hs) a g ha hg
  have e2 := hg.dist_eq hu.1
  have e3 := hgz.dist_eq ha.1
  have e4 := hmid 1 (by omega)
  have e5 := hlong 0 hs
  have e6 := hP.fourPoint u a (y 1) z
  have e7 := hc.dist_triangle (u := a) (v := y 1) (w := z)
  have e8 := hc.dist_triangle (u := u) (v := g) (w := a)
  have e9 := hc.dist_triangle (u := a) (v := g) (w := y 1)
  have e10 := hfar _ (hmem 0 (by omega)) hqi a a'' haq
  rw [hy0] at e5
  simp only [Nat.zero_add] at e4 e5
  simp only [SimpleGraph.dist_comm (u := y 1) (v := g), SimpleGraph.dist_comm (u := y 1) (v := u),
    SimpleGraph.dist_comm (u := g) (v := u), SimpleGraph.dist_comm (u := g) (v := a),
    SimpleGraph.dist_comm (u := z) (v := u), SimpleGraph.dist_comm (u := u) (v := a),
    SimpleGraph.dist_comm (u := z) (v := a)] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  omega

end CubeComplex.HalfspaceSystem
