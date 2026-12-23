/-
Counting the odd classes of hyperplanes on a segment.
-/
import Canon.Lemmas.CubeComplex.Filling.LinkedGates
import Canon.Lemmas.CubeComplex.Filling.ParityClass

/-!
# Counting walls along minimal segments

A vertex that no element of a group brings nearer to another one sees a core on which the group
is cobounded in a bounded stretch.  On a segment whose gates to a core are far apart, a
hyperplane cutting the core away from the ends of the stretch has its edge on the segment near
the core, so every hyperplane of the stretch is next to a vertex near that edge.  A rule that
sends each separating hyperplane to a class, all of whose separating members see the hyperplane
nearby, therefore takes linearly many values.

## Main results

* `CubeComplex.HalfspaceSystem.IsGate.dist_le_of_minimal`: stretches of minimal segments are
  short.
* `CubeComplex.HalfspaceSystem.IsGate.exists_step_near`: hyperplanes of one stretch are near one
  another on the segment.
* `CubeComplex.HalfspaceSystem.dist_le_mul_ncard_of_near`: the linear count.
* `CubeComplex.HalfspaceSystem.dist_le_mul_ncard_odd`: walls made of orbits linked at the sets
  cross a segment oddly linearly often.
-/

open MulAction

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] {X : HalfspaceSystem V P} {δ : ℕ}
  (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
    max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)

include hδ in
/-- If no element of a set `K` of isometries brings `v` nearer to `u` and one of them brings the
gate of `v` within `D` of the gate of `u`, the gates are close. -/
theorem IsGate.dist_le_of_minimal {A : Set V} {u v g g' : V} (hg : X.IsGate A u g)
    (hg' : X.IsGate A v g') {K : Set G} {D : ℕ}
    (hiso : ∀ h ∈ K, ∀ a b : V, X.graph.dist (h • a) (h • b) = X.graph.dist a b)
    (hmin : ∀ h ∈ K, X.graph.dist u v ≤ X.graph.dist u (h • v))
    (hcob : ∃ h ∈ K, X.graph.dist g (h • g') ≤ D) : X.graph.dist g g' ≤ D + δ := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨h, hh, hD⟩ := hcob
  have h₁ := hmin h hh
  have h₂ := (connected_graph (X := X)).dist_triangle (u := u) (v := g) (w := h • v)
  have h₃ := (connected_graph (X := X)).dist_triangle (u := g) (v := h • g') (w := h • v)
  rw [hiso h hh] at h₃
  rcases hg.contracting hδ hg' with h₄ | h₄ <;> omega

omit [MulAction G V] in
/-- The gates of the ends of an edge across a hyperplane cutting the set span an edge across it. -/
theorem IsGate.step_of_cuts {A : Set V} {a a' g g' : V} {q : P} (hg : X.IsGate A a g)
    (hg' : X.IsGate A a' g') (hs : X.Step a q a') {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hq : X.side q x ≠ X.side q y) : X.Step g q g' := by
  intro r
  refine ⟨fun hr => ?_, fun e => e ▸ ?_⟩
  · obtain ⟨h₁, h₂⟩ := hg.side_eq_of_ne hg' hr
    exact (hs r).1 fun e => hr (h₁.symm.trans (e.trans h₂))
  · rw [hg.side_eq_of_cuts hx hy hq, hg'.side_eq_of_cuts hx hy hq]
    exact hs.side_ne

include hδ in
omit [MulAction G V] in
/-- Let the gates `g`, `g'` of `u`, `v` on a convex set be at most `D` apart, and let `q` cut the
set with an edge `(a, a')` between `u` and `v`, and with no edge within `ρ ≥ δ` of either gate.
Then every hyperplane separating the gates is next to a vertex within `D + δ` of `a`. -/
theorem IsGate.exists_step_near {A : Set V} (hA : X.IsConvex A) {u v a a' g g' : V} {p q : P}
    (hg : X.IsGate A u g) (hg' : X.IsGate A v g') {ρ D : ℕ} (hρ : δ ≤ ρ)
    (hD : X.graph.dist g g' ≤ D) (ha : X.Between u a v) (hs : X.Step a q a')
    (hq : X.side q g ≠ X.side q g')
    (hfar : ∀ z z', X.Step z q z' → ρ < X.graph.dist g z ∧ ρ < X.graph.dist g' z)
    (hp : X.side p g ≠ X.side p g') :
    ∃ z z', X.Step z p z' ∧ X.graph.dist a z ≤ D + δ := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨b, hb⟩ := hA.exists_isGate ⟨g, hg.1⟩ a
  obtain ⟨b', hb'⟩ := hA.exists_isGate ⟨g, hg.1⟩ a'
  obtain ⟨hfg, hfg'⟩ := hfar b b' (hb.step_of_cuts hb' hs hg.1 hg'.1 hq)
  -- the vertex is within `δ` of the set
  have hab : X.graph.dist a b ≤ δ := by
    have h₁ := (hg.contracting hδ hb).resolve_left (by omega)
    have h₂ := (hb.contracting hδ hg').resolve_left
      (by rw [X.graph.dist_comm]; omega)
    have h₃ := ha.dist_add
    have h₄ := (connected_graph (X := X)).dist_triangle (u := u) (v := g) (w := g')
    have h₅ := (connected_graph (X := X)).dist_triangle (u := u) (v := g') (w := v)
    have h₆ := (hg.between_gates hb hg' ha).dist_add
    rw [X.graph.dist_comm (u := b) (v := a)] at h₁
    omega
  -- the edge of `p` inside the interval of the gates
  obtain ⟨z, z', hz, hgz, -⟩ := exists_step_between hp
  refine ⟨z, z', hz, ?_⟩
  have hbz : X.graph.dist b z ≤ D := by
    rw [dist_eq_ncard] at hD ⊢
    refine le_trans (Set.ncard_le_ncard (fun r hr => ?_) (X.finite_separating g g')) hD
    intro e
    have h₁ := hg.between_gates hb hg' ha r e
    exact hr (h₁.trans (hgz r e).symm)
  have := (connected_graph (X := X)).dist_triangle (u := a) (v := b) (w := z)
  omega

omit [MulAction G V] in
/-- **The count**: if each separating hyperplane has a class among those in `O`, whose separating
members each have an edge on the segment within `r` of one next to the hyperplane, and at most
`B` hyperplanes are next to an `r`-ball, then the distance is at most `B` times the number of
classes in `O`. -/
theorem dist_le_mul_ncard_of_near {W : Type*} {u v : V} (f : P → W) (O : Set W) {r B : ℕ}
    (hO : O.Finite)
    (hmem : ∀ w ∈ O, ∃ q, X.side q u ≠ X.side q v ∧ f q = w)
    (hball : ∀ a, {p | ∃ z z', X.Step z p z' ∧ X.graph.dist a z ≤ r}.Finite ∧
      {p | ∃ z z', X.Step z p z' ∧ X.graph.dist a z ≤ r}.ncard ≤ B)
    (hnear : ∀ p, X.side p u ≠ X.side p v → ∃ w ∈ O, ∀ q, X.side q u ≠ X.side q v → f q = w →
      ∀ a a', X.Step a q a' → X.Between u a v → ∃ z z', X.Step z p z' ∧ X.graph.dist a z ≤ r) :
    X.graph.dist u v ≤ B * O.ncard := by
  classical
  choose q hq hfq using hmem
  have hedge : ∀ w : O, ∃ a a', X.Step a (q w w.2) a' ∧ X.Between u a v := fun w => by
    obtain ⟨a, a', hs, ha, -⟩ := exists_step_between (hq w w.2)
    exact ⟨a, a', hs, ha⟩
  choose a a' hs ha using hedge
  have := hO.fintype
  have hsub : {p | X.side p u ≠ X.side p v} ⊆
      ↑((Finset.univ : Finset O).biUnion fun w => (hball (a w)).1.toFinset) := fun p hp => by
    obtain ⟨w, hw, hnear⟩ := hnear p hp
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.Finite.coe_toFinset, Set.mem_iUnion]
    exact ⟨⟨w, hw⟩, hnear _ (hq w hw) (hfq w hw) _ _ (hs ⟨w, hw⟩) (ha ⟨w, hw⟩)⟩
  rw [dist_eq_ncard]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ B fun w _ => ?_).trans_eq ?_
  · rw [← Set.ncard_eq_toFinset_card _ (hball (a w)).1]
    exact (hball (a w)).2
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mul_comm]

omit [MulAction G V] in
/-- **Walls on a segment**: let the walls `f` be constant on the orbits of `U i` at the sets `C i`
and let the members of one wall that separate `u` and `v` lie in one linked set with one orbit at
each set. If the stretches of `u`, `v` on the sets have length at most `D` and each long one has
an odd orbit away from its ends, the distance is at most `M` times the number of walls crossed
oddly, for a bound `M` on the hyperplanes next to a ball of radius `D + δ`. -/
theorem dist_le_mul_ncard_odd {ι W : Type*} [MulAction G P] {C : ι → Set V} {B R ρ D M : ℕ}
    (hP : X.HasBoundedOverlaps C δ B) (hR : 1000 * (δ + B + 1) ≤ R)
    (hρ : 40 * (δ + B + 1) ≤ ρ) {U : ι → Subgroup G} (f : P → W) {u v : V}
    (hlink : ∀ i p, X.CutsSet (C i) p → ∀ q ∈ orbit ↥(U i) p, f q = f p)
    (hset : ∀ p, X.side p u ≠ X.side p v → ∃ O, p ∈ O ∧ X.IsLinkedSet C R O ∧
      (∀ i, ∀ q ∈ O, ∀ q' ∈ O, X.CutsSet (C i) q → X.CutsSet (C i) q' → q' ∈ orbit ↥(U i) q) ∧
      ∀ q, X.side q u ≠ X.side q v → f q = f p → q ∈ O)
    (hstretch : ∀ i g g', X.IsGate (C i) u g → X.IsGate (C i) v g' → X.graph.dist g g' ≤ D)
    (hodd : ∀ i g g', X.IsGate (C i) u g → X.IsGate (C i) v g' → R / 2 < X.graph.dist g g' →
      ∃ p, X.parityBetween (orbit ↥(U i) p) g g' ≠ 0 ∧ ∀ q ∈ orbit ↥(U i) p, ∀ z z',
        X.Step z q z' → ρ < X.graph.dist g z ∧ ρ < X.graph.dist g' z)
    (hball : ∀ a, {p | ∃ z z', X.Step z p z' ∧ X.graph.dist a z ≤ D + δ}.Finite ∧
      {p | ∃ z z', X.Step z p z' ∧ X.graph.dist a z ≤ D + δ}.ncard ≤ M) :
    X.graph.dist u v ≤ M * {w | X.parityBetween {q | f q = w} u v ≠ 0}.ncard := by
  classical
  set O := {w | X.parityBetween {q | f q = w} u v ≠ 0}
  have hmem : ∀ w ∈ O, ∃ q, X.side q u ≠ X.side q v ∧ f q = w := fun w hw => by
    obtain ⟨q, hq, hside⟩ := exists_mem_of_parityBetween_ne_zero hw
    exact ⟨q, hside, hq⟩
  have hOfin : O.Finite := ((X.finite_separating u v).image f).subset fun w hw => by
    obtain ⟨q, hq, he⟩ := hmem w hw
    exact ⟨q, hq, he⟩
  refine dist_le_mul_ncard_of_near f O hOfin hmem hball fun p hp => ?_
  by_cases halone : ∀ q, X.side q u ≠ X.side q v → f q = f p → q = p
  · refine ⟨f p, ?_, fun q hq hqp a a' hs _ => ⟨a, a', halone q hq hqp ▸ hs, by simp⟩⟩
    have hsingle : {q | q ∈ {q | f q = f p} ∧ X.side q u ≠ X.side q v} = {p} :=
      Set.ext fun q => ⟨fun h => halone q h.2 h.1, by rintro rfl; exact ⟨rfl, hp⟩⟩
    change X.parityBetween _ u v ≠ 0
    rw [parityBetween, hsingle, Set.ncard_singleton, Nat.cast_one]
    exact one_ne_zero
  simp only [not_forall] at halone
  obtain ⟨p', hp', hpp', hne⟩ := halone
  obtain ⟨Q, hpQ, hQ, -, hQall⟩ := hset p hp
  obtain ⟨i, hpi, hlong⟩ := hQ.exists_cutsSet_lt_dist_gate hP hR hpQ (hQall p' hp' hpp')
    (Ne.symm hne) hp hp'
  obtain ⟨g, hg⟩ := (hP.convex i).exists_isGate (hP.nonempty i) u
  obtain ⟨g', hg'⟩ := (hP.convex i).exists_isGate (hP.nonempty i) v
  obtain ⟨p₀, hp₀, hfar⟩ := hodd i g g' hg hg' (hlong g g' hg hg')
  obtain ⟨q₀, hq₀, hq₀g⟩ := exists_mem_of_parityBetween_ne_zero hp₀
  have hsep : ∀ {q}, X.side q g ≠ X.side q g' → X.side q u ≠ X.side q v := fun {q} hq => by
    rwa [← hg.side_eq_of_cuts hg.1 hg'.1 hq, ← hg'.side_eq_of_cuts hg.1 hg'.1 hq]
  obtain ⟨Q₀, hq₀Q, hQ₀, horb, hQ₀all⟩ := hset q₀ (hsep hq₀g)
  have hq₀i : X.CutsSet (C i) q₀ := ⟨g, hg.1, g', hg'.1, hq₀g⟩
  -- the members of the wall on the segment are those of the orbit on the stretch
  have hM : ∀ q, (X.side q u ≠ X.side q v ∧ f q = f q₀) ↔
      (q ∈ orbit ↥(U i) p₀ ∧ X.side q g ≠ X.side q g') := by
    refine fun q => ⟨fun ⟨hq, hfq⟩ => ?_, fun ⟨hq, hqg⟩ => ⟨hsep hqg, ?_⟩⟩
    · have hqQ := hQ₀all q hq hfq
      have key : ∀ {x a : V}, X.IsGate (C i) x a →
          (∀ q' ∈ orbit ↥(U i) p₀, ∀ z z', X.Step z q' z' → ρ < X.graph.dist a z) →
          X.side q x = X.side q a := fun {x a} hxa hd =>
        hQ₀.side_eq_side_gate hP hR ⟨q₀, hq₀Q, hq₀i⟩ hxa (fun q' hq' hq'i z z' hs => by
          rw [X.graph.dist_comm]
          have hq'o := orbit_eq_iff.2 hq₀ ▸ horb i q₀ hq₀Q q' hq' hq₀i hq'i
          have := hd q' hq'o z z' hs
          omega) hqQ
      have hqg : X.side q g ≠ X.side q g' := by
        rwa [← key hg fun q' hq' z z' hs => (hfar q' hq' z z' hs).1,
          ← key hg' fun q' hq' z z' hs => (hfar q' hq' z z' hs).2]
      exact ⟨orbit_eq_iff.2 hq₀ ▸ horb i q₀ hq₀Q q hqQ hq₀i ⟨g, hg.1, g', hg'.1, hqg⟩, hqg⟩
    · exact hlink i q₀ hq₀i q (orbit_eq_iff.2 hq₀ ▸ hq)
  refine ⟨f q₀, ?_, fun q hq hfq a a' hs ha => ?_⟩
  · change X.parityBetween _ u v ≠ 0
    have heq : {q | q ∈ {q | f q = f q₀} ∧ X.side q u ≠ X.side q v} =
        {q | q ∈ orbit ↥(U i) p₀ ∧ X.side q g ≠ X.side q g'} :=
      Set.ext fun q => and_comm.trans (hM q)
    rw [parityBetween, heq]
    exact hp₀
  · obtain ⟨hqo, hqg⟩ := (hM q).1 ⟨hq, hfq⟩
    have hpg : X.side p g ≠ X.side p g' := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hpi
      rwa [hg.side_eq_of_cuts hx hy hxy, hg'.side_eq_of_cuts hx hy hxy]
    exact hg.exists_step_near hP.fourPoint (hP.convex i) hg' (by omega)
      (hstretch i g g' hg hg') ha hs hqg (fun z z' hz => hfar q hqo z z' hz) hpg

end CubeComplex.HalfspaceSystem
