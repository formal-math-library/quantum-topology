/-
Convex sets of vertices of a halfspace system.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Carrier
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Equivariant
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-!
# Convex sets, gates and hulls

A vertex is between two others when no hyperplane separates it from both. A set is convex when it
contains whatever is between two of its members. A nonempty convex set has a gate for every
vertex: the point of the set such that no hyperplane cutting the set separates the two.

## Main results

* `CubeComplex.HalfspaceSystem.exists_step_of_separates_both`: the median step.
* `CubeComplex.HalfspaceSystem.IsConvex.exists_isGate`, `IsGate.dist_eq`: gates.
* `CubeComplex.HalfspaceSystem.exists_median`, `exists_mem_inter_of_pairwise`: medians, Helly.
* `CubeComplex.HalfspaceSystem.dist_gate_le_of_mem_hull`: the hull of a set near a convex set
  stays near it.
* `CubeComplex.HalfspaceSystem.exists_card_le_of_pairwise_crosses`: finite dimension.
-/

open scoped Classical

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} (X : HalfspaceSystem V P)

/-- The vertex `u` is between `v` and `w`: it is on the common side wherever they agree. -/
def Between (v u w : V) : Prop :=
  ∀ p, X.side p v = X.side p w → X.side p u = X.side p v

/-- A set containing whatever is between two of its members. -/
def IsConvex (C : Set V) : Prop :=
  ∀ v ∈ C, ∀ w ∈ C, ∀ u, X.Between v u w → u ∈ C

/-- The point `g` of `C` is the gate of `v`: hyperplanes separating the two miss `C`. -/
def IsGate (C : Set V) (v g : V) : Prop :=
  g ∈ C ∧ ∀ p, X.side p v ≠ X.side p g → ∀ c ∈ C, X.side p c = X.side p g

/-- The vertices lying in every halfspace that contains `S`. -/
def hull (S : Set V) : Set V :=
  {u | ∀ p b, (∀ s ∈ S, X.side p s = b) → X.side p u = b}

/-- The vertices next to `p` on the side `b`. -/
def carrierSide (p : P) (b : Bool) : Set V :=
  {v | X.side p v = b ∧ ∃ w, X.Step v p w}

variable {X}

/-- The distance is the number of separating hyperplanes. -/
theorem dist_eq_ncard (v w : V) :
    X.graph.dist v w = {p | X.side p v ≠ X.side p w}.ncard := by
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) v w
  rw [hl.dist_eq hnd, ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  refine congrArg _ (Set.ext fun p => ?_)
  simp only [List.coe_toFinset, Set.mem_ofPred_eq]
  exact ⟨hl.side_ne_of_mem hnd, hl.mem_of_side_ne⟩

/-- A vertex between two others splits their distance. -/
theorem Between.dist_add {v u w : V} (h : X.Between v u w) :
    X.graph.dist v u + X.graph.dist u w = X.graph.dist v w := by
  rw [dist_eq_ncard, dist_eq_ncard, dist_eq_ncard,
    ← Set.ncard_union_eq ?_ (X.finite_separating _ _) (X.finite_separating _ _)]
  · refine congrArg _ (Set.ext fun p => ?_)
    have := h p
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    revert this
    cases X.side p v <;> cases X.side p u <;> cases X.side p w <;> simp
  · refine Set.disjoint_left.2 fun p h₁ h₂ => ?_
    have := h p
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    revert this h₁ h₂
    cases X.side p v <;> cases X.side p u <;> cases X.side p w <;> simp

theorem between_self_left (v w : V) : X.Between v v w := fun _ _ => rfl

theorem between_self_right (v w : V) : X.Between v w w := fun _ h => h.symm

theorem Between.symm {v u w : V} (h : X.Between v u w) : X.Between w u v :=
  fun p hp => (h p hp.symm).trans hp.symm

/-- The vertices of a path without repetitions are between its ends. -/
theorem between_of_isPath {v u w : V} {l l' : List P} (h : X.IsPath v l u)
    (h' : X.IsPath u l' w) (hnd : (l ++ l').Nodup) : X.Between v u w := by
  intro p hp
  refine by_contra fun hne => ?_
  exact (h.append h').side_ne_of_mem hnd
    (List.mem_append_left _ (h.mem_of_side_ne (Ne.symm hne))) hp

/-- Convexity in terms of geodesic paths. -/
theorem isConvex_iff {C : Set V} : X.IsConvex C ↔ ∀ v ∈ C, ∀ w ∈ C, ∀ u l l',
    X.IsPath v l u → X.IsPath u l' w → (l ++ l').Nodup → u ∈ C := by
  refine ⟨fun hC v hv w hw u l l' h h' hnd => hC v hv w hw u (between_of_isPath h h' hnd),
    fun hC v hv w hw u hu => ?_⟩
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) v u
  obtain ⟨l', hl', hnd'⟩ := exists_geodesic (X := X) u w
  refine hC v hv w hw u l l' hl hl' (List.nodup_append.2 ⟨hnd, hnd', fun p hp q hq hpq => ?_⟩)
  subst hpq
  have h₁ := hl.side_ne_of_mem hnd hp
  have h₂ := hl'.side_ne_of_mem hnd' hq
  have := hu p
  revert h₁ h₂ this
  cases X.side p v <;> cases X.side p u <;> cases X.side p w <;> simp

/-- A list with an entry satisfying a property has a first one. -/
theorem exists_first_of_mem {α : Type*} {l : List α} {R : α → Prop} (h : ∃ x ∈ l, R x) :
    ∃ m q m', l = m ++ q :: m' ∧ R q ∧ ∀ r ∈ m, ¬R r := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : R a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨x, hx, hRx⟩ := h
      have hxl : x ∈ l := (List.mem_cons.1 hx).resolve_left fun e => ha (e ▸ hRx)
      obtain ⟨m, q, m', rfl, hq, hm⟩ := ih ⟨x, hxl, hRx⟩
      exact ⟨a :: m, q, m', rfl, hq, by simpa [ha] using hm⟩

/-- If some hyperplane separates `g` from both `v` and `c`, one of them is next to `g`. -/
theorem exists_step_of_separates_both {g v c : V} {q₀ : P} (hv : X.side q₀ g ≠ X.side q₀ v)
    (hc : X.side q₀ g ≠ X.side q₀ c) :
    ∃ q u, X.Step g q u ∧ X.side q g ≠ X.side q v ∧ X.side q g ≠ X.side q c := by
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) g c
  obtain ⟨m, q, m', rfl, hqv, hm⟩ := exists_first_of_mem (R := fun q => X.side q g ≠ X.side q v)
    ⟨q₀, hl.mem_of_side_ne hc, hv⟩
  have hqc : X.side q g ≠ X.side q c := hl.side_ne_of_mem hnd (by simp)
  obtain ⟨a, ha, hab⟩ := hl.split
  cases hab with
  | @cons _ b _ _ _ hab' hrest =>
    obtain ⟨hmnd, -, hdisj⟩ := List.nodup_append.1 hnd
    have hqm : q ∉ m := fun h => hdisj q h q List.mem_cons_self rfl
    have hcr : ∀ r ∈ m, X.Crosses q r := by
      intro r hr
      have hrv : X.side r g = X.side r v := by simpa using hm r hr
      have hrq : r ≠ q := fun e => hqm (e ▸ hr)
      refine (crosses_of_quadrants (a := g) (b := a) (c := v) (d := b)
        (ha.side_ne_of_mem hmnd hr) (ha.side_eq_of_notMem hqm) hrv hqv
        (hab'.side_eq hrq) hab'.side_ne).symm
    obtain ⟨u, hu⟩ := ha.reverse.exists_step_parallel
      (fun r hr => hcr r (List.mem_reverse.1 hr)) hab'
    exact ⟨q, u, hu, hqv, hqc⟩

/-- A nonempty convex set has a gate for every vertex. -/
theorem IsConvex.exists_isGate {C : Set V} (hC : X.IsConvex C) (hne : C.Nonempty) (v : V) :
    ∃ g, X.IsGate C v g := by
  have hex : ∃ n, ∃ g ∈ C, {p | X.side p v ≠ X.side p g}.ncard = n :=
    ⟨_, hne.some, hne.some_mem, rfl⟩
  obtain ⟨g, hg, hgn⟩ := Nat.find_spec hex
  refine ⟨g, hg, fun q₀ hq₀ c hc => by_contra fun hne' => ?_⟩
  obtain ⟨q, u, hu, hqv, hqc⟩ := exists_step_of_separates_both (Ne.symm hq₀) (Ne.symm hne')
  have huC : u ∈ C := by
    refine hC g hg c hc u fun r hr => ?_
    exact (hu.side_eq fun e => hqc (e ▸ hr)).symm
  refine Nat.find_min hex (m := {p | X.side p v ≠ X.side p u}.ncard) ?_ ⟨u, huC, rfl⟩
  rw [← hgn]
  refine Set.ncard_lt_ncard ?_ (X.finite_separating _ _)
  rw [Set.ssubset_iff_of_subset]
  · refine ⟨q, Ne.symm hqv, ?_⟩
    have := hu.side_ne
    simp only [Set.mem_ofPred_eq, not_not]
    revert this hqv
    cases X.side q g <;> cases X.side q v <;> cases X.side q u <;> simp
  · intro r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    by_cases e : r = q
    · exact e ▸ Ne.symm hqv
    · rwa [hu.side_eq e]

/-- A gate is between the vertex and each point of the set. -/
theorem IsGate.between {C : Set V} {v g c : V} (h : X.IsGate C v g) (hc : c ∈ C) :
    X.Between v g c := fun p hp =>
  (eq_or_ne (X.side p v) (X.side p g)).elim Eq.symm
    fun hne => absurd (hp.trans (h.2 p hne c hc)) hne

/-- The distance to a point of the set passes through the gate. -/
theorem IsGate.dist_eq {C : Set V} {v g c : V} (h : X.IsGate C v g) (hc : c ∈ C) :
    X.graph.dist v g + X.graph.dist g c = X.graph.dist v c :=
  (h.between hc).dist_add

/-- A hyperplane separating two gates cuts the set and separates the two vertices. -/
theorem IsGate.side_eq_of_ne {C : Set V} {v g v' g' : V} (h : X.IsGate C v g)
    (h' : X.IsGate C v' g') {p : P} (hp : X.side p g ≠ X.side p g') :
    X.side p v = X.side p g ∧ X.side p v' = X.side p g' :=
  ⟨by_contra fun hne => hp (h.2 p hne g' h'.1).symm,
    by_contra fun hne => hp (h'.2 p hne g h.1)⟩

/-- Gates are unique. -/
theorem IsGate.unique {C : Set V} {v g g' : V} (h : X.IsGate C v g) (h' : X.IsGate C v g') :
    g = g' :=
  X.ext_side g g' fun _ => by_contra fun hne =>
    hne ((h.side_eq_of_ne h' hne).1.symm.trans (h.side_eq_of_ne h' hne).2)

/-- The gate of a point of a convex set meeting `C` lies in that set. -/
theorem IsGate.mem_of_mem {C D : Set V} (hD : X.IsConvex D) {v g c : V} (h : X.IsGate C v g)
    (hv : v ∈ D) (hc : c ∈ C) (hcD : c ∈ D) : g ∈ D :=
  hD v hv c hcD g (h.between hc)

/-- An intersection of two convex sets is convex. -/
theorem IsConvex.inter {C D : Set V} (hC : X.IsConvex C) (hD : X.IsConvex D) :
    X.IsConvex (C ∩ D) :=
  fun v hv w hw u hu => ⟨hC v hv.1 w hw.1 u hu, hD v hv.2 w hw.2 u hu⟩

/-- Halfspaces are convex. -/
theorem isConvex_halfspace (p : P) (b : Bool) : X.IsConvex {v | X.side p v = b} :=
  fun _ hv _ hw _ hu => (hu p (hv.trans hw.symm)).trans hv

/-- The interval between two vertices is convex. -/
theorem isConvex_interval (a c : V) : X.IsConvex {u | X.Between a u c} :=
  fun _ hv _ hw _ hu p hp => (hu p ((hv p hp).trans (hw p hp).symm)).trans (hv p hp)

/-- Three vertices have a median. -/
theorem exists_median (a b c : V) :
    ∃ m, X.Between a m b ∧ X.Between b m c ∧ X.Between a m c := by
  obtain ⟨g, hg⟩ := (isConvex_interval (X := X) a b).exists_isGate ⟨a, between_self_left a b⟩ c
  exact ⟨g, hg.1, (hg.between (between_self_right a b)).symm,
    (hg.between (between_self_left a b)).symm⟩

/-- Three convex sets that meet in pairs meet. -/
theorem exists_mem_inter_three {A B C : Set V} (hA : X.IsConvex A) (hB : X.IsConvex B)
    (hC : X.IsConvex C) (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty)
    (hAC : (A ∩ C).Nonempty) : (A ∩ B ∩ C).Nonempty := by
  obtain ⟨x, hx⟩ := hAB
  obtain ⟨y, hy⟩ := hBC
  obtain ⟨z, hz⟩ := hAC
  obtain ⟨m, hxy, hyz, hxz⟩ := exists_median (X := X) x y z
  exact ⟨m, ⟨hA x hx.1 z hz.1 m hxz, hB x hx.2 y hy.1 m hxy⟩, hC y hy.2 z hz.2 m hyz⟩

/-- Helly: finitely many convex sets that meet in pairs meet. -/
theorem exists_mem_inter_of_pairwise {α : Type*} {s : Finset α} {C : α → Set V} {D : Set V}
    (hD : X.IsConvex D) (hne : D.Nonempty) (hC : ∀ i ∈ s, X.IsConvex (C i))
    (hDC : ∀ i ∈ s, (D ∩ C i).Nonempty)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (C i ∩ C j).Nonempty) :
    ∃ x ∈ D, ∀ i ∈ s, x ∈ C i := by
  induction s using Finset.induction_on generalizing D with
  | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
  | @insert a s ha ih =>
    have hai : a ∈ insert a s := Finset.mem_insert_self a s
    obtain ⟨x, hx, hxs⟩ := ih (D := D ∩ C a) (hD.inter (hC a hai)) (hDC a hai)
      (fun i hi => hC i (Finset.mem_insert_of_mem hi))
      (fun i hi => exists_mem_inter_three hD (hC a hai) (hC i (Finset.mem_insert_of_mem hi))
        (hDC a hai) (h a hai i (Finset.mem_insert_of_mem hi) fun e => ha (e ▸ hi))
        (hDC i (Finset.mem_insert_of_mem hi)))
      (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    refine ⟨x, hx.1, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hx.2
    · exact hxs i hi

/-- The side of a carrier is convex. -/
theorem isConvex_carrierSide (p : P) (b : Bool) : X.IsConvex (X.carrierSide p b) :=
  isConvex_iff.2 fun _ hv _ hw _ _ _ h h' hnd =>
    ⟨(between_of_isPath h h' hnd p (hv.1.trans hw.1.symm)).trans hv.1,
      exists_step_of_geodesic hv.2.choose_spec hw.2.choose_spec h h' hnd⟩

/-- The carrier is convex. -/
theorem isConvex_carrier (p : P) : X.IsConvex {v | ∃ w, X.Step v p w} :=
  isConvex_iff.2 fun _ hv _ hw _ _ _ h h' hnd =>
    exists_step_of_geodesic hv.choose_spec hw.choose_spec h h' hnd

/-- A set lies in its hull. -/
theorem subset_hull (S : Set V) : S ⊆ X.hull S := fun s hs _ _ h => h s hs

/-- The hull is convex. -/
theorem isConvex_hull (S : Set V) : X.IsConvex (X.hull S) := fun _ hv _ hw _ hu p b h =>
  (hu p ((hv p b h).trans (hw p b h).symm)).trans (hv p b h)

/-- Two hyperplanes with the same halfspaces are equal as soon as one separates two vertices. -/
theorem eq_of_side_ne_iff {u g : V} {p q : P} (hp : X.side p u ≠ X.side p g)
    (h : ∀ x, X.side p x = X.side p u ↔ X.side q x = X.side q u) : p = q := by
  obtain ⟨l, hl, -⟩ := exists_geodesic (X := X) u g
  obtain ⟨m, m', rfl⟩ := List.append_of_mem (hl.mem_of_side_ne hp)
  obtain ⟨a, -, hab⟩ := hl.split
  cases hab with
  | @cons _ b _ _ _ hab' _ =>
    refine ((hab' q).1 fun e => hab'.side_ne ?_).symm
    by_cases hb : X.side p a = X.side p u
    · exact hb.trans ((h b).2 (e ▸ (h a).1 hb)).symm
    · have h' : X.side p b ≠ X.side p u := fun hb' => hb ((h a).2 (e.symm ▸ (h b).1 hb'))
      revert hb h'
      cases X.side p a <;> cases X.side p b <;> cases X.side p u <;> simp

/-- Points of the hull of a set within `r` of a convex set are within `r D` of it, where `D`
bounds the number of pairwise crossing hyperplanes. -/
theorem dist_gate_le_of_mem_hull {C S : Set V} {r D : ℕ}
    (hD : ∀ s : Finset P, (s : Set P).Pairwise X.Crosses → s.card ≤ D)
    (hS : ∀ s ∈ S, ∃ c ∈ C, X.graph.dist s c ≤ r) {u g : V} (hu : u ∈ X.hull S)
    (hg : X.IsGate C u g) : X.graph.dist u g ≤ r * D := by
  set T := (X.finite_separating u g).toFinset with hT
  have memT : ∀ {p}, p ∈ T ↔ X.side p u ≠ X.side p g := by simp [hT]
  let above : P → Finset P := fun p =>
    T.filter fun q => ∀ x, X.side p x = X.side p u → X.side q x = X.side q u
  have hheight : ∀ p ∈ T, 1 ≤ (above p).card ∧ (above p).card ≤ r := by
    intro p hp
    refine ⟨Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, fun _ h => h⟩⟩, ?_⟩
    obtain ⟨s, hs, hsp⟩ : ∃ s ∈ S, X.side p s = X.side p u := by
      by_contra hnone
      refine memT.1 hp (hu p (X.side p g) fun s hs => ?_)
      by_contra hne'
      refine hnone ⟨s, hs, ?_⟩
      have := memT.1 hp
      revert this hne'
      cases X.side p s <;> cases X.side p u <;> cases X.side p g <;> simp
    obtain ⟨c, hc, hsc⟩ := hS s hs
    rw [dist_eq_ncard, Set.ncard_eq_toFinset_card _ (X.finite_separating s c)] at hsc
    refine (Finset.card_le_card fun q hq => ?_).trans hsc
    obtain ⟨hqT, hq⟩ := Finset.mem_filter.1 hq
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hq s hsp, hg.2 q (memT.1 hqT) c hc]
    exact memT.1 hqT
  -- hyperplanes at one height cross in pairs
  have hlevel : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (above p).card = (above q).card → X.Crosses p q := by
    intro p hp q hq hpq hcard a b
    by_contra hab
    rw [not_exists] at hab
    have hp' := memT.1 hp
    have hq' := memT.1 hq
    have key : ∀ {p q : P}, q ∈ T → p ≠ q → X.side p u ≠ X.side p g →
        (above p).card = (above q).card →
        ¬∀ x, X.side q x = X.side q u → X.side p x = X.side p u := by
      intro p q hqT hne hp hcard hsub
      refine hcard.not_lt (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ?_))
      · intro r hr
        obtain ⟨hrT, hr⟩ := Finset.mem_filter.1 hr
        exact Finset.mem_filter.2 ⟨hrT, fun x hx => hr x (hsub x hx)⟩
      · refine ⟨q, Finset.mem_filter.2 ⟨hqT, fun _ h => h⟩, fun hq => hne ?_⟩
        exact eq_of_side_ne_iff hp fun x => ⟨(Finset.mem_filter.1 hq).2 x, hsub x⟩
    have h₁ : a = X.side p u → b ≠ X.side q u := fun e e' => hab u ⟨e.symm, e'.symm⟩
    have h₂ : a = X.side p g → b ≠ X.side q g := fun e e' => hab g ⟨e.symm, e'.symm⟩
    by_cases ha : a = X.side p u
    · refine key hp (Ne.symm hpq) hq' hcard.symm fun x hx => by_contra fun hne' => hab x ⟨?_, ?_⟩
      · exact hx.trans ha.symm
      · have := h₁ ha
        revert this hne'
        cases X.side q x <;> cases X.side q u <;> cases b <;> simp
    · refine key hq hpq hp' hcard fun x hx => by_contra fun hne' => hab x ⟨?_, ?_⟩
      · revert ha hne'
        cases X.side p x <;> cases X.side p u <;> cases a <;> simp
      · have hag : a = X.side p g := by
          revert ha hp'
          cases X.side p u <;> cases X.side p g <;> cases a <;> simp
        have := h₂ hag
        revert hx this hq'
        cases X.side q x <;> cases X.side q u <;> cases X.side q g <;> cases b <;> simp
  rw [dist_eq_ncard, Set.ncard_eq_toFinset_card _ (X.finite_separating u g), ← hT]
  calc T.card ≤ ((Finset.Icc 1 r).biUnion fun n => T.filter fun p => (above p).card = n).card :=
        Finset.card_le_card fun p hp => Finset.mem_biUnion.2
          ⟨_, Finset.mem_Icc.2 (hheight p hp), Finset.mem_filter.2 ⟨hp, rfl⟩⟩
    _ ≤ ∑ n ∈ Finset.Icc 1 r, (T.filter fun p => (above p).card = n).card :=
        Finset.card_biUnion_le
    _ ≤ (Finset.Icc 1 r).card • D := Finset.sum_le_card_nsmul _ _ _ fun n _ =>
        hD _ fun p hp q hq hpq => hlevel p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
          hpq ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm)
    _ = r * D := by simp

/-- Pairwise crossing hyperplanes are next to one vertex. -/
theorem exists_forall_step_of_pairwise_crosses [Nonempty V] {s : Finset P}
    (hs : (s : Set P).Pairwise X.Crosses) (hne : ∀ p ∈ s, ∃ v w, X.Step v p w) :
    ∃ v, ∀ p ∈ s, ∃ w, X.Step v p w := by
  obtain ⟨v, -, hv⟩ := exists_mem_inter_of_pairwise (X := X) (s := s) (D := Set.univ)
    (C := fun p => {v | ∃ w, X.Step v p w}) (fun _ _ _ _ _ _ => trivial) Set.univ_nonempty
    (fun p _ => isConvex_carrier p) (fun p hp => (hne p hp).imp fun v hv => ⟨trivial, hv⟩)
    fun p hp q hq hpq => (hs hp hq hpq).exists_nextTo
  exact ⟨v, hv⟩

/-- With finitely many orbits of vertices in a locally finite system, pairwise crossing
hyperplanes are boundedly many. -/
theorem exists_card_le_of_pairwise_crosses {G : Type*} [Group G] [MulAction G V] [MulAction G P]
    [Finite (MulAction.orbitRel.Quotient G V)] [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) :
    ∃ D, ∀ s : Finset P, (s : Set P).Pairwise X.Crosses → s.card ≤ D := by
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G V)
  refine ⟨(Finset.univ.sup fun o : MulAction.orbitRel.Quotient G V =>
    {p | ∃ w, X.Step o.out p w}.ncard) + 1, fun s hs => ?_⟩
  rcases le_or_gt s.card 1 with h1 | h1
  · omega
  have hne : ∀ p ∈ s, ∃ v w, X.Step v p w := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne h1 p
    obtain ⟨v, hv, -⟩ := (hs hp hq (Ne.symm hqp)).exists_nextTo
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := exists_forall_step_of_pairwise_crosses hs hne
  obtain ⟨g, hg⟩ : ∃ g : G, g • v = (Quotient.mk'' v : MulAction.orbitRel.Quotient G V).out :=
    MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq
      (Quotient.mk'' v : MulAction.orbitRel.Quotient G V)))
  have hle : (s.image (g • ·)).card ≤ {p | ∃ w, X.Step (g • v) p w}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun q hq => ?_) (hnext _)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨w, hw⟩ := hv p hp
    exact ⟨g • w, hstep g hw⟩
  rw [Finset.card_image_of_injective _ (MulAction.injective g)] at hle
  rw [hg] at hle
  exact hle.trans ((Finset.le_sup (f := fun o : MulAction.orbitRel.Quotient G V =>
    {p | ∃ w, X.Step o.out p w}.ncard) (Finset.mem_univ _)).trans (Nat.le_succ _))

end CubeComplex.HalfspaceSystem
