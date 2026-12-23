import Canon.Lemmas.CombinatorialMap.Truncation
import Canon.Lemmas.StateCircles.ThreeTransitions

/-!
# Sub-maps of a map of genus zero and their boundary cycles

A map is a rotation `σ` and a flip `α` of a finite type `D` of darts. A set of edges of the map is
recorded by the permutation `β` that is the flip on the darts of these edges and fixes every other
dart; the vertices, edges, boundary cycles and components of the sub-map are the cycles of `σ`, of
`β`, of `σ * β` and the orbits of the two.

* `CombinatorialMapB.IsGenusZero.of_forall_apply_eq_or`: a sub-map of a map of genus zero has
  genus zero.
* `CombinatorialMapB.numOrbits_singleton_add_eq_card`: the cycles of an involution.
* `CombinatorialMapB.IsGenusZero.numOrbits_add_numOrbits_mul`: on a sub-map with `m` edges of a
  map of genus zero, vertices plus boundary cycles are twice the components plus `m`.
* `CombinatorialMapB.numOrbits_medFlip_prodCongr`: on the corners `D × Bool` of the map, the
  pairing `CombinatorialMapB.medFlip σ` of the two names of a corner and the pairing that joins
  the two corners on each side of an edge of the sub-map and the two corners of every other dart
  give closed curves, as many as the sub-map has boundary cycles.
* `CombinatorialMapB.isSmoothingPair_medFlip`, `CombinatorialMapB.numCircles_medFlip_statePairing`:
  the corners are a diagram in the sense of `StateCircles` whose crossings are the edges of the
  map, and the state that pairs along the edges of a set `T` and across the others has
  `2 k + |T| - v` closed curves on a map of genus zero.
* `CombinatorialMapB.numOrbits_pair_eq_card_quotient_ends`: the components `k` as classes of the
  vertices under the pairs of ends of the edges in `T`.
-/

namespace CombinatorialMapB

variable {D : Type*}

open Equiv

/-- A sub-map of a map of genus zero has genus zero. Let `α` be an involution and let `β` agree
with `α` on some darts and fix the others. If `(σ, α)` has genus zero, so has `(σ, β)`. -/
theorem IsGenusZero.of_forall_apply_eq_or [Finite D] {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    (h : IsGenusZero σ α) {β : Perm D} (hβ : ∀ d, β d = α d ∨ β d = d) :
    IsGenusZero σ β := by
  classical
  induction hn : {d | β d ≠ α d}.ncard using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    by_cases hT : ∀ d, β d = α d
    · rw [Perm.ext hT]
      exact h
    · obtain ⟨x, hx⟩ := not_forall.1 hT
      have hβx : β x = x := (hβ x).resolve_left hx
      have hxy : x ≠ α x := fun hh => hx (hβx.trans hh)
      have hβy : β (α x) = α x := by
        rcases hβ (α x) with h1 | h1
        · rw [hα] at h1
          exact absurd (β.injective (h1.trans hβx.symm)).symm hxy
        · exact h1
      refine IsGenusZero.of_mul_swap hβx hxy (ih _ ?_ (fun d => ?_) rfl)
      · rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun d hd => ?_, fun hsub => ?_⟩ (Set.toFinite _)
        · have hdx : d ≠ x := by
            rintro rfl
            exact hd (by rw [Perm.mul_apply, swap_apply_left, hβy])
          have hdy : d ≠ α x := by
            rintro rfl
            exact hd (by rw [Perm.mul_apply, swap_apply_right, hβx, hα])
          have hd' : (β * swap x (α x)) d ≠ α d := hd
          rwa [Perm.mul_apply, swap_apply_of_ne_of_ne hdx hdy] at hd'
        · have hx' : (β * swap x (α x)) x ≠ α x := hsub hx
          exact hx' (by rw [Perm.mul_apply, swap_apply_left, hβy])
      · by_cases hdx : d = x
        · subst hdx
          left
          rw [Perm.mul_apply, swap_apply_left, hβy]
        by_cases hdy : d = α x
        · subst hdy
          left
          rw [Perm.mul_apply, swap_apply_right, hβx, hα]
        · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hdx hdy]
          exact hβ d

/-- The cycles of an involution `β` of a finite type: with `2 * m` points moved, there are `m`
cycles of two points and every other point is a cycle, so the cycles are `m` fewer than the
points. -/
theorem numOrbits_singleton_add_eq_card [Finite D] {β : Perm D} (hβ : ∀ d, β (β d) = d)
    {m : ℕ} (hm : Nat.card {d // β d ≠ d} = 2 * m) :
    numOrbits ({β} : Set (Perm D)) + m = Nat.card D := by
  classical
  have := Fintype.ofFinite D
  have hp : ∀ d, β (β d) ≠ β d ↔ β d ≠ d := fun d =>
    ⟨fun hd hh => hd (by rw [hh, hh]), fun hd hh => hd (β.injective hh)⟩
  have h1 := card_quotient_eq_add_card_not (Perm.SameCycle.setoid β) (fun d => β d ≠ d)
    fun u d hd hud => eq_of_sameCycle_of_apply_eq (not_not.1 hd) hud
  have h2 : Nat.card (Quotient ((Perm.SameCycle.setoid β).comap
      (Subtype.val : {d // β d ≠ d} → D))) = m := by
    have h3 := card_eq_two_mul_numOrbits (α := β.subtypePerm (p := fun d => β d ≠ d) hp)
      (fun d => Subtype.ext (hβ d.1)) fun d hd => d.2 (congrArg Subtype.val hd)
    rw [numOrbits_singleton, ← Nat.card_eq_fintype_card, hm] at h3
    have h4 : (Perm.SameCycle.setoid β).comap (Subtype.val : {d // β d ≠ d} → D) =
        Perm.SameCycle.setoid (β.subtypePerm (p := fun d => β d ≠ d) hp) := by
      ext a b
      exact (Perm.sameCycle_subtypePerm (f := β) (h := hp) (x := a) (y := b)).symm
    rw [h4]
    omega
  have h5 : Nat.card D = Nat.card {d // β d ≠ d} + Nat.card {d // ¬ β d ≠ d} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun d => β d ≠ d).symm
  rw [numOrbits_singleton, h1, h2, h5, hm]
  omega

/-- The boundary cycles of a sub-map of a map of genus zero. Let `(σ, β)` have genus zero, `β` an
involution that moves `2 * m` darts (the sub-map has `m` edges). The cycles of `σ` (vertices) and
of `σ * β` (boundary cycles) are together twice the orbits of the group generated by `σ` and `β`
(components) plus `m`. -/
theorem IsGenusZero.numOrbits_add_numOrbits_mul [Finite D] {σ β : Perm D} (h : IsGenusZero σ β)
    (hβ : ∀ d, β (β d) = d) {m : ℕ} (hm : Nat.card {d // β d ≠ d} = 2 * m) :
    numOrbits ({σ} : Set (Perm D)) + numOrbits ({σ * β} : Set (Perm D)) =
      2 * numOrbits ({σ, β} : Set (Perm D)) + m := by
  have h1 := numOrbits_singleton_add_eq_card hβ hm
  unfold IsGenusZero at h
  omega

/-- Closed curves around a sub-map. On the corners `D × Bool` of a map with rotation `σ`, join
the two names of every corner (`medFlip σ`) and join `(d, b)` to `(β d, !b)`, where the
involution `β` is the flip on the darts of the sub-map and fixes the other darts: the two
corners on one side of an edge of the sub-map, the two corners of a dart outside it. The curves
obtained are as many as the cycles of `σ * β`, the boundary cycles of the sub-map. -/
theorem numOrbits_medFlip_prodCongr (σ : Perm D) {β : Perm D} (hβ : ∀ d, β (β d) = d) :
    numOrbits ({medFlip σ, Equiv.prodCongr β Equiv.boolNot} : Set (Perm (D × Bool))) =
      numOrbits ({σ * β} : Set (Perm D)) := by
  rw [numOrbits_singleton]
  let c : D × Bool → Quotient (Perm.SameCycle.setoid (σ * β)) := fun x =>
    Quotient.mk _ (cond x.2 (σ x.1) x.1)
  have hstep : ∀ d, MulAction.orbitRel (Subgroup.closure
      ({medFlip σ, Equiv.prodCongr β Equiv.boolNot} : Set (Perm (D × Bool)))) (D × Bool)
      (d, false) ((σ * β) d, false) := by
    intro d
    have h1 := orbitRel_closure_of_mem (S := ({medFlip σ, Equiv.prodCongr β Equiv.boolNot} :
      Set (Perm (D × Bool)))) (Set.mem_insert _ _) (β d, true)
    have h2 := orbitRel_closure_of_mem (S := ({medFlip σ, Equiv.prodCongr β Equiv.boolNot} :
      Set (Perm (D × Bool)))) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (d, false)
    exact Setoid.symm' _ (Setoid.trans' _ h1 h2)
  refine numOrbits_eq_card_of_classifier c ?_ (fun k => ?_) fun x y hxy => ?_
  · rintro g (rfl | hg) ⟨d, _ | _⟩
    · exact congrArg (Quotient.mk _) (σ.apply_symm_apply d)
    · rfl
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine Quotient.sound ⟨-1, ?_⟩
      change ((σ * β) ^ (-1 : ℤ)) (σ (β d)) = d
      rw [zpow_neg_one, Perm.inv_eq_iff_eq, Perm.mul_apply]
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine Quotient.sound ⟨1, ?_⟩
      change ((σ * β) ^ (1 : ℤ)) (β d) = σ d
      rw [zpow_one, Perm.mul_apply, hβ]
  · induction k using Quotient.inductionOn with
    | h d => exact ⟨(d, false), rfl⟩
  · have hfalse : ∀ x : D × Bool, MulAction.orbitRel (Subgroup.closure
        ({medFlip σ, Equiv.prodCongr β Equiv.boolNot} : Set (Perm (D × Bool)))) (D × Bool)
        x (cond x.2 (σ x.1) x.1, false) := by
      rintro ⟨d, _ | _⟩
      · exact Setoid.refl' _ _
      · exact Setoid.symm' _ (orbitRel_closure_of_mem (Set.mem_insert _ _) (d, true))
    have hcyc : (σ * β).SameCycle (cond x.2 (σ x.1) x.1) (cond y.2 (σ y.1) y.1) :=
      Quotient.exact hxy
    have hmid := Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun u v => MulAction.orbitRel (Subgroup.closure
        ({medFlip σ, Equiv.prodCongr β Equiv.boolNot} : Set (Perm (D × Bool)))) (D × Bool)
        (u, false) (v, false))
      ⟨fun u => Setoid.refl' _ _, fun huv => Setoid.symm' _ huv,
        fun huv hvw => Setoid.trans' _ huv hvw⟩ hstep hcyc
    exact Setoid.trans' _ (hfalse x) (Setoid.trans' _ hmid (Setoid.symm' _ (hfalse y)))

/-! ### The closed curves of the states of the medial structure

The corners `D × Bool` of a map with rotation `σ` and flip `α` carry the structure of a diagram
in the sense of `StateCircles`: the arcs are the corners (`medFlip σ`), the crossings are the
edges of the map, and at an edge the four corners are paired along the edge (the two corners on
each side) or across it (the two corners at each end). A state chooses the first pairing on a set
`T` of edges; its closed curves are the boundary cycles of the sub-map with the edges `T`. -/

/-- For two permutations, the classes of `StateCircles.circleSetoid` are the orbits of the group
that they generate. -/
theorem numCircles_eq_numOrbits {H : Type*} (α τ : Perm H) :
    StateCircles.numCircles α τ = numOrbits ({α, τ} : Set (Perm H)) := by
  rw [numOrbits_pair]
  unfold StateCircles.numCircles
  congr 2
  refine le_antisymm (StateCircles.circleSetoid_le (fun x => ?_) fun x => ?_) (sup_le ?_ ?_)
  · exact (le_sup_left : Perm.SameCycle.setoid α ≤ _) ⟨1, by rw [zpow_one]⟩
  · exact (le_sup_right : Perm.SameCycle.setoid τ ≤ _) ⟨1, by rw [zpow_one]⟩
  · exact fun x y hxy => Perm.SameCycle.rel_of_forall_rel_apply
      (StateCircles.circleSetoid (⇑α) ⇑τ).iseqv (StateCircles.circleSetoid_left _ _) hxy
  · exact fun x y hxy => Perm.SameCycle.rel_of_forall_rel_apply
      (StateCircles.circleSetoid (⇑α) ⇑τ).iseqv (StateCircles.circleSetoid_right _ _) hxy

variable {C : Type*}

/-- The corners of a map are a diagram whose crossings are the edges of the map: with the two
names of a corner exchanged by `medFlip σ`, the pairing along an edge `(d, b) ↦ (α d, !b)` and
the pairing across it `(d, b) ↦ (d, !b)` are the two smoothings. Here `cr` sends a dart to its
edge. -/
theorem isSmoothingPair_medFlip (σ : Perm D) {α : Perm D} (hα : ∀ d, α (α d) = d)
    {cr : D → C} (hcr : ∀ d, cr (α d) = cr d)
    (hfib : ∀ d d', cr d' = cr d → d' = d ∨ d' = α d) :
    StateCircles.IsSmoothingPair (medFlip σ) (fun x : D × Bool => (α x.1, !x.2))
      (fun x : D × Bool => (x.1, !x.2)) fun x : D × Bool => cr x.1 where
  α_α x := by
    rcases x with ⟨d, _ | _⟩
    · exact Prod.ext (σ.apply_symm_apply d) rfl
    · exact Prod.ext (σ.symm_apply_apply d) rfl
  α_ne x := by
    rcases x with ⟨d, _ | _⟩ <;> exact fun h => Bool.noConfusion (congrArg Prod.snd h)
  a_a x := by simp [hα]
  a_ne x := by rcases x with ⟨d, _ | _⟩ <;> simp
  b_b x := by simp
  b_ne x := by rcases x with ⟨d, _ | _⟩ <;> simp
  a_b x := rfl
  cr_a x := hcr x.1
  cr_b x := rfl
  fibre x x' h := by
    rcases x with ⟨d, b⟩
    rcases x' with ⟨d', b'⟩
    rcases hfib d d' h with rfl | rfl <;> cases b <;> cases b' <;> simp

/-- The darts of a set `T` of edges are twice as many as the edges: `cr` sends a dart to its
edge, every edge has a dart, and the darts of an edge are a dart and its flip. -/
theorem card_subtype_mem_eq_two_mul [Finite D] {α : Perm D} (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) {cr : D → C} (hcr : ∀ d, cr (α d) = cr d)
    (hfib : ∀ d d', cr d' = cr d → d' = d ∨ d' = α d) (hsurj : Function.Surjective cr)
    (T : Finset C) : Nat.card {d // cr d ∈ T} = 2 * T.card := by
  classical
  have := Fintype.ofFinite D
  have hp : ∀ d, cr (α d) ∈ T ↔ cr d ∈ T := fun d => by rw [hcr]
  have h1 := card_eq_two_mul_numOrbits (α := α.subtypePerm (p := fun d => cr d ∈ T) hp)
    (fun d => Subtype.ext (hα d.1)) fun d hd => hα' d.1 (congrArg Subtype.val hd)
  have h2 : numOrbits
      ({α.subtypePerm (p := fun d => cr d ∈ T) hp} : Set (Perm {d // cr d ∈ T})) =
        Nat.card T := by
    refine numOrbits_singleton_eq_card_of_classifier _ (fun d => (⟨cr d.1, d.2⟩ : T))
      (fun d => Subtype.ext (hcr d.1)) (fun c => ?_) fun d d' hdd' => ?_
    · obtain ⟨d, hd⟩ := hsurj c.1
      exact ⟨⟨d, by rw [hd]; exact c.2⟩, Subtype.ext hd⟩
    · rcases hfib d'.1 d.1 (congrArg Subtype.val hdd') with h3 | h3
      · rw [Subtype.ext h3]
      · exact ⟨-1, by
          rw [zpow_neg_one, Perm.inv_eq_iff_eq]
          exact Subtype.ext h3⟩
  rw [Nat.card_eq_fintype_card, h1, h2, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The closed curves of a state of the medial structure of a map of genus zero.** Let
`(σ, α)` be a map of genus zero, `cr` the function that sends a dart to its edge, `T` a set of
edges and `β` the flip of the sub-map with the edges `T`. The state of the corner diagram
(`isSmoothingPair_medFlip`) that pairs along the edges of `T` and across the other edges has
`2 k + |T| - v` closed curves: `v` the number of vertices of the map (cycles of `σ`) and `k` the
number of components of the sub-map (orbits of `σ` and `β`, a vertex without edge of `T` being a
component). -/
theorem numCircles_medFlip_statePairing [Finite D] [DecidableEq C] {σ α : Perm D}
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (h : IsGenusZero σ α) {cr : D → C}
    (hcr : ∀ d, cr (α d) = cr d) (hfib : ∀ d d', cr d' = cr d → d' = d ∨ d' = α d)
    (hsurj : Function.Surjective cr) (T : Finset C) {β : Perm D}
    (hβ : ∀ d, β d = if cr d ∈ T then α d else d) :
    StateCircles.numCircles (medFlip σ) (StateCircles.statePairing
        (fun x : D × Bool => (α x.1, !x.2)) (fun x : D × Bool => (x.1, !x.2))
        (fun x : D × Bool => cr x.1) T) + numOrbits ({σ} : Set (Perm D)) =
      2 * numOrbits ({σ, β} : Set (Perm D)) + T.card := by
  have hββ : ∀ d, β (β d) = d := fun d => by
    by_cases hd : cr d ∈ T
    · rw [hβ d, if_pos hd, hβ (α d), if_pos (by rwa [hcr]), hα]
    · rw [hβ d, if_neg hd, hβ d, if_neg hd]
  have hst : StateCircles.statePairing (fun x : D × Bool => (α x.1, !x.2))
      (fun x : D × Bool => (x.1, !x.2)) (fun x : D × Bool => cr x.1) T =
        ⇑(Equiv.prodCongr β Equiv.boolNot) := by
    funext x
    unfold StateCircles.statePairing
    by_cases hd : cr x.1 ∈ T
    · rw [if_pos hd]
      exact Prod.ext (by simp [hβ x.1, hd]) rfl
    · rw [if_neg hd]
      exact Prod.ext (by simp [hβ x.1, hd]) rfl
  have hm : Nat.card {d // β d ≠ d} = 2 * T.card := by
    rw [← card_subtype_mem_eq_two_mul hα hα' hcr hfib hsurj T]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)
    by_cases hd : cr d ∈ T
    · simp [hβ d, hd, hα' d]
    · simp [hβ d, hd]
  have hgz : IsGenusZero σ β := h.of_forall_apply_eq_or hα fun d => by
    by_cases hd : cr d ∈ T
    · exact Or.inl (by rw [hβ d, if_pos hd])
    · exact Or.inr (by rw [hβ d, if_neg hd])
  rw [hst, numCircles_eq_numOrbits, numOrbits_medFlip_prodCongr σ hββ, add_comm]
  exact hgz.numOrbits_add_numOrbits_mul hββ hm

/-- **The components of a sub-map as classes of vertices.** Let `base` send a dart to its
vertex (onto, two darts having the same vertex exactly when they are on one cycle of the
rotation `σ`), and let the edge `cr d` of a dart `d` have the ends `s (cr d)` and `t (cr d)`, the
vertices of `d` and of `α d` in some order. For a set `T` of edges and the flip `β` of the
sub-map with the edges `T`, the orbits of the group generated by `σ` and `β` are as many as the
classes of the vertices under the relation generated by the pairs of ends of the edges in `T`. -/
theorem numOrbits_pair_eq_card_quotient_ends {V : Type*} [DecidableEq C] {σ α β : Perm D}
    {base : D → V} (hbase : Function.Surjective base)
    (hσ : ∀ d d', base d = base d' ↔ σ.SameCycle d d') {cr : D → C}
    (hsurj : Function.Surjective cr) {s t : C → V}
    (hends : ∀ d, (base d = s (cr d) ∧ base (α d) = t (cr d)) ∨
      (base d = t (cr d) ∧ base (α d) = s (cr d)))
    (T : Finset C) (hβ : ∀ d, β d = if cr d ∈ T then α d else d) :
    numOrbits ({σ, β} : Set (Perm D)) =
      Nat.card
        (Quotient (Relation.EqvGen.setoid fun a b : V => ∃ e ∈ T, a = s e ∧ b = t e)) := by
  set r : Setoid V := Relation.EqvGen.setoid fun a b : V => ∃ e ∈ T, a = s e ∧ b = t e with hr
  have hrel : ∀ e ∈ T, r (s e) (t e) := fun e he =>
    Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  have hmem : ∀ g ∈ ({σ, β} : Set (Perm D)), ∀ d, r (base (g d)) (base d) := by
    rintro g (rfl | hg) d
    · rw [(hσ (g d) d).2 ⟨-1, by rw [zpow_neg_one]; exact g.symm_apply_apply d⟩]
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      by_cases hd : cr d ∈ T
      · rw [hβ d, if_pos hd]
        rcases hends d with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact r.symm' (hrel _ hd)
        · rw [h1, h2]
          exact hrel _ hd
      · rw [hβ d, if_neg hd]
  refine numOrbits_eq_card_of_classifier (fun d => Quotient.mk r (base d))
    (fun g hg d => Quotient.sound (hmem g hg d)) (fun k => ?_) fun d d' hdd' => ?_
  · induction k using Quotient.inductionOn with
    | h v =>
      obtain ⟨d, rfl⟩ := hbase v
      exact ⟨d, rfl⟩
  · have hvert : ∀ d d', base d = base d' → MulAction.orbitRel (Subgroup.closure
        ({σ, β} : Set (Perm D))) D d d' := fun d d' hdd' =>
      (orbitRel_closure_pair σ β).symm ▸
        (le_sup_left : Perm.SameCycle.setoid σ ≤ _) ((hσ d d').1 hdd')
    have key : ∀ u v, r u v → ∀ d d', base d = u → base d' = v →
        MulAction.orbitRel (Subgroup.closure ({σ, β} : Set (Perm D))) D d d' := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨e, he, rfl, rfl⟩ := huv
        obtain ⟨x, rfl⟩ := hsurj e
        have hx : MulAction.orbitRel (Subgroup.closure ({σ, β} : Set (Perm D))) D (α x) x := by
          have := orbitRel_closure_of_mem (S := ({σ, β} : Set (Perm D)))
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)) x
          rwa [hβ x, if_pos he] at this
        intro d d' hd hd'
        rcases hends x with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Setoid.trans' _ (hvert d x (hd.trans h1.symm))
            (Setoid.trans' _ (Setoid.symm' _ hx) (hvert (α x) d' (h2.trans hd'.symm)))
        · exact Setoid.trans' _ (hvert d (α x) (hd.trans h2.symm))
            (Setoid.trans' _ hx (hvert x d' (h1.trans hd'.symm)))
      | refl u => exact fun d d' hd hd' => hvert d d' (hd.trans hd'.symm)
      | symm u v _ ih => exact fun d d' hd hd' => Setoid.symm' _ (ih d' d hd' hd)
      | trans u v w _ _ ih1 ih2 =>
        intro d d' hd hd'
        obtain ⟨x, hx⟩ := hbase v
        exact Setoid.trans' _ (ih1 d x hd hx) (ih2 x d' hx hd')
    exact key _ _ (Quotient.exact hdd') d d' rfl rfl

end CombinatorialMapB

