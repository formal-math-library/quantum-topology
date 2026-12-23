/-
The rim of a part of a diagram that a disc cuts out.
-/
import Canon.Lemmas.Diagram.Growth
import Canon.Lemmas.Diagram.Raw.Flows
import Mathlib.Data.List.Cycle

/-!
# The rim of a disc

Let a disc cut out a part `S` of a diagram, so that `S` and the other crossings are connected.  The
arcs that lead out of `S` cross the boundary of the disc one after the other: this file reads their
cyclic order off the code and says how it changes when a crossing is added to `S`.

Given two of these arcs, a flow runs through `S` from the one to the other and comes back outside.
It is the coboundary of a function on the regions, which changes across these two arcs and across no
other arc that leads out of `S`.  A function on the regions has the same sum over the regions on the
right of the arcs that lead out of `S` as over those on their left; so no two of these arcs have the
same region on their right, and the arc after a given one is determined.

## Main results

* `Diagram.PD.IsDiscPart.eq_of_sameCycle`: the arcs that lead out of `S` have different regions on
  their right.
* `Diagram.PD.IsRim`: a list of the darts at which arcs lead out of `S`, in their cyclic order.
* `Diagram.PD.IsPrime.exists_isRim`: every part of a prime code cut out by a disc has a rim.
* `Diagram.PD.IsRim.isRotated`: it has only one, which may be read from any of its darts.
* `Diagram.PD.IsRim.compl`: the rim of the rest is the same one, read backwards.
* `Diagram.PD.IsPrime.exists_split_darts`: a crossing that is added to `S` is joined to it by one,
  two or three neighbouring arcs.
* `Diagram.PD.IsRim.insert`: they are neighbours on the rim too, and the other arcs of the crossing
  take their place.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The flow of strength one along the arc that leaves a crossing at a given dart. -/
def arcFlow (D : PD) (x : D.Dart) : D.Dart → ℤ := Pi.single x 1 - Pi.single (D.edge x) 1

/-- The flow along an arc changes its sign when the arc is run through the other way. -/
theorem arcFlow_edge (x d : D.Dart) : D.arcFlow x (D.edge d) = -D.arcFlow x d := by
  have h : ∀ a b : D.Dart, D.edge a = b ↔ a = D.edge b := fun a b =>
    ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
  simp [arcFlow, Pi.single_apply, h, D.edge_edge]

/-- The flow along an arc leaves the crossing at its start and enters the one at its end. -/
theorem sum_arcFlow (x : D.Dart) (c : D.Crossing) :
    ∑ i : ZMod 4, D.arcFlow x (c, i) =
      (if c = x.1 then 1 else 0) - if c = (D.edge x).1 then 1 else 0 := by
  have h : ∀ y : D.Dart, ∑ i : ZMod 4, (Pi.single y 1 : D.Dart → ℤ) (c, i) =
      if c = y.1 then 1 else 0 := by
    intro y
    simp only [Pi.single_apply, Prod.ext_iff]
    split_ifs with hc <;> simp [hc]
  simp only [arcFlow, Pi.sub_apply, Finset.sum_sub_distrib, h]

/-- In a connected set of crossings a flow of strength one leads from any crossing to any other. -/
theorem exists_flow_of_preconnected {A : Set D.Crossing}
    (hA : ((SimpleGraph.fromRel D.Adj).induce A).Preconnected) {a b : D.Crossing} (ha : a ∈ A)
    (hb : b ∈ A) :
    ∃ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) ∧
      (∀ d, z d ≠ 0 → d.1 ∈ A ∧ (D.edge d).1 ∈ A) ∧
      ∀ c, ∑ i : ZMod 4, z (c, i) = (if c = a then 1 else 0) - if c = b then 1 else 0 := by
  suffices h : {b | b ∈ A ∧ ∃ z : D.Dart → ℤ, (∀ d, z (D.edge d) = -z d) ∧
      (∀ d, z d ≠ 0 → d.1 ∈ A ∧ (D.edge d).1 ∈ A) ∧
      ∀ c, ∑ i : ZMod 4, z (c, i) = (if c = a then 1 else 0) - if c = b then 1 else 0} = A from
    (h.ge hb).2
  refine SimpleGraph.preconnected_iff_closed.1 hA _ (fun b hb => hb.1)
    ⟨a, ha, 0, by simp, by simp, by simp⟩ ?_
  rintro x ⟨hx, z, h1, h2, h3⟩ y hy hxy
  obtain ⟨i, rfl⟩ : D.Adj x y := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with h | h
    · exact h
    · exact D.adj_symm h
  refine ⟨hy, z + D.arcFlow (x, i), fun d => ?_, fun d hd => ?_, fun c => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, h1, arcFlow_edge, neg_add]
  · by_cases hz : z d = 0
    · rw [Pi.add_apply, hz, zero_add, arcFlow, Pi.sub_apply, Pi.single_apply, Pi.single_apply] at hd
      by_cases h4 : d = (x, i)
      · rw [h4]
        exact ⟨hx, hy⟩
      · by_cases h5 : d = D.edge (x, i)
        · rw [h5, D.edge_edge]
          exact ⟨hy, hx⟩
        · simp [h4, h5] at hd
    · exact h2 d hz
  · simp only [Pi.add_apply, Finset.sum_add_distrib, h3, sum_arcFlow]
    ring

/-- Let two arcs lead from one connected set of crossings to another one.  Then there is a function
on the regions that changes by one across these two arcs and is the same on both sides of every
other arc that does not stay in one of the two sets. -/
theorem exists_potential_of_preconnected {A B : Set D.Crossing}
    (hA : ((SimpleGraph.fromRel D.Adj).induce A).Preconnected)
    (hB : ((SimpleGraph.fromRel D.Adj).induce B).Preconnected) {x y : D.Dart} (hx : x.1 ∈ A)
    (hx' : (D.edge x).1 ∈ B) (hy : y.1 ∈ A) (hy' : (D.edge y).1 ∈ B) :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.nextCorner d) = g d) ∧
      ∀ d, ¬ (d.1 ∈ A ∧ (D.edge d).1 ∈ A) → ¬ (d.1 ∈ B ∧ (D.edge d).1 ∈ B) →
        g d - g (D.edge d) = ((D.arcFlow y d - D.arcFlow x d : ℤ) : ℚ) := by
  obtain ⟨z, h1, h2, h3⟩ := exists_flow_of_preconnected hA hx hy
  obtain ⟨w, h4, h5, h6⟩ := exists_flow_of_preconnected hB hy' hx'
  have hz : ∀ d, (z + w + D.arcFlow y - D.arcFlow x) (D.edge d) =
      -(z + w + D.arcFlow y - D.arcFlow x) d := fun d => by
    change z (D.edge d) + w (D.edge d) + D.arcFlow y (D.edge d) - D.arcFlow x (D.edge d) =
      -(z d + w d + D.arcFlow y d - D.arcFlow x d)
    rw [h1, h4, arcFlow_edge, arcFlow_edge]
    ring
  have hc : ∀ c, ∑ i : ZMod 4, (z + w + D.arcFlow y - D.arcFlow x) (c, i) = 0 := fun c => by
    change ∑ i : ZMod 4, (z (c, i) + w (c, i) + D.arcFlow y (c, i) - D.arcFlow x (c, i)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h3, h6,
      sum_arcFlow, sum_arcFlow]
    ring
  obtain ⟨g, hg, hg'⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne
    ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) _ hz hc
  refine ⟨g, hg, fun d hdA hdB => ?_⟩
  have h7 : z d = 0 := by_contra fun h => hdA (h2 d h)
  have h8 : w d = 0 := by_contra fun h => hdB (h5 d h)
  rw [← hg' d]
  simp [h7, h8]

/-- A function on the regions has the same sum over the regions on the right and over those on the
left of the arcs that lead out of a set of crossings. -/
theorem sum_filter_boundary (S : Set D.Crossing) [DecidablePred (· ∈ S)] {M : Type*}
    [AddCommGroup M] {f : D.Dart → M} (hf : ∀ d, f (D.nextCorner d) = f d) :
    ∑ d : D.Dart with d.1 ∈ S ∧ (D.edge d).1 ∉ S, f d =
      ∑ d : D.Dart with d.1 ∈ S ∧ (D.edge d).1 ∉ S, f (D.edge d) := by
  have h1 : ∑ d : D.Dart with d.1 ∈ S, f d = ∑ d : D.Dart with d.1 ∈ S, f (D.edge d) := by
    simp only [Finset.sum_filter]
    rw [← Equiv.sum_comp D.nextCorner, ← Equiv.sum_comp D.edgePerm]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (if (D.edge (D.edge d)).1 ∈ S then f (D.nextCorner (D.edge d)) else 0) = _
    rw [D.edge_edge, hf]
  have h2 : ∑ d : D.Dart with d.1 ∈ S ∧ (D.edge d).1 ∈ S, f d =
      ∑ d : D.Dart with d.1 ∈ S ∧ (D.edge d).1 ∈ S, f (D.edge d) := by
    simp only [Finset.sum_filter]
    rw [← Equiv.sum_comp D.edgePerm]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (if (D.edge d).1 ∈ S ∧ (D.edge (D.edge d)).1 ∈ S then f (D.edge d) else 0) = _
    rw [D.edge_edge]
    exact if_congr and_comm rfl rfl
  have h3 : ∀ h : D.Dart → M, ∑ d : D.Dart with d.1 ∈ S, h d =
      ∑ d : D.Dart with d.1 ∈ S ∧ (D.edge d).1 ∈ S, h d +
        ∑ d : D.Dart with d.1 ∈ S ∧ (D.edge d).1 ∉ S, h d := fun h => by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => (D.edge d).1 ∈ S), Finset.filter_filter,
      Finset.filter_filter]
  rw [h3 f, h3 fun d => f (D.edge d), h2] at h1
  exact add_left_cancel h1

/-- The arcs that lead out of a part of a diagram cut out by a disc have different regions on their
right. -/
theorem IsDiscPart.eq_of_sameCycle {S : Set D.Crossing} (hS : D.IsDiscPart S) {x y : D.Dart}
    (hx : x.1 ∈ S) (hx' : (D.edge x).1 ∉ S) (hy : y.1 ∈ S) (hy' : (D.edge y).1 ∉ S)
    (h : D.nextCorner.SameCycle x y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨g, hg, hg'⟩ := exists_potential_of_preconnected hS.inside hS.outside hx hx' hy hy'
  have hedge : ∀ {a b : D.Dart}, a.1 ∈ S → (D.edge b).1 ∉ S → a ≠ D.edge b := fun ha hb e =>
    hb (e ▸ ha)
  have hout : ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∉ S → g d - g (D.edge d) =
      (if d = y then 1 else 0) - if d = x then 1 else 0 := by
    intro d hd hd'
    rw [hg' d (fun h => hd' h.2) fun h => h.1 hd]
    simp [arcFlow, Pi.single_apply, hedge hd hx', hedge hd hy']
  have hgxy : g y = g x := CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := g) hg h.symm
  have h1 := hout x hx hx'
  rw [if_neg hxy, if_pos rfl] at h1
  refine absurd (D.sum_filter_boundary S (f := fun d => if g x < g d then (1 : ℤ) else 0)
    fun d => by rw [hg]) (Finset.sum_lt_sum (fun d hd => ?_) ⟨x, by simp [hx, hx'], ?_⟩).ne
  · obtain ⟨hd, hd'⟩ := (Finset.mem_filter.1 hd).2
    have h2 := hout d hd hd'
    by_cases hdx : d = x
    · rw [hdx, if_neg (lt_irrefl _)]
      split_ifs <;> simp
    by_cases hdy : d = y
    · rw [hdy, if_neg hgxy.not_gt]
      split_ifs <;> simp
    · rw [if_neg hdx, if_neg hdy, sub_zero, sub_eq_zero] at h2
      rw [h2]
  · rw [if_neg (lt_irrefl _), if_pos (by linarith)]
    exact zero_lt_one

/-- The arcs that lead out of a part of a diagram cut out by a disc have different regions on their
left. -/
theorem IsDiscPart.eq_of_sameCycle_edge {S : Set D.Crossing} (hS : D.IsDiscPart S) {x y : D.Dart}
    (hx : x.1 ∈ S) (hx' : (D.edge x).1 ∉ S) (hy : y.1 ∈ S) (hy' : (D.edge y).1 ∉ S)
    (h : D.nextCorner.SameCycle (D.edge x) (D.edge y)) : x = y := by
  have h1 := (hS.compl ⟨_, hx'⟩).eq_of_sameCycle hx' (by rw [D.edge_edge]; exact not_not.2 hx)
    hy' (by rw [D.edge_edge]; exact not_not.2 hy) h
  rw [← D.edge_edge x, h1, D.edge_edge]

/-- The dart after a given one at the same crossing lies on the region on the left of its arc. -/
theorem sameCycle_edge_rot (d : D.Dart) : D.nextCorner.SameCycle (D.edge d) (D.rot d) :=
  nextCorner_edge D d ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- Let a crossing be added to a part of a diagram cut out by a disc, so that a disc cuts out the
new part too.  Then not exactly two opposite arcs of the crossing lead to the part. -/
theorem IsDiscPart.not_opposite {S : Set D.Crossing} (hS : D.IsDiscPart S) {c : D.Crossing}
    (hc : c ∉ S) (hS' : D.IsDiscPart (insert c S)) {i : ZMod 4} (h0 : (D.edge (c, i)).1 ∈ S)
    (h1 : (D.edge (c, i + 1)).1 ∉ insert c S) (h2 : (D.edge (c, i + 2)).1 ∈ S)
    (h3 : (D.edge (c, i + 3)).1 ∉ insert c S) : False := by
  have hc1 : ((SimpleGraph.fromRel D.Adj).induce {c}).Preconnected :=
    SimpleGraph.preconnected_iff_closed.2 fun K hK hne _ => hne.subset_singleton_iff.1 hK
  obtain ⟨g, hg, hg'⟩ := exists_potential_of_preconnected hS.inside hc1 (x := D.edge (c, i))
    (y := D.edge (c, i + 2)) h0 (by rw [D.edge_edge]; rfl) h2 (by rw [D.edge_edge]; rfl)
  have hrot : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by rw [← nextCorner_edge, hg]
  have hout : ∀ d : D.Dart, d.1 ∉ insert c S → g (D.edge d) = g d := by
    intro d hd
    have e : ∀ j, d ≠ (c, j) := fun j e => hd (by rw [e]; exact Or.inl rfl)
    have e' : ∀ j, (D.edge (c, j)).1 ∈ S → d ≠ D.edge (c, j) := fun j hj h =>
      hd (by rw [h]; exact Or.inr hj)
    have h4 := hg' d (fun h => hd (Or.inr h.1)) fun h => hd (Or.inl h.1)
    simp only [arcFlow, D.edge_edge, Pi.sub_apply, Pi.single_apply, if_neg (e _), if_neg (e' _ h0),
      if_neg (e' _ h2)] at h4
    exact (sub_eq_zero.1 (by simpa using h4)).symm
  -- so the function takes one value only at the crossings outside
  have hsame : ∀ t ∉ insert c S, ∀ j k, g (t, j) = g (t, k) := by
    intro t ht j k
    have h4 : ∀ j, g (t, j + 1) = g (t, j) := fun j => (hrot (t, j)).trans (hout (t, j) ht)
    have h5 : ∀ (n : ℕ), g (t, j + n) = g (t, j) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc, h4, ih]
    have h6 := h5 (k - j).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h6
    exact h6.symm
  have hconst : ∀ t ∉ insert c S, ∀ j, g (t, j) = g (D.edge (c, i + 1)) := by
    have h4 := SimpleGraph.preconnected_iff_closed.1 hS'.outside
      {t | t ∈ (insert c S)ᶜ ∧ ∀ j, g (t, j) = g (D.edge (c, i + 1))} (fun t ht => ht.1)
      ⟨(D.edge (c, i + 1)).1, h1, fun j => hsame _ h1 j _⟩ ?_
    · exact fun t ht => (h4.ge ht).2
    · rintro x ⟨hx, hx'⟩ y hy hxy
      obtain ⟨j, rfl⟩ : D.Adj x y := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with h | h
        · exact h
        · exact D.adj_symm h
      exact ⟨hy, fun k => (hsame _ hy k _).trans ((hout (x, j) hx).trans (hx' j))⟩
  have key : ∀ j : ZMod 4, D.rot (c, j) = (c, j + 1) := fun j => rfl
  have h4 : g (c, i + 2) = g (D.edge (c, i + 1)) := by
    rw [← hrot, key, add_assoc, one_add_one_eq_two]
  have h5 : g (c, i + 3) = g (D.edge (c, i + 2)) := by
    rw [← hrot, key, add_assoc]
    rfl
  have h6 : g (D.edge (c, i + 3)) = g (D.edge (c, i + 1)) := hconst _ h3 _
  have h7 := hout _ h3
  rw [D.edge_edge, h5, h6, ← h4] at h7
  have h8 := hg' (c, i + 2) (fun h => hc h.1) fun h => hc (h.2 ▸ h2)
  have e1 : ∀ j, (D.edge (c, j)).1 ∈ S → (c, i + 2) ≠ D.edge (c, j) := fun j hj h => by
    rw [← h] at hj
    exact hc hj
  have e2 : ((c, i + 2) : D.Dart) ≠ (c, i) := fun h =>
    (by decide : ∀ i : ZMod 4, i + 2 ≠ i) i (congrArg Prod.snd h)
  rw [h7, sub_self] at h8
  simp [arcFlow, D.edge_edge, e1 _ h0, e1 _ h2, e2] at h8

/-- The list `l` is a rim of the set `S` of crossings: it lists the darts at which arcs lead out of
`S`, each of them once, counterclockwise.  So the region on the left of each of these arcs is the
region on the right of the next one, and the last one is followed by the first. -/
structure IsRim (D : PD) (S : Set D.Crossing) (l : List D.Dart) : Prop where
  /-- Every dart is listed once. -/
  nodup : l.Nodup
  /-- The darts listed are those at which arcs lead out of the set. -/
  mem_iff : ∀ d, d ∈ l ↔ d.1 ∈ S ∧ (D.edge d).1 ∉ S
  /-- Neighbours on the rim have a region between them. -/
  chain : (l : Cycle D.Dart).Chain fun a b => D.nextCorner.SameCycle (D.edge a) b

/-- A rim may be read from any of its darts. -/
theorem IsRim.of_isRotated {S : Set D.Crossing} {l l' : List D.Dart} (h : D.IsRim S l)
    (hl : l ~r l') : D.IsRim S l' where
  nodup := hl.nodup_iff.1 h.nodup
  mem_iff d := by rw [← hl.mem_iff, h.mem_iff]
  chain := by rw [← Cycle.coe_eq_coe.2 hl]; exact h.chain

/-- A rim may be read from a given dart. -/
theorem IsRim.exists_cons {S : Set D.Crossing} {l : List D.Dart} (h : D.IsRim S l) {x : D.Dart}
    (hx : x.1 ∈ S) (hx' : (D.edge x).1 ∉ S) : ∃ t, l ~r x :: t := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ((h.mem_iff x).2 ⟨hx, hx'⟩)
  exact ⟨b ++ a, List.isRotated_append⟩

/-- The next dart on a rim is the one with the region on the left of the given one on its right. -/
theorem IsRim.exists_cons_cons {S : Set D.Crossing} (hS : D.IsDiscPart S) {t : List D.Dart}
    {x y : D.Dart} (h : D.IsRim S (x :: t)) (hxy : x ≠ y) (hy : y.1 ∈ S) (hy' : (D.edge y).1 ∉ S)
    (hs : D.nextCorner.SameCycle (D.edge x) y) : ∃ t', t = y :: t' := by
  have key : ∀ z ∈ x :: t, D.nextCorner.SameCycle (D.edge x) z → z = y := fun z hz hz' =>
    hS.eq_of_sameCycle ((h.mem_iff z).1 hz).1 ((h.mem_iff z).1 hz).2 hy hy' (hz'.symm.trans hs)
  have h1 := h.chain
  cases t with
  | nil => exact absurd (key x (by simp) ((Cycle.chain_singleton _ _).1 h1)) hxy
  | cons z t =>
    rw [Cycle.chain_coe_cons, List.cons_append, List.isChain_cons_cons] at h1
    exact ⟨t, by rw [key z (by simp) h1.1]⟩

/-- In a prime code with more than one crossing no arc leads from a crossing back to it. -/
theorem IsPrime.edge_fst_ne (hP : D.IsPrime) {c : D.Crossing} {i : ZMod 4}
    (h : (D.edge (c, i)).1 ≠ c) (j : ZMod 4) : (D.edge (c, j)).1 ≠ c := by
  intro hj
  have hk : D.edge (c, j) = (c, (D.edge (c, j)).2) := Prod.ext hj rfl
  have hjk : j ≠ (D.edge (c, j)).2 := fun e => D.edge_ne (c, j) (by rw [← e] at hk; exact hk)
  have hij : i ≠ j := fun e => h (e ▸ hj)
  have hik : i ≠ (D.edge (c, j)).2 := fun e => h (by rw [e, ← hk, D.edge_edge])
  have hm := (by decide : ∀ i j k n : ZMod 4, j ≠ k → i ≠ j → i ≠ k →
    n = j ∨ n = k ∨ n = i ∨ n = 2 - i - j - k) i j (D.edge (c, j)).2
  refine hP.not_forall_eq_or_eq (K := {c}) (x := (c, i)) rfl h
    (c, 2 - i - j - (D.edge (c, j)).2) ?_
  rintro ⟨a, n⟩ (ha : a = c) hn
  rw [ha] at hn ⊢
  rcases hm n hjk hij hik with e | e | e | e
  · rw [e] at hn
    exact absurd hj hn
  · rw [e, ← hk, D.edge_edge] at hn
    exact absurd rfl hn
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e])

/-- A crossing of a prime code that can be added to a part cut out by a disc is joined to it by one,
two or three neighbouring arcs, and the other arcs lead further out. -/
theorem IsPrime.exists_split_darts (hP : D.IsPrime) {S : Set D.Crossing} (hS : D.IsDiscPart S)
    {c : D.Crossing} (hc : c ∉ S) (hi : ∃ i, (D.edge (c, i)).1 ∈ S)
    (hS' : D.IsDiscPart (insert c S)) (hne : (insert c S)ᶜ.Nonempty) :
    ∃ (i : ZMod 4) (us vs : List D.Dart), us ≠ [] ∧ vs ≠ [] ∧
      us ++ vs = [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)] ∧ (∀ d ∈ us, (D.edge d).1 ∈ S) ∧
      ∀ d ∈ vs, (D.edge d).1 ∉ insert c S := by
  classical
  obtain ⟨i₀, hi₀⟩ := hi
  have hloop := hP.edge_fst_ne (c := c) (i := i₀) fun e => hc (e ▸ hi₀)
  have hout : ∃ j, (D.edge (c, j)).1 ∉ S := by
    by_contra! hcon
    have h1 := SimpleGraph.preconnected_iff_closed.1 hS.outside {c} (Set.singleton_subset_iff.2 hc)
      (Set.singleton_nonempty c) ?_
    · obtain ⟨x, hx⟩ := hne
      exact hx (Or.inl (h1.ge fun h => hx (Or.inr h)))
    · rintro x rfl y hy hxy
      obtain ⟨j, rfl⟩ : D.Adj x y := by
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with h | h
        · exact h
        · exact D.adj_symm h
      exact absurd (hcon j) hy
  have hopp : ∀ j, ¬ ((D.edge (c, j)).1 ∈ S ∧ (D.edge (c, j + 1)).1 ∉ S ∧
      (D.edge (c, j + 2)).1 ∈ S ∧ (D.edge (c, j + 3)).1 ∉ S) := fun j h =>
    hS.not_opposite hc hS' h.1 (fun h1 => h1.elim (hloop _) h.2.1) h.2.2.1
      fun h1 => h1.elim (hloop _) h.2.2.2
  obtain ⟨i, hi⟩ : ∃ i, (D.edge (c, i)).1 ∈ S ∧ (D.edge (c, i + 3)).1 ∉ S ∧
      ((D.edge (c, i + 2)).1 ∈ S → (D.edge (c, i + 1)).1 ∈ S) := by
    have key : ∀ f : ZMod 4 → Bool, (∃ j, f j = true) → (∃ j, f j = false) →
        (∀ j, ¬ (f j = true ∧ f (j + 1) = false ∧ f (j + 2) = true ∧ f (j + 3) = false)) →
        ∃ i, f i = true ∧ f (i + 3) = false ∧ (f (i + 2) = true → f (i + 1) = true) := by
      decide
    simpa using key (fun j => decide ((D.edge (c, j)).1 ∈ S)) ⟨i₀, by simpa using hi₀⟩
      (by simpa using hout) (by simpa using hopp)
  obtain ⟨h0, h3, h21⟩ := hi
  by_cases h1 : (D.edge (c, i + 1)).1 ∈ S
  · by_cases h2 : (D.edge (c, i + 2)).1 ∈ S
    · exact ⟨i, [(c, i), (c, i + 1), (c, i + 2)], [(c, i + 3)], by simp, by simp, rfl,
        by simp [h0, h1, h2], by simp [h3, hloop]⟩
    · exact ⟨i, [(c, i), (c, i + 1)], [(c, i + 2), (c, i + 3)], by simp, by simp, rfl,
        by simp [h0, h1], by simp [h2, h3, hloop]⟩
  · exact ⟨i, [(c, i)], [(c, i + 1), (c, i + 2), (c, i + 3)], by simp, by simp, rfl,
      by simp [h0], by simp [h1, mt h21 h1, h3, hloop]⟩

/-- In a chain the first and the last term may be replaced by terms with the same neighbours. -/
theorem _root_.List.IsChain.replace_ends {α : Type*} {R : α → α → Prop} {a a' b b' : α}
    {l : List α} (h : (a :: (l ++ [b])).IsChain R) (ha : ∀ x, R a x → R a' x)
    (hb : ∀ x, R x b → R x b') : (a' :: (l ++ [b'])).IsChain R := by
  induction l generalizing a a' with
  | nil => simpa using hb _ (ha _ (by simpa using h))
  | cons x l ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨ha _ h.1, ih h.2 fun _ h => h⟩

/-- A dart on a rim is followed by the one with the region on the left of the given one on its
right. -/
theorem IsRim.exists_append_cons {S : Set D.Crossing} (hS : D.IsDiscPart S) {w t : List D.Dart}
    {x y : D.Dart} (h : D.IsRim S (w ++ x :: t)) (hw : y ∉ w) (hxy : x ≠ y) (hy : y.1 ∈ S)
    (hy' : (D.edge y).1 ∉ S) (hs : D.nextCorner.SameCycle (D.edge x) y) : ∃ t', t = y :: t' := by
  have h1 : D.IsRim S (x :: (t ++ w)) := h.of_isRotated List.isRotated_append
  obtain ⟨t', ht'⟩ := h1.exists_cons_cons hS hxy hy hy' hs
  cases t with
  | nil => exact absurd (by rw [← List.nil_append w, ht']; simp) hw
  | cons z t => exact ⟨t, by rw [(List.cons.inj ht').1]⟩

/-- The rim of the rest of a diagram: the other ends of the arcs on the rim of the part, in the
opposite order. -/
theorem IsRim.compl {S : Set D.Crossing} {l : List D.Dart} (h : D.IsRim S l) :
    D.IsRim Sᶜ (l.map D.edge).reverse where
  nodup := List.nodup_reverse.2 (h.nodup.map D.edgePerm.injective)
  mem_iff d := by
    rw [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [D.edge_edge]
      exact ⟨((h.mem_iff d).1 hd).2, not_not.2 ((h.mem_iff d).1 hd).1⟩
    · exact fun hd => ⟨D.edge d, (h.mem_iff _).2 ⟨not_not.1 hd.2, by rw [D.edge_edge]; exact hd.1⟩,
        D.edge_edge d⟩
  chain := by
    cases l with
    | nil => exact Cycle.Chain.nil _
    | cons x t =>
      have h1 := h.chain
      rw [Cycle.chain_coe_cons] at h1
      have h2 : ((x :: t).map D.edge).reverse ~r D.edge x :: (t.map D.edge).reverse := by
        rw [List.map_cons, List.reverse_cons]
        exact List.isRotated_append
      rw [Cycle.coe_eq_coe.2 h2, Cycle.chain_coe_cons]
      have h3 : D.edge x :: ((t.map D.edge).reverse ++ [D.edge x]) =
          ((x :: (t ++ [x])).map D.edge).reverse := by simp
      rw [h3, List.isChain_reverse, List.isChain_map]
      refine h1.imp fun a b hab => ?_
      rw [D.edge_edge]
      exact hab.symm

/-- A part of a diagram cut out by a disc has one rim only, which may be read from any of its
darts. -/
theorem IsRim.isRotated {S : Set D.Crossing} {l l' : List D.Dart} (hS : D.IsDiscPart S)
    (h : D.IsRim S l) (h' : D.IsRim S l') : l ~r l' := by
  have key : ∀ (t t' w : List D.Dart) (x : D.Dart), D.IsRim S (w ++ x :: t) →
      D.IsRim S (w ++ x :: t') → t = t' := by
    have step : ∀ (t t' w : List D.Dart) (x y : D.Dart), D.IsRim S (w ++ x :: t) →
        D.IsRim S (w ++ x :: y :: t') → ∃ s, t = y :: s := by
      intro t t' w x y h h'
      have hn := h'.nodup
      have hy := (h'.mem_iff y).1 (by simp)
      have h1 := (h'.of_isRotated (l' := x :: y :: (t' ++ w)) List.isRotated_append).chain
      rw [Cycle.chain_coe_cons, List.cons_append, List.isChain_cons_cons] at h1
      rw [List.nodup_append, List.nodup_cons] at hn
      exact h.exists_append_cons hS (fun hw => hn.2.2 y hw y (by simp) rfl)
        (fun e => hn.2.1.1 (by simp [e])) hy.1 hy.2 h1.1
    intro t
    induction t with
    | nil =>
      intro t' w x h h'
      cases t' with
      | nil => rfl
      | cons y t' =>
        obtain ⟨s, hs⟩ := step _ _ _ _ _ h h'
        exact absurd hs (by simp)
    | cons y t ih =>
      intro t' w x h h'
      obtain ⟨s, rfl⟩ := step _ _ _ _ _ h' h
      rw [ih s (w ++ [x]) y (by simpa using h) (by simpa using h')]
  cases l with
  | nil =>
    have : l' = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd =>
      List.not_mem_nil ((h.mem_iff d).2 ((h'.mem_iff d).1 hd))
    rw [this]
  | cons x t =>
    have hx := (h.mem_iff x).1 (by simp)
    obtain ⟨t', ht'⟩ := h'.exists_cons hx.1 hx.2
    rw [key t t' [] x h (h'.of_isRotated ht')]
    exact ht'.symm

/-- The rim of a part passes one after the other, clockwise, through the other ends of neighbouring
arcs that lead to the part from one crossing. -/
theorem IsRim.exists_isRotated_append {S : Set D.Crossing} (hS : D.IsDiscPart S) {l : List D.Dart}
    (h : D.IsRim S l) {us : List D.Dart} (hus : us ≠ []) (hn : us.Nodup)
    (hr : us.IsChain fun a b => b = D.rot a) (hu : ∀ d ∈ us, d.1 ∉ S ∧ (D.edge d).1 ∈ S) :
    ∃ t, l ~r (us.map D.edge).reverse ++ t := by
  have hu' : ∀ d ∈ us, (D.edge d).1 ∈ S ∧ (D.edge (D.edge d)).1 ∉ S := fun d hd =>
    ⟨(hu d hd).2, by rw [D.edge_edge]; exact (hu d hd).1⟩
  have hinj : Function.Injective D.edge := D.edgePerm.injective
  induction us with
  | nil => exact absurd rfl hus
  | cons u us ih =>
    cases us with
    | nil => simpa using h.exists_cons (hu' u (by simp)).1 (hu' u (by simp)).2
    | cons u' us =>
      rw [List.isChain_cons_cons] at hr
      obtain ⟨t, ht⟩ := ih (by simp) hn.of_cons hr.2 (fun d hd => hu d (List.mem_cons_of_mem u hd))
        fun d hd => hu' d (List.mem_cons_of_mem u hd)
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at ht
      have hne := List.nodup_cons.1 (hn.map hinj)
      rw [List.map_cons, List.mem_cons, not_or] at hne
      obtain ⟨t', rfl⟩ := (h.of_isRotated ht).exists_append_cons hS (y := D.edge u)
        (fun hmem => hne.1.2 (List.mem_reverse.1 hmem)) (Ne.symm hne.1.1) (hu' u (by simp)).1
        (hu' u (by simp)).2 (by rw [D.edge_edge, hr.1]; exact (sameCycle_edge_rot u).symm)
      exact ⟨t', by simpa using ht⟩

/-- **A crossing is added on the rim.**  Let the arcs at the darts `us` of the crossing `c` lead to
the part `S` and those at the other darts `vs` further out.  The rim of `S` passes through the other
ends of the arcs `us` one after the other, in the opposite order, and the rim of the new part has
the darts `vs` in their place. -/
theorem IsRim.insert {S : Set D.Crossing} (hS : D.IsDiscPart S) {l : List D.Dart} (h : D.IsRim S l)
    {c : D.Crossing} (hc : c ∉ S) {i : ZMod 4} {us vs : List D.Dart} (hus : us ≠ []) (hvs : vs ≠ [])
    (huv : us ++ vs = [(c, i), (c, i + 1), (c, i + 2), (c, i + 3)])
    (hu : ∀ d ∈ us, (D.edge d).1 ∈ S) (hv : ∀ d ∈ vs, (D.edge d).1 ∉ insert c S) :
    ∃ t, l ~r (us.map D.edge).reverse ++ t ∧ D.IsRim (insert c S) (vs ++ t) := by
  have hfour : (us ++ vs).Nodup := by
    rw [huv]
    have h4 := (by decide : ∀ i : ZMod 4, [i, i + 1, i + 2, i + 3].Nodup) i
    exact h4.map (f := fun j => (c, j)) fun a b hab => congrArg Prod.snd hab
  have hrot : (us ++ vs).IsChain fun a b => b = D.rot a := by
    rw [huv]
    simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true, true_and, rot, add_assoc]
    exact ⟨rfl, rfl⟩
  have hall : ∀ d, d ∈ us ++ vs ↔ d.1 = c := by
    rintro ⟨a, j⟩
    have h4 := (by decide : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) i j
    rw [huv]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, ← and_or_left]
    exact and_iff_left h4
  have hus1 : ∀ d ∈ us, d.1 = c := fun d hd => (hall d).1 (List.mem_append_left _ hd)
  have hvs1 : ∀ d ∈ vs, d.1 = c := fun d hd => (hall d).1 (List.mem_append_right _ hd)
  obtain ⟨t, ht⟩ := h.exists_isRotated_append hS hus hfour.of_append_left hrot.left_of_append
    fun d hd => ⟨hus1 d hd ▸ hc, hu d hd⟩
  have h' := h.of_isRotated ht
  have ht' : ∀ d ∈ t, d.1 ∈ S ∧ (D.edge d).1 ∉ S := fun d hd =>
    (h'.mem_iff d).1 (List.mem_append_right _ hd)
  refine ⟨t, ht, ?_, fun d => ?_, ?_⟩
  · refine hfour.of_append_right.append h'.nodup.of_append_right fun d hd hdt => hc ?_
    rw [← hvs1 d hd]
    exact (ht' d hdt).1
  · rw [List.mem_append]
    constructor
    · rintro (hd | hd)
      · exact ⟨Or.inl (hvs1 d hd), hv d hd⟩
      · refine ⟨Or.inr (ht' d hd).1, fun h => h.elim (fun h1 => ?_) (ht' d hd).2⟩
        rcases List.mem_append.1 ((hall _).2 h1) with h2 | h2
        · refine (List.nodup_append.1 h'.nodup).2.2 d ?_ d hd rfl
          exact List.mem_reverse.2 (List.mem_map.2 ⟨_, h2, D.edge_edge d⟩)
        · exact hv _ h2 (by rw [D.edge_edge]; exact Or.inr (ht' d hd).1)
    · rintro ⟨hd, hd'⟩
      rcases hd with hd | hd
      · exact Or.inl ((List.mem_append.1 ((hall d).2 hd)).resolve_left
          fun h => hd' (Or.inr (hu d h)))
      · have h1 := List.mem_append.1 ((h'.mem_iff d).2 ⟨hd, fun h => hd' (Or.inr h)⟩)
        refine Or.inr (h1.resolve_left fun h => hd' (Or.inl ?_))
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
        rw [D.edge_edge]
        exact hus1 e he
  · obtain ⟨u, us', hu1⟩ := List.exists_cons_of_ne_nil hus
    obtain ⟨v, vs', hv1⟩ := List.exists_cons_of_ne_nil hvs
    obtain ⟨us'', u', hu2⟩ : ∃ a b, us = a ++ [b] :=
      ⟨_, _, (List.dropLast_append_getLast hus).symm⟩
    obtain ⟨vs'', v', hv2⟩ : ∃ a b, vs = a ++ [b] :=
      ⟨_, _, (List.dropLast_append_getLast hvs).symm⟩
    have e1 : u = D.rot v' := by
      have h1 := congrArg List.head? huv
      have h2 := congrArg List.getLast? huv
      rw [hu1, List.cons_append, List.head?_cons] at h1
      rw [hv2, ← List.append_assoc, List.getLast?_append] at h2
      rw [List.getLast?_singleton, Option.some_or] at h2
      rw [Option.some.inj h1, Option.some.inj h2]
      exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i = i + 3 + 1) i)
    have e2 : v = D.rot u' := by
      rw [hu2, hv1, List.append_assoc, List.singleton_append] at hrot
      exact (List.isChain_append_cons_cons.1 hrot).2.1
    -- the old rim from the first of the arcs to the last one
    have h1 := h'.chain
    have h2 : (us.map D.edge).reverse ++ t ~r D.edge u :: (t ++ (us'.map D.edge).reverse) := by
      rw [hu1, List.map_cons, List.reverse_cons, List.append_assoc]
      exact List.isRotated_append
    rw [Cycle.coe_eq_coe.2 h2, Cycle.chain_coe_cons, List.append_assoc, ← List.reverse_cons,
      ← List.map_cons, ← hu1, hu2, List.map_append, List.reverse_append] at h1
    have h3 := (List.isChain_cons_split.1 h1).1
    -- the new rim
    have h4 : vs ++ t ~r v' :: (t ++ vs'') := by
      rw [hv2, List.append_assoc]
      exact List.isRotated_append
    rw [Cycle.coe_eq_coe.2 h4, Cycle.chain_coe_cons, List.append_assoc, ← hv2, hv1]
    refine List.isChain_cons_split.2 ⟨h3.replace_ends (fun x hx => ?_) fun x hx => ?_, ?_⟩
    · rw [D.edge_edge, e1] at hx
      exact (sameCycle_edge_rot v').trans hx
    · rw [e2]
      exact hx.trans (sameCycle_edge_rot u')
    · rw [← hv1]
      refine hrot.right_of_append.imp fun a b (hab : b = D.rot a) => ?_
      rw [hab]
      exact sameCycle_edge_rot a

/-- The rim of a crossing of a prime code with more than one crossing: its four darts. -/
theorem IsPrime.isRim_singleton (hP : D.IsPrime) (c : D.Crossing)
    (hne : ({c} : Set D.Crossing)ᶜ.Nonempty) : D.IsRim {c} [(c, 0), (c, 1), (c, 2), (c, 3)] := by
  obtain ⟨i, hi⟩ : ∃ i, (D.edge (c, i)).1 ≠ c := by
    by_contra! hcon
    obtain ⟨x, hx⟩ := hne
    refine hx (mem_of_closed_of_numPieces_le_one hP.1 (S := {c}) ?_ rfl x)
    rintro y rfl i
    exact hcon i
  have hloop := hP.edge_fst_ne hi
  refine ⟨?_, ?_, ?_⟩
  · exact (by decide : [(0 : ZMod 4), 1, 2, 3].Nodup).map (f := fun j => (c, j))
      fun a b hab => congrArg Prod.snd hab
  · rintro ⟨a, j⟩
    have h4 := (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, ← and_or_left]
    constructor
    · rintro ⟨rfl, -⟩
      exact ⟨rfl, hloop j⟩
    · exact fun h => ⟨h.1, h4⟩
  · rw [Cycle.chain_coe_cons]
    have key := fun j => sameCycle_edge_rot (D := D) (c, j)
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.IsChain.singleton,
      and_true]
    exact ⟨key 0, key 1, key 2, key 3⟩

/-- Every part of a prime code cut out by a disc has a rim, unless it is the whole diagram. -/
theorem IsPrime.exists_isRim (hP : D.IsPrime) {S : Set D.Crossing} (hS : D.IsDiscPart S)
    (hne : Sᶜ.Nonempty) : ∃ l, D.IsRim S l := by
  refine hP.isDiscPart_induction (p := fun S => Sᶜ.Nonempty → ∃ l, D.IsRim S l)
    (fun c hc => ⟨_, hP.isRim_singleton c hc⟩) (fun S c hS hc hi hS' ih hne => ?_) hS hne
  obtain ⟨l, hl⟩ := ih ⟨c, hc⟩
  obtain ⟨i, us, vs, hus, hvs, huv, hu, hv⟩ := hP.exists_split_darts hS hc hi hS' hne
  obtain ⟨t, -, ht⟩ := hl.insert hS hc hus hvs huv hu hv
  exact ⟨_, ht⟩

end PD

end Diagram
