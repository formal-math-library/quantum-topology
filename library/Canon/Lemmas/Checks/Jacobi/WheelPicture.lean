import Canon.Jacobi.WheelDiagram
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.TangleSpace
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# The graph of a wheel

A wheel is drawn as a circle with legs attached. Here the graph is recovered from what the drawing
shows: a connected uni-trivalent graph with at least one trivalent vertex in which every trivalent
vertex carries exactly one leg is a wheel. With the orientation of the plane at its vertices its
class in the space of open diagrams is the wheel `w_n`; with any other cyclic orders the class is
`w_n` or `-w_n`.

## Main results

* `Checks.Wheel.of_eq_wheel`: a diagram whose rim runs once through all trivalent vertices, each
  with the cyclic order spoke, next vertex, previous vertex, has the class `w_n`.
* `Checks.Wheel.exists_of_eq_smul_wheel`: a connected diagram with exactly one leg at every
  trivalent vertex has the class `w_n` or `-w_n`.
-/

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.TangleSpace

namespace Checks.Wheel

variable (k : Type*) [CommRing k]

/-- The three slots, counted from any of them. -/
theorem slot_cases : ∀ i b : Fin 3, i = b ∨ i = b + 1 ∨ i = b + 2 := by decide

/-- A diagram with a leg at every trivalent vertex, whose other edges run from each vertex to the
next one along a permutation `ρ` that runs through all vertices, every vertex having the cyclic
order leg, edge to the next vertex, edge from the previous vertex, is the wheel. -/
theorem of_eq_wheel (D : TangleDiagram Unit) [Nonempty D.V] (a : D.V → Fin 3)
    (ρ : Equiv.Perm D.V) (hρ : ∀ v w, ρ.SameCycle v w) (hlegs : D.graph.LegsOnVertices)
    (hspoke : ∀ v, ∃ l, D.graph.pair (Sum.inl (v, a v)) = Sum.inr l)
    (hrim : ∀ v, D.graph.pair (Sum.inl (v, a v + 1)) = Sum.inl (ρ v, a (ρ v) + 2)) :
    TangleSpace.of k _ D = wheel k (Fintype.card D.V) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty D.V›
  have hcyc : ρ.IsCycleOn (Finset.univ : Finset D.V) := by
    refine ⟨?_, fun v _ w _ => hρ v w⟩
    rw [Finset.coe_univ]
    exact Set.bijOn_univ.2 ρ.bijective
  -- the vertices in the order of the rim
  have hpos : 0 < Fintype.card D.V := Fintype.card_pos_iff.2 ⟨v₀⟩
  let e : Fin (Fintype.card D.V) → D.V := fun i => (ρ ^ (i : ℕ)) v₀
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).2 ⟨fun i j hij => ?_, Fintype.card_fin _⟩
    have h := (hcyc.pow_apply_eq_pow_apply (Finset.mem_univ v₀)).1 hij
    rw [Finset.card_univ] at h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h i.2 j.2)
  have hnext : ∀ i, e (finRotate _ i) = ρ (e i) := by
    intro i
    have h1 : ρ (e i) = (ρ ^ ((i : ℕ) + 1)) v₀ := by rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1]
    refine (hcyc.pow_apply_eq_pow_apply (Finset.mem_univ v₀)).2 ?_
    rw [Finset.card_univ]
    have := i.neZero
    rw [finRotate_apply, Fin.val_add]
    exact (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
  -- the legs in the order of the rim
  choose leg hleg using hspoke
  have hleg' : Function.Bijective leg := by
    refine ⟨fun v w h => ?_, fun l => ?_⟩
    · have h1 := hleg v
      rw [h, ← hleg w] at h1
      have h2 := D.graph.pair_injective h1
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h2
      exact h2.1
    · obtain ⟨⟨v, i⟩, hp⟩ := hlegs l
      refine ⟨v, ?_⟩
      have hp' : D.graph.pair (Sum.inl (v, i)) = Sum.inr l := by rw [← hp, D.graph.pair_pair]
      have hi : i = a v ∨ i = a v + 1 ∨ i = a v + 2 := slot_cases _ _
      rcases hi with rfl | rfl | rfl
      · rw [hleg] at hp'
        exact Sum.inr_injective hp'
      · rw [hrim] at hp'
        exact absurd hp' Sum.inl_ne_inr
      · have h := hrim (ρ.symm v)
        rw [Equiv.apply_symm_apply] at h
        rw [← h, D.graph.pair_pair] at hp'
        exact absurd hp' Sum.inl_ne_inr
  -- the rim and the spokes go to the rim and the spokes
  have key : ∀ x : HalfEdge (Fin (Fintype.card D.V)) (Fin (Fintype.card D.V)),
      D.graph.pair (turnMap (Equiv.ofBijective e he)
        ((Equiv.ofBijective e he).trans (Equiv.ofBijective leg hleg')) (fun i => a (e i)) x) =
      turnMap (Equiv.ofBijective e he)
        ((Equiv.ofBijective e he).trans (Equiv.ofBijective leg hleg')) (fun i => a (e i))
        (wheelFun _ x) := by
    rintro (⟨i, j⟩ | i)
    · fin_cases j
      · change D.graph.pair (Sum.inl (e i, 0 + a (e i))) = Sum.inr (leg (e i))
        rw [zero_add, hleg]
      · change D.graph.pair (Sum.inl (e i, 1 + a (e i))) =
          Sum.inl (e (finRotate _ i), 2 + a (e (finRotate _ i)))
        rw [add_comm 1, hrim, hnext, add_comm 2]
      · change D.graph.pair (Sum.inl (e i, 2 + a (e i))) =
          Sum.inl (e ((finRotate _).symm i), 1 + a (e ((finRotate _).symm i)))
        have h := hnext ((finRotate _).symm i)
        rw [Equiv.apply_symm_apply] at h
        have h' := hrim (e ((finRotate _).symm i))
        rw [← h] at h'
        rw [add_comm 2, ← h', D.graph.pair_pair, add_comm 1]
    · change D.graph.pair (Sum.inr (leg (e i))) = Sum.inl (e i, 0 + a (e i))
      rw [← hleg, D.graph.pair_pair, zero_add]
  refine of_eq_of_turnMap (D := wheelDiagram (Fintype.card D.V)) _ _ _ key fun s => ?_
  refine (List.perm_ext_iff_of_nodup (D.legs_nodup s)
    ((List.nodup_finRange _).map (Equiv.injective _))).2 fun l => ⟨fun _ => ?_, fun _ => ?_⟩
  · exact List.mem_map.2 ⟨_, List.mem_finRange _, Equiv.apply_symm_apply _ l⟩
  · obtain ⟨t, ht⟩ := D.legs_cover l
    exact ht

/-! ### A direction of the rim -/

/-- A graph with two half-edges at every vertex is a circle: when it is connected, its edges can
be directed so that they run from each vertex to the next one along a permutation that runs
through all vertices. -/
theorem exists_direction {V : Type*} (q : Equiv.Perm (V × Bool)) (hq : ∀ x, q (q x) = x)
    (hne : ∀ x, q x ≠ x) (v₀ : V)
    (hconn : ∀ w, Relation.ReflTransGen (fun v w => ∃ b, (q (v, b)).1 = w) v₀ w) :
    ∃ (b : V → Bool) (ρ : Equiv.Perm V), (∀ v w, ρ.SameCycle v w) ∧
      ∀ v, q (v, b v) = (ρ v, !b (ρ v)) := by
  classical
  -- `F` exchanges the two half-edges at a vertex, `τ` walks along the rim
  let F : Equiv.Perm (V × Bool) := (Equiv.refl V).prodCongr Equiv.boolNot
  have hF : ∀ x, F x = (x.1, !x.2) := fun x => rfl
  have hFF : ∀ x, F (F x) = x := fun x => by simp [hF]
  have hFne : ∀ x, F x ≠ x := fun x h => by
    have := congrArg Prod.snd h
    simp [hF] at this
  let τ : Equiv.Perm (V × Bool) := F * q
  have hτ : ∀ x, τ x = F (q x) := fun x => rfl
  have hinv : ∀ x, τ.symm x = q (F x) := fun x => by
    rw [Equiv.symm_apply_eq, hτ, hq, hFF]
  have hconj : F * τ * F⁻¹ = τ⁻¹ := by
    ext1 x
    change F (τ (F.symm x)) = τ.symm x
    rw [hτ, hFF, hinv]
    exact congrArg q ((Equiv.symm_apply_eq F).2 (hFF x).symm)
  have hpow : ∀ (m : ℤ) x, (τ ^ (-m)) (F x) = F ((τ ^ m) x) := by
    intro m x
    rw [zpow_neg, ← inv_zpow, ← hconj, conj_zpow]
    exact congrArg (fun y => F ((τ ^ m) y)) (F.symm_apply_apply x)
  have hdisj : ∀ x, ¬ τ.SameCycle x (F x) := by
    rintro x ⟨m, hm⟩
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
    · refine hFne ((τ ^ j) x) ?_
      rw [← hpow, ← hm, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    · refine hne ((τ ^ j) x) (F.injective ?_)
      rw [← hτ, ← hpow, ← hm, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add,
        ← zpow_one_add]
      congr 2
      ring
  -- the half-edges met on a walk from `v₀`, one at every vertex
  let O : Set (V × Bool) := {x | τ.SameCycle (v₀, true) x}
  have hcov : ∀ w, (w, true) ∈ O ∨ (w, false) ∈ O := by
    intro w
    induction hconn w with
    | refl => exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
    | tail _ h ih =>
      rename_i v w _
      obtain ⟨b, hb⟩ := h
      have h1 : (v, b) ∈ O ∨ F (v, b) ∈ O := by
        rw [hF]
        cases b
        · exact ih.symm
        · exact ih
      have h2 : F (q (v, b)) ∈ O ∨ q (v, b) ∈ O := by
        refine h1.imp (fun h => ?_) fun h => ?_
        · exact Equiv.Perm.sameCycle_apply_right.2 h
        · have h' := Equiv.Perm.sameCycle_symm_apply_right.2 h
          rwa [hinv, hFF] at h'
      have h3 : q (v, b) = (w, (q (v, b)).2) := Prod.ext hb rfl
      rw [h3, hF] at h2
      cases hc : (q (v, b)).2 <;> rw [hc] at h2
      · exact h2
      · exact h2.symm
  let b : V → Bool := fun v => decide ((v, true) ∈ O)
  have hb : ∀ v, (v, b v) ∈ O := by
    intro v
    by_cases h : (v, true) ∈ O
    · have : b v = true := decide_eq_true h
      rwa [this]
    · have : b v = false := decide_eq_false h
      rw [this]
      exact (hcov v).resolve_left h
  have huniq : ∀ x ∈ O, x = (x.1, b x.1) := by
    intro x hx
    by_contra h
    have h' : F (x.1, b x.1) = x := by
      refine Prod.ext rfl ?_
      have h2 : x.2 ≠ b x.1 := fun h' => h (Prod.ext rfl h')
      exact (Bool.eq_not_of_ne h2).symm
    refine hdisj (x.1, b x.1) ?_
    rw [h']
    exact (hb x.1).symm.trans hx
  have hstep : ∀ v, τ (v, b v) = ((τ (v, b v)).1, b (τ (v, b v)).1) := fun v =>
    huniq _ (Equiv.Perm.sameCycle_apply_right.2 (hb v))
  have hstep' : ∀ v, τ.symm (v, b v) = ((τ.symm (v, b v)).1, b (τ.symm (v, b v)).1) := fun v =>
    huniq _ (Equiv.Perm.sameCycle_symm_apply_right.2 (hb v))
  let ρ : Equiv.Perm V :=
    { toFun := fun v => (τ (v, b v)).1
      invFun := fun v => (τ.symm (v, b v)).1
      left_inv := fun v => by
        change (τ.symm ((τ (v, b v)).1, b (τ (v, b v)).1)).1 = v
        rw [← hstep, Equiv.symm_apply_apply]
      right_inv := fun v => by
        change (τ ((τ.symm (v, b v)).1, b (τ.symm (v, b v)).1)).1 = v
        rw [← hstep', Equiv.apply_symm_apply] }
  have hρ : ∀ v, τ (v, b v) = (ρ v, b (ρ v)) := hstep
  have hρpow : ∀ (m : ℕ) v, (τ ^ m) (v, b v) = ((ρ ^ m) v, b ((ρ ^ m) v)) := by
    intro m
    induction m with
    | zero => exact fun v => rfl
    | succ m ih =>
      intro v
      rw [pow_succ, Equiv.Perm.mul_apply, hρ, ih, pow_succ, Equiv.Perm.mul_apply]
  refine ⟨b, ρ, fun v w => ?_, fun v => ?_⟩
  · obtain ⟨m, hm⟩ := (hb v).symm.trans (hb w)
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast, hρpow] at hm
      exact ⟨m, congrArg Prod.fst hm⟩
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, hρpow] at hm
      exact Equiv.Perm.SameCycle.symm ⟨m, (congrArg Prod.fst hm).symm⟩
  · rw [← hFF (q (v, b v)), ← hτ, hρ, hF]

/-! ### One leg at every trivalent vertex -/

/-- In a graph with a trivalent vertex `v`, what is linked to `v` is joined to it by edges between
trivalent vertices, but for the last edge to a leg. -/
theorem reach {V L : Type*} (D : Diagram V L) (R : V → V → Prop)
    (hR : ∀ v i w j, D.pair (Sum.inl (v, i)) = Sum.inl (w, j) → R v w) {v : V} {b : V ⊕ L}
    (h : D.Linked (Sum.inl v) b) :
    Sum.elim (fun w => Relation.ReflTransGen R v w)
      (fun l => ∃ w i, D.pair (Sum.inr l) = Sum.inl (w, i) ∧ Relation.ReflTransGen R v w) b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨⟨w, i⟩ | l, rfl, rfl⟩ := hbc
    · rcases hx : D.pair (Sum.inl (w, i)) with ⟨u, j⟩ | l
      · exact Relation.ReflTransGen.tail ih (hR w i u j hx)
      · exact ⟨w, i, by rw [← hx, D.pair_pair], ih⟩
    · obtain ⟨w, i, hl, hw⟩ := ih
      rw [hl]
      exact hw

/-- The slots of the two half-edges beside the slot `a` of the leg. -/
def rimSlot (a : Fin 3) (b : Bool) : Fin 3 :=
  a + bif b then 1 else 2

/-- The slots of a vertex whose cyclic order is reversed when `b` is false. -/
def turned (b : Bool) : Equiv.Perm (Fin 3) :=
  bif b then 1 else Equiv.swap 1 2

/-- A slot other than the slot `a` of the leg is one of the two slots beside it. -/
theorem exists_rimSlot : ∀ i a : Fin 3, i ≠ a → ∃ b, i = rimSlot a b := by decide

/-- The slots beside the slot of the leg are different from it. -/
theorem rimSlot_ne : ∀ (a : Fin 3) b, rimSlot a b ≠ a := by decide

/-- The two slots beside the slot of the leg are different. -/
theorem rimSlot_injective : ∀ (a : Fin 3) b c, rimSlot a b = rimSlot a c → b = c := by decide

/-- In the cyclic order that `b` keeps or reverses, the slot `rimSlot a b` comes right after the
slot of the leg. -/
theorem turned_rimSlot : ∀ (a : Fin 3) b, turned b (rimSlot a b) = turned b a + 1 := by decide

/-- In the cyclic order that `b` keeps or reverses, the other slot beside the leg comes right before
the slot of the leg. -/
theorem turned_rimSlot_not : ∀ (a : Fin 3) b, turned b (rimSlot a !b) = turned b a + 2 := by
  decide

/-- **The graph of a wheel.** A connected open diagram with at least one trivalent vertex, in
which every trivalent vertex carries exactly one leg, is the wheel with as many spokes as
vertices, up to the cyclic orders at the vertices: its class is `w_n` or `-w_n`. -/
theorem exists_of_eq_smul_wheel (D : TangleDiagram Unit) [Nonempty D.V] (hD : D.graph.Connected)
    (h : ∀ v, ∃! i, ∃ l, D.graph.pair (Sum.inl (v, i)) = Sum.inr l) :
    ∃ m : ℕ, TangleSpace.of k _ D = (-1) ^ m • wheel k (Fintype.card D.V) := by
  classical
  obtain ⟨v₀⟩ := id ‹Nonempty D.V›
  choose a ha hauniq using h
  -- the other half-edges at the vertices are joined to each other
  have hstep : ∀ x : D.V × Bool, ∃ y : D.V × Bool,
      D.graph.pair (Sum.inl (x.1, rimSlot (a x.1) x.2)) =
        Sum.inl (y.1, rimSlot (a y.1) y.2) := by
    intro x
    rcases hx : D.graph.pair (Sum.inl (x.1, rimSlot (a x.1) x.2)) with ⟨w, i⟩ | l
    · have hi : i ≠ a w := by
        rintro rfl
        obtain ⟨l, hl⟩ := ha w
        rw [← hx, D.graph.pair_pair] at hl
        exact Sum.inl_ne_inr hl
      obtain ⟨c, rfl⟩ := exists_rimSlot i (a w) hi
      exact ⟨(w, c), rfl⟩
    · exact absurd (hauniq _ _ ⟨l, hx⟩) (rimSlot_ne _ _)
  choose q hq using hstep
  have hinj : ∀ x y : D.V × Bool, (Sum.inl (x.1, rimSlot (a x.1) x.2) : HalfEdge D.V D.L) =
      Sum.inl (y.1, rimSlot (a y.1) y.2) → x = y := by
    rintro ⟨v, b⟩ ⟨w, c⟩ h
    have h' := Sum.inl_injective h
    obtain rfl : v = w := congrArg Prod.fst h'
    exact Prod.ext rfl (rimSlot_injective _ _ _ (congrArg Prod.snd h'))
  have hqq : Function.Involutive q := fun x => hinj _ _ (by rw [← hq, ← hq, D.graph.pair_pair])
  have hqne : ∀ x, q x ≠ x := fun x hx => D.graph.pair_ne _ (by rw [hq, hx])
  have hR : ∀ v i w j, D.graph.pair (Sum.inl (v, i)) = Sum.inl (w, j) →
      ∃ b, (q (v, b)).1 = w := by
    intro v i w j hvw
    have hi : i ≠ a v := by
      rintro rfl
      obtain ⟨l, hl⟩ := ha v
      rw [hvw] at hl
      exact Sum.inl_ne_inr hl
    obtain ⟨b, rfl⟩ := exists_rimSlot i (a v) hi
    refine ⟨b, ?_⟩
    have := (hq (v, b)).symm.trans hvw
    exact congrArg Prod.fst (Sum.inl_injective this)
  obtain ⟨b, ρ, hρ, hb⟩ := exists_direction (Function.Involutive.toPerm q hqq) hqq hqne v₀ fun w =>
    reach D.graph (fun v w => ∃ b, (q (v, b)).1 = w) hR
      (hD.2 (Sum.inl v₀) (Sum.inl w))
  -- reverse the cyclic order at the vertices where it disagrees with the direction of the rim
  let l : List D.V := (Finset.univ.filter fun v => b v = false).toList
  have hflip : ∀ v j, D.flipPerm l (Sum.inl (v, j)) = Sum.inl (v, turned (b v) j) := by
    intro v j
    cases hv : b v
    · exact D.flipPerm_inl (Finset.nodup_toList _) (by simp [hv]) j
    · exact D.flipPerm_inl_of_notMem (by simp [l, hv]) j
  have : Nonempty (D.flip l).V := ⟨v₀⟩
  have hpair : ∀ x, (D.flip l).graph.pair (D.flipPerm l x) = D.flipPerm l (D.graph.pair x) :=
    fun x => map_pair_apply _ _ _
  have hlegs : ∀ c : D.L, ∃ p : D.V × Fin 3, (D.flip l).graph.pair (Sum.inr c) = Sum.inl p := by
    intro c
    obtain ⟨w, i, hc, -⟩ := reach D.graph (fun v w => ∃ b, (q (v, b)).1 = w) hR
      (hD.2 (Sum.inl v₀) (Sum.inr c))
    refine ⟨(w, turned (b w) i), ?_⟩
    have h := hpair (Sum.inr c)
    rwa [flipPerm_inr, hc, hflip] at h
  have hspoke : ∀ v : D.V, ∃ c : D.L,
      (D.flip l).graph.pair (Sum.inl (v, turned (b v) (a v))) = Sum.inr c := by
    intro v
    obtain ⟨c, hc⟩ := ha v
    refine ⟨c, ?_⟩
    have h := hpair (Sum.inl (v, a v))
    rwa [hc, flipPerm_inr, hflip] at h
  have hrim : ∀ v : D.V, (D.flip l).graph.pair (Sum.inl (v, turned (b v) (a v) + 1)) =
      Sum.inl (ρ v, turned (b (ρ v)) (a (ρ v)) + 2) := by
    intro v
    have h := hpair (Sum.inl (v, rimSlot (a v) (b v)))
    have h2 : q (v, b v) = (ρ v, !b (ρ v)) := hb v
    rwa [hq (v, b v), h2, hflip, hflip, turned_rimSlot, turned_rimSlot_not] at h
  have key := of_eq_wheel k (D.flip l) (fun v => turned (b v) (a v)) ρ hρ hlegs hspoke hrim
  refine ⟨l.length, ?_⟩
  change _ = (-1) ^ l.length • wheel k (Fintype.card (D.flip l).V)
  rw [← key, of_flip, smul_smul, ← mul_pow]
  simp

end Checks.Wheel
