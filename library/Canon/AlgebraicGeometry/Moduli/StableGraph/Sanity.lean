/-
Tests for stable graphs.
-/
import Canon.AlgebraicGeometry.Moduli.StableGraph
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for stable graphs

* the graphs of type `(1, 1)` are exactly the smooth vertex and the sphere with a loop
  (`eq_smoothTorus_or_eq_loop`, `smoothTorus_ne_loop`), of weight `1` and `1/2`;
* the legs at a vertex come before the half-edges and the first end of an edge before the second
  (`slots_loop`, `slots_pair`), each has one number at its vertex (`existsUnique_slot_iff`), and the
  numbers follow that order (`ofFn_slot`);
* there is one graph of type `(0, 3)` (`subsingleton_zero_three`), and none in the unstable range
  (`isEmpty_of_le_two`);
* a graph with a sphere carrying two points is not stable (`not_exists_pair_two_three`);
* the graph is connected: some edge leaves every proper part (`exists_edge_between`), so that two
  elliptic curves with a marked point each are none (`not_exists_two_elliptic`);
* an elliptic curve may cross another component at two nodes: two edges between the same vertices
  (`exists_parallel_edges`), which one symmetry exchanges (`card_symmetries_ellipticBridge`), and
  the weight counts the orders of the two edges (`weight_two_two`);
* the numbers and orientations may be changed at will (`renumber`), and the weights of all
  numberings of a graph add up to one divided by the number of its automorphisms
  (`card_range_renumber_mul_weight`).
-/

namespace StableGraph.Sanity

variable {g n : ℕ}

/-- The smooth genus-one vertex with one leg. -/
def smoothTorus : StableGraph 1 1 where
  numVertices := 1
  numEdges := 0
  genus _ := 1
  endVertex e := e.elim0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact .refl _
  genus_eq := by simp
  stable v := by fin_cases v; decide

/-- The sphere with a loop and one leg. -/
def loop : StableGraph 1 1 where
  numVertices := 1
  numEdges := 1
  genus _ := 0
  endVertex _ _ := 0
  legVertex _ := 0
  numVertices_pos := one_pos
  connected v w := by rw [Subsingleton.elim v w]; exact .refl _
  genus_eq := by simp
  stable v := by fin_cases v; decide

/-- Two spheres joined by an edge, with two legs on each. -/
def pair : StableGraph 0 4 where
  numVertices := 2
  numEdges := 1
  genus _ := 0
  endVertex _ s := if s then 1 else 0
  legVertex i := if i.val < 2 then 0 else 1
  numVertices_pos := two_pos
  connected v w := by
    fin_cases v <;> fin_cases w <;> first
      | exact .refl _
      | exact .rel _ _ ⟨0, rfl, rfl⟩
      | exact .symm _ _ (.rel _ _ ⟨0, rfl, rfl⟩)
  genus_eq := by simp
  stable v := by fin_cases v <;> decide

/-- The two graphs of type `(1, 1)` differ. -/
theorem smoothTorus_ne_loop : smoothTorus ≠ loop := fun h =>
  absurd (congrArg StableGraph.numEdges h) (by decide)

/-- Every graph of type `(1, 1)` is the smooth vertex or the loop. -/
theorem eq_smoothTorus_or_eq_loop (Γ : StableGraph 1 1) : Γ = smoothTorus ∨ Γ = loop := by
  have hb := Γ.bounds
  have hp := Γ.numVertices_pos
  have hg := Γ.genus_eq
  obtain ⟨V, E, gen, ends, leg, hV, hc, hge, hs⟩ := Γ
  simp only at hb hp hg
  obtain rfl : V = 1 := by omega
  have hsum : ∑ v, gen v = gen 0 := Fin.sum_univ_one _
  rw [hsum] at hg
  rcases (show E = 0 ∨ E = 1 by omega) with rfl | rfl
  · left
    ext1
    · rfl
    · rfl
    · exact heq_of_eq (funext fun v => by rw [Subsingleton.elim v 0]; show gen 0 = 1; omega)
    · exact heq_of_eq (funext fun e => e.elim0)
    · exact heq_of_eq (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  · right
    ext1
    · rfl
    · rfl
    · exact heq_of_eq (funext fun v => by rw [Subsingleton.elim v 0]; show gen 0 = 0; omega)
    · exact heq_of_eq (funext fun _ => funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    · exact heq_of_eq (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- The smooth vertex has weight `1`, the loop `1/2`: the loop has one automorphism exchanging
the ends of its edge. -/
theorem weight_smoothTorus_loop : smoothTorus.weight = 1 ∧ loop.weight = 1 / 2 := by
  constructor <;> norm_num [weight, smoothTorus, loop]

/-- Some graph of type `(1, 1)` has an edge. -/
theorem exists_one_one : ∃ Γ : StableGraph 1 1, Γ.numEdges = 1 :=
  ⟨loop, rfl⟩

/-- A graph of type `(1, 1)` with an edge has weight `1/2`. -/
theorem weight_of_one_edge : ∀ Γ : StableGraph 1 1, Γ.numEdges = 1 → Γ.weight = 1 / 2 := by
  intro Γ h
  rcases eq_smoothTorus_or_eq_loop Γ with rfl | rfl
  · exact absurd h (by decide)
  · exact weight_smoothTorus_loop.2

/-- The weights of the two-vertex graph: `1 / (2! 1! 2)`. -/
theorem weight_pair : pair.weight = 1 / 4 := by
  norm_num [weight, pair]

/-- At the vertex of the loop the leg comes first, then the two ends of the edge in order. -/
theorem slots_loop :
    loop.slots (0 : Fin 1) =
      [Sum.inl 0, Sum.inr ((0 : Fin 1), false), Sum.inr ((0 : Fin 1), true)] :=
  rfl

/-- At each vertex of the two-vertex graph: its legs in order, then its half-edge. -/
theorem slots_pair :
    pair.slots (0 : Fin 2) = [Sum.inl 0, Sum.inl 1, Sum.inr ((0 : Fin 1), false)] ∧
      pair.slots (1 : Fin 2) = [Sum.inl 2, Sum.inl 3, Sum.inr ((0 : Fin 1), true)] :=
  ⟨rfl, rfl⟩

/-- A leg or half-edge is listed at its own vertex and at no other. -/
theorem mem_slots_iff (Γ : StableGraph g n) (v : Fin Γ.numVertices) (s : Γ.Slot) :
    s ∈ Γ.slots v ↔ Γ.slotVertex s = v := by
  rcases s with l | ⟨e, b⟩
  · simp [slots, slotVertex]
  · cases b <;> simp [slots, slotVertex]

/-- Every half-edge is listed once. -/
theorem nodup_halves (E : ℕ) :
    ((List.finRange E).flatMap fun e => [(e, false), (e, true)]).Nodup :=
  List.nodup_flatMap.2 ⟨fun _ _ => by simp, (List.nodup_finRange _).imp fun h => by simp [h.symm]⟩

/-- A leg or half-edge has exactly one number at its own vertex and none at another. -/
theorem existsUnique_slot_iff (Γ : StableGraph g n) (v : Fin Γ.numVertices) (s : Γ.Slot) :
    (∃! i, Γ.slot v i = s) ↔ Γ.slotVertex s = v := by
  have hn : (Γ.slots v).Nodup :=
    (((List.nodup_finRange n).filter _).map Sum.inl_injective).append
      (((nodup_halves _).filter _).map Sum.inr_injective) (by simp [List.Disjoint])
  rw [← mem_slots_iff]
  refine ⟨fun ⟨i, hi, _⟩ => hi ▸ List.get_mem _ _, fun h => ?_⟩
  obtain ⟨i, hi⟩ := List.get_of_mem h
  exact ⟨i, hi, fun j hj => List.nodup_iff_injective_get.1 hn (hj.trans hi.symm)⟩

/-- The numbers at a vertex follow the order of the legs and half-edges there. -/
theorem ofFn_slot (Γ : StableGraph g n) (v : Fin Γ.numVertices) :
    List.ofFn (Γ.slot v) = Γ.slots v :=
  List.ofFn_get _

/-- There is one stable graph of type `(0, 3)`. -/
theorem subsingleton_zero_three : Subsingleton (StableGraph 0 3) := by
  refine ⟨fun Γ Δ => ?_⟩
  have hΓ := Γ.bounds
  have hΔ := Δ.bounds
  obtain ⟨V, E, gen, ends, leg, hV, hc, hge, hs⟩ := Γ
  obtain ⟨V', E', gen', ends', leg', hV', hc', hge', hs'⟩ := Δ
  simp only at hΓ hΔ
  obtain rfl : V = 1 := by omega
  obtain rfl : V' = 1 := by omega
  obtain rfl : E = 0 := by omega
  obtain rfl : E' = 0 := by omega
  rw [Fin.sum_univ_one] at hge hge'
  ext1
  · rfl
  · rfl
  · exact heq_of_eq (funext fun v => by rw [Subsingleton.elim v 0]; show gen 0 = gen' 0; omega)
  · exact heq_of_eq (funext fun e => e.elim0)
  · exact heq_of_eq (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- There are no stable graphs in the unstable range. -/
theorem isEmpty_of_le_two (h : 2 * g + n ≤ 2) : IsEmpty (StableGraph g n) :=
  ⟨fun Γ => by have := Γ.bounds; have := Γ.numVertices_pos; omega⟩

/-- Two spheres with one and three legs do not make a stable graph. -/
theorem not_exists_pair_two_three : ¬ ∃ Γ : StableGraph 0 4, ∃ v, Γ.genus v = 0 ∧
    Γ.valence v = 2 := by
  rintro ⟨Γ, v, hg, hv⟩
  have := Γ.two_lt_valence v
  omega

/-- Between a part of the vertices and the others there is an edge. -/
theorem exists_edge_between (Γ : StableGraph g n) (S : Set (Fin Γ.numVertices)) (h : S.Nonempty)
    (h' : Sᶜ.Nonempty) : ∃ e b, Γ.endVertex e b ∈ S ∧ Γ.endVertex e (!b) ∉ S := by
  by_contra! hS
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h, h'
  have key : ∀ {a b}, Relation.EqvGen
      (fun a b => ∃ e, Γ.endVertex e false = a ∧ Γ.endVertex e true = b) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b h
    induction h with
    | rel _ _ h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact ⟨hS e false, hS e true⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hw ((key (Γ.connected v w)).1 hv)

/-- Two elliptic curves with a marked point each, without a node between them, are no stable graph,
although the genera would add up. -/
theorem not_exists_two_elliptic : ¬ ∃ Γ : StableGraph 1 2, ∃ v w, v ≠ w ∧ Γ.genus v = 1 ∧
    Γ.genus w = 1 := by
  rintro ⟨Γ, v, w, hvw, hv, hw⟩
  obtain ⟨e, -⟩ := exists_edge_between Γ {v} ⟨v, rfl⟩ ⟨w, hvw.symm⟩
  have h : ∑ u ∈ {v, w}, Γ.genus u ≤ ∑ u, Γ.genus u :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hvw, hv, hw] at h
  have := Γ.genus_eq
  have := Γ.bounds
  have := e.pos
  omega

/-- A component of genus `g` with the marked point, crossed by an elliptic curve at two nodes. -/
def ellipticBridge (g : ℕ) : StableGraph (g + 2) 1 where
  numVertices := 2
  numEdges := 2
  genus v := if v = 0 then g else 1
  endVertex _ s := if s then 1 else 0
  legVertex _ := 0
  numVertices_pos := two_pos
  connected v w := by
    fin_cases v <;> fin_cases w <;> first
      | exact .refl _
      | exact .rel _ _ ⟨0, rfl, rfl⟩
      | exact .symm _ _ (.rel _ _ ⟨0, rfl, rfl⟩)
  genus_eq := by simp
  stable v := by
    fin_cases v
    · exact (by omega : 2 < 2 * g + 1 + 2)
    · exact (by decide : 2 < 2 * 1 + 0 + 2)

/-- Two vertices of genus `g` and `1` can be joined by two edges, with a leg at the first. -/
theorem exists_parallel_edges : ∀ g : ℕ, ∃ Γ : StableGraph (g + 2) 1, ∃ v w e f,
    v ≠ w ∧ e ≠ f ∧ Γ.genus v = g ∧ Γ.genus w = 1 ∧ Γ.legVertex 0 = v ∧
      ∀ s, Γ.endVertex e s = (if s then w else v) ∧ Γ.endVertex f s = if s then w else v :=
  fun g => ⟨ellipticBridge g, (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), (1 : Fin 2),
    zero_ne_one (α := Fin 2), zero_ne_one (α := Fin 2), rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- A graph of type `(2, 1)` with two vertices and two edges has weight `1/16`: there are two orders
of the vertices, two of the edges and four orientations. -/
theorem weight_two_two : ∀ Γ : StableGraph 2 1, Γ.numVertices = 2 → Γ.numEdges = 2 →
    Γ.weight = 1 / 16 := fun Γ hV hE => by
  norm_num [weight, hV, hE]

/-- The renumberings of a graph: permutations of the vertices and of the edges, and the edges that
are reversed. -/
abbrev Renumbering (Γ : StableGraph g n) : Type :=
  Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Fin Γ.numEdges) × (Fin Γ.numEdges → Bool)

/-- A graph with its vertices and edges numbered otherwise, and some edges reversed. -/
def renumber (Γ : StableGraph g n) (x : Renumbering Γ) : StableGraph g n where
  numVertices := Γ.numVertices
  numEdges := Γ.numEdges
  genus v := Γ.genus (x.1 v)
  endVertex e s := x.1.symm (Γ.endVertex (x.2.1 e) (xor (x.2.2 e) s))
  legVertex i := x.1.symm (Γ.legVertex i)
  numVertices_pos := Γ.numVertices_pos
  connected v w := by
    suffices h : ∀ {a b}, Relation.EqvGen
        (fun a b => ∃ e, Γ.endVertex e false = a ∧ Γ.endVertex e true = b) a b →
        Relation.EqvGen (fun a b => ∃ e,
          x.1.symm (Γ.endVertex (x.2.1 e) (xor (x.2.2 e) false)) = a ∧
          x.1.symm (Γ.endVertex (x.2.1 e) (xor (x.2.2 e) true)) = b) (x.1.symm a) (x.1.symm b) by
      simpa using h (Γ.connected (x.1 v) (x.1 w))
    intro a b h
    induction h with
    | rel _ _ h =>
      obtain ⟨e, rfl, rfl⟩ := h
      rcases he : x.2.2 (x.2.1.symm e)
      · exact .rel _ _ ⟨x.2.1.symm e, by simp [he], by simp [he]⟩
      · exact .symm _ _ (.rel _ _ ⟨x.2.1.symm e, by simp [he], by simp [he]⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  genus_eq := by rw [Equiv.sum_comp x.1 Γ.genus]; exact Γ.genus_eq
  stable v := by
    have h := Γ.stable (x.1 v)
    have hm : ∀ h, h ∈ (List.finRange Γ.numEdges).flatMap fun e => [(e, false), (e, true)] := by
      rintro ⟨e, _ | _⟩ <;> simp
    have hp : (((List.finRange Γ.numEdges).flatMap fun e => [(e, false), (e, true)]).map
        fun h => (x.2.1 h.1, xor (x.2.2 h.1) h.2)).Perm
          ((List.finRange Γ.numEdges).flatMap fun e => [(e, false), (e, true)]) := by
      refine (List.perm_ext_iff_of_nodup ((nodup_halves _).map fun a b h => ?_)
        (nodup_halves _)).2 fun h => ⟨fun _ => hm h, fun _ => List.mem_map.2
          ⟨(x.2.1.symm h.1, xor (x.2.2 (x.2.1.symm h.1)) h.2), hm _, by simp⟩⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain h₁ := x.2.1.injective h₁
      exact Prod.ext h₁ (by simpa [h₁] using h₂)
    simp only [← List.countP_eq_length_filter] at h ⊢
    rw [← hp.countP_eq, List.countP_map] at h
    simpa only [Function.comp_def, Equiv.symm_apply_eq] using h

/-- When two renumberings give the same graph. -/
theorem renumber_eq_renumber_iff {Γ : StableGraph g n} {x y : Renumbering Γ} :
    renumber Γ x = renumber Γ y ↔ (∀ v, Γ.genus (x.1 v) = Γ.genus (y.1 v)) ∧
      (∀ e s, x.1.symm (Γ.endVertex (x.2.1 e) (xor (x.2.2 e) s)) =
        y.1.symm (Γ.endVertex (y.2.1 e) (xor (y.2.2 e) s))) ∧
      ∀ i, x.1.symm (Γ.legVertex i) = y.1.symm (Γ.legVertex i) := by
  simp [renumber, funext_iff]

/-- The renumbering that changes nothing. -/
theorem renumber_refl (Γ : StableGraph g n) :
    renumber Γ (.refl _, .refl _, fun _ => false) = Γ := by
  cases Γ
  simp [renumber]

/-- By the orbit–stabiliser theorem the weights of all numberings of a graph add up to one divided
by the number of its automorphisms, the renumberings that fix it. -/
theorem card_range_renumber_mul_weight (Γ : StableGraph g n) :
    Nat.card (Set.range (renumber Γ)) * Γ.weight = 1 / Nat.card {x // renumber Γ x = Γ} := by
  let shift : Renumbering Γ → Renumbering Γ ≃ Renumbering Γ := fun y =>
    { toFun x := (y.1.trans x.1, y.2.1.trans x.2.1, fun e => xor (x.2.2 (y.2.1 e)) (y.2.2 e))
      invFun x := (y.1.symm.trans x.1, y.2.1.symm.trans x.2.1,
        fun e => xor (x.2.2 (y.2.1.symm e)) (y.2.2 (y.2.1.symm e)))
      left_inv x := by ext <;> simp
      right_inv x := by ext <;> simp }
  have h₀ : ∀ x y, renumber Γ x = Γ ↔ renumber Γ (shift y x) = renumber Γ y := fun x y => by
    trans renumber Γ x = renumber Γ (.refl _, .refl _, fun _ => false)
    · rw [renumber_refl]
    rw [renumber_eq_renumber_iff, renumber_eq_renumber_iff]
    refine and_congr (y.1.forall_congr fun _ => Iff.rfl).symm
      (and_congr ⟨fun h e s => ?_, fun h e s => ?_⟩ (by simp [shift]))
    · simpa [shift] using h (y.2.1 e) (xor (y.2.2 e) s)
    · simpa [shift] using h (y.2.1.symm e) (xor (y.2.2 (y.2.1.symm e)) s)
  have h₁ : ∀ Δ : Set.range (renumber Γ), Nonempty
      ({x // Set.rangeFactorization (renumber Γ) x = Δ} ≃ {x // renumber Γ x = Γ}) := by
    rintro ⟨_, y, rfl⟩
    exact ⟨((shift y).subtypeEquiv fun x => (h₀ x y).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩).symm⟩
  have h := Nat.card_congr <|
    (Equiv.sigmaFiberEquiv (Set.rangeFactorization (renumber Γ))).symm.trans
      ((Equiv.sigmaCongrRight fun Δ => (h₁ Δ).some).trans (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_prod (Set.range _), Nat.card_eq_fintype_card] at h
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, ← mul_assoc] at h
  replace h := congrArg (Nat.cast : ℕ → ℚ) h
  rw [Nat.cast_mul (Nat.card _)] at h
  have h₂ : ((Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ) : ℚ) ≠ 0 := by
    positivity
  rw [weight, mul_one_div, div_eq_div_iff h₂ (right_ne_zero_of_mul (h ▸ h₂)), one_mul, h]

/-- Two renumberings fix the graph: the identity and the exchange of the two nodes. -/
theorem card_symmetries_ellipticBridge (g : ℕ) :
    Nat.card {x // renumber (ellipticBridge g) x = ellipticBridge g} = 2 := by
  have h : ∀ x, renumber (ellipticBridge g) x = ellipticBridge g ↔
      x.1 = 1 ∧ x.2.2 = fun _ => false := by
    rintro ⟨σ, τ, ε⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨-, h, h₀⟩ := renumber_eq_renumber_iff.1 (h.trans (renumber_refl _).symm)
      obtain rfl : σ = 1 :=
        (by decide : ∀ σ : Equiv.Perm (Fin 2), σ.symm 0 = 0 → σ = 1) σ (h₀ 0)
      refine ⟨rfl, funext fun e => ?_⟩
      have h := h e false
      revert h
      change (if xor (ε e) false = true then (1 : Fin 2) else 0) = 0 → ε e = false
      cases ε e <;> decide
    · rintro ⟨rfl, rfl⟩
      exact (renumber_eq_renumber_iff.2 ⟨fun _ => rfl, fun e s => by cases s <;> rfl,
        fun _ => rfl⟩).trans (renumber_refl _)
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  exact (by decide : Fintype.card {x : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × (Fin 2 → Bool) //
    x.1 = 1 ∧ x.2.2 = fun _ => false} = 2)

end StableGraph.Sanity
