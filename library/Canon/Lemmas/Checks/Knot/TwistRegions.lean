/-
The knots `5_2` and `6_1` as the knots with two twist regions, of two and of three or four
crossings.
-/
import Canon.Diagram.Alternating
import Canon.Knot.SmallTwistKnots
import Canon.Lemmas.Diagram.PlanarTable
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.LinkPoly.CableKnot

/-!
# Diagrams with two twist regions

Purcell's book defines the twist knots by their twist regions.  A bigon is a region of the diagram
with two edges and two vertices; a twist region is a maximal string of bigons joined end to end at
their vertices, or a single crossing at which there is no bigon; and the knots `5_2` and `6_1` have
alternating diagrams with exactly two twist regions, one of two crossings and one of three or four.
According to the book this determines the diagram.  That is true, up to the mirror image, of
diagrams without a region that has a single edge, and the resulting knots are the library's
`Knot.IsFiveTwo` and `Knot.IsSixOne`.

## Main results

* `Checks.TwistRegions.IsBigon`, `IsTwistRegion`, `HasTwistRegions`: the notions of the book.
* `Checks.TwistRegions.iso_doubleTwistDiagram`: the diagram is unique up to its mirror image.
* `Checks.TwistRegions.isFiveTwo_iff`, `isSixOne_iff`: the definition of the book.
-/

open scoped Manifold
open Diagram Knot

namespace Checks.TwistRegions

section Pairings

variable {α : Type*} [DecidableEq α]

/-- The ways to arrange the entries of a list in pairs. -/
def pairings : ℕ → List α → List (List (α × α))
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | n + 1, x :: l => l.flatMap fun y => (pairings n (l.erase y)).map ((x, y) :: ·)

/-- The map that exchanges the two entries of each pair of a list. -/
def exchange (m : List (α × α)) (x : α) : α :=
  ((m.find? fun p => p.1 = x).map Prod.snd).getD (((m.find? fun p => p.2 = x).map Prod.fst).getD x)

/-- A map given on the pairs of a list is the exchange of their entries. -/
theorem exchange_eq {σ : α → α} {m : List (α × α)} (h : ∀ p ∈ m, σ p.1 = p.2 ∧ σ p.2 = p.1) {x : α}
    (hx : ∃ p ∈ m, x = p.1 ∨ x = p.2) : exchange m x = σ x := by
  unfold exchange
  cases h1 : m.find? (fun p => p.1 = x) with
  | some p =>
    have e := List.find?_some h1
    simp only [decide_eq_true_eq] at e
    simp [← (h p (List.mem_of_find?_eq_some h1)).1, e]
  | none =>
    cases h2 : m.find? (fun p => p.2 = x) with
    | some p =>
      have e := List.find?_some h2
      simp only [decide_eq_true_eq] at e
      simp [← (h p (List.mem_of_find?_eq_some h2)).2, e]
    | none =>
      obtain ⟨p, hp, e | e⟩ := hx
      · simpa [e] using List.find?_eq_none.1 h1 p hp
      · simpa [e] using List.find?_eq_none.1 h2 p hp

/-- A map without fixed points that is its own inverse arranges every list that it preserves in
pairs. -/
theorem exists_mem_pairings {σ : α → α} (h2 : ∀ x, σ (σ x) = x) (h1 : ∀ x, σ x ≠ x) :
    ∀ (n : ℕ) (l : List α), l.length ≤ 2 * n → l.Nodup → (∀ x ∈ l, σ x ∈ l) →
      ∃ m ∈ pairings n l, (∀ p ∈ m, σ p.1 = p.2 ∧ σ p.2 = p.1) ∧ ∀ x ∈ l, ∃ p ∈ m, x = p.1 ∨ x = p.2
  | 0, l, hl, _, _ => by
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simp [pairings], by simp, by simp⟩
  | n + 1, [], _, _, _ => ⟨[], by simp [pairings], by simp, by simp⟩
  | n + 1, x :: l, hl, hn, hc => by
    have hx : σ x ∈ l := (List.mem_cons.1 (hc x List.mem_cons_self)).resolve_left (h1 x)
    have hxl : x ∉ l := (List.nodup_cons.1 hn).1
    have hnl : l.Nodup := (List.nodup_cons.1 hn).2
    obtain ⟨m, hm, hm1, hm2⟩ := exists_mem_pairings h2 h1 n (l.erase (σ x))
      (by rw [List.length_erase_of_mem hx]; simp only [List.length_cons] at hl; omega)
      (hnl.erase _) fun y hy => by
        rw [hnl.mem_erase_iff] at hy ⊢
        refine ⟨fun e => hxl ?_, (List.mem_cons.1 (hc y (List.mem_cons_of_mem _ hy.2))).resolve_left
          fun e => hy.1 ?_⟩
        · rw [← h2 x, ← e, h2]
          exact hy.2
        · rw [← e, h2]
    refine ⟨(x, σ x) :: m, List.mem_flatMap.2 ⟨σ x, hx, List.mem_map.2 ⟨m, hm, rfl⟩⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨rfl, h2 x⟩
      · exact hm1 p hp
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
      · by_cases e : y = σ x
        · exact ⟨_, List.mem_cons_self, Or.inr e⟩
        · obtain ⟨p, hp, h⟩ := hm2 y (hnl.mem_erase_iff.2 ⟨e, hy⟩)
          exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

end Pairings

section Regions

variable (D : PD)

/-- At the dart `d` begins the boundary of a bigon: a region with two edges, from one crossing to
another and back. -/
def IsBigon (d : D.Dart) : Prop :=
  D.rot (D.edge (D.rot (D.edge d))) = d ∧ (D.edge d).1 ≠ d.1

instance (d : D.Dart) : Decidable (IsBigon D d) := by unfold IsBigon; infer_instance

/-- The crossings of the list form a twist region.  Any two consecutive ones are the vertices of
a bigon, which fills the corner of the first between the darts `r`, `r + 1` and the corner of the
second between `r + 2`, `r + 3`; so the bigons are joined end to end.  There are no further bigons
at these crossings. -/
def IsTwistRegion (l : List D.Crossing) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ ∃ r : D.Crossing → ZMod 4,
    l.IsChain (fun c c' => D.edge (c, r c) = (c', r c' + 3) ∧
      D.edge (c, r c + 1) = (c', r c' + 2)) ∧
    ∀ d, IsBigon D d → d.1 ∈ l →
      ∃ c c', [c, c'] <:+: l ∧ (d = (c, r c + 1) ∨ d = (c', r c' + 3))

/-- The diagram has exactly two twist regions, of `m` and of `n` crossings, and no region with a
single edge. -/
def HasTwistRegions (m n : ℕ) : Prop :=
  (∀ d, D.rot (D.edge d) ≠ d) ∧ ∃ l₁ l₂ : List D.Crossing,
    IsTwistRegion D l₁ ∧ IsTwistRegion D l₂ ∧ l₁.length = m ∧ l₂.length = n ∧ l₁.Disjoint l₂ ∧
      ∀ c, c ∈ l₁ ∨ c ∈ l₂

end Regions

/-! ### The ways to join two twist regions -/

variable {n : ℕ}

/-- The ends at `n + 2` crossings. -/
abbrev End (n : ℕ) : Type := Fin (n + 2) × ZMod 4

/-- The next end at the same crossing. -/
def turn (d : End n) : End n := (d.1, d.2 + 1)

/-- The pairs of consecutive crossings in two strings, of which the first has the crossings `0` and
`1`. -/
def steps (n : ℕ) : List (Fin (n + 2) × Fin (n + 2)) :=
  ((List.finRange (n + 1)).filter (·.val ≠ 1)).map fun i => (i.castSucc, i.succ)

/-- The arcs of the bigons in the two strings. -/
def inner (n : ℕ) : List (End n × End n) :=
  (steps n).flatMap fun p => [((p.1, 0), (p.2, 3)), ((p.1, 1), (p.2, 2))]

/-- The ends of the first string that are not joined in it, in their order around the string. -/
def first (n : ℕ) : Fin 4 → End n := ![(0, 2), (0, 3), (1, 0), (1, 1)]

/-- The ends of the second string that are not joined in it, in their order around the string. -/
def second (n : ℕ) : Fin 4 → End n := ![(2, 2), (2, 3), (Fin.last _, 0), (Fin.last _, 1)]

/-- The ends not joined in the two strings. -/
def free (n : ℕ) : List (End n) := List.ofFn (first n) ++ List.ofFn (second n)

/-- Every end is free or lies on an arc of the bigons. -/
theorem mem_free_or (hn : n = 3 ∨ n = 4) :
    ∀ y : End n, y ∈ free n ∨ ∃ p ∈ inner n, y = p.1 ∨ y = p.2 := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- The ends of the arcs of the bigons are not free. -/
theorem notMem_free (hn : n = 3 ∨ n = 4) : ∀ p ∈ inner n, p.1 ∉ free n ∧ p.2 ∉ free n := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- One way to join the free ends, and the one with the second string turned upside down. -/
def outer (n : ℕ) (b : Bool) : List (End n × End n) :=
  List.ofFn fun i => (first n i, second n ((if b then 0 else 2) - i))

/-- The ways to join the free ends in the same order. -/
def crossed (n : ℕ) (s : Fin 4) : List (End n × End n) :=
  List.ofFn fun i => (first n i, second n (i + s))

/-- The overcrossing ends when the strand through the ends `1` and `3` is the upper one at the
crossings of the first string exactly if `a` fails, and at those of the second exactly if `b`
fails. -/
def over (a b : Bool) (d : End n) : Bool :=
  (if d.1 ≤ 1 then a else b) ^^ decide (d.2 = 1 ∨ d.2 = 3)

/-- The arcs alternate between over and under. -/
def Alternates (σ : End n → End n) (a b : Bool) : Prop := ∀ d, over a b (σ d) = !over a b d

instance (σ : End n → End n) (a b : Bool) : Decidable (Alternates σ a b) := by
  unfold Alternates; infer_instance

/-- No region has a single edge. -/
def Reduced (σ : End n → End n) : Prop := ∀ d, turn (σ d) ≠ d

instance (σ : End n → End n) : Decidable (Reduced σ) := by unfold Reduced; infer_instance

/-- There are no bigons but those of the two strings. -/
def Maximal (σ : End n → End n) : Prop :=
  ∀ d, turn (σ (turn (σ d))) = d → (σ d).1 ≠ d.1 → ∃ p ∈ steps n, d = (p.1, 1) ∨ d = (p.2, 3)

instance (σ : End n → End n) : Decidable (Maximal σ) := by unfold Maximal; infer_instance

set_option maxRecDepth 100000 in
/-- The ways to put two twist regions together on a closed surface. -/
theorem eq_outer_or_eq_crossed (hn : n = 3 ∨ n = 4) : ∀ m ∈ pairings 4 (free n),
    (∃ a b, Alternates (exchange (inner n ++ m)) a b) → Reduced (exchange (inner n ++ m)) →
      Maximal (exchange (inner n ++ m)) → (∃ b, m = outer n b) ∨ ∃ s, m = crossed n s := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- The numbers of the ends that follow the ends in their regions. -/
def nextNumbers (σ : End n → End n) : List ℕ :=
  (List.finRange (n + 2)).flatMap fun c => ([0, 1, 2, 3] : List (ZMod 4)).map fun i =>
    PD.dartNumber (turn (σ (c, i)))

/-- Joined in the same order, the two strings do not lie on a sphere: there are too few regions. -/
theorem not_isPlanarPairing_crossed (hn : n = 3 ∨ n = 4) (s : Fin 4) :
    ¬IsPlanarPairing (exchange (inner n ++ crossed n s)) := by
  rintro ⟨h, hp⟩
  have h1 : 0 < pieceCount (exchange (inner n ++ crossed n s)) :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have h2 : faceCount _ h = n + 2 := by
    rw [faceCount_eq_leastCount h
      (fun x => (nextNumbers (exchange (inner n ++ crossed n s))).getD x 0)]
    all_goals rcases hn with rfl | rfl <;> fin_cases s <;> decide +kernel
  omega

/-- The diagram of `J(2, -n)` if `a` holds, and otherwise its mirror image. -/
def twist (n : ℕ) (a : Bool) : PD :=
  bif a then doubleTwistDiagram 2 (-n) else doubleTwistDiagram (-2) n

/-- The number of a crossing of the two strings in the diagram of the double twist knot. -/
def place (b : Bool) (c : Fin (n + 2)) : Fin (n + 2) :=
  if b ∨ c ≤ 1 then c - 2 else Fin.last _ - c

/-- Every crossing has its place in the diagram of the double twist knot. -/
theorem place_bijective (hn : n = 3 ∨ n = 4) (b : Bool) : (place (n := n) b).Bijective := by
  rcases hn with rfl | rfl <;> cases b <;> decide +kernel

/-- The rotation of the ends of a crossing. -/
def rotation (b : Bool) (c : Fin (n + 2)) : ZMod 4 := if c ≤ 1 then 3 else if b then 2 else 0

set_option maxRecDepth 100000 in
/-- The strings joined in one of the two ways give the diagram of `J(2, -n)` or its mirror image. -/
theorem exists_relabel (hn : n = 3 ∨ n = 4) (b a : Bool) :
    (twist n a).loops = 0 ∧ ∃ (e : Fin (n + 2) ≃ (twist n a).Crossing) (r : Fin (n + 2) → ZMod 4),
      (∀ x, (twist n a).edge (e x.1, x.2 + r x.1) =
        (e (exchange (inner n ++ outer n b) x).1, (exchange (inner n ++ outer n b) x).2 +
          r (exchange (inner n ++ outer n b) x).1)) ∧
      ∀ x, (twist n a).isOver (e x.1, x.2 + r x.1) = over a (!a) x := by
  rcases hn with rfl | rfl <;> cases a
  all_goals
    refine ⟨rfl, .ofBijective (place b) (place_bijective (by decide) b), rotation b, ?_, ?_⟩
    all_goals cases b <;> decide +kernel

/-- Joined in one of the two ways, the strings alternate only if their strands are twisted in
opposite ways. -/
theorem eq_not_of_alternates (hn : n = 3 ∨ n = 4) : ∀ u a b,
    Alternates (exchange (inner n ++ outer n u)) a b → b = !a := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- A map that is constant along the two strings. -/
theorem eq_ite_of_steps (hn : n = 3 ∨ n = 4) : ∀ g : Fin (n + 2) → Bool,
    (∀ p ∈ steps n, g p.2 = g p.1) → ∀ k, g k = if k ≤ 1 then g 0 else g 2 := by
  rcases hn with rfl | rfl <;> decide +kernel

/-- The labels of the ends at a crossing, from the label of one of them. -/
theorem isOver_add (D : PD) (c : D.Crossing) (i j : ZMod 4) :
    D.isOver (c, i + j) = (D.isOver (c, j) ^^ decide (i = 1 ∨ i = 3)) := by
  have key : ∀ g : ZMod 4 → Bool, (∀ j, g (j + 1) = !g j) →
      ∀ i j, g (i + j) = (g j ^^ decide (i = 1 ∨ i = 3)) := by decide
  exact key (fun j => D.isOver (c, j)) (D.isOver_rot c) i j

/-- The consecutive entries of a list. -/
theorem pair_infix_iff {α : Type*} {l : List α} {x y : α} :
    [x, y] <:+: l ↔ ∃ k, l[k]? = some x ∧ l[k + 1]? = some y := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, -, h⟩
    exact ⟨k, by simpa using h 0 (by simp), by simpa [add_comm] using h 1 (by simp)⟩
  · rintro ⟨k, h, h'⟩
    refine ⟨k, ?_, fun i hi => ?_⟩
    · have := (List.getElem?_eq_some_iff.1 h').1
      simp only [List.length_cons, List.length_nil]
      omega
    · simp only [List.length_cons, List.length_nil] at hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa using h
      · simpa [add_comm] using h'

/-- The crossings of a diagram with two twist regions, of which the first has two crossings, in the
order in which they lie in the two strings. -/
theorem HasTwistRegions.exists_equiv {D : PD} (h : HasTwistRegions D 2 n) :
    ∃ (e : Fin (n + 2) ≃ D.Crossing) (r : D.Crossing → ZMod 4),
      (∀ p ∈ steps n, D.edge (e p.1, r (e p.1)) = (e p.2, r (e p.2) + 3) ∧
        D.edge (e p.1, r (e p.1) + 1) = (e p.2, r (e p.2) + 2)) ∧
      ∀ d, IsBigon D d → ∃ p ∈ steps n,
        d = (e p.1, r (e p.1) + 1) ∨ d = (e p.2, r (e p.2) + 3) := by
  obtain ⟨-, l₁, l₂, ⟨-, hn₁, r₁, hc₁, hb₁⟩, ⟨-, hn₂, r₂, hc₂, hb₂⟩, hlen₁, rfl, hdis, hcov⟩ := h
  obtain ⟨a, a', rfl⟩ := List.length_eq_two.1 hlen₁
  let e : Fin (l₂.length + 2) ≃ D.Crossing := List.Nodup.getEquivOfForallMemList (a :: a' :: l₂)
    (List.nodup_append'.2 ⟨hn₁, hn₂, hdis⟩) fun c => List.mem_append.2 (hcov c)
  let r : D.Crossing → ZMod 4 := fun c => if c ∈ [a, a'] then r₁ c else r₂ c
  have h₁ : ∀ c ∈ [a, a'], r₁ c = r c := fun c hc => (if_pos hc).symm
  have h₂ : ∀ c ∈ l₂, r₂ c = r c := fun c hc => (if_neg fun h => hdis h hc).symm
  refine ⟨e, r, fun p hp => ?_, fun d hd => ?_⟩
  · have hs : [e p.1, e p.2] <:+: [a, a'] ∨ [e p.1, e p.2] <:+: l₂ := by
      simp only [steps, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hp
      obtain ⟨⟨_ | _ | k, hk⟩, hi, rfl⟩ := hp
      · exact Or.inl ⟨[], [], rfl⟩
      · simp at hi
      · exact Or.inr (pair_infix_iff.2
          ⟨k, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩)
    rcases hs with h | h
    · have := List.isChain_pair.1 (hc₁.infix h)
      rwa [h₁ _ (h.subset (by simp)), h₁ _ (h.subset (by simp))] at this
    · have := List.isChain_pair.1 (hc₂.infix h)
      rwa [h₂ _ (h.subset (by simp)), h₂ _ (h.subset (by simp))] at this
  · have hs : ∀ c c', [c, c'] <:+: [a, a'] ∨ [c, c'] <:+: l₂ →
        ∃ p ∈ steps l₂.length, e p.1 = c ∧ e p.2 = c' := by
      rintro c c' (h | h)
      · obtain ⟨k, h, h'⟩ := pair_infix_iff.1 h
        obtain rfl : k = 0 := by simpa using (List.getElem?_eq_some_iff.1 h').1
        exact ⟨_, List.mem_map_of_mem (a := 0) (by simp), Option.some.inj h, Option.some.inj h'⟩
      · obtain ⟨k, h, h'⟩ := pair_infix_iff.1 h
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 h'
        exact ⟨_, List.mem_map_of_mem (a := ⟨k + 2, by omega⟩) (by simp), rfl, rfl⟩
    rcases hcov d.1 with h | h
    · obtain ⟨c, c', hcc, h⟩ := hb₁ d hd h
      rw [h₁ _ (hcc.subset (by simp)), h₁ _ (hcc.subset (by simp))] at h
      obtain ⟨p, hp, rfl, rfl⟩ := hs _ _ (Or.inl hcc)
      exact ⟨p, hp, h⟩
    · obtain ⟨c, c', hcc, h⟩ := hb₂ d hd h
      rw [h₂ _ (hcc.subset (by simp)), h₂ _ (hcc.subset (by simp))] at h
      obtain ⟨p, hp, rfl, rfl⟩ := hs _ _ (Or.inr hcc)
      exact ⟨p, hp, h⟩

/-- **The diagram of the book is unique.**  An alternating diagram with exactly two twist regions,
of two and of three or four crossings, is that of `J(2, -3)` or `J(2, -4)` or its mirror image. -/
theorem iso_doubleTwistDiagram (hn : n = 3 ∨ n = 4) {D : PD} (hl : D.loops = 0)
    (ha : D.IsAlternating) (h : HasTwistRegions D 2 n) : ∃ a, D.Iso (twist n a) := by
  obtain ⟨e, r, hs, hb⟩ := h.exists_equiv
  let ψ : End n ≃ D.Dart :=
    { toFun := fun x => (e x.1, x.2 + r (e x.1))
      invFun := fun d => (e.symm d.1, d.2 - r d.1)
      left_inv := fun x => by simp
      right_inv := fun d => by simp }
  let σ : End n → End n := fun x => ψ.symm (D.edge (ψ x))
  have hσ : ∀ x, ψ (σ x) = D.edge (ψ x) := fun x => ψ.apply_symm_apply _
  have h2 : ∀ x, σ (σ x) = x := fun x => by
    apply ψ.injective
    rw [hσ, hσ, D.edge_edge]
  have h1 : ∀ x, σ x ≠ x := fun x hx => D.edge_ne (ψ x) (by rw [← hσ, hx])
  have hin : ∀ p ∈ inner n, σ p.1 = p.2 ∧ σ p.2 = p.1 := by
    suffices h : ∀ p ∈ inner n, σ p.1 = p.2 from fun p hp => ⟨h p hp, by rw [← h p hp, h2]⟩
    intro p hp
    apply ψ.injective
    rw [hσ]
    obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simpa [ψ, add_comm] using (hs q hq).1
    · simpa [ψ, add_comm] using (hs q hq).2
  -- the other darts are joined in pairs
  have hfree : ∀ x ∈ free n, σ x ∈ free n := fun x hx => by
    refine (mem_free_or hn (σ x)).resolve_right ?_
    rintro ⟨p, hp, h | h⟩
    · refine (notMem_free hn p hp).2 ?_
      rwa [← (hin p hp).1, ← h, h2]
    · refine (notMem_free hn p hp).1 ?_
      rwa [← (hin p hp).2, ← h, h2]
  obtain ⟨m, hm, hm1, hm2⟩ := exists_mem_pairings h2 h1 4 (free n) (by simp [free])
    (by rcases hn with rfl | rfl <;> decide) hfree
  have hex : exchange (inner n ++ m) = σ := funext fun x => by
    refine exchange_eq (fun p hp => (List.mem_append.1 hp).elim (hin p) (hm1 p)) ?_
    rcases mem_free_or hn x with hx | ⟨p, hp, h⟩
    · obtain ⟨p, hp, h⟩ := hm2 x hx
      exact ⟨p, List.mem_append_right _ hp, h⟩
    · exact ⟨p, List.mem_append_left _ hp, h⟩
  -- over and under
  let f : End n → Bool := fun x => D.isOver (ψ x)
  have hf : ∀ x, f (σ x) = !f x := fun x => by
    change D.isOver (ψ (σ x)) = _
    rw [hσ]
    exact ha _
  have hf' : ∀ k i, f (k, i) = (f (k, 0) ^^ decide (i = 1 ∨ i = 3)) := fun k i => by
    change D.isOver (e k, i + r (e k)) = (D.isOver (e k, 0 + r (e k)) ^^ _)
    rw [isOver_add, zero_add]
  have hover : f = over (f (0, 0)) (f (2, 0)) := funext fun x => by
    rw [← Prod.mk.eta (p := x), hf', over]
    congr 1
    refine eq_ite_of_steps hn (fun k => f (k, 0)) (fun p hp => ?_) x.1
    have h3 := hf (p.1, 0)
    rw [(hin ((p.1, 0), (p.2, 3)) (List.mem_flatMap.2 ⟨p, hp, by simp⟩)).1, hf' p.2 3] at h3
    simpa using h3
  have halt : Alternates σ (f (0, 0)) (f (2, 0)) := fun x => by
    rw [← hover]
    exact hf x
  -- the regions
  have hturn : ∀ x, ψ (turn x) = D.rot (ψ x) := fun x => Prod.ext rfl (add_right_comm _ _ _)
  have hre : Reduced σ := fun x hx => h.1 (ψ x) (by rw [← hσ, ← hturn, hx])
  have hmax : Maximal σ := fun x hx hx' => by
    obtain ⟨p, hp, h⟩ := hb (ψ x) ⟨by rw [← hσ, ← hturn, ← hσ, ← hturn, hx], fun h => hx' <| by
      rw [← hσ] at h
      exact e.injective h⟩
    exact ⟨p, hp, h.imp (fun h => ψ.injective (h.trans (Prod.ext rfl (add_comm _ _))))
      fun h => ψ.injective (h.trans (Prod.ext rfl (add_comm _ _)))⟩
  have hψ : ∀ c i, ψ (e.symm c, i + -r c) = (c, i) := fun c i => by simp [ψ]
  have hσ' : ∀ c i, σ (e.symm c, i + -r c) =
      (e.symm (D.edge (c, i)).1, (D.edge (c, i)).2 + -r (D.edge (c, i)).1) := fun c i => by
    apply ψ.injective
    rw [hσ, hψ, hψ]
  have hplanar : IsPlanarPairing σ := ⟨h2, planar_of_relabel D.edge_edge h2 e.symm (fun c => -r c)
    hσ' ((isPlanarPairing_iff D.edge_edge).1 D.planar.out)⟩
  obtain ⟨u, rfl⟩ := (eq_outer_or_eq_crossed hn m hm (by rw [hex]; exact ⟨_, _, halt⟩)
    (by rw [hex]; exact hre) (by rw [hex]; exact hmax)).resolve_right fun ⟨s, hs⟩ =>
      not_isPlanarPairing_crossed hn s (by rwa [← hs, hex])
  have hne : f (2, 0) = !f (0, 0) := eq_not_of_alternates hn u _ _ (by rwa [hex])
  obtain ⟨hl', e', r', he, ho⟩ := exists_relabel hn u (f (0, 0))
  rw [hex] at he
  refine ⟨f (0, 0), hl.trans hl'.symm, e.symm.trans e', fun c => -r c + r' (e.symm c),
    fun c i => ?_, fun c i => ?_⟩
  · have := he (e.symm c, i + -r c)
    rw [hσ'] at this
    simpa [add_assoc] using this
  · have := ho (e.symm c, i + -r c)
    rw [← hne, ← hover] at this
    simpa [add_assoc, f, hψ] using this

/-- The diagrams of `J(2, -3)` and `J(2, -4)` and their mirror images are alternating and have
exactly two twist regions, of two and of three or four crossings. -/
theorem hasTwistRegions_twist (hn : n = 3 ∨ n = 4) (a : Bool) :
    (twist n a).IsAlternating ∧ HasTwistRegions (twist n a) 2 n := by
  rcases hn with rfl | rfl <;> cases a
  iterate 2 exact ⟨by decide +kernel, by decide +kernel, [⟨3, by decide⟩, ⟨4, by decide⟩],
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
    ⟨by decide, by decide, fun _ => 3, by decide +kernel, by decide +kernel⟩,
    ⟨by decide, by decide, fun _ => 2, by decide +kernel, by decide +kernel⟩, rfl, rfl,
    by unfold List.Disjoint; decide, by decide⟩
  iterate 2 exact ⟨by decide +kernel, by decide +kernel, [⟨4, by decide⟩, ⟨5, by decide⟩],
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩],
    ⟨by decide, by decide, fun _ => 3, by decide +kernel, by decide +kernel⟩,
    ⟨by decide, by decide, fun _ => 2, by decide +kernel, by decide +kernel⟩, rfl, rfl,
    by unfold List.Disjoint; decide, by decide⟩

/-- A knot has an alternating diagram with exactly two twist regions, of two and of three or four
crossings, exactly if it is the double twist knot `J(2, -3)` or `J(2, -4)` or its mirror image. -/
theorem isDoubleTwist_or_iff (hn : n = 3 ∨ n = 4)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsDoubleTwist 2 (-n) K ∨ IsDoubleTwist (-2) n K ↔ ∃ (D : PD) (o : D.Orientation),
      D.IsDiagramOfSphere o K ∧ D.IsAlternating ∧ HasTwistRegions D 2 n := by
  constructor
  · rintro (⟨o, h⟩ | ⟨o, h⟩)
    · exact ⟨_, o, h, hasTwistRegions_twist hn true⟩
    · exact ⟨_, o, h, hasTwistRegions_twist hn false⟩
  · rintro ⟨D, o, ⟨L, hL, P, hD, hP⟩, ha, h⟩
    have h0 : D.loops = 0 := by
      obtain ⟨-, l₁, l₂, -, -, hl, -⟩ := h
      obtain ⟨a, -⟩ := List.length_eq_two.1 hl
      exact D.loops_eq_zero_of_numComponents_eq_one hD.numComponents_eq a.pos
    obtain ⟨a, hi⟩ := iso_doubleTwistDiagram hn h0 ha h
    obtain ⟨o', ho'⟩ := hD.of_iso hi
    cases a
    · exact Or.inr ⟨o', L, hL, P, ho', hP⟩
    · exact Or.inl ⟨o', L, hL, P, ho', hP⟩

/-- **The definition of the book.**  A knot is the knot `5_2` exactly if it has an alternating
diagram with exactly two twist regions, of two and of three crossings. -/
theorem isFiveTwo_iff (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsFiveTwo K ↔ ∃ (D : PD) (o : D.Orientation),
      D.IsDiagramOfSphere o K ∧ D.IsAlternating ∧ HasTwistRegions D 2 3 :=
  isDoubleTwist_or_iff (Or.inl rfl) K

/-- **The definition of the book.**  A knot is the knot `6_1` exactly if it has an alternating
diagram with exactly two twist regions, of two and of four crossings. -/
theorem isSixOne_iff (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSixOne K ↔ ∃ (D : PD) (o : D.Orientation),
      D.IsDiagramOfSphere o K ∧ D.IsAlternating ∧ HasTwistRegions D 2 4 :=
  isDoubleTwist_or_iff (Or.inr rfl) K

end Checks.TwistRegions
