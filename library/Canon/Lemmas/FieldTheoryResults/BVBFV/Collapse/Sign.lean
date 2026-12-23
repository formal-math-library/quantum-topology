/-
The sign of a collapsing subgraph in terms of the order of its insertions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.HalfEdges
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Graphs

/-!
# The sign of a collapsing subgraph

The sign of a collapsing subgraph brings the action into the order coefficients, edges, integral
over the fibre, composite fields, leaves.  The order by `BVBFV.collapsedRank` has the composite
fields before the edges and no place for the integral.

## Main results

* `FieldTheoryResults.BVBFV.sign_eq`: the two signs differ by that of moving the composite fields past the
  edges and the integral, and the integral past the leaves.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Lists

variable {α : Type}

/-- A list without duplicates is in the order of the indices of its entries. -/
theorem pairwise_idxOf [DecidableEq α] {L : List α} (h : L.Nodup) :
    L.Pairwise fun a b => L.idxOf a < L.idxOf b :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    rwa [h.idxOf_getElem, h.idxOf_getElem]

/-- The sign of bringing factors into another order, by way of a third one in which they are sorted
by a key. -/
theorem reorderingSign_eq {β : Type*} [LinearOrder β] (deg : α → ℤ) (key : α → β)
    {L L' L'' : List α} (h : L.Perm L') (h' : L.Perm L'')
    (hs : L'.Pairwise fun a b => key a < key b) :
    reorderingSign deg L L'' = sortingSign (keyed deg key L) * reorderingSign deg L' L'' := by
  classical
  have hn : L'.Nodup := hs.imp fun h e => h.ne (congrArg key e)
  have hn'' : L''.Nodup := (h'.symm.trans h).nodup_iff.2 hn
  have e := sortingSign_perm deg (f := fun a => L''.idxOf a) h ((h'.map _).nodup_iff.2
    (List.pairwise_map.2 ((pairwise_idxOf hn'').imp ne_of_lt)))
    ((h.map _).nodup_iff.2 (List.pairwise_map.2 (hs.imp ne_of_lt))) (hs.imp le_of_lt)
  unfold reorderingSign
  convert e

/-- Moving the last factor `x` past `d` and then `b` past `c` and `x`. -/
theorem sortingSign_blocks {β : Type*} [LinearOrder β] (a b c d : List (ℤ × β)) (x : ℤ × β)
    (h : (a ++ c ++ x :: b ++ d).Pairwise fun y z => y.2 < z.2) :
    sortingSign (a ++ b ++ c ++ d ++ [x]) =
      (degreeTotal b * (degreeTotal c + x.1) + degreeTotal d * x.1).negOnePow := by
  have h1 := sortingSign_swap_blocks (a ++ b ++ c) d [x] [] fun y hy z hz => by
    obtain rfl := List.mem_singleton.1 hz
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h
    exact (h.2.2 z (Or.inr (Or.inl rfl)) y hy).ne
  have h2 := sortingSign_swap_blocks a b (c ++ [x]) d fun y hy z hz => by
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h
    rcases List.mem_append.1 hz with hz | hz
    · exact (h.1.2.2 z (Or.inr hz) y (Or.inr hy)).ne
    · obtain rfl := List.mem_singleton.1 hz
      exact (h.1.2.1.1 y hy).ne
  have h3 : sortingSign (a ++ (c ++ [x] ++ (b ++ d))) = 1 :=
    sortingSign_eq_one (by simpa using h.imp le_of_lt)
  simp only [List.append_nil, List.append_assoc] at h1 h2 h3 ⊢
  rw [h1, h2, h3, mul_one, ← Int.negOnePow_add, degreeTotal_append]
  congr 1
  simp [degreeTotal]
  ring

/-- The sign of an order of the action in which the factors `b` come after `c` and `x`, by way of
the order by a key in which `b` comes before `c` and `x` is the last factor. -/
theorem reorderingSign_blocks {β : Type*} [LinearOrder β] (deg : α → ℤ) (key : α → β)
    {L a b c d : List α} {x : α} (h : L.Perm (a ++ b ++ c ++ d ++ [x]))
    (hs : (a ++ b ++ c ++ d ++ [x]).Pairwise fun y z => key y < key z) :
    reorderingSign deg L (a ++ c ++ x :: b ++ d) = sortingSign (keyed deg key L) *
      ((b.map deg).sum * ((c.map deg).sum + deg x) + (d.map deg).sum * deg x).negOnePow := by
  classical
  have hp : (a ++ b ++ c ++ d ++ [x]).Perm (a ++ c ++ x :: b ++ d) :=
    List.perm_iff_count.2 fun y => by
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
  have hn : (a ++ c ++ x :: b ++ d).Nodup :=
    hp.nodup_iff.1 (hs.imp fun h e => h.ne (congrArg key e))
  rw [reorderingSign_eq deg key h (h.trans hp) hs]
  have hk : ((a ++ c ++ x :: b ++ d).map fun y => (deg y, (a ++ c ++ x :: b ++ d).idxOf y)).Pairwise
      fun y z => y.2 < z.2 := List.pairwise_map.2 (pairwise_idxOf hn)
  simp only [List.map_append, List.map_cons] at hk
  have h1 := sortingSign_blocks _ _ _ _ _ hk
  unfold reorderingSign
  simp only [List.map_append, List.map_cons, List.map_nil] at h1 ⊢
  refine congrArg (_ * ·) (Eq.trans ?_ (h1.trans ?_))
  · congr!
  · simp [degreeTotal, Function.comp_def]

/-- The halves of the edges, listed at one of their ends. -/
theorem flatMap_edges {H β : Type*} (p : H → Option H) (left : H → Bool) (f : H → β) (L : List H) :
    ((L.filterMap fun h => if left h then (p h).map fun h' => (h, h') else none).flatMap
        fun e => [f e.1, f e.2]) =
      (L.filter fun h => (p h).isSome && left h).flatMap fun h => f h :: ((p h).map f).toList := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    rcases hp : p h with - | h' <;> rcases hl : left h with - | - <;> simp [hp, hl, ih]

/-- The degrees of pairs of a given total degree. -/
theorem sum_flatMap_pair {H : Type*} (deg : H → ℤ) (d : ℤ) {L : List (H × H)}
    (h : ∀ e ∈ L, deg e.1 + deg e.2 = d) :
    ((L.flatMap fun e => [e.1, e.2]).map deg).sum = d * L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := h e List.mem_cons_self
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ih, List.length_cons]
    push_cast
    linear_combination he

end Lists

section Graph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool}
  {S : List (G.variables ι).Point} {k : ℕ} (Γ : CollapsingGraph V inA k (blockWord S))

/-- **The sign of a collapsing subgraph** in terms of the order of its insertions. -/
theorem sign_eq (hS : IsOnPart G inA S) :
    Γ.sign = sortingSign (actionOrder V.toInteraction G Γ.monomial S
        (collapsedRank V.toInteraction G Γ.monomial S Γ.partner HalfEdge.position)) *
      ((∑ b, compositeDegree n inA (blockWord S b).length) * (n * Γ.edges.length - Γ.fibreDim) -
        (Γ.leaves.map fun h => fieldDegree n h.field).sum * Γ.fibreDim).negOnePow *
      (n * (1 + Γ.edges.length + Γ.derivatives) : ℤ).negOnePow *
      (∏ b, wordSign n inA (blockWord S b).length) * wordSign n inA Γ.word.length := by
  let Q : BVBFV.HalfEdge V.toInteraction G Γ.monomial S →
    Option (BVBFV.HalfEdge V.toInteraction G Γ.monomial S) := Γ.partner
  have hQ : IsJoining V.toInteraction G Γ.monomial S Q := (isCollapsedGraph_partner hS Γ).1
  let φ : GraphSlot V.toInteraction G Γ.monomial S → Γ.ActionFactor := some
  let key : Γ.ActionFactor → WithTop ℕ := fun x =>
    x.elim ⊤ fun z : GraphSlot V.toInteraction G Γ.monomial S => (subgraphKey Q z : WithTop ℕ)
  -- the order by rank, with the integral at the end
  have hitems : (subgraphItems Q ++ subgraphExternals Q).map φ ++ [none] =
      (List.finRange (k + 1)).map (some ∘ Sum.inl ∘ Sum.inl) ++
        (List.finRange _).map (some ∘ Sum.inl ∘ Sum.inr) ++
        (Γ.edges.flatMap fun e => [some (Sum.inr e.1), some (Sum.inr e.2)]) ++
        Γ.leaves.map (some ∘ Sum.inr) ++ [none] := by
    simp only [subgraphItems, subgraphFactorSlots, subgraphExternals, List.flatMap_append,
      List.map_append, List.flatMap_map, subgraphBlock, ← List.map_eq_flatMap, List.map_map]
    refine congrArg (· ++ [none]) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_)
    · have h := flatMap_edges Γ.partner (fun h => h.field.isLeft)
        (fun h => (some (Sum.inr h) : Γ.ActionFactor)) Γ.halfEdges
      refine Eq.trans ?_ h.symm
      rw [List.map_flatMap, halfEdges_eq]
      refine Eq.trans ?_ (congrArg (List.flatMap _) (List.filter_congr fun g _ => congrArg
        (fun z : ι ⊕ ι => (Γ.partner g).isSome && z.isLeft) (field_toInsertion hS g)))
      refine List.flatMap_congr fun g _ => ?_
      change φ _ :: List.map φ (Option.map _ (Γ.partner g)).toList = _
      rcases Γ.partner g with - | g' <;> rfl
    · rw [leaves_eq]
      rfl
  have h := reorderingSign_blocks Γ.factorDegree key
    (L := (actionSlots V.toInteraction G Γ.monomial S).map φ ++ [none])
    (a := (List.finRange (k + 1)).map (some ∘ Sum.inl ∘ Sum.inl))
    (b := (List.finRange _).map (some ∘ Sum.inl ∘ Sum.inr))
    (c := Γ.edges.flatMap fun e => [some (Sum.inr e.1), some (Sum.inr e.2)])
    (d := Γ.leaves.map (some ∘ Sum.inr)) (x := none)
    (hitems ▸ ((subgraphItems_append_perm hQ).map φ).append_right _) (by
      rw [← hitems, List.pairwise_append, List.pairwise_map]
      refine ⟨(pairwise_subgraphKey hQ).imp fun h => WithTop.coe_lt_coe.2 h,
        List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
      obtain rfl := List.mem_singleton.1 hz
      exact WithTop.coe_lt_top _)
  have hL : ((((List.finRange (k + 1)).map Sum.inl ++
      (List.finRange _).map Sum.inr).flatMap fun a => some (Sum.inl a) ::
        (FeynmanGraph.halfEdgesAt V Γ.monomial (fun b => (inA, blockWord S b)) a).map
          (some ∘ Sum.inr)) ++ [none] : List Γ.ActionFactor) =
      (actionSlots V.toInteraction G Γ.monomial S).map φ ++ [none] := by
    simp only [actionSlots, List.flatMap_append, List.flatMap_map, List.map_append,
      List.map_flatMap, List.map_cons, List.map_map]
    rfl
  have hedges : ((Γ.edges.flatMap fun e => [some (Sum.inr e.1), some (Sum.inr e.2)]).map
      Γ.factorDegree).sum = n * Γ.edges.length := by
    refine Eq.trans ?_ (sum_flatMap_pair (fun h => fieldDegree n (FeynmanGraph.HalfEdge.field h)) n
      fun e he => ?_)
    · simp only [List.map_flatMap]
      rfl
    · rw [Γ.field_partner (FeynmanGraph.partner_of_mem_edges he).1]
      rcases e.1.field with i | i <;> simp [fieldDegree]
  have hkey : sortingSign (keyed Γ.factorDegree key
      ((actionSlots V.toInteraction G Γ.monomial S).map φ ++ [none])) =
      sortingSign (actionOrder V.toInteraction G Γ.monomial S
        (collapsedRank V.toInteraction G Γ.monomial S Γ.partner HalfEdge.position)) := by
    have hk : keyed Γ.factorDegree key
        ((actionSlots V.toInteraction G Γ.monomial S).map φ ++ [none]) =
        keyed slotItemDegree (fun z => (subgraphKey Q z : WithTop ℕ))
          (actionSlots V.toInteraction G Γ.monomial S) ++ [(-(Γ.fibreDim : ℤ), ⊤)] := by
      simp only [keyed, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun z _ => Prod.ext ?_ rfl) rfl
      rcases z with (v | b) | g
      · rfl
      · exact (congrArg (fun b' => compositeDegree n b' (blockWord S b).length)
          (blockAt_fst hS b)).symm
      · exact congrArg (fieldDegree n) (field_toInsertion hS g).symm
    rw [hk, sortingSign_append, crossParity_eq_zero fun x _ y hy => by
      obtain rfl := List.mem_singleton.1 hy
      exact le_top, sortingSign_eq_one (List.pairwise_singleton _ _), Int.negOnePow_zero, mul_one,
      mul_one]
    exact (sortingSign_congr_key (g := subgraphKey Q) _ _ fun _ _ _ _ => WithTop.coe_lt_coe).trans
      (congrArg sortingSign (actionOrder_eq_keyed _).symm)
  rw [CollapsingGraph.sign, hL, h, hedges, hkey]
  refine congrArg (· * _) (congrArg (· * _) (congrArg (· * _) (congrArg (_ * ·)
    (congrArg Int.negOnePow ?_))))
  have hring : ∀ a b c d : ℤ, a * (b + -c) + d * -c = a * (b - c) - d * c := by
    intros
    ring
  simp only [List.map_map, Fin.sum_univ_def]
  exact hring _ _ _ _

end Graph

end FieldTheoryResults.BVBFV
