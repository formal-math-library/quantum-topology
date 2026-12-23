/-
No wire of a diagram closes up to a loop.
-/
import Canon.Lemmas.Autonomous.NoLoop
import Canon.Lemmas.Autonomous.Sweep.Bridge
import Canon.Lemmas.Autonomous.Sweep.Comp
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Finite.List

/-!
# No wire closes up to a loop

Along a wire of a diagram the winding number changes by one at every turning point, up at a
counterclockwise turn and down at a clockwise one, so it would change by two along a closed
wire.  Here this is read off the sweep of the diagram:

* `Autonomous.Diagram.edges_eq_nil_of_boxes_eq_nil`: a diagram without boxes, inputs and outputs
  has no edges.  Its sweep is a word of cups and caps from the empty sequence to itself, which is
  empty; so the diagram has no turning point, and a wire without turning points runs on to a
  side of the rectangle.
* `Autonomous.Diagram.not_exists_chain`: no diagram has an infinite sequence of edges in which
  every edge ends, away from the boxes, where the next one starts.  The edges of such a sequence
  that occur again and again would form a diagram of closed wires alone.
* `Autonomous.Diagram.eq_of_dom_cod_singleton`: a diagram without boxes with one input and one
  output has the same wire at both, so none leads from a wire to its double dual.
-/

namespace Autonomous

universe u

open WordCat

namespace WordCat

variable {T : Sig.{u}}

/-- The generators of the slabs of a word given by positions and generators are the given
generators. -/
theorem gen_mem_of_mem_foldWord {l : List (ℕ × Gen T)} {X : List T.Label} {s : Slab T}
    (h : s ∈ foldWord X l) : s.gen ∈ l.map Prod.snd := by
  induction l generalizing X with
  | nil => simp [foldWord] at h
  | cons a l ih =>
    obtain ⟨k, g⟩ := a
    simp only [foldWord, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- A word given by positions and generators is empty only if no generator is given. -/
theorem eq_nil_of_foldWord_eq_nil {l : List (ℕ × Gen T)} {X : List T.Label}
    (h : foldWord X l = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => simp [foldWord] at h

end WordCat

variable {S : Signature.{u}}

/-- A configuration without boxes has no box among its generators. -/
theorem genAt_nil_ne_box (ν : Edge S.Obj → ℤ) (es : List (Edge S.Obj)) (p : ℝ × ℝ) (f : S.Mor) :
    genAt ν es ([] : List ((ℝ × ℝ) × S.Mor)) p ≠ some (Gen.box f) := by
  unfold genAt
  simp only [List.find?_nil]
  split
  · split_ifs <;> simp
  · simp

namespace Diagram

/-- The sweep of a diagram without boxes has no slab of a box. -/
theorem gen_ne_box_of_mem_sweep (D : Diagram S) (hb : D.boxes = []) {s : Slab S.wordSig}
    (hs : s ∈ D.sweep) (f : S.Mor) : s.gen ≠ Gen.box f := by
  intro hf
  have h1 := gen_mem_of_mem_foldWord hs
  obtain ⟨a, ha, hag⟩ := List.mem_map.1 h1
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 ha
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [hb] at hg
  exact genAt_nil_ne_box _ _ _ f (hg.trans (congrArg some (hag.trans hf)))

/-- A diagram without boxes, inputs and outputs has no turning point: its sweep is a word of
cups and caps from the empty sequence to itself. -/
theorem not_isTurn_of_boxes_eq_nil (D : Diagram S) (hb : D.boxes = []) (hi : D.ins = [])
    (ho : D.outs = []) (p : ℝ × ℝ) : ¬ D.IsTurn p := by
  intro hp
  have hd : ∀ y : S.wordSig.Label, S.wordSig.dual (S.wordSig.dual y) ≠ y := by
    intro y hy
    have h2 : y.2 + 1 + 1 = y.2 := congrArg Prod.snd hy
    omega
  have hw : IsPath (S := S.wordSig) [] D.sweep [] := by
    have h := D.isPath_sweep
    have h1 : D.dom = [] := by simp [Diagram.dom, hi]
    have h2 : D.cod = [] := by simp [Diagram.cod, ho]
    rwa [h1, h2] at h
  have h0 : D.sweep = [] :=
    hw.eq_nil_of_forall_ne_box hd fun s hs f => D.gen_ne_box_of_mem_sweep hb hs f
  have h1 : skel 0 Edge.num D.edges D.boxes = [] := eq_nil_of_foldWord_eq_nil h0
  have h2 : p ∈ D.events := (D.mem_events p).2 (Or.inr hp)
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (Autonomous.mem_events.1 h2)
  have h3 : (Autonomous.above 0 D.edges p, g) ∈ skel 0 Edge.num D.edges D.boxes :=
    List.mem_filterMap.2 ⟨p, h2, by rw [hg]; rfl⟩
  rw [h1] at h3
  exact absurd h3 List.not_mem_nil

/-- A vector runs forward exactly when its end comes after its start in the lexicographic
order of the plane. -/
theorem forward_sub_iff (p q : ℝ × ℝ) : Forward (q - p) ↔ toLex p < toLex q := by
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [Forward, Prod.fst_sub, Prod.snd_sub, sub_pos]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sub_eq_zero.1 h).symm, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨sub_eq_zero.2 h.symm, h'⟩

/-- A diagram without boxes, inputs and outputs has no edges: closed wires alone do not make a
diagram. -/
theorem edges_eq_nil_of_boxes_eq_nil (D : Diagram S) (hb : D.boxes = []) (hi : D.ins = [])
    (ho : D.outs = []) : D.edges = [] := by
  classical
  by_contra hne
  have hbox : ∀ p : ℝ × ℝ, p ∉ D.boxes.map Prod.fst := fun p => by simp [hb]
  have hint : ∀ e ∈ D.edges, D.left < e.tgt.1 ∧ e.tgt.1 < D.right := by
    intro e he
    obtain ⟨h1, h2, -, -⟩ := D.edge_mem e he e.tgt (Or.inr rfl)
    refine ⟨lt_of_le_of_ne h1 fun h => ?_, lt_of_le_of_ne h2 fun h => ?_⟩
    · have := (D.edge_ins e he e.tgt (Or.inr rfl) h.symm).1
      rw [hi] at this
      exact absurd this List.not_mem_nil
    · have := (D.edge_outs e he e.tgt (Or.inr rfl) h).1
      rw [ho] at this
      exact absurd this List.not_mem_nil
  have hnext : ∀ e ∈ D.edges, ∃ e' ∈ D.edges, e'.src = e.tgt ∧ e'.num = e.num := by
    intro e he
    obtain ⟨e', he', hs, -, -⟩ := D.joint_tgt e he (hint e he).1 (hint e he).2 (hbox _)
    refine ⟨e', he', hs, ?_⟩
    by_contra hnum
    exact D.not_isTurn_of_boxes_eq_nil hb hi ho e.tgt
      ⟨hbox _, e, he, e', he', rfl, hs, fun h => hnum h.symm⟩
  by_cases hev : ∃ e ∈ D.edges, Even e.num
  · obtain ⟨e, he, hen⟩ := hev
    obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image
      (D.edges.toFinset.filter fun e => Even e.num) (fun e => toLex e.tgt)
      ⟨e, Finset.mem_filter.2 ⟨List.mem_toFinset.2 he, hen⟩⟩
    obtain ⟨he₀, hen₀⟩ := Finset.mem_filter.1 he₀
    rw [List.mem_toFinset] at he₀
    obtain ⟨e', he', hs, hn⟩ := hnext e₀ he₀
    have hen' : Even e'.num := hn ▸ hen₀
    have h1 := hmax e' (Finset.mem_filter.2 ⟨List.mem_toFinset.2 he', hen'⟩)
    rcases D.edge_runs e' he' with ⟨-, hf⟩ | ⟨ho', -⟩
    · have h2 := (forward_sub_iff _ _).1 hf
      rw [hs] at h2
      exact absurd h1 (not_le.2 h2)
    · exact absurd hen' (Int.not_even_iff_odd.2 ho')
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image D.edges.toFinset (fun e => toLex e.tgt)
      ⟨e, List.mem_toFinset.2 he⟩
    rw [List.mem_toFinset] at he₀
    obtain ⟨e', he', hs, -⟩ := hnext e₀ he₀
    have h1 := hmin e' (List.mem_toFinset.2 he')
    rcases D.edge_runs e' he' with ⟨hen', -⟩ | ⟨-, hf⟩
    · exact hev ⟨e', he', hen'⟩
    · have h2 := (forward_sub_iff _ _).1 (by simpa using hf : Forward (e'.src - e'.tgt))
      rw [hs] at h2
      exact absurd h1 (not_le.2 h2)

/-- No wire of a diagram runs on for ever, and so no wire closes up to a loop: there is no
infinite sequence of edges of the diagram in which every edge ends, away from the boxes, where
the next one starts. -/
theorem not_exists_chain (D : Diagram S) :
    ¬ ∃ c : ℕ → Edge S.Obj, ∀ k, c k ∈ D.edges ∧ (c k).tgt = (c (k + 1)).src ∧
      (c k).tgt ∉ D.boxes.map Prod.fst := by
  classical
  rintro ⟨c, hc⟩
  have hninj : ¬ Function.Injective c := fun hinj =>
    Set.infinite_of_injective_forall_mem hinj (fun k => (hc k).1) (List.finite_toSet D.edges)
  obtain ⟨i, j, hij, hlt⟩ : ∃ i j, c i = c j ∧ i < j := by
    simp only [Function.Injective, not_forall] at hninj
    obtain ⟨a, b, hab, hne⟩ := hninj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, hab, h⟩
    · exact ⟨b, a, hab.symm, h⟩
  have hpred : ∀ k, i ≤ k → ∃ m, i ≤ m ∧ (c m).tgt = (c k).src := by
    intro k hk
    rcases hk.eq_or_lt with rfl | hk'
    · refine ⟨j - 1, by omega, ?_⟩
      have h := (hc (j - 1)).2.1
      rwa [show j - 1 + 1 = j by omega, ← hij] at h
    · refine ⟨k - 1, by omega, ?_⟩
      have h := (hc (k - 1)).2.1
      rwa [show k - 1 + 1 = k by omega] at h
  have hmem : ∀ e, e ∈ D.edges.filter (fun e => ∃ k, i ≤ k ∧ e = c k) ↔
      e ∈ D.edges ∧ ∃ k, i ≤ k ∧ e = c k := fun e => by simp
  let D' : Diagram S :=
    { left := D.left
      right := D.right
      bottom := D.bottom
      top := D.top
      edges := D.edges.filter fun e => ∃ k, i ≤ k ∧ e = c k
      boxes := []
      ins := []
      outs := []
      left_lt_right := D.left_lt_right
      bottom_lt_top := D.bottom_lt_top
      edges_nodup := D.edges_nodup.filter _
      boxes_nodup := List.nodup_nil
      edge_ne := fun e he => D.edge_ne e ((hmem e).1 he).1
      edge_runs := fun e he => D.edge_runs e ((hmem e).1 he).1
      edge_mem := fun e he => D.edge_mem e ((hmem e).1 he).1
      box_mem := fun b hb => absurd hb List.not_mem_nil
      planar := fun e he e' he' => D.planar e ((hmem e).1 he).1 e' ((hmem e').1 he').1
      box_planar := fun b hb => absurd hb List.not_mem_nil
      joint_tgt := fun e he h1 h2 _ => by
        obtain ⟨-, k, hk, rfl⟩ := (hmem e).1 he
        obtain ⟨e', he', hs, ho, ht⟩ := D.joint_tgt (c k) (hc k).1 h1 h2 (hc k).2.2
        obtain rfl : e' = c (k + 1) :=
          D.src_inj e' he' (c (k + 1)) (hc (k + 1)).1 (hs.trans (hc k).2.1)
            (by rw [hs]; exact (hc k).2.2)
        exact ⟨c (k + 1), (hmem _).2 ⟨(hc (k + 1)).1, k + 1, by omega, rfl⟩, hs, ho, ht⟩
      joint_src := fun e he _ _ _ => by
        obtain ⟨-, k, hk, rfl⟩ := (hmem e).1 he
        obtain ⟨m, hm, h⟩ := hpred k hk
        exact ⟨c m, (hmem _).2 ⟨(hc m).1, m, hm, rfl⟩, h⟩
      tgt_inj := fun e he e' he' h _ => by
        obtain ⟨h1, k, -, rfl⟩ := (hmem e).1 he
        exact D.tgt_inj (c k) h1 e' ((hmem e').1 he').1 h (hc k).2.2
      src_inj := fun e he e' he' h _ => by
        obtain ⟨h1, k, hk, rfl⟩ := (hmem e).1 he
        obtain ⟨m, -, hm⟩ := hpred k hk
        exact D.src_inj (c k) h1 e' ((hmem e').1 he').1 h (hm ▸ (hc m).2.2)
      joint_mem := fun e he e' he' h => D.joint_mem e ((hmem e).1 he).1 e' ((hmem e').1 he').1 h
      ins_sorted := List.Pairwise.nil
      outs_sorted := List.Pairwise.nil
      ins_edge := fun x hx => absurd hx List.not_mem_nil
      outs_edge := fun x hx => absurd hx List.not_mem_nil
      edge_ins := fun e he p hp hl => by
        exfalso
        obtain ⟨-, k, hk, rfl⟩ := (hmem e).1 he
        rcases hp with rfl | rfl
        · obtain ⟨m, -, hm⟩ := hpred k hk
          have h := (D.joint_mem (c m) (hc m).1 (c k) (hc k).1 hm).1
          rw [hm, hl] at h
          exact lt_irrefl _ h
        · have h := (D.joint_mem (c k) (hc k).1 (c (k + 1)) (hc (k + 1)).1 (hc k).2.1).1
          rw [hl] at h
          exact lt_irrefl _ h
      edge_outs := fun e he p hp hr => by
        exfalso
        obtain ⟨-, k, hk, rfl⟩ := (hmem e).1 he
        rcases hp with rfl | rfl
        · obtain ⟨m, -, hm⟩ := hpred k hk
          have h := (D.joint_mem (c m) (hc m).1 (c k) (hc k).1 hm).2
          rw [hm, hr] at h
          exact lt_irrefl _ h
        · have h := (D.joint_mem (c k) (hc k).1 (c (k + 1)) (hc (k + 1)).1 (hc k).2.1).2
          rw [hr] at h
          exact lt_irrefl _ h
      box_side := fun b hb => absurd hb List.not_mem_nil
      box_dom := fun b hb => absurd hb List.not_mem_nil
      box_cod := fun b hb => absurd hb List.not_mem_nil }
  have h0 : D'.edges = [] := D'.edges_eq_nil_of_boxes_eq_nil rfl rfl rfl
  have h1 : c i ∈ D'.edges := (hmem _).2 ⟨(hc i).1, i, le_rfl, rfl⟩
  rw [h0] at h1
  exact absurd h1 List.not_mem_nil

/-- A diagram without boxes with one input and one output has the same wire at both: no wire
without a box joins a wire on the left side to its double dual on the right side. -/
theorem eq_of_dom_cod_singleton (D : Diagram S) (hb : D.boxes = []) {x y : S.Obj × ℤ}
    (hx : D.dom = [x]) (hy : D.cod = [y]) : x = y := by
  have hd : ∀ y : S.wordSig.Label, S.wordSig.dual (S.wordSig.dual y) ≠ y := by
    intro y hy
    have h2 : y.2 + 1 + 1 = y.2 := congrArg Prod.snd hy
    omega
  have hw : IsPath (S := S.wordSig) [x] D.sweep [y] := by
    have h := D.isPath_sweep
    rwa [hx, hy] at h
  exact hw.eq_of_singleton hd fun s hs f => D.gen_ne_box_of_mem_sweep hb hs f

end Diagram

end Autonomous
