/-
Tests of left-directed sl_n webs.
-/
import Canon.FoamCategories.Foam.Web
import Canon.Lemmas.FoamCategories.FoamCalculus.Sheets

/-!
# Tests for `Canon.FoamCategories.Foam.Web`

* merges and splits at explicit sequences, on either side of a position, and their failures:
  a label above `n`, a part equal to `0`, a position outside the sequence, the zero object;
* flow is conserved and labels stay in `{1, …, n}`; on such sequences a vertex acts exactly
  when its three edges have labels in `{1, …, n}`;
* on a sequence with a label above `n`, which is no object, a split acts all the same;
* a vertex with a leg labelled `0` is the empty word;
* the ladders with one rung at explicit labels, divided powers and erased edges included;
* at each sequence the steps that fit correspond to the trivalent vertices there: every such
  vertex is one step and two steps never have the same effect;
* the webs of `sl₂` and `sl₃`: the six vertices of level `3`, the four of them with an edge `3`
  in place of a tag, a circle and a digon;
* with its outgoing edge turned round a merge has labels of sum `n`, which turning the vertex
  permutes in a circle; for `n = 3` the vertices without an edge `3` are sinks and sources of edges
  `1`.
-/

namespace FoamCat.WebTest

open PresentedBicategory

theorem merge_values :
    webAct 4 (.merge 1) (some [1, 2, 2, 1]) = some [1, 4, 1] ∧
      webAct 4 (.merge 0) (some [1, 2, 2, 1]) = some [3, 2, 1] ∧
      webAct 4 (.merge 1) (some [1, 2, 3]) = none ∧
      webAct 4 (.merge 1) (some [1, 2]) = none ∧
      webAct 4 (.merge 0) none = none := by
  decide

theorem split_values :
    webAct 4 (.split 1 1) (some [2, 3, 1]) = some [2, 1, 2, 1] ∧
      webAct 4 (.split 1 2) (some [2, 3, 1]) = some [2, 2, 1, 1] ∧
      webAct 4 (.split 1 0) (some [2, 3, 1]) = none ∧
      webAct 4 (.split 1 3) (some [2, 3, 1]) = none ∧
      webAct 4 (.split 3 1) (some [2, 3, 2]) = none := by
  decide

/-- On a sequence with labels in `{1, …, n}` a merge or a split at a position acts exactly when
its three edges have labels in `{1, …, n}`; in particular no edge is attached at a point
labelled `0`. -/
theorem vertex_acts_iff {n : ℕ} (u v : List ℕ) (a b c : ℕ) :
    (webAct n (.merge u.length) (some (u ++ a :: b :: v)) ≠ none ↔
        0 < a ∧ 0 < b ∧ a + b ≤ n) ∧
      (c ≤ n → (webAct n (.split u.length a) (some (u ++ c :: v)) ≠ none ↔
        0 < a ∧ 0 < c - a ∧ c ≤ n)) ∧
      webAct 4 (.merge 0) (some [0, 2]) = none ∧ webAct 4 (.merge 1) (some [2, 1, 0]) = none := by
  refine ⟨?_, fun hc => ?_, by decide, by decide⟩
  · simp only [webAct, Option.bind_some, WebStep.apply]
    induction u with
    | nil => simp [WebStep.mergeLabels]
    | cons x u ih => simpa [WebStep.mergeLabels] using ih
  · simp only [webAct, Option.bind_some, WebStep.apply]
    induction u with
    | nil =>
      simp [WebStep.splitLabels, hc]
    | cons x u ih => simpa [WebStep.splitLabels] using ih

/-- Outside the objects: a split acts on a label above `n` all the same, and its parts may be above
`n` too; a merge of such a label never acts. -/
theorem split_above_level :
    webAct 2 (.split 0 2) (some [5]) = some [2, 3] ∧
      (Vertex.split 2 3).input = [5] ∧ (Vertex.split 2 3).output = [2, 3] ∧
      ∀ n a b : ℕ, n < a → webAct n (.merge 0) (some [a, b]) = none := by
  refine ⟨by decide, by decide, by decide, fun n a b h => ?_⟩
  simp [webAct, WebStep.apply, WebStep.mergeLabels]
  omega

/-- A vertex moved to the right of further points acts on the points after them. -/
theorem shift_values :
    webAct 4 ((WebStep.split 0 1).shift 2) (some [3, 3, 2]) = some [3, 3, 1, 1] ∧
      webAct 4 ((WebStep.merge 0).shift 1) (some [3, 1, 2]) = some [3, 3] := by
  decide

/-- The last letter of a word is met first. -/
theorem word_order :
    wordAct (webAct 2) [.merge 0, .split 0 1] (some [2]) = some [2] ∧
      wordAct (webAct 2) [.split 0 1, .merge 0] (some [2]) = none ∧
      wordAct (webAct 2) [.split 0 1, .merge 0] (some [1, 1]) = some [1, 1] ∧
      wordAct (webAct 1) [.split 0 1, .merge 0] (some [1, 1]) = none := by
  decide

/-- A web joins sequences of the same sum and keeps the labels in `{1, …, n}`. -/
theorem webAct_flow {n : ℕ} {s : WebStep} {l l' : List ℕ}
    (hl : ∀ x ∈ l, 0 < x ∧ x ≤ n) (h : webAct n s (some l) = some l') :
    l'.sum = l.sum ∧ ∀ x ∈ l', 0 < x ∧ x ≤ n := by
  simp only [webAct, Option.bind_some] at h
  cases s with
  | merge p =>
    simp only [WebStep.apply] at h
    induction p generalizing l l' with
    | zero =>
      match l, hl, h with
      | [], _, h => simp [WebStep.mergeLabels] at h
      | [_], _, h => simp [WebStep.mergeLabels] at h
      | a :: b :: r, hl, h =>
        simp only [WebStep.mergeLabels] at h
        split_ifs at h with hab
        obtain rfl := Option.some.inj h
        simp_all [List.sum_cons, add_assoc]
    | succ p ih =>
      match l, hl, h with
      | [], _, h => simp [WebStep.mergeLabels] at h
      | a :: r, hl, h =>
        simp only [WebStep.mergeLabels, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        have := ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) ht
        simp_all
  | split p a =>
    simp only [WebStep.apply] at h
    induction p generalizing l l' with
    | zero =>
      match l, hl, h with
      | [], _, h => simp [WebStep.splitLabels] at h
      | c :: r, hl, h =>
        simp only [WebStep.splitLabels] at h
        split_ifs at h with hac
        obtain rfl := Option.some.inj h
        refine ⟨by simp; omega, ?_⟩
        have := hl c List.mem_cons_self
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        exact hl x (List.mem_cons_of_mem c hx)
    | succ p ih =>
      match l, hl, h with
      | [], _, h => simp [WebStep.splitLabels] at h
      | b :: r, hl, h =>
        simp only [WebStep.splitLabels, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        have := ih (fun x hx => hl x (List.mem_cons_of_mem b hx)) ht
        simp_all

/-- The vertices are trivalent: every step that fits changes the number of points by one. -/
theorem step_trivalent {n : ℕ} (s : WebStep) (l l' : List ℕ)
    (h : webAct n s (some l) = some l') :
    l'.length + 1 = l.length ∨ l'.length = l.length + 1 := by
  obtain ⟨A, v, B, -, -, rfl, rfl⟩ := WebStep.exists_vertex_of_apply h
  cases v <;> simp [Vertex.input, Vertex.output] <;> omega

/-- No web joins sequences of different sums. -/
theorem no_web_one_two (n : ℕ) (w : List WebStep) (hn : 2 ≤ n) :
    wordAct (webAct n) w (some [1]) ≠ some [2] := by
  have key : ∀ (w : List WebStep) (l : List ℕ), wordAct (webAct n) w (some [1]) = some l →
      l.sum = 1 ∧ ∀ x ∈ l, 0 < x ∧ x ≤ n := by
    intro w
    induction w with
    | nil =>
      intro l h
      obtain rfl := Option.some.inj h
      simp
      omega
    | cons s w ih =>
      intro l h
      rw [wordAct_cons] at h
      cases hm : wordAct (webAct n) w (some [1]) with
      | none => simp [hm, webAct] at h
      | some m =>
        obtain ⟨h1, h2⟩ := ih m hm
        rw [hm] at h
        obtain ⟨h3, h4⟩ := webAct_flow h2 h
        exact ⟨h3.trans h1, h4⟩
  intro h
  simpa using (key w [2] h).1

/-- `E 1_(2,1)` and `F 1_(2,1)` behind one strand: a rung of label `1`, to the left for `E`. -/
theorem rung_values :
    eRung [1] 2 0 1 = [.merge 1] ∧ eRung [1] 2 2 1 = [.merge 1, .split 2 1] ∧
      fRung [1] 2 1 1 = [.merge 2, .split 1 2] ∧ fRung [1, 0] 0 1 1 = [.merge 1] := by
  decide

/-- A split or a merge with a leg labelled `0` is the empty word and so is not zero: the web from
`(3)` to `(3, 0)` fixes the sequence `[3]`. -/
theorem zero_leg :
    splitWord [] 3 0 = [] ∧ splitWord [2] 0 3 = [] ∧ mergeWord [] 3 0 = [] ∧
      wordAct (webAct 4) (splitWord [] 3 0) (some (eraseZeros [3])) = some (eraseZeros [3, 0]) ∧
      wordAct (webAct 4) (mergeWord [] 3 0) (some (eraseZeros [3, 0])) = some [3] := by
  decide

/-- The ladders act as `E^{(r)}` and `F^{(r)}` do on weights. -/
theorem rung_actions :
    wordAct (webAct 4) (eRung [3] 1 1 2) (some [3, 1, 3]) = some [3, 3, 1] ∧
      wordAct (webAct 4) (fRung [3] 1 1 2) (some [3, 3, 1]) = some [3, 1, 3] ∧
      wordAct (webAct 4) (eRung [3] 3 1 2) (some [3, 3, 3]) = none ∧
      wordAct (webAct 4) (fRung [] 0 0 3) (some [3]) = some [3] := by
  decide

/-- A vertex conserves the flow and, placed after the position of the labels on its left, takes
its incoming labels to its outgoing ones. -/
theorem vertex_flow :
    (∀ v : Vertex, v.input.sum = v.output.sum) ∧
      (Vertex.merge 2 1).input = [2, 1] ∧ (Vertex.split 2 1).output = [2, 1] ∧
      webAct 4 ((Vertex.split 2 1).step 1) (some [4, 3]) = some [4, 2, 1] ∧
      (WebStep.split 1 2).vertex [4, 3] = Vertex.split 2 1 := by
  refine ⟨fun v => by cases v <;> simp [Vertex.input, Vertex.output], ?_⟩
  decide

/-- The vertex that a step makes: a merge joins the edge at its position with the next one, and a
split divides the edge at its position. -/
theorem vertex_values :
    (WebStep.merge 1).vertex [1, 2, 3] = .merge 2 3 ∧
      (WebStep.split 1 2).vertex [1, 5, 3] = .split 2 3 := by
  decide

/-- The vertices of level `n` are those with three labels in `{1, …, n}`: from edges labelled
at most `n`, exactly these take their incoming edges to their outgoing ones. -/
theorem vertex_level {n : ℕ} (v : Vertex) (h : ∀ x ∈ v.input, x ≤ n) :
    webAct n (v.step 0) (some v.input) = some v.output ↔
      ∀ x ∈ v.input ++ v.output, 0 < x ∧ x ≤ n := by
  cases v with
  | merge a b =>
    simp only [Vertex.input, List.forall_mem_cons] at h
    simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply, WebStep.mergeLabels]
    omega
  | split a b =>
    simp only [Vertex.input, List.forall_mem_cons] at h
    simp [Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply, WebStep.splitLabels]
    omega

/-- In an enhanced web an edge labelled `n` is kept: two edges `1`, `1` meet at level `2` in an
edge `2`, which splits again, and they form no vertex of level `1`. -/
theorem vertex_top_edge :
    webAct 2 ((Vertex.merge 1 1).step 0) (some [1, 1]) = some (Vertex.merge 1 1).output ∧
      (Vertex.merge 1 1).output = [2] ∧
      webAct 2 ((Vertex.split 1 1).step 0) (some [2]) = some (Vertex.split 1 1).output ∧
      webAct 1 ((Vertex.merge 1 1).step 0) (some [1, 1]) = none := by
  decide

/-- Every vertex of level `n` that stands in a sequence is the effect of a step: a split may give
its left edge any label below the one that comes in. -/
theorem vertex_realised {n : ℕ} (v : Vertex) (A B : List ℕ)
    (h : ∀ x ∈ v.input ++ v.output, 0 < x ∧ x ≤ n) :
    ∃ s : WebStep, webAct n s (some (A ++ v.input ++ B)) = some (A ++ v.output ++ B) := by
  cases v with
  | merge a b =>
    refine ⟨.merge A.length, ?_⟩
    simp only [Vertex.input, Vertex.output, List.cons_append, List.nil_append,
      List.forall_mem_cons] at h
    simpa [Vertex.input, Vertex.output] using webAct_merge A B h.1.1 h.2.1.1 h.2.2.1.2
  | split a b =>
    refine ⟨.split A.length a, ?_⟩
    simp only [Vertex.input, Vertex.output, List.cons_append, List.nil_append,
      List.forall_mem_cons] at h
    simpa [Vertex.input, Vertex.output] using webAct_split A B h.2.1.1 h.2.2.1.1

/-- A step carries nothing beyond the vertex that it places: two steps with the same effect on a
sequence are equal. -/
theorem step_injective {n : ℕ} (s t : WebStep) (l l' : List ℕ)
    (hs : webAct n s (some l) = some l') (ht : webAct n t (some l) = some l') : s = t := by
  obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hs
  obtain ⟨A', w, B', hw, rfl, hin, hout⟩ := WebStep.exists_vertex_of_apply ht
  clear hs ht
  have hi := congrArg List.length hin
  have ho := congrArg List.length hout
  induction A generalizing A' with
  | nil =>
    cases A' <;> cases v <;> cases w <;>
      simp_all [Vertex.input, Vertex.output, Vertex.step, Vertex.Fits]
    all_goals first
      | omega
      | exact absurd (congrArg List.length hout.2) (by simp only [List.length_cons]; omega)
  | cons c A ih =>
    cases A' with
    | nil =>
      cases v <;> cases w <;>
        simp_all [Vertex.input, Vertex.output, Vertex.step, Vertex.Fits]
    | cons c' A' =>
      simp only [List.cons_append, List.cons.injEq] at hin hout
      have := ih A' hin.2 hout.2 (congrArg List.length hin.2) (congrArg List.length hout.2)
      cases v <;> cases w <;> simp_all [Vertex.step]

/-- The webs of `sl₃`: the vertices of level `3` join two edges `1` to an edge `2`, or edges `1`
and `2`, in either order, to an edge `3`. -/
theorem sl3_vertices (v : Vertex) :
    (∀ x ∈ v.input ++ v.output, 0 < x ∧ x ≤ 3) ↔
      v ∈ [Vertex.merge 1 1, .merge 1 2, .merge 2 1,
        .split 1 1, .split 1 2, .split 2 1] := by
  cases v <;> simp [Vertex.input, Vertex.output] <;> omega

/-- In `sl₃` three edges `1` meet in an edge `3`, whichever pair meets first; that edge is no tag:
it stays among the labels, takes no further edge and may split again. The digon on an edge `2`
and the square between two edges `1` return to their sequences. -/
theorem sl3_webs :
    wordAct (webAct 3) [.merge 0, .merge 0] (some [1, 1, 1]) = some [3] ∧
      wordAct (webAct 3) [.merge 0, .merge 1] (some [1, 1, 1]) = some [3] ∧
      wordAct (webAct 3) [.split 0 2, .merge 0, .merge 0] (some [1, 1, 1]) = some [2, 1] ∧
      webAct 3 (.merge 0) (some [3, 1]) = none ∧
      wordAct (webAct 3) [.merge 0, .split 0 1] (some [2]) = some [2] ∧
      wordAct (webAct 3) [.split 0 1, .merge 0, .split 0 1, .merge 0] (some [1, 1]) =
        some [1, 1] := by
  decide

/-- The vertices of level `n` with an edge `n`, which stand in place of a tag, are those whose two
labels on the branched side have the sum `n`. -/
theorem vertex_tag_iff {n : ℕ} (v : Vertex) (h : ∀ x ∈ v.input ++ v.output, 0 < x ∧ x ≤ n) :
    n ∈ v.input ++ v.output ↔ v.labels.sum = n := by
  cases v <;> simp [Vertex.input, Vertex.output, Vertex.labels] at h ⊢ <;> omega

/-- An edge `k` that goes out is an edge `n - k` that comes in. A merge without an edge `n` then has
three edges that come in, with labels of sum `n`, and turning the vertex permutes them in a circle:
the first edge becomes the one on the other side. -/
theorem vertex_turn {n a b : ℕ} (h : a + b < n) :
    let turned (v : Vertex) := v.input ++ v.output.map (n - ·)
    (turned (.merge a b)).sum = n ∧
      turned (.merge b (n - (a + b))) = (turned (.merge a b)).rotate 1 := by
  simp [Vertex.input, Vertex.output]
  omega

/-- The vertices of `sl₃` without an edge `3` are sinks and sources: with the edge `2` turned round
into an edge `1`, three edges `1` come in or three go out. -/
theorem sl3_sink_or_source (v : Vertex) (h : ∀ x ∈ v.input ++ v.output, 0 < x ∧ x < 3) :
    v.input ++ v.output.map (3 - ·) = [1, 1, 1] ∨ v.input.map (3 - ·) ++ v.output = [1, 1, 1] := by
  cases v with
  | merge a b =>
    simp only [Vertex.input, Vertex.output, List.cons_append, List.nil_append,
      List.forall_mem_cons] at h
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    exact .inl rfl
  | split a b =>
    simp only [Vertex.input, Vertex.output, List.cons_append, List.nil_append,
      List.forall_mem_cons] at h
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    exact .inr rfl

/-- In place of a tag, edges `a` and `n - a` meet in an edge `n`, which stays among the labels:
no further edge joins it and it splits into any two labels with sum `n`. -/
theorem tag_edge {n a k : ℕ} (u v : List ℕ) (ha : 0 < a) (ha' : a < n) (hk : 0 < k)
    (hk' : k < n) :
    webAct n (.merge u.length) (some (u ++ a :: (n - a) :: v)) = some (u ++ n :: v) ∧
      webAct n (.merge u.length) (some (u ++ n :: k :: v)) = none ∧
      webAct n (.split u.length k) (some (u ++ n :: v)) = some (u ++ k :: (n - k) :: v) := by
  refine ⟨?_, ?_, ?_⟩
  · have := webAct_merge (n := n) u v ha (Nat.sub_pos_of_lt ha') (by omega)
    rwa [Nat.add_sub_cancel' ha'.le] at this
  · by_contra h
    have := ((vertex_acts_iff (n := n) u v n k 0).1).1 h
    omega
  · have := webAct_split (n := n) u v hk (Nat.sub_pos_of_lt hk')
    rwa [Nat.add_sub_cancel' hk'.le] at this

/-- The webs of `sl₂`: only two edges `1` meet, forming an edge `2` in place of a cup, and the
circle is the digon on that edge. -/
theorem sl2_webs :
    (∀ v : Vertex, (∀ x ∈ v.input ++ v.output, 0 < x ∧ x ≤ 2) ↔
      v ∈ [Vertex.merge 1 1, .split 1 1]) ∧
      wordAct (webAct 2) [.merge 0, .split 0 1] (some [2]) = some [2] ∧
      webAct 2 (.merge 0) (some [2, 1]) = none := by
  refine ⟨fun v => ?_, by decide⟩
  cases v <;> simp [Vertex.input, Vertex.output] <;> omega

end FoamCat.WebTest
