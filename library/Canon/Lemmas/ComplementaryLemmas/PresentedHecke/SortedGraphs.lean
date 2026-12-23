import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphGrading
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.OneColourGrading

/-!
# Sorting the layers of a graph

In the Soergel calculus of a Coxeter system without finite bonds, every graph is, up to the
relations, a combination of graphs in which strands first end and merge, and only then start and
split.

## Main results

* `ComplementaryLemmas.GraphModel.word_mem_sorted`
-/

noncomputable section

open Module CoxeterMatrix.Realization

namespace ComplementaryLemmas.GraphModel

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

omit [IsDomain k] in
/-- A word of layers is a graph exactly if both its parts are and fit. -/
theorem isGraph_append_iff {ls ls' : List P.Layer} {x z : List B} {n : ℤ} :
    IsGraph (ls ++ ls') x z n ↔ ∃ y m, IsGraph ls x y m ∧ IsGraph ls' y z (n - m) := by
  constructor
  · intro h
    induction ls generalizing x n with
    | nil => exact ⟨x, 0, .nil x, by simpa using h⟩
    | cons a ls ih =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨y, m, h₁, h₂⟩ := ih h
      exact ⟨y, a.gen.degree + m, .cons a h₁, by rwa [← sub_sub]⟩
  · rintro ⟨y, m, h₁, h₂⟩
    simpa using h₁.append h₂

/-- Start dots, splitting vertices and polynomials of positive degree. -/
inductive IsUp : P.Generator → Prop
  /-- A start dot. -/
  | startDot (s : B) : IsUp (.startDot s)
  /-- A splitting vertex. -/
  | split (s : B) : IsUp (.split s)
  /-- A polynomial of positive degree. -/
  | box {i : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (hi : 0 < i) :
      IsUp (.box i f)

/-- End dots and merging vertices. -/
inductive IsDown : P.Generator → Prop
  /-- An end dot. -/
  | endDot (s : B) : IsDown (.endDot s)
  /-- A merging vertex. -/
  | merge (s : B) : IsDown (.merge s)

variable (cs) in
/-- Up to the relations, the combinations of the graphs from `x` to `y` of degree `n` in which at
most `m` end dots and merging vertices come first, then the other generators. -/
def sorted (m : ℕ) (x y : List B) (n : ℤ) : Submodule k P.LayerAlgebra :=
  Submodule.span k {c | ∃ ls ls' : List P.Layer, ls.length ≤ m ∧ (∀ a ∈ ls, IsDown a.gen) ∧
    (∀ a ∈ ls', IsUp a.gen) ∧ IsGraph (ls ++ ls') x y n ∧ c = word (ls ++ ls')} ⊔
      P.relationCombinations cs x y n

/-- A sorted graph is a combination of sorted graphs. -/
theorem mem_sorted {m : ℕ} {x y : List B} {n : ℤ} {ls ls' : List P.Layer} (hm : ls.length ≤ m)
    (hls : ∀ a ∈ ls, IsDown a.gen) (hls' : ∀ a ∈ ls', IsUp a.gen)
    (hg : IsGraph (ls ++ ls') x y n) : word (ls ++ ls') ∈ sorted cs m x y n :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨ls, ls', hm, hls, hls', hg, rfl⟩)

/-- What is true of sorted graphs and of the relations and linear is true of their combinations. -/
theorem sorted_le {m : ℕ} {x y : List B} {n : ℤ} {N : Submodule k P.LayerAlgebra}
    (hN : ∀ ls ls' : List P.Layer, ls.length ≤ m → (∀ a ∈ ls, IsDown a.gen) →
      (∀ a ∈ ls', IsUp a.gen) → IsGraph (ls ++ ls') x y n → word (ls ++ ls') ∈ N)
    (hR : P.relationCombinations cs x y n ≤ N) : sorted cs m x y n ≤ N := by
  refine sup_le (Submodule.span_le.2 ?_) hR
  rintro _ ⟨ls, ls', hm, hls, hls', hg, rfl⟩
  exact hN ls ls' hm hls hls' hg

/-- Further start dots, splitting vertices and polynomials keep sorted graphs sorted. -/
theorem mul_mem_sorted_right {m : ℕ} {x y z : List B} {n p q : ℤ} {c : P.LayerAlgebra}
    (hc : c ∈ sorted cs m x y n) {ls : List P.Layer} (hls : ∀ a ∈ ls, IsUp a.gen)
    (hg : IsGraph ls y z p) (hq : n + p = q) : c * word ls ∈ sorted cs m x z q := by
  subst hq
  refine sorted_le (N := (sorted cs m x z (n + p)).comap (LinearMap.mulRight k (word ls)))
    (fun ls₁ ls₂ hm h₁ h₂ hg' => ?_) (fun d hd => ?_) hc
  · change word (ls₁ ++ ls₂) * word ls ∈ sorted cs m x z (n + p)
    rw [← word_append, List.append_assoc]
    refine mem_sorted hm h₁ (fun a ha => ?_) (by rw [← List.append_assoc]; exact hg'.append hg)
    exact (List.mem_append.1 ha).elim (h₂ a) (hls a)
  · exact Submodule.mem_sup_right (mul_mem_relationCombinations_right hd (word_mem hg) rfl)

/-- End dots and merging vertices before a sorted graph keep it sorted. -/
theorem mul_mem_sorted_left {m : ℕ} {x y z : List B} {n p q : ℤ} {c : P.LayerAlgebra}
    (hc : c ∈ sorted cs m y z n) {ls : List P.Layer} (hls : ∀ a ∈ ls, IsDown a.gen)
    (hg : IsGraph ls x y p) (hq : p + n = q) : word ls * c ∈ sorted cs (ls.length + m) x z q := by
  subst hq
  refine sorted_le (N := (sorted cs (ls.length + m) x z (p + n)).comap
    (LinearMap.mulLeft k (word ls))) (fun ls₁ ls₂ hm h₁ h₂ hg' => ?_) (fun d hd => ?_) hc
  · change word ls * word (ls₁ ++ ls₂) ∈ sorted cs (ls.length + m) x z (p + n)
    rw [← word_append, ← List.append_assoc]
    refine mem_sorted (by simpa using hm) (fun a ha => ?_) h₂
      (by rw [List.append_assoc]; exact hg.append hg')
    exact (List.mem_append.1 ha).elim (hls a) (h₁ a)
  · exact Submodule.mem_sup_right (mul_mem_relationCombinations_left (word_mem hg) hd rfl)

/-- What differs from a combination of sorted graphs by a relation is one. -/
theorem mem_sorted_of_sub_mem {m : ℕ} {x y : List B} {n : ℤ} {c d : P.LayerAlgebra}
    (h : c - d ∈ P.relationCombinations cs x y n) (hd : d ∈ sorted cs m x y n) :
    c ∈ sorted cs m x y n := by
  rw [← sub_add_cancel c d]
  exact add_mem (Submodule.mem_sup_right h) hd

/-- Two generators on disjoint strands may be exchanged. -/
theorem interchange_mem (l m r : List B) (g g' : P.Generator) :
    word [((l, g, m ++ (g'.bottom ++ r)) : P.Layer), (l ++ (g.top ++ m), g', r)] -
        word [(l ++ (g.bottom ++ m), g', r), (l, g, m ++ (g'.top ++ r))] ∈
      P.relationCombinations cs (l ++ (g.bottom ++ (m ++ (g'.bottom ++ r))))
        (l ++ (g.top ++ (m ++ (g'.top ++ r)))) (g.degree + g'.degree) := by
  simpa [whisker_word, Layer.whisker, List.append_assoc] using
    whisker_mem_relationCombinations l r (relation_mem_relationCombinations (cs := cs)
      (IsDefiningRelation.interchange g g' m))

/-- A defining relation between other strands is a relation. -/
theorem whisker_mem {u v : List B} {n : ℤ} {c : P.LayerAlgebra}
    (hc : P.IsDefiningRelation cs u v n c) (l r : List B) :
    whisker l r c ∈ P.relationCombinations cs (l ++ (u ++ r)) (l ++ (v ++ r)) n :=
  whisker_mem_relationCombinations l r (relation_mem_relationCombinations hc)

/-- A box is a scalar or holds a polynomial of positive degree. -/
theorem word_box_mem_sorted (l r : List B) {i : ℤ}
    (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    word [((l, .box i f, r) : P.Layer)] ∈ sorted cs 0 (l ++ r) (l ++ r) i := by
  have hsmul (c : k) (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
      word [((l, .box i (c • f), r) : P.Layer)] - c • word [((l, .box i f, r) : P.Layer)] ∈
        P.relationCombinations cs (l ++ r) (l ++ r) i := by
    simpa [whisker_word, Layer.whisker] using
      whisker_mem (cs := cs) (IsDefiningRelation.boxSMul i c f) l r
  rcases SoergelCalculus.eq_algebraMap_or_pos f.2 with h0 | hi | ⟨rfl, c, hc⟩
  · refine mem_sorted_of_sub_mem (d := (0 : k) • word [((l, .box i f, r) : P.Layer)]) ?_ (by simp)
    have : f = (0 : k) • f := by rw [zero_smul]; exact Subtype.ext h0
    have key := hsmul 0 f
    rwa [← this] at key
  · refine mem_sorted (ls := []) (ls' := [(l, .box i f, r)]) le_rfl (by simp) ?_ ?_
    · simpa using IsUp.box f hi
    · exact IsGraph.single ((l, .box i f, r) : P.Layer)
  · have hf : f = c • (⟨1, SetLike.one_mem_graded _⟩ :
        SymmetricAlgebra.doubledIntGrading k (Dual k h) 0) :=
      Subtype.ext (by rw [hc, Algebra.algebraMap_eq_smul_one]; rfl)
    have h1 := whisker_mem (cs := cs) (IsDefiningRelation.boxOne (P := P)) l r
    simp only [map_sub, whisker_word, List.map_cons, List.map_nil, Layer.whisker, map_one] at h1
    have h2 := hsmul c ⟨1, SetLike.one_mem_graded _⟩
    rw [← hf] at h2
    refine mem_sorted_of_sub_mem (d := c • (1 : P.LayerAlgebra)) ?_ ?_
    · have := add_mem h2 (Submodule.smul_mem _ c h1)
      simpa [smul_sub] using this
    · exact Submodule.smul_mem _ c (word_nil (P := P) ▸ mem_sorted (ls := []) (ls' := []) le_rfl
        (by simp) (by simp) (.nil _))

/-- The empty graph is sorted. -/
theorem one_mem_sorted (m : ℕ) (x : List B) : (1 : P.LayerAlgebra) ∈ sorted cs m x x 0 :=
  word_nil (P := P) ▸ mem_sorted (ls := []) (ls' := []) (Nat.zero_le m) (by simp) (by simp) (.nil x)

/-- Further strands at the sides keep sorted graphs sorted. -/
theorem whisker_mem_sorted {m : ℕ} {x y : List B} {n : ℤ} {c : P.LayerAlgebra}
    (hc : c ∈ sorted cs m x y n) (l r : List B) :
    whisker l r c ∈ sorted cs m (l ++ (x ++ r)) (l ++ (y ++ r)) n := by
  refine sorted_le (N := (sorted cs m (l ++ (x ++ r)) (l ++ (y ++ r)) n).comap
    (whisker l r).toLinearMap) (fun ls₁ ls₂ hm h₁ h₂ hg => ?_) (fun d hd => ?_) hc
  · change whisker l r (word (ls₁ ++ ls₂)) ∈ sorted cs m (l ++ (x ++ r)) (l ++ (y ++ r)) n
    rw [whisker_word, List.map_append]
    refine mem_sorted (by simpa using hm) (fun a ha => ?_) (fun a ha => ?_)
      (by rw [← List.map_append]; exact hg.whisker l r)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact h₁ b hb
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact h₂ b hb
  · exact Submodule.mem_sup_right (whisker_mem_relationCombinations l r hd)

/-- Two layers, of which the first makes strands and the second ends some, are up to the relations
a combination of graphs in which they are exchanged, or of graphs that make strands. -/
def Sortable (cs : CoxeterSystem M W) (a b : P.Layer) : Prop :=
  word [a, b] ∈ sorted cs 1 a.bottom b.top (a.gen.degree + b.gen.degree)

/-- A generator at the left of an earlier one may come first. -/
theorem sortable_left (l m r : List B) {g g' : P.Generator} (hg : IsUp g) (hg' : IsDown g') :
    Sortable cs (l ++ (g'.bottom ++ m), g, r) (l, g', m ++ (g.top ++ r)) := by
  have h := neg_mem (interchange_mem (cs := cs) l m r g' g)
  rw [neg_sub] at h
  have key := mem_sorted_of_sub_mem h (mem_sorted (ls := [_]) (ls' := [_]) le_rfl (by simpa)
    (by simpa) (by simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top]))
  simpa [Sortable, Layer.bottom, Layer.top, add_comm] using key

/-- A generator at the right of an earlier one may come first. -/
theorem sortable_right (l m r : List B) {g g' : P.Generator} (hg : IsUp g) (hg' : IsDown g') :
    Sortable cs (l, g, m ++ (g'.bottom ++ r)) (l ++ (g.top ++ m), g', r) := by
  have key := mem_sorted_of_sub_mem (interchange_mem (cs := cs) l m r g g')
    (mem_sorted (ls := [_]) (ls' := [_]) le_rfl (by simpa)
      (by simpa) (by simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top]))
  simpa [Sortable, Layer.bottom, Layer.top] using key

/-- Further strands at the sides do not matter. -/
theorem Sortable.whisker {a b : P.Layer} (h : Sortable cs a b) (l r : List B) :
    Sortable cs (a.whisker l r) (b.whisker l r) := by
  have := whisker_mem_sorted h l r
  rwa [whisker_word, ← Layer.bottom_whisker, ← Layer.top_whisker] at this

/-- The barbell. -/
theorem sortable_startDot_endDot (s : B) :
    Sortable cs (([], .startDot s, []) : P.Layer) ([], .endDot s, []) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.barbell s))
    (mem_sorted (ls := []) (ls' := [_]) (Nat.zero_le 1) (by simp)
      (by simpa using IsUp.box _ two_pos) (IsGraph.single (([], .box 2 _, []) : P.Layer)))

/-- A start dot on the left input of a merging vertex. -/
theorem sortable_startDot_merge (s : B) :
    Sortable cs (([], .startDot s, [s]) : P.Layer) ([], .merge s, []) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.unitLeft s))
    (one_mem_sorted 1 [s])

/-- A start dot on the right input of a merging vertex. -/
theorem sortable_startDot_merge' (s : B) :
    Sortable cs (([s], .startDot s, []) : P.Layer) ([], .merge s, []) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.unitRight s))
    (one_mem_sorted 1 [s])

/-- An end dot on the left output of a splitting vertex. -/
theorem sortable_split_endDot (s : B) :
    Sortable cs (([], .split s, []) : P.Layer) ([], .endDot s, [s]) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.counitLeft s))
    (one_mem_sorted 1 [s])

/-- An end dot on the right output of a splitting vertex. -/
theorem sortable_split_endDot' (s : B) :
    Sortable cs (([], .split s, []) : P.Layer) ([s], .endDot s, []) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.counitRight s))
    (one_mem_sorted 1 [s])

/-- The needle. -/
theorem sortable_split_merge (s : B) :
    Sortable cs (([], .split s, []) : P.Layer) ([], .merge s, []) :=
  Submodule.mem_sup_right (relation_mem_relationCombinations (IsDefiningRelation.needle s))

/-- A splitting vertex and a merging vertex at its right. -/
theorem sortable_split_merge_right (s : B) :
    Sortable cs (([], .split s, [s]) : P.Layer) ([s], .merge s, []) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.frobeniusLeft s))
    (mem_sorted (ls := [_]) (ls' := [_]) le_rfl (by simpa using IsDown.merge s)
      (by simpa using IsUp.split s) (IsGraph.append (IsGraph.single (([], .merge s, []) : P.Layer))
        (IsGraph.single (([], .split s, []) : P.Layer))))

/-- A splitting vertex and a merging vertex at its left. -/
theorem sortable_split_merge_left (s : B) :
    Sortable cs (([s], .split s, []) : P.Layer) ([], .merge s, [s]) :=
  mem_sorted_of_sub_mem (relation_mem_relationCombinations (IsDefiningRelation.frobeniusRight s))
    (mem_sorted (ls := [_]) (ls' := [_]) le_rfl (by simpa using IsDown.merge s)
      (by simpa using IsUp.split s) (IsGraph.append (IsGraph.single (([], .merge s, []) : P.Layer))
        (IsGraph.single (([], .split s, []) : P.Layer))))

omit [IsDomain k] in
/-- The Demazure operator lowers the degree by two. -/
theorem exists_root_mul_eq (s : B) {i : ℤ}
    (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    ∃ g : SymmetricAlgebra.doubledIntGrading k (Dual k h) (i - 2),
      SymmetricAlgebra.ι k _ (P.root s) * (g : SymmetricAlgebra k (Dual k h)) =
        f - P.polyAction cs (cs.simple s) f := by
  refine ⟨DirectSum.decompose (SymmetricAlgebra.doubledIntGrading k (Dual k h))
    (P.demazureOperator s f) (i - 2), ?_⟩
  rw [← DirectSum.coe_decompose_mul_add_of_left_mem _ (P.root_mem_doubledIntGrading s),
    add_sub_cancel, root_mul_demazure P cs]
  exact DirectSum.decompose_of_mem_same _
    (sub_mem f.2 (polyAction_mem_doubledIntGrading (cs.simple s) f.2))

/-- A box between the two inputs of a merging vertex. -/
theorem sortable_box_merge (hd : P.IsDemazureSurjective) (s : B) {i : ℤ}
    (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (hi : 0 < i) :
    Sortable cs (([s], .box i f, [s]) : P.Layer) ([], .merge s, []) := by
  obtain ⟨F, hF⟩ : ∃ F : SymmetricAlgebra.doubledIntGrading k (Dual k h) i,
      (f : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) F :=
    ⟨⟨_, polyAction_mem_doubledIntGrading (cs := cs) (P := P) (cs.simple s) f.2⟩,
      (polyAction_simple_simple P cs s f).symm⟩
  obtain ⟨g, hg⟩ := exists_root_mul_eq (P := P) (cs := cs) s F
  rw [← hF] at hg
  have h1 : word [(([], .box i F, [s, s]) : P.Layer), ([], .merge s, [])] -
      word [(([s], .box i f, [s]) : P.Layer), ([], .merge s, [])] -
      word [(([], .endDot s, [s]) : P.Layer), ([], .box (i - 2) g, [s]), ([], .startDot s, [s]),
        ([], .merge s, [])] ∈ P.relationCombinations cs [s, s] [s] (i + -1) := by
    have := mul_mem_relationCombinations_right (whisker_mem (cs := cs)
      (IsDefiningRelation.forcing s i F f g (hd.root_ne_zero s) hF hg) [] [s]) (z := [s])
        (word_mem (IsGraph.single (([], .merge s, []) : P.Layer))) (p := i + -1) rfl
    simpa [whisker_word, Layer.whisker, sub_mul, ← word_append] using this
  have h2 : word [(([], .endDot s, [s]) : P.Layer), ([], .box (i - 2) g, [s]),
      ([], .startDot s, [s]), ([], .merge s, [])] -
      word [(([], .endDot s, [s]) : P.Layer), ([], .box (i - 2) g, [s])] ∈
        P.relationCombinations cs [s, s] [s] (i + -1) := by
    have := mul_mem_relationCombinations_left (x := [s, s]) (word_mem (IsGraph.append
      (IsGraph.single (([], .endDot s, [s]) : P.Layer))
        (IsGraph.single (([], .box (i - 2) g, [s]) : P.Layer))))
      (relation_mem_relationCombinations (cs := cs) (IsDefiningRelation.unitLeft (P := P) s))
        (p := i + -1) (by simp [Generator.degree]; ring)
    simpa [mul_sub, ← word_append] using this
  have h3 : word [(([], .endDot s, [s]) : P.Layer), ([], .box (i - 2) g, [s])] ∈
      sorted cs 1 [s, s] [s] (i + -1) := by
    have := mul_mem_sorted_left (word_box_mem_sorted (cs := cs) (P := P) [] [s] g)
      (ls := [(([], .endDot s, [s]) : P.Layer)]) (by simpa using IsDown.endDot s) (x := [s, s])
        (IsGraph.single (([], .endDot s, [s]) : P.Layer)) (q := i + -1)
          (by simp [Generator.degree]; ring)
    simpa [← word_append] using this
  have h4 := sortable_right (P := P) (cs := cs) ([] : List B) [] [] (.box F hi) (.merge s)
  have h5 := neg_mem h1
  rw [neg_sub, sub_sub_eq_add_sub, add_comm (word _) (word _), ← sub_sub_eq_add_sub] at h5
  exact mem_sorted_of_sub_mem h5 (sub_mem h4 (mem_sorted_of_sub_mem h2 h3))

/-- Two layers, of which the first makes strands and the second ends some, may be exchanged. -/
theorem sortable (hd : P.IsDemazureSurjective) {a b : P.Layer} (ha : IsUp a.gen)
    (hb : IsDown b.gen) (hab : a.top = b.bottom) : Sortable cs a b := by
  obtain ⟨l, g, r⟩ := a
  obtain ⟨l', g', r'⟩ := b
  have hR (m : List B) (h₁ : l' = l ++ (g.top ++ m)) (h₂ : r = m ++ (g'.bottom ++ r')) :
      Sortable cs (l, g, r) (l', g', r') := by
    subst h₁ h₂
    exact sortable_right l m r' ha hb
  have hL (m : List B) (h₁ : l = l' ++ (g'.bottom ++ m)) (h₂ : r' = m ++ (g.top ++ r)) :
      Sortable cs (l, g, r) (l', g', r') := by
    subst h₁ h₂
    exact sortable_left l' m r ha hb
  have hW {a b : P.Layer} (h : Sortable cs a b) (l r : List B) :
      Sortable cs (l ++ a.left, a.gen, a.right ++ r) (l ++ b.left, b.gen, b.right ++ r) :=
    h.whisker l r
  change IsUp g at ha
  change IsDown g' at hb
  change l ++ (g.top ++ r) = l' ++ (g'.bottom ++ r') at hab
  rcases List.append_eq_append_iff.1 hab with ⟨m, rfl, h⟩ | ⟨m, rfl, h⟩
  · cases ha with
    | startDot s =>
      cases hb with
      | endDot u =>
        cases m with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          simpa using hW (sortable_startDot_endDot s) l r
        | cons v m =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          exact hR m rfl rfl
      | merge u =>
        cases m with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          simpa using hW (sortable_startDot_merge s) l r'
        | cons v m =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          exact hR m rfl rfl
    | split s =>
      cases hb with
      | endDot u =>
        match m, h with
        | [], h =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          simpa using hW (sortable_split_endDot s) l r
        | [v], h =>
          obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
          simpa using hW (sortable_split_endDot' s) l r
        | v :: v' :: m, h =>
          obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
          exact hR m rfl rfl
      | merge u =>
        match m, h with
        | [], h =>
          obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
          obtain ⟨-, rfl⟩ := List.cons_eq_cons.1 h'
          simpa using hW (sortable_split_merge s) l r
        | [v], h =>
          obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
          simpa using hW (sortable_split_merge_right s) l r'
        | v :: v' :: m, h =>
          obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
          exact hR m rfl rfl
    | box f hi =>
      exact hR m rfl h
  · cases hb with
    | endDot u =>
      cases m with
      | cons v m =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
        exact hL m rfl rfl
      | nil =>
        cases ha with
        | startDot s =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          simpa using hW (sortable_startDot_endDot u) l' r'
        | split s =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          simpa using hW (sortable_split_endDot u) l' r
        | box f hi =>
          exact hR [] (by simp [Generator.top]) h.symm
    | merge u =>
      match m, h with
      | v :: v' :: m, h =>
        obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
        exact hL m rfl rfl
      | [v], h =>
        obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
        cases ha with
        | startDot s =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
          simpa using hW (sortable_startDot_merge' u) l' r'
        | split s =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
          simpa using hW (sortable_split_merge_left u) l' r
        | box f hi =>
          obtain rfl : u :: r' = r := h'
          simpa using hW (sortable_box_merge hd u f hi) l' r'
      | [], h =>
        cases ha with
        | startDot s =>
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
          simpa using hW (sortable_startDot_merge u) l' r'
        | split s =>
          obtain ⟨rfl, h'⟩ := List.cons_eq_cons.1 h
          obtain ⟨-, rfl⟩ := List.cons_eq_cons.1 h'
          simpa using hW (sortable_split_merge u) l' r'
        | box f hi =>
          exact hR [] (by simp [Generator.top]) h.symm

/-- A bound on the number of layers may be weakened. -/
theorem sorted_mono {m m' : ℕ} (hm : m ≤ m') (x y : List B) (n : ℤ) :
    sorted cs m x y n ≤ sorted (P := P) cs m' x y n :=
  sorted_le (fun _ _ h h₁ h₂ hg => mem_sorted (h.trans hm) h₁ h₂ hg) le_sup_right

/-- An end dot or a merging vertex moves before layers that make strands. -/
theorem word_append_mem_sorted (hd : P.IsDemazureSurjective) {ls : List P.Layer}
    (hls : ∀ a ∈ ls, IsUp a.gen) {b : P.Layer} (hb : IsDown b.gen) {x y : List B} {n : ℤ}
    (hg : IsGraph (ls ++ [b]) x y n) : word (ls ++ [b]) ∈ sorted cs 1 x y n := by
  induction ls using List.reverseRecOn generalizing b y n with
  | nil => exact mem_sorted (ls := [b]) (ls' := []) le_rfl (by simpa) (by simp) hg
  | append_singleton ls a ih =>
    have hls' : ∀ c ∈ ls, IsUp c.gen := fun c hc => hls c (List.mem_append_left _ hc)
    rw [List.append_assoc] at hg ⊢
    obtain ⟨z, m, h₁, rfl, h₂, rfl, hn⟩ := isGraph_append_iff.1 hg
    obtain rfl : n = m + (a.gen.degree + b.gen.degree) := by linarith
    rw [word_append]
    refine sorted_le (N := (sorted cs 1 x b.top (m + (a.gen.degree + b.gen.degree))).comap
      (LinearMap.mulLeft k (word ls))) (fun ls₁ ls₂ hm h₃ h₄ hg' => ?_) (fun d hd => ?_)
        (sortable (cs := cs) hd (hls a (by simp)) hb h₂)
    · change word ls * word (ls₁ ++ ls₂) ∈ sorted cs 1 x b.top _
      match ls₁, hm with
      | [], _ =>
        rw [← word_append]
        exact mem_sorted (ls := []) (Nat.zero_le 1) (by simp)
          (fun c hc => (List.mem_append.1 hc).elim (hls' c) (h₄ c)) (h₁.append hg')
      | [c], _ =>
        obtain ⟨z, p, h₅, h₆⟩ := isGraph_append_iff.1 hg'
        rw [word_append, ← mul_assoc, ← word_append]
        exact mul_mem_sorted_right (ih hls' (h₃ c (by simp)) (h₁.append h₅)) h₄ h₆ (by ring)
    · exact Submodule.mem_sup_right (mul_mem_relationCombinations_left (word_mem h₁) hd rfl)

/-- Without finite bonds, every graph is, up to the relations, a combination of graphs in which
strands first end and merge, and only then start and split. -/
theorem word_mem_sorted (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0)
    {ls : List P.Layer} {x y : List B} {n : ℤ} (hg : IsGraph ls x y n) :
    word ls ∈ sorted cs ls.length x y n := by
  induction ls using List.reverseRecOn generalizing y n with
  | nil => exact mem_sorted (ls := []) (ls' := []) le_rfl (by simp) (by simp) hg
  | append_singleton ls b ih =>
    obtain ⟨z, m, h₁, h₂⟩ := isGraph_append_iff.1 hg
    obtain ⟨rfl, rfl, hn⟩ := h₂
    obtain rfl : n = m + b.gen.degree := by linarith
    rw [word_append, List.length_append]
    refine sorted_le (N := (sorted cs (ls.length + 1) x b.top (m + b.gen.degree)).comap
      (LinearMap.mulRight k (word [b]))) (fun ls₁ ls₂ hm h₃ h₄ hg' => ?_) (fun d hd => ?_) (ih h₁)
    · change word (ls₁ ++ ls₂) * word [b] ∈ sorted cs (ls.length + 1) x b.top _
      have hup (hb : IsUp b.gen) := mul_mem_sorted_right (mem_sorted (cs := cs) (hm.trans
        (Nat.le_succ _)) h₃ h₄ hg') (ls := [b]) (by simpa using hb) (IsGraph.single b) rfl
      have hdown (hb : IsDown b.gen) : word (ls₁ ++ ls₂) * word [b] ∈
          sorted cs (ls.length + 1) x b.top (m + b.gen.degree) := by
        obtain ⟨z, p, h₅, h₆⟩ := isGraph_append_iff.1 hg'
        rw [word_append, mul_assoc, ← word_append]
        exact sorted_mono (by omega) _ _ _ (mul_mem_sorted_left
          (word_append_mem_sorted hd h₄ hb (h₆.append (IsGraph.single b))) h₃ h₅ (by ring))
      obtain ⟨l, g, r⟩ := b
      cases g with
      | startDot s => exact hup (.startDot s)
      | endDot s => exact hdown (.endDot s)
      | merge s => exact hdown (.merge s)
      | split s => exact hup (.split s)
      | vertex s t hst hm => exact (hm (hM s t hst)).elim
      | box i f =>
        refine sorted_le (N := (sorted cs (ls.length + 1) x (l ++ r) (m + i)).comap
          (LinearMap.mulLeft k (word (ls₁ ++ ls₂)))) (fun ls₃ ls₄ hm' _ h₆ hg'' => ?_)
            (fun d hd => ?_) (word_box_mem_sorted (cs := cs) (P := P) l r f)
        · obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hm')
          exact mul_mem_sorted_right (mem_sorted (hm.trans (Nat.le_succ _)) h₃ h₄ hg') h₆ hg'' rfl
        · exact Submodule.mem_sup_right (mul_mem_relationCombinations_left (word_mem hg') hd rfl)
    · exact Submodule.mem_sup_right (mul_mem_relationCombinations_right hd
        (word_mem (IsGraph.single b)) rfl)

end ComplementaryLemmas.GraphModel
