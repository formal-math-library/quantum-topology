/-
Left-directed sl_n webs as words of trivalent vertices acting on sequences of labels.
-/
import Canon.Bicategory.Presented

/-!
# Left-directed `sl_n` webs

A left-directed web joins two sequences of labelled points, read from right to left: at each
trivalent vertex two edges merge into one or one edge splits into two, and the flow is
conserved. Edges labelled `0` are erased, so a web only sees the non-zero labels, in their
order from the back (left, small index) to the front (right, large index).

* `FoamCat.WebStep`: the merge and the split at a position of a sequence of non-zero labels.
* `FoamCat.webAct`: their action; a merge into a label above `n` gives the zero object `none`.
* `FoamCat.Vertex`: a vertex with the labels of its edges.
* `FoamCat.eraseZeros`, `FoamCat.mergeWord`, `FoamCat.splitWord`: erasure of the label `0`.
* `FoamCat.eRung`, `FoamCat.fRung`: the ladders with one rung.

A web is a word of steps; as in `Canon.Bicategory.Presented` the last letter acts first.
Positions are counted from `0`.
-/

namespace FoamCat

/-- A trivalent vertex of a left-directed web, placed in a sequence of non-zero labels:
`merge p` merges the edges at the positions `p` and `p + 1`, and `split p a` splits the edge at
the position `p` so that its left part has the label `a`.

See more: queffelec-rose-athfraksl-n-foam p.59
Convention: left means smaller index, that is towards the first point of a sequence and, in the pictures of Queffelec and Rose, towards the back. A web is a word of vertices at distinct heights, the last one met first; foams between such words identify the orders of distant vertices. -/
inductive WebStep : Type
  /-- The merge of the edges at the positions `p` and `p + 1`. -/
  | merge (p : ℕ)
  /-- The split of the edge at the position `p`, with left part `a`. -/
  | split (p a : ℕ)
  deriving DecidableEq

namespace WebStep

/-- The position of the left-most edge at a vertex. -/
def pos : WebStep → ℕ
  | .merge p => p
  | .split p _ => p

/-- The vertex moved `q` positions to the right. -/
def shift (q : ℕ) : WebStep → WebStep
  | .merge p => .merge (q + p)
  | .split p a => .split (q + p) a

/-- The effect of `merge p` on a sequence of labels; the merged labels are non-zero and their sum
is at most `n`. -/
def mergeLabels (n : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, a :: b :: r => if 0 < a ∧ 0 < b ∧ a + b ≤ n then some ((a + b) :: r) else none
  | p + 1, a :: r => (mergeLabels n p r).map (a :: ·)
  | _, _ => none

/-- The effect of `split p a` on a sequence of labels; both new labels are non-zero. -/
def splitLabels (a : ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, c :: r => if 0 < a ∧ a < c then some (a :: (c - a) :: r) else none
  | p + 1, b :: r => (splitLabels a p r).map (b :: ·)
  | _, _ => none

/-- The sequence of labels after a vertex, or `none` when the vertex does not fit the sequence,
would merge into a label above `n` or would split off the label `0`. -/
def apply (n : ℕ) : WebStep → List ℕ → Option (List ℕ)
  | .merge p, l => mergeLabels n p l
  | .split p a, l => splitLabels a p l

end WebStep

/-- The action of the vertices on the objects of the `sl_n` foam 2-category whose labels `0` are
erased: `some l` is the sequence `l` of labels in `{1, …, n}` and `none` is the zero object,
which absorbs every vertex. A vertex with an edge labelled `0` is erased along with that edge, so
it is no `WebStep`: the web from `(a)` to `(a, 0)` is the empty word, which fixes `some [a]`
(`splitWord`, `mergeWord`). A step stands for a vertex whose three edges remain. On a sequence of
labels in `{1, …, n}` it acts when the labels that it makes are in `{1, …, n}` too, and leads to
the zero object otherwise.

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.66
Convention: a vertex with a `0` leg is no step, its edge is erased: `(a)` to `(a,0)` is the empty word, a non-zero web (`splitWord`). Only steps leaving `{1, …, n}` give zero, as p.66. Lists with a `0` get defaults. From `none` no word leads to a sequence: that zero 1-morphism is the empty sum of `nFoam`. 
More exactly, this is so on labels in `{1, …, n}`. Other lists are no objects and get defaults: a
split acts on a label above `n` too. -/
def webAct (n : ℕ) (s : WebStep) (o : Option (List ℕ)) : Option (List ℕ) :=
  o.bind (s.apply n)

/-- A trivalent vertex of a left-directed enhanced `sl_n` web, given by the labels of the two
edges on its branched side: a merge or a split. All edges point left, and the third edge
carries the sum of the two labels (`Vertex.input`, `Vertex.output`).

See more: queffelec-rose-athfraksl-n-foam p.59
See more: queffelec-rose-athfraksl-n-foam p.31
Convention: enhanced webs keep their edges labelled `n`, so there is no tag; labels are any natural numbers and `n` is no parameter: the vertices of level `n` are those whose three labels lie in `{1, …, n}`, exactly those on which `webAct n` acts. 
More exactly, `webAct n` realises these when the labels that come in are at most `n`. -/
inductive Vertex : Type
  /-- Edges `a` (left) and `b` (right) merge into `a + b`. -/
  | merge (a b : ℕ)
  /-- An edge `a + b` splits into `a` (left) and `b` (right). -/
  | split (a b : ℕ)
  deriving DecidableEq

namespace Vertex

/-- The two labels that determine a vertex. -/
def labels : Vertex → List ℕ
  | .merge a b => [a, b]
  | .split a b => [a, b]

/-- The labels of the incoming edges. -/
def input : Vertex → List ℕ
  | .merge a b => [a, b]
  | .split a b => [a + b]

/-- The labels of the outgoing edges. -/
def output : Vertex → List ℕ
  | .merge a b => [a + b]
  | .split a b => [a, b]

/-- The vertex at the position `p`. -/
def step : Vertex → ℕ → WebStep
  | .merge _ _, p => .merge p
  | .split a _, p => .split p a

end Vertex

/-- The vertex that a step makes in the sequence `s`. -/
def WebStep.vertex : WebStep → List ℕ → Vertex
  | .merge i, s => .merge (s.getD i 0) (s.getD (i + 1) 0)
  | .split i a, s => .split a (s.getD i 0 - a)

/-- A sequence of labels with the zeros deleted. -/
def eraseZeros (l : List ℕ) : List ℕ := l.filter (· ≠ 0)

/-- The web with at most one vertex that merges `a` and `b`, standing to the right of the
labels `L`: no vertex when one of the two edges is erased. -/
def mergeWord (L : List ℕ) (a b : ℕ) : List WebStep :=
  if a = 0 ∨ b = 0 then [] else [.merge (eraseZeros L).length]

/-- The web with at most one vertex that splits `a + b` into `a` and `b`, standing to the right
of the labels `L`: no vertex when one of the two edges is erased. -/
def splitWord (L : List ℕ) (a b : ℕ) : List WebStep :=
  if a = 0 ∨ b = 0 then [] else [.split (eraseZeros L).length a]

/-- The ladder of a divided power of `E` on two neighbouring points: from the labels `L`, `a`,
`b + r` to `L`, `a + r`, `b`, a rung `r` leaving the right upright and joining the left one.

Convention: the split at the bottom of the rung is the last letter, so it is met first. -/
def eRung (L : List ℕ) (a b r : ℕ) : List WebStep :=
  mergeWord L a r ++ splitWord (L ++ [a]) r b

/-- The ladder of a divided power of `F` on two neighbouring points: from the labels `L`,
`a + r`, `b` to `L`, `a`, `r + b`, a rung `r` leaving the left upright and joining the right
one.

Convention: as for `eRung`. -/
def fRung (L : List ℕ) (a b r : ℕ) : List WebStep :=
  mergeWord (L ++ [a]) r b ++ splitWord L a r

theorem eraseZeros_append (u v : List ℕ) : eraseZeros (u ++ v) = eraseZeros u ++ eraseZeros v :=
  List.filter_append u v

theorem eraseZeros_cons_zero (v : List ℕ) : eraseZeros (0 :: v) = eraseZeros v := rfl

theorem eraseZeros_cons {a : ℕ} (ha : a ≠ 0) (v : List ℕ) :
    eraseZeros (a :: v) = a :: eraseZeros v := by
  simp [eraseZeros, ha]

theorem webAct_merge {n a b : ℕ} (u v : List ℕ) (ha : 0 < a) (hb : 0 < b) (h : a + b ≤ n) :
    webAct n (.merge u.length) (some (u ++ a :: b :: v)) = some (u ++ (a + b) :: v) := by
  simp only [webAct, Option.bind_some, WebStep.apply]
  induction u with
  | nil => simp [WebStep.mergeLabels, ha, hb, h]
  | cons x u ih => simp [WebStep.mergeLabels, ih]

theorem webAct_split {n a b : ℕ} (u v : List ℕ) (ha : 0 < a) (hb : 0 < b) :
    webAct n (.split u.length a) (some (u ++ (a + b) :: v)) = some (u ++ a :: b :: v) := by
  simp only [webAct, Option.bind_some, WebStep.apply]
  induction u with
  | nil => simp [WebStep.splitLabels, ha, hb]
  | cons x u ih => simp [WebStep.splitLabels, ih]

/-- A merge with the zeros erased. -/
theorem wordAct_mergeWord {n : ℕ} (L : List ℕ) (a b : ℕ) (R : List ℕ) (h : a + b ≤ n) :
    PresentedBicategory.wordAct (webAct n) (mergeWord L a b)
        (some (eraseZeros (L ++ [a, b] ++ R))) =
      some (eraseZeros (L ++ [a + b] ++ R)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mergeWord, eraseZeros_append, eraseZeros_cons_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [mergeWord, eraseZeros_append, eraseZeros_cons ha, eraseZeros_cons_zero]
  have hab : a + b ≠ 0 := by omega
  simp [mergeWord, ha, hb, eraseZeros_append, eraseZeros_cons ha, eraseZeros_cons hb,
    eraseZeros_cons hab, webAct_merge _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) h]

/-- A split with the zeros erased. -/
theorem wordAct_splitWord {n : ℕ} (L : List ℕ) (a b : ℕ) (R : List ℕ) :
    PresentedBicategory.wordAct (webAct n) (splitWord L a b)
        (some (eraseZeros (L ++ [a + b] ++ R))) =
      some (eraseZeros (L ++ [a, b] ++ R)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [splitWord, eraseZeros_append, eraseZeros_cons_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [splitWord, eraseZeros_append, eraseZeros_cons ha, eraseZeros_cons_zero]
  have hab : a + b ≠ 0 := by omega
  simp [splitWord, ha, hb, eraseZeros_append, eraseZeros_cons ha, eraseZeros_cons hb,
    eraseZeros_cons hab, webAct_split (n := n) _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)]

/-- The ladder of `E` joins its two sequences. -/
theorem wordAct_eRung {n : ℕ} (L : List ℕ) (a b r : ℕ) (R : List ℕ) (h : a + r ≤ n) :
    PresentedBicategory.wordAct (webAct n) (eRung L a b r)
        (some (eraseZeros (L ++ [a, r + b] ++ R))) =
      some (eraseZeros (L ++ [a + r, b] ++ R)) := by
  have h1 := wordAct_splitWord (n := n) (L ++ [a]) r b R
  have h2 := wordAct_mergeWord L a r (b :: R) h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
  rw [eRung, PresentedBicategory.wordAct_append, h1, h2]

/-- The ladder of `F` joins its two sequences. -/
theorem wordAct_fRung {n : ℕ} (L : List ℕ) (a b r : ℕ) (R : List ℕ) (h : r + b ≤ n) :
    PresentedBicategory.wordAct (webAct n) (fRung L a b r)
        (some (eraseZeros (L ++ [a + r, b] ++ R))) =
      some (eraseZeros (L ++ [a, r + b] ++ R)) := by
  have h1 := wordAct_splitWord (n := n) L a r (b :: R)
  have h2 := wordAct_mergeWord (L ++ [a]) r b R h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
  rw [fRung, PresentedBicategory.wordAct_append, h1, h2]

end FoamCat
