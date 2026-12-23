import Canon.FusionRules.HomSystem
import Canon.FusionRules.TangleWord
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The cabling axiom

A reduced tangle functor for a set of labels `L` consists of a Hom system `W` for `L` and of
linear maps `[t]^x : W^x_{l₁} → W^x_{l₂}`, one for every label `x` and every ribbon tangle `t`
with labelled ribbons, where `l₁` and `l₂` are the rows of labels of the ends of `t` below and
above. The cabling axiom computes the value of a tangle one of whose ribbons has been replaced
by parallel copies of itself, labelled `a₁, …, aₙ`, from the values of the tangle with a single
label `y` on that ribbon, the space `W^y_{(a₁, …, aₙ)}` of the Hom system taking the place of
the parallel copies. The axiom itself is not declared; this file has the cables.

## Main definitions

* `FusionRules.SatisfiesCabling.cable`: a word of elementary tangles with every strand replaced
  by a row of parallel strands.
* `FusionRules.SatisfiesCabling.ribbons`: the number of marked ribbons of a word some of whose
  ribbons are marked.
* `FusionRules.SatisfiesCabling.dualElement`: the element of a pairing that corresponds to the
  identity.
-/

open scoped DirectSum TensorProduct

namespace FusionRules

universe u u' v w

namespace SatisfiesCabling

section Cable

variable {M : Type u} {N : Type u'} {dual : M → M} {dual' : N → N}

/-- The dual `l* = (âₙ, …, â₁)` of a row `l = (a₁, …, aₙ)` of labels: the row read backwards,
with every label replaced by its dual. -/
def dualRow (dual' : N → N) (l : List N) : List N :=
  (l.map dual').reverse

/-- The strand labelled `a` crossing the parallel strands of the row `v`, from their left to
their right, over them if `over` holds and under them if not, first the leftmost strand of
`v`. -/
def crossRow (dual' : N → N) (over : Bool) (a : N) :
    (v : List N) → TangleWord dual' (a :: v) (v ++ [a])
  | [] => .nil [a]
  | b :: v =>
    .cons [] (if over then .crossing a b else .crossingInv a b) v (r' := b :: a :: v)
      (by cases over <;> rfl) (by cases over <;> rfl)
      ((crossRow dual' over a v).whisker [b] [] (by simp) (by simp))

/-- The parallel strands of the row `u` crossing those of the row `v`, from their left to
their right, over them if `over` holds and under them if not: every strand of `u` crosses every
strand of `v` once, first the rightmost strand of `u`. -/
def crossRows (dual' : N → N) (over : Bool) :
    (u v : List N) → TangleWord dual' (u ++ v) (v ++ u)
  | [], v => .ofEq (by simp)
  | a :: u, v =>
    ((crossRows dual' over u v).whisker [a] [] (r' := a :: (v ++ u)) (by simp) (by simp)).comp
      ((crossRow dual' over a v).whisker [] u (by simp) (by simp))

/-- Nested cups: the arcs with both ends above that join the strands of the row `u` to those of
its dual `u*` on its right, the innermost arc being the last one. -/
def cupRow (dual' : N → N) : (u : List N) → TangleWord dual' [] (u ++ dualRow dual' u)
  | [] => .nil []
  | a :: u =>
    .cons [] (.cup a) [] rfl rfl
      ((cupRow dual' u).whisker [a] [dual' a] (by simp) (by simp [dualRow]))

/-- Nested caps: the arcs with both ends below that join the strands of the row `u` to those of
its dual `u*` on its right, the innermost arc being the first one. -/
def capRow (dual' : N → N) : (u : List N) → TangleWord dual' (u ++ dualRow dual' u) []
  | [] => .nil []
  | a :: u =>
    ((capRow dual' u).whisker [a] [dual' a] (r' := [a, dual' a]) (by simp [dualRow])
      (by simp)).comp (.cons [] (.cap a) [] rfl rfl (.nil []))

/-- An elementary tangle with every strand replaced by a row of parallel strands, the strand
labelled `a` by the row `f a`, where `f â = (f a)*`: a crossing becomes the crossing of two
rows, in which every strand of one row crosses every strand of the other in the same way, and a
cup or a cap becomes nested cups or caps. -/
def cableLetter (f : M → List N) (hf : ∀ a, f (dual a) = dualRow dual' (f a)) :
    (g : TangleLetter M) → TangleWord dual' ((g.bottom dual).flatMap f) ((g.top dual).flatMap f)
  | .crossing a b => (crossRows dual' true (f a) (f b)).whisker [] [] (by simp) (by simp)
  | .crossingInv a b => (crossRows dual' false (f a) (f b)).whisker [] [] (by simp) (by simp)
  | .cup a => (cupRow dual' (f a)).whisker [] [] (by simp) (by simp [hf])
  | .cap a => (capRow dual' (f a)).whisker [] [] (by simp [hf]) (by simp)

theorem isWord_cable (f : M → List N) (hf : ∀ a, f (dual a) = dualRow dual' (f a))
    {w : List (List M × TangleLetter M × List M)} {r r' : List M}
    (hw : TangleWord.IsWord dual w r r') :
    TangleWord.IsWord dual'
      (w.flatMap fun t =>
        ((cableLetter f hf t.2.1).whisker (t.1.flatMap f) (t.2.2.flatMap f) rfl rfl).1)
      (r.flatMap f) (r'.flatMap f) := by
  induction w generalizing r with
  | nil => exact congrArg (List.flatMap f) hw
  | cons t w ih =>
    obtain ⟨p, g, s⟩ := t
    have h1 := ((cableLetter f hf g).whisker (p.flatMap f) (s.flatMap f) rfl rfl).2
    have h2 := ih hw.2
    rw [List.flatMap_append, List.flatMap_append] at h2
    rw [hw.1, List.flatMap_append, List.flatMap_append, List.flatMap_cons]
    exact h1.append h2

/-- A word of elementary tangles with every strand replaced by a row of parallel strands, the
strand labelled `a` by the row `f a`, where `f â = (f a)*`: the rows of ends and the elementary
tangles are replaced accordingly. -/
def cable (f : M → List N) (hf : ∀ a, f (dual a) = dualRow dual' (f a)) {r r' : List M}
    (w : TangleWord dual r r') : TangleWord dual' (r.flatMap f) (r'.flatMap f) :=
  ⟨w.1.flatMap fun t =>
    ((cableLetter f hf t.2.1).whisker (t.1.flatMap f) (t.2.2.flatMap f) rfl rfl).1,
    isWord_cable f hf w.2⟩

end Cable

variable {L : Type u} {dual : L → L}

section Ribbon

/-- The label in `L` of a strand of a tangle one of whose ribbons is marked, when the marked
ribbon gets the label `y`: a label of `L` is kept, the mark `Sum.inr false` of the ribbon
becomes `y` and the mark `Sum.inr true` of the ribbon read backwards becomes `ŷ`. -/
def ribbonLabel (dual : L → L) (y : L) : L ⊕ Bool → L
  | .inl a => a
  | .inr false => y
  | .inr true => dual y

/-- The row of labels in `L` of the strands that replace a strand of a tangle one of whose
ribbons is marked, when the marked ribbon is replaced by parallel copies labelled by the row
`l`: a strand with a label of `L` is kept, a strand with the mark `Sum.inr false` of the ribbon
becomes the row `l` and a strand with the mark `Sum.inr true` of the ribbon read backwards
becomes the dual row `l*`. -/
def cableLabel (dual : L → L) (l : List L) : L ⊕ Bool → List L
  | .inl a => [a]
  | .inr false => l
  | .inr true => dualRow dual l

/-- The tangle `t_y`: the word `D`, one of whose ribbons is marked, with the label `y` on the
marked ribbon. -/
def label (hd : ∀ a, dual (dual a) = a) (y : L) {r r' : List (L ⊕ Bool)}
    (D : TangleWord (Sum.map dual not) r r') :
    TangleWord dual (r.map (ribbonLabel dual y)) (r'.map (ribbonLabel dual y)) :=
  D.map (ribbonLabel dual y) fun a => by
    rcases a with a | _ | _
    · rfl
    · rfl
    · exact (hd y).symm

/-- The tangle `t'`: the word `D`, one of whose ribbons is marked, with the marked ribbon
replaced by parallel copies of itself labelled by the row `l`. -/
def ribbonCable (hd : ∀ a, dual (dual a) = a) (l : List L) {r r' : List (L ⊕ Bool)}
    (D : TangleWord (Sum.map dual not) r r') :
    TangleWord dual (r.flatMap (cableLabel dual l)) (r'.flatMap (cableLabel dual l)) :=
  cable (cableLabel dual l)
    (fun a => by
      rcases a with a | _ | _
      · rfl
      · rfl
      · simp [cableLabel, dualRow, Function.comp_def, hd]) D

/-- One step of the count of the marked ribbons of a word, at an elementary tangle `g` with
`k` parallel strands on its left. The state `(ids, n, c)` lists for every end of the row below
`g` a name `ids[i]` of the piece of ribbon that ends there, two ends having the same name when
their pieces are joined below; `n` is a name not yet used and `c` the number of marked ribbons
met so far. A crossing exchanges two names; a cup starts a piece with a new name, which is one
more ribbon if it is marked; a cap joins the pieces of its two ends, which is one ribbon fewer
if it is marked and the two pieces had different names, and it gives both pieces the same
name. -/
def ribbonsStep (g : TangleLetter (L ⊕ Bool)) (k : ℕ) : List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ
  | (ids, n, c) =>
    match g with
    | .crossing _ _ | .crossingInv _ _ =>
      (ids.take k ++ [ids.getD (k + 1) 0, ids.getD k 0] ++ ids.drop (k + 2), n, c)
    | .cup a => (ids.take k ++ [n, n] ++ ids.drop k, n + 1, if a.isRight then c + 1 else c)
    | .cap a =>
      ((ids.take k ++ ids.drop (k + 2)).map fun e =>
          if e = ids.getD (k + 1) 0 then ids.getD k 0 else e,
        n, if a.isRight ∧ ids.getD k 0 ≠ ids.getD (k + 1) 0 then c - 1 else c)

/-- The number of marked ribbons of a word of elementary tangles with labels in `L ⊕ Bool`,
the labels `Sum.inr false` and `Sum.inr true` being the marks: the number of connected pieces
of the union of the marked strands. At the row below, every end is a piece of its own, and
every marked end counts for one ribbon; the elementary tangles are then taken one after the
other, from the lowest. -/
def ribbons {r r' : List (L ⊕ Bool)} (D : TangleWord (Sum.map dual not) r r') : ℕ :=
  (D.1.foldl (fun σ t => ribbonsStep t.2.1 t.1.length σ)
    (List.range r.length, r.length, r.countP Sum.isRight)).2.2

end Ribbon

variable {k : Type w} [Field k]

/-- The element of `V ⊗ V'` that corresponds to the identity of `V` when a perfect pairing
`B : V ⊗ V' → k` of vector spaces of finite dimension identifies `V'` with the dual of `V`: the
sum of the `eᵢ ⊗ eⁱ` for a basis `eᵢ` of `V` and the vectors `eⁱ` of `V'` with
`B (eⱼ, eⁱ) = δᵢⱼ`. -/
noncomputable def dualElement {V V' : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] (B : V →ₗ[k] V' →ₗ[k] k) [B.IsPerfPair] : V ⊗[k] V' :=
  LinearMap.lTensor V B.flip.toPerfPair.symm.toLinearMap (coevaluation k V 1)

end SatisfiesCabling

end FusionRules
