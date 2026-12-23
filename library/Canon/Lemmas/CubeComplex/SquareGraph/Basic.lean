/-
Paths of a square graph up to pushing them across squares.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Logic.Relation

/-!
# Square graphs with the cube condition

A square graph is the two-skeleton of a nonpositively curved cube complex, seen from its ends of
edges. Two adjacent ends `a`, `b` span a square, in which the side after `a` is `slide a b`, so
the paths `[a, slide a b]` and `[b, slide b a]` are exchanged by a swap. Three pairwise adjacent
ends span a cube.

By the cube condition, equivalent paths with different first edges come from one square there
(Garside's argument), so being reduced, that is, admitting no backtrack after swaps, can be
checked edge by edge from the end.

## Main results

* `CubeComplex.SquareGraph.Swaps.cancel`: first edges of equivalent paths.
* `CubeComplex.SquareGraph.Reduced.swaps`: swaps keep reduced paths reduced.
* `CubeComplex.SquareGraph.reduced_concat_or`: appending an edge to a reduced path.
-/

universe u v

namespace CubeComplex

/-- The edges, squares and corners of cubes of a nonpositively curved cube complex. -/
structure SquareGraph (V : Type u) (E : Type v) where
  /-- The start of an oriented edge. -/
  origin : E → V
  /-- The reversed edge. -/
  rev : E → E
  /-- Reversing twice gives the edge back. -/
  rev_rev : ∀ a, rev (rev a) = a
  /-- Two ends are consecutive sides of a square. -/
  Adj : E → E → Prop
  /-- The side after `a` in the square of `a` and `b`. -/
  slide : E → E → E
  /-- Adjacency is symmetric. -/
  adj_symm : ∀ {a b}, Adj a b → Adj b a
  /-- Adjacent ends are different. -/
  adj_ne : ∀ {a b}, Adj a b → a ≠ b
  /-- Adjacent ends start at one vertex. -/
  adj_origin : ∀ {a b}, Adj a b → origin a = origin b
  /-- The side after `a` starts at the other end of `a`. -/
  slide_origin : ∀ {a b}, Adj a b → origin (slide a b) = origin (rev a)
  /-- The square closes. -/
  slide_target : ∀ {a b}, Adj a b → origin (rev (slide a b)) = origin (rev (slide b a))
  /-- The square seen from the other end of `a`. -/
  adj_rev_slide : ∀ {a b}, Adj a b → Adj (rev a) (slide a b)
  /-- From the other end of `a` the side after `rev a` is `b`. -/
  slide_rev_slide : ∀ {a b}, Adj a b → slide (rev a) (slide a b) = b
  /-- From the other end of `a` the side after the next one is the reversed opposite side. -/
  slide_slide_rev : ∀ {a b}, Adj a b → slide (slide a b) (rev a) = rev (slide b a)
  /-- Three pairwise adjacent ends span a cube. -/
  cube : ∀ {a b c}, Adj a b → Adj a c → Adj b c → Adj (slide a b) (slide a c) ∧
    slide (slide a b) (slide a c) = slide (slide b a) (slide b c)

namespace SquareGraph

variable {V : Type u} {E : Type v} (S : SquareGraph V E)

/-- The end of an oriented edge. -/
def target (a : E) : V :=
  S.origin (S.rev a)

theorem target_rev (a : E) : S.target (S.rev a) = S.origin a := by
  rw [target, S.rev_rev]

variable {S}

/-- The side after `a` determines the end next to `a`. -/
theorem slide_inj {a b c : E} (hb : S.Adj a b) (hc : S.Adj a c)
    (h : S.slide a b = S.slide a c) : b = c := by
  rw [← S.slide_rev_slide hb, h, S.slide_rev_slide hc]

/-- The cube condition backwards. -/
theorem adj_of_adj_slide {a b c : E} (hb : S.Adj a b) (hc : S.Adj a c)
    (h : S.Adj (S.slide a b) (S.slide a c)) : S.Adj b c := by
  have := (S.cube (S.adj_rev_slide hb) (S.adj_rev_slide hc) h).1
  rwa [S.slide_rev_slide hb, S.slide_rev_slide hc] at this

/-- The corner of a square away from the first one. -/
theorem adj_rev_slide_rev_slide {a b : E} (h : S.Adj a b) :
    S.Adj (S.rev (S.slide a b)) (S.rev (S.slide b a)) := by
  have := S.adj_rev_slide (S.adj_symm (S.adj_rev_slide h))
  rwa [S.slide_slide_rev h] at this

variable (S)

/-- One swap: two consecutive edges are pushed across their square. -/
inductive Swap : List E → List E → Prop
  | square {a b : E} (p : List E) :
      S.Adj a b → Swap (a :: S.slide a b :: p) (b :: S.slide b a :: p)
  | cons (x : E) {p q : List E} : Swap p q → Swap (x :: p) (x :: q)

/-- Paths that differ by swaps. -/
def Swaps : List E → List E → Prop :=
  Relation.ReflTransGen S.Swap

/-- The edges lead from the first vertex to the second. -/
inductive IsPath : V → List E → V → Prop
  | nil (v : V) : IsPath v [] v
  | cons {a : E} {p : List E} {w : V} :
      IsPath (S.target a) p w → IsPath (S.origin a) (a :: p) w

/-- Some equivalent path begins with `a`. -/
def First (p : List E) (a : E) : Prop :=
  ∃ q, S.Swaps p (a :: q)

/-- No edge can be cancelled against the path after it. -/
def Reduced : List E → Prop
  | [] => True
  | x :: p => Reduced p ∧ ¬S.First p (S.rev x)

variable {S}

theorem Swap.symm {p q : List E} (h : S.Swap p q) : S.Swap q p := by
  induction h with
  | square p h => exact Swap.square p (S.adj_symm h)
  | cons x _ ih => exact Swap.cons x ih

theorem Swaps.refl (p : List E) : S.Swaps p p :=
  Relation.ReflTransGen.refl

theorem Swaps.trans {p q r : List E} (h : S.Swaps p q) (h' : S.Swaps q r) : S.Swaps p r :=
  Relation.ReflTransGen.trans h h'

theorem Swaps.symm {p q : List E} (h : S.Swaps p q) : S.Swaps q p := by
  induction h with
  | refl => exact Swaps.refl _
  | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih

theorem Swaps.cons (x : E) {p q : List E} (h : S.Swaps p q) : S.Swaps (x :: p) (x :: q) :=
  Relation.ReflTransGen.lift (fun l => x :: l) (fun _ _ => Swap.cons x) _ _ h

theorem Swaps.of_square {a b : E} (h : S.Adj a b) (p : List E) :
    S.Swaps (a :: S.slide a b :: p) (b :: S.slide b a :: p) :=
  Relation.ReflTransGen.single (Swap.square p h)

theorem Swap.append {p q : List E} (h : S.Swap p q) (r : List E) :
    S.Swap (p ++ r) (q ++ r) := by
  induction h with
  | square p h => exact Swap.square (p ++ r) h
  | cons x _ ih => exact Swap.cons x ih

theorem Swaps.append {p q : List E} (h : S.Swaps p q) (r : List E) :
    S.Swaps (p ++ r) (q ++ r) :=
  Relation.ReflTransGen.lift (fun l => l ++ r) (fun _ _ hs => hs.append r) _ _ h

theorem Swap.length_eq {p q : List E} (h : S.Swap p q) : p.length = q.length := by
  induction h <;> simp [*]

theorem Swaps.length_eq {p q : List E} (h : S.Swaps p q) : p.length = q.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.length_eq

theorem not_first_nil (a : E) : ¬S.First [] a :=
  fun ⟨_, h⟩ => by simpa using h.length_eq

theorem First.of_swaps {p q : List E} {a : E} (h : S.First p a) (hs : S.Swaps p q) :
    S.First q a :=
  h.imp fun _ hr => hs.symm.trans hr

theorem First.append {p : List E} {a : E} (h : S.First p a) (r : List E) :
    S.First (p ++ r) a :=
  h.elim fun q hq => ⟨q ++ r, hq.append r⟩

/-- **First edges of equivalent paths.** They are equal, with equivalent rests, or adjacent,
and then the rests begin with the further sides of their square. -/
theorem Swaps.cancel {a b : E} {u w : List E} (h : S.Swaps (a :: u) (b :: w)) :
    (a = b ∧ S.Swaps u w) ∨ (S.Adj a b ∧
      ∃ z, S.Swaps u (S.slide a b :: z) ∧ S.Swaps w (S.slide b a :: z)) := by
  induction hn : u.length using Nat.strong_induction_on generalizing a b u w with
  | _ n ih =>
  suffices key : ∀ r, S.Swaps (a :: u) r → ∀ b w, r = b :: w →
      (a = b ∧ S.Swaps u w) ∨ (S.Adj a b ∧
        ∃ z, S.Swaps u (S.slide a b :: z) ∧ S.Swaps w (S.slide b a :: z)) from
    key _ h b w rfl
  intro r hr
  induction hr with
  | refl =>
    rintro b w ⟨⟩
    exact Or.inl ⟨rfl, Swaps.refl _⟩
  | @tail m r hm hs ih' =>
    rintro b w rfl
    cases hs with
    | @square c _ q hcb =>
      rcases ih' _ _ rfl with ⟨rfl, hu⟩ | ⟨hac, z, hu, hy⟩
      · exact Or.inr ⟨hcb, q, hu, Swaps.refl _⟩
      · have hlen : q.length < n := by
          have h1 := hu.length_eq
          have h2 := hy.length_eq
          simp only [List.length_cons] at h1 h2
          omega
        rcases ih _ hlen hy rfl with ⟨heq, hqz⟩ | ⟨hadj, t, hq, hz⟩
        · obtain rfl := slide_inj hcb (S.adj_symm hac) heq
          exact Or.inl ⟨rfl, hu.trans (Swaps.cons _ hqz.symm)⟩
        · have hca := S.adj_symm hac
          have hba := adj_of_adj_slide hcb hca hadj
          have hab := S.adj_symm hba
          refine Or.inr ⟨hab, S.slide (S.slide a b) (S.slide a c) :: t, ?_, ?_⟩
          · have e := (S.cube hca hcb hab).2
            have hsq := (S.cube hac hab hcb).1
            rw [e] at hz
            exact (hu.trans (Swaps.cons _ hz)).trans (Swaps.of_square hsq t)
          · have e := (S.cube hcb hca hba).2
            have e' := (S.cube hab hac (S.adj_symm hcb)).2
            have hsq := (S.cube (S.adj_symm hcb) hba hca).1
            rw [e] at hq
            rw [e']
            exact (Swaps.cons _ hq).trans (Swaps.of_square hsq t)
    | @cons _ y q hyq =>
      rcases ih' _ _ rfl with ⟨rfl, hu⟩ | ⟨hab, z, hu, hy⟩
      · exact Or.inl ⟨rfl, hu.trans (Relation.ReflTransGen.single hyq)⟩
      · exact Or.inr ⟨hab, z, hu,
          (Relation.ReflTransGen.single hyq.symm : S.Swaps _ _).trans hy⟩

theorem Reduced.tail {x : E} {p : List E} (h : S.Reduced (x :: p)) : S.Reduced p :=
  h.1

theorem Reduced.swap {p q : List E} (h : S.Reduced p) (hs : S.Swap p q) : S.Reduced q := by
  induction hs with
  | @square a b p hab =>
    obtain ⟨⟨hp, h₁⟩, h₂⟩ := h
    refine ⟨⟨hp, fun ⟨q, hq⟩ => h₂ ⟨b :: q, ?_⟩⟩, fun ⟨q, hq⟩ => ?_⟩
    · refine (Swaps.cons _ hq).trans ?_
      have := Swaps.of_square (S.adj_symm (S.adj_rev_slide hab)) q
      rwa [S.slide_slide_rev hab, S.slide_rev_slide hab] at this
    · have hba := S.adj_symm hab
      rcases hq.cancel with ⟨he, -⟩ | ⟨-, z, hz, -⟩
      · exact S.adj_ne (S.adj_rev_slide hba) he.symm
      · exact h₁ ⟨z, by rwa [S.slide_slide_rev hba] at hz⟩
  | cons x hs ih =>
    exact ⟨ih h.1, fun hf => h.2 (hf.of_swaps (Relation.ReflTransGen.single hs.symm))⟩

theorem Reduced.swaps {p q : List E} (h : S.Reduced p) (hs : S.Swaps p q) : S.Reduced q := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact ih.swap hs

theorem Reduced.of_append {p r : List E} (h : S.Reduced (p ++ r)) : S.Reduced p := by
  induction p with
  | nil => trivial
  | cons x p ih => exact ⟨ih h.1, fun hf => h.2 (hf.append r)⟩

theorem reduced_singleton (a : E) : S.Reduced [a] :=
  ⟨trivial, not_first_nil _⟩

theorem IsPath.swap {v w : V} {p q : List E} (h : S.IsPath v p w) (hs : S.Swap p q) :
    S.IsPath v q w := by
  induction hs generalizing v with
  | @square a b p hab =>
    cases h with
    | cons h =>
      rw [S.adj_origin hab]
      refine IsPath.cons ?_
      rw [target, ← S.slide_origin (S.adj_symm hab)]
      refine IsPath.cons ?_
      rw [target, ← S.slide_target hab]
      generalize S.target a = o at h
      cases h with
      | cons h => exact h
  | cons x _ ih =>
    cases h with
    | cons h => exact IsPath.cons (ih h)

theorem IsPath.swaps {v w : V} {p q : List E} (h : S.IsPath v p w) (hs : S.Swaps p q) :
    S.IsPath v q w := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact ih.swap hs

theorem IsPath.tail {v w : V} {a : E} {p : List E} (h : S.IsPath v (a :: p) w) :
    S.origin a = v ∧ S.IsPath (S.target a) p w := by
  cases h with
  | cons h => exact ⟨rfl, h⟩

theorem IsPath.append {u v w : V} {p q : List E} (h : S.IsPath u p v) (h' : S.IsPath v q w) :
    S.IsPath u (p ++ q) w := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact IsPath.cons (ih h')

theorem IsPath.split {u w : V} {p q : List E} (h : S.IsPath u (p ++ q) w) :
    ∃ v, S.IsPath u p v ∧ S.IsPath v q w := by
  induction p generalizing u with
  | nil => exact ⟨u, IsPath.nil u, h⟩
  | cons x p ih =>
    obtain ⟨hx, h⟩ := h.tail
    obtain ⟨v, h₁, h₂⟩ := ih h
    exact ⟨v, hx ▸ IsPath.cons h₁, h₂⟩

variable (S)

/-- The side of a square opposite to an edge. -/
def IsOpposite (a a' : E) : Prop :=
  ∃ b, S.Adj b a ∧ a' = S.slide b a

/-- Edges crossing the same hyperplane in the same direction. -/
def Parallel : E → E → Prop :=
  Relation.EqvGen S.IsOpposite

variable {S}

theorem Parallel.refl (a : E) : S.Parallel a a :=
  Relation.EqvGen.refl a

theorem Parallel.symm {a b : E} (h : S.Parallel a b) : S.Parallel b a :=
  Relation.EqvGen.symm _ _ h

theorem Parallel.trans {a b c : E} (h : S.Parallel a b) (h' : S.Parallel b c) :
    S.Parallel a c :=
  Relation.EqvGen.trans _ _ _ h h'

theorem parallel_slide {a b : E} (h : S.Adj b a) : S.Parallel a (S.slide b a) :=
  Relation.EqvGen.rel _ _ ⟨b, h, rfl⟩

theorem Parallel.rev {a b : E} (h : S.Parallel a b) : S.Parallel (S.rev a) (S.rev b) := by
  induction h with
  | rel a a' h =>
    obtain ⟨b, hba, rfl⟩ := h
    rw [← S.slide_slide_rev (S.adj_symm hba)]
    exact parallel_slide (S.adj_symm (S.adj_rev_slide (S.adj_symm hba)))
  | refl a => exact Parallel.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A first edge of a path with one edge appended is a first edge of the path, or is parallel to
the appended edge, and then it can be pushed to the end. -/
theorem First.of_concat {r : List E} {x a : E} (h : S.First (r ++ [x]) a) :
    S.First r a ∨ (S.Parallel a x ∧ ∃ s, S.Swaps (S.rev a :: r) (s ++ [S.rev x])) := by
  induction r generalizing a with
  | nil =>
    obtain ⟨q, hq⟩ := h
    rcases hq.cancel with ⟨rfl, -⟩ | ⟨-, z, hz, -⟩
    · exact Or.inr ⟨Parallel.refl x, [], Swaps.refl _⟩
    · simpa using hz.length_eq
  | cons b r ih =>
    obtain ⟨q, hq⟩ := h
    rcases Swaps.cancel (u := r ++ [x]) hq with ⟨rfl, -⟩ | ⟨hba, z, hz, -⟩
    · exact Or.inl ⟨r, Swaps.refl _⟩
    · rcases ih ⟨z, hz⟩ with ⟨q', hq'⟩ | ⟨hpar, s, hs⟩
      · exact Or.inl ⟨_, (Swaps.cons b hq').trans (Swaps.of_square hba q')⟩
      · refine Or.inr ⟨(parallel_slide hba).trans hpar, S.slide a b :: s, ?_⟩
        have hab := S.adj_symm hba
        have := Swaps.of_square (S.adj_rev_slide hab) r
        rw [S.slide_rev_slide hab, S.slide_slide_rev hab] at this
        exact this.trans (Swaps.cons _ hs)

/-- A reduced path stays reduced when an edge is appended, unless it can end with the reversed
edge. -/
theorem reduced_concat_or {r : List E} (h : S.Reduced r) (x : E) :
    S.Reduced (r ++ [x]) ∨ ∃ s, S.Swaps r (s ++ [S.rev x]) := by
  induction r with
  | nil => exact Or.inl (reduced_singleton x)
  | cons y r ih =>
    rcases ih h.1 with hr | ⟨s, hs⟩
    · by_cases hf : S.First (r ++ [x]) (S.rev y)
      · rcases hf.of_concat with hf' | ⟨-, s, hs⟩
        · exact absurd hf' h.2
        · rw [S.rev_rev] at hs
          exact Or.inr ⟨s, hs⟩
      · exact Or.inl ⟨hr, hf⟩
    · exact Or.inr ⟨y :: s, Swaps.cons y hs⟩

end SquareGraph

end CubeComplex
