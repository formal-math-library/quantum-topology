import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Diagrams for linear 2-categories given by generators and relations

This file prepares the construction of a strict `k`-linear 2-category from generators and
relations (Rouquier, *2-Kac-Moody algebras*, 2.2.3), in the following form.

* The objects form a type `X`, and there is a type `L` of letters with an action
  `act : L → X → X`. A 1-morphism with source `a` is a word `w : List L`; its target is
  `wordAct act w a`, where the last letter of `w` acts first (as in a composite of functions).
* There is a type `G` of generating 2-morphisms. The generator `g` lives over the object
  `reg g` and goes from the word `dom g` to the word `cod g` (both with source `reg g`).
* A layer `(u, g, v)` is the generator `g` with the words `u` and `v` written on its two sides.
  Seen from a base object `a`, it goes from `u ++ dom g ++ v` to `u ++ cod g ++ v`, provided
  `reg g = wordAct act v a`.
* A diagram is a list of layers, each starting at the word where the previous one ended. Its
  value is the product of its layers in the free algebra `PreCell k L G` on all layers, so that
  the product `m * n` in this algebra reads as the vertical composite: first `m`, then `n`.

The main definitions are `cells` (the span of the diagrams between two words), `ideal` (the
relations between them: the interchange law and the given relations, with words on both
sides and diagrams before and after), and their quotient `Hom₂`, the module of 2-morphisms.
-/

universe u₁ u₂ u₃ u₄

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃}

/-- The object `w a`: the letters of the word `w` act on `a` one after the other, the last
letter first. -/
def wordAct (act : L → X → X) (w : List L) (a : X) : X := w.foldr act a

/-- A layer `(u, g, v)`: the generator `g` with the word `u` before it and the word `v`
after it. -/
abbrev Layer (L : Type u₂) (G : Type u₃) : Type (max u₂ u₃) := List L × G × List L

variable (k : Type u₄) [CommRing k]

/-- The free `k`-algebra on all layers. Its monomials are the lists of layers; the product
`m * n` stands for the vertical composite, first `m` then `n`. -/
abbrev PreCell (L : Type u₂) (G : Type u₃) : Type (max u₂ u₃ u₄) := FreeAlgebra k (Layer L G)

variable (act : L → X → X) (reg : G → X) (dom cod : G → List L)

/-- `IsDiag act reg dom cod a x y d`: seen from the base object `a`, the list of layers `d` is
a diagram from the word `x` to the word `y`. Each layer `(u, g, v)` must satisfy
`reg g = wordAct act v a`, its generator must go between words with the same target, it starts
at the word `u ++ dom g ++ v` reached so far, and it ends at `u ++ cod g ++ v`. The empty list
is a diagram from `x` to `x` only. -/
def IsDiag (a : X) : List L → List L → List (Layer L G) → Prop
  | x, y, [] => x = y
  | x, y, l :: d =>
      reg l.2.1 = wordAct act l.2.2 a ∧
      wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1) ∧
      x = l.1 ++ dom l.2.1 ++ l.2.2 ∧ IsDiag a (l.1 ++ cod l.2.1 ++ l.2.2) y d

/-- The `k`-span, inside the free algebra on the layers, of the diagrams from the word `x` to
the word `y` seen from the base object `a`. -/
def cells (a : X) (x y : List L) : Submodule k (PreCell k L G) :=
  Submodule.span k
    {m | ∃ d, IsDiag act reg dom cod a x y d ∧ m = (d.map (FreeAlgebra.ι k)).prod}

/-- Writing the word `u` before and the word `v` after every layer. -/
def whisk (u v : List L) : PreCell k L G →ₐ[k] PreCell k L G :=
  FreeAlgebra.lift k fun l => FreeAlgebra.ι k (u ++ l.1, l.2.1, l.2.2 ++ v)

/-- The interchange elements from `x` to `y`: for two generators `g` and `g'` side by side, with
words `p`, `q`, `r` around them, the difference between applying `g` first and `g'` second
and applying `g'` first and `g` second. Both orders are required to be diagrams. -/
def exch (a : X) (x y : List L) : Set (PreCell k L G) :=
  {m | ∃ (p : List L) (g : G) (q : List L) (g' : G) (r : List L),
      IsDiag act reg dom cod a x y [(p, g, q ++ dom g' ++ r), (p ++ cod g ++ q, g', r)] ∧
      IsDiag act reg dom cod a x y [(p ++ dom g ++ q, g', r), (p, g, q ++ cod g' ++ r)] ∧
      m = FreeAlgebra.ι k (p, g, q ++ dom g' ++ r) * FreeAlgebra.ι k (p ++ cod g ++ q, g', r) -
          FreeAlgebra.ι k (p ++ dom g ++ q, g', r) * FreeAlgebra.ι k (p, g, q ++ cod g' ++ r)}

variable (R : X → List L → List L → Set (PreCell k L G))

/-- The relations between the diagrams from `x` to `y` seen from `a`: the span of all
`α * whisk u v ρ * β`, where `ρ` is an interchange element or a member of the given family
`R` over the object `wordAct act v a`, from a word `x'` to a word `y'`, and `α`, `β` are spans
of diagrams from `x` to `u ++ x' ++ v` and from `u ++ y' ++ v` to `y`. Members of `R` that are
not spans of diagrams between their two words are ignored. -/
def ideal (a : X) (x y : List L) : Submodule k (PreCell k L G) :=
  Submodule.span k
    {m | ∃ (u v x' y' : List L) (ρ α β : PreCell k L G),
      (ρ ∈ R (wordAct act v a) x' y' ∨ ρ ∈ exch k act reg dom cod (wordAct act v a) x' y') ∧
      ρ ∈ cells k act reg dom cod (wordAct act v a) x' y' ∧
      α ∈ cells k act reg dom cod a x (u ++ x' ++ v) ∧
      β ∈ cells k act reg dom cod a (u ++ y' ++ v) y ∧
      m = α * whisk k u v ρ * β}

section Lemmas

variable {k act reg dom cod R}

/-- The empty word acts as the identity. -/
@[simp]
theorem wordAct_nil (a : X) : wordAct act [] a = a := rfl

/-- The first letter of a word acts last. -/
@[simp]
theorem wordAct_cons (l : L) (w : List L) (a : X) :
    wordAct act (l :: w) a = act l (wordAct act w a) := rfl

/-- A concatenation `u ++ v` acts as `v` followed by `u`. -/
theorem wordAct_append (u v : List L) (a : X) :
    wordAct act (u ++ v) a = wordAct act u (wordAct act v a) :=
  List.foldr_append ..

/-- If `v` takes `a` to `b` and `u` takes `b` to `c`, then `u ++ v` takes `a` to `c`. -/
theorem wordAct_append_of_eq {u v : List L} {a b c : X} (hv : wordAct act v a = b)
    (hu : wordAct act u b = c) : wordAct act (u ++ v) a = c := by
  rw [wordAct_append, hv, hu]

/-- The empty list of layers is a diagram from a word to itself. -/
theorem isDiag_nil (a : X) (x : List L) : IsDiag act reg dom cod a x x [] := rfl

/-- The empty list of layers is a diagram only between equal words. -/
theorem isDiag_nil_iff {a : X} {x y : List L} : IsDiag act reg dom cod a x y [] ↔ x = y :=
  Iff.rfl

/-- Unfolding of `IsDiag` on a nonempty list of layers. -/
theorem isDiag_cons_iff {a : X} {x y : List L} {l : Layer L G} {d : List (Layer L G)} :
    IsDiag act reg dom cod a x y (l :: d) ↔
      reg l.2.1 = wordAct act l.2.2 a ∧
      wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1) ∧
      x = l.1 ++ dom l.2.1 ++ l.2.2 ∧
      IsDiag act reg dom cod a (l.1 ++ cod l.2.1 ++ l.2.2) y d :=
  Iff.rfl

/-- Diagrams compose vertically. -/
theorem IsDiag.append {a : X} {x y z : List L} {d e : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) (he : IsDiag act reg dom cod a y z e) :
    IsDiag act reg dom cod a x z (d ++ e) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    exact he
  | cons l d ih => exact ⟨hd.1, hd.2.1, hd.2.2.1, ih hd.2.2.2⟩

/-- The two ends of a diagram are words with the same target. -/
theorem IsDiag.wordAct_eq {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) : wordAct act x a = wordAct act y a := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    rw [hd]
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    rw [← ih h4, h3, wordAct_append, wordAct_append, wordAct_append, wordAct_append, ← h1, h2]

/-- A diagram seen from `wordAct act v a` stays one, seen from `a`, when the word `u` is
written before and `v` after each of its layers. -/
theorem IsDiag.whisk {a : X} {x y : List L} {d : List (Layer L G)} (u v : List L)
    (hd : IsDiag act reg dom cod (wordAct act v a) x y d) :
    IsDiag act reg dom cod a (u ++ x ++ v) (u ++ y ++ v)
      (d.map fun l => (u ++ l.1, l.2.1, l.2.2 ++ v)) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    exact isDiag_nil _ _
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    refine ⟨?_, h2, ?_, ?_⟩
    · rw [h1, wordAct_append]
    · rw [h3]
      simp only [List.append_assoc]
    · have h5 := ih h4
      simp only [List.append_assoc] at h5 ⊢
      exact h5

/-- The product of the layers of a diagram lies in `cells`. -/
theorem prod_mem_cells {a : X} {x y : List L} {d : List (Layer L G)}
    (hd : IsDiag act reg dom cod a x y d) :
    (d.map (FreeAlgebra.ι k)).prod ∈ cells k act reg dom cod a x y :=
  Submodule.subset_span ⟨d, hd, rfl⟩

/-- The unit of the free algebra is the empty diagram. -/
theorem one_mem_cells (a : X) (x : List L) :
    (1 : PreCell k L G) ∈ cells k act reg dom cod a x x := by
  have h := prod_mem_cells (k := k) (isDiag_nil (act := act) (reg := reg) (dom := dom)
    (cod := cod) a x)
  simpa using h

/-- The unit of the free algebra lies in `cells a x y` when `x = y`. -/
theorem one_mem_cells_of_eq (a : X) {x y : List L} (h : x = y) :
    (1 : PreCell k L G) ∈ cells k act reg dom cod a x y := by
  subst h
  exact one_mem_cells a x

/-- Spans of diagrams compose vertically. -/
theorem mul_mem_cells {a : X} {x y z : List L} {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (hn : n ∈ cells k act reg dom cod a y z) :
    m * n ∈ cells k act reg dom cod a x z := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨e, he, rfl⟩ := hn
      rw [← List.prod_append, ← List.map_append]
      exact prod_mem_cells (hd.append he)
    | zero => simp
    | add n n' _ _ ihn ihn' =>
      rw [mul_add]
      exact add_mem ihn ihn'
    | smul c n _ ihn =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ ihn
  | zero => simp
  | add m m' _ _ ihm ihm' =>
    rw [add_mul]
    exact add_mem ihm ihm'
  | smul c m _ ihm =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ ihm

/-- Powers of a span of diagrams from a word to itself are spans of diagrams. -/
theorem pow_mem_cells {a : X} {x : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x x) (n : ℕ) :
    m ^ n ∈ cells k act reg dom cod a x x := by
  induction n with
  | zero => simpa using one_mem_cells (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) a x
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_cells ih hm

/-- Scalars are spans of diagrams from a word to itself. -/
theorem algebraMap_mem_cells (a : X) (x : List L) (c : k) :
    algebraMap k (PreCell k L G) c ∈ cells k act reg dom cod a x x := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (one_mem_cells a x)

/-- Value of `whisk` on a layer. -/
@[simp]
theorem whisk_ι (u v : List L) (l : Layer L G) :
    whisk k u v (FreeAlgebra.ι k l) = FreeAlgebra.ι k (u ++ l.1, l.2.1, l.2.2 ++ v) := by
  simp [whisk]

/-- Whiskering twice is whiskering by the concatenated words. -/
theorem whisk_whisk (u u' v v' : List L) (m : PreCell k L G) :
    whisk k u v (whisk k u' v' m) = whisk k (u ++ u') (v' ++ v) m := by
  have h : (whisk k u v).comp (whisk k u' v') = whisk (G := G) k (u ++ u') (v' ++ v) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [List.append_assoc]
  exact DFunLike.congr_fun h m

/-- Whiskering by empty words does nothing. -/
@[simp]
theorem whisk_nil (m : PreCell k L G) : whisk k [] [] m = m := by
  have h : whisk (G := G) k ([] : List L) [] = AlgHom.id k (PreCell k L G) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp
  rw [h]
  rfl

/-- Whiskering the value of a list of layers. -/
theorem whisk_prod (u v : List L) (d : List (Layer L G)) :
    whisk k u v ((d.map (FreeAlgebra.ι k)).prod) =
      ((d.map fun l => (u ++ l.1, l.2.1, l.2.2 ++ v)).map (FreeAlgebra.ι k)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  simp

/-- Whiskering maps spans of diagrams to spans of diagrams. -/
theorem whisk_mem_cells {a : X} {x y : List L} (u v : List L) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod (wordAct act v a) x y) :
    whisk k u v m ∈ cells k act reg dom cod a (u ++ x ++ v) (u ++ y ++ v) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [whisk_prod]
    exact prod_mem_cells (hd.whisk u v)
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- Whiskering on the left only. -/
theorem whisk_left_mem_cells {a : X} {x y : List L} (u : List L) {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    whisk k u [] m ∈ cells k act reg dom cod a (u ++ x) (u ++ y) := by
  have h := whisk_mem_cells (a := a) u [] (m := m) hm
  simpa using h

/-- Whiskering on the right only. -/
theorem whisk_right_mem_cells {a b : X} {x y : List L} (v : List L) (hb : wordAct act v a = b)
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod b x y) :
    whisk k [] v m ∈ cells k act reg dom cod a (x ++ v) (y ++ v) := by
  subst hb
  exact whisk_mem_cells (a := a) [] v (m := m) hm

/-- The relations are spans of diagrams. -/
theorem ideal_le_cells (a : X) (x y : List L) :
    ideal k act reg dom cod R a x y ≤ cells k act reg dom cod a x y := by
  refine Submodule.span_le.2 ?_
  rintro m ⟨u, v, x', y', ρ, α, β, -, hρ, hα, hβ, rfl⟩
  exact mul_mem_cells (mul_mem_cells hα (whisk_mem_cells u v hρ)) hβ

/-- A relation followed by a span of diagrams is a relation. -/
theorem mul_mem_ideal_of_mem_cells {a : X} {x y z : List L} {m n : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) (hn : n ∈ cells k act reg dom cod a y z) :
    m * n ∈ ideal k act reg dom cod R a x z := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    refine Submodule.subset_span ⟨u, v, x', y', ρ, α, β * n, hR, hρ, hα, mul_mem_cells hβ hn, ?_⟩
    rw [mul_assoc]
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [add_mul]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ ih

/-- A span of diagrams followed by a relation is a relation. -/
theorem mul_mem_ideal_of_mem_cells' {a : X} {x y z : List L} {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) (hn : n ∈ ideal k act reg dom cod R a y z) :
    m * n ∈ ideal k act reg dom cod R a x z := by
  induction hn using Submodule.span_induction with
  | mem n hn =>
    obtain ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hn
    refine Submodule.subset_span ⟨u, v, x', y', ρ, m * α, β, hR, hρ, mul_mem_cells hm hα, hβ, ?_⟩
    simp only [mul_assoc]
  | zero => simp
  | add n n' _ _ ih ih' =>
    rw [mul_add]
    exact add_mem ih ih'
  | smul c n _ ih =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ ih

/-- Whiskering maps relations to relations. -/
theorem whisk_mem_ideal {a : X} {x y : List L} (u v : List L) {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R (wordAct act v a) x y) :
    whisk k u v m ∈ ideal k act reg dom cod R a (u ++ x ++ v) (u ++ y ++ v) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u', v', x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩ := hm
    rw [← wordAct_append] at hR hρ
    have hα' := whisk_mem_cells u v hα
    have hβ' := whisk_mem_cells u v hβ
    refine Submodule.subset_span
      ⟨u ++ u', v' ++ v, x', y', ρ, whisk k u v α, whisk k u v β, hR, hρ, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using hα'
    · simpa only [List.append_assoc] using hβ'
    · rw [map_mul, map_mul, whisk_whisk]
  | zero => simp
  | add m m' _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'
  | smul c m _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

/-- A given relation that is a span of diagrams lies in `ideal`. -/
theorem mem_ideal_of_mem {a : X} {x y : List L} {ρ : PreCell k L G} (hR : ρ ∈ R a x y)
    (hρ : ρ ∈ cells k act reg dom cod a x y) : ρ ∈ ideal k act reg dom cod R a x y := by
  refine Submodule.subset_span ⟨[], [], x, y, ρ, 1, 1, Or.inl hR, hρ, ?_, ?_, ?_⟩
  · simpa using one_mem_cells (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) a x
  · simpa using one_mem_cells (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) a y
  · simp

/-- Interchange elements are spans of diagrams. -/
theorem exch_subset_cells (a : X) (x y : List L) {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) : ρ ∈ cells k act reg dom cod a x y := by
  obtain ⟨p, g, q, g', r, h1, h2, rfl⟩ := hρ
  have e1 := prod_mem_cells (k := k) h1
  have e2 := prod_mem_cells (k := k) h2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e1 e2
  exact sub_mem e1 e2

/-- Interchange elements lie in `ideal`. -/
theorem mem_ideal_of_mem_exch {a : X} {x y : List L} {ρ : PreCell k L G}
    (hρ : ρ ∈ exch k act reg dom cod a x y) : ρ ∈ ideal k act reg dom cod R a x y := by
  refine Submodule.subset_span
    ⟨[], [], x, y, ρ, 1, 1, Or.inr hρ, exch_subset_cells a x y hρ, ?_, ?_, ?_⟩
  · simpa using one_mem_cells (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) a x
  · simpa using one_mem_cells (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) a y
  · simp

/-- A single layer of a diagram is a span of diagrams. -/
theorem ι_mem_cells {a : X} {x y : List L} {l : Layer L G}
    (h : IsDiag act reg dom cod a x y [l]) :
    FreeAlgebra.ι k l ∈ cells k act reg dom cod a x y := by
  have e := prod_mem_cells (k := k) h
  simpa using e

/-- The interchange law for two layers side by side, modulo the relations. -/
theorem exchange_layer_layer {a : X} {x y p q : List L} {l₁ l₂ : Layer L G}
    (h₁ : IsDiag act reg dom cod a x y [l₁])
    (h₂ : IsDiag act reg dom cod (wordAct act x a) p q [l₂]) :
    whisk k [] x (FreeAlgebra.ι k l₂) * whisk k q [] (FreeAlgebra.ι k l₁) -
        whisk k p [] (FreeAlgebra.ι k l₁) * whisk k [] y (FreeAlgebra.ι k l₂) ∈
      ideal k act reg dom cod R a (p ++ x) (q ++ y) := by
  obtain ⟨p₁, g₁, q₁⟩ := l₁
  obtain ⟨p₂, g₂, q₂⟩ := l₂
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  rw [isDiag_nil_iff] at a4 b4
  dsimp only at a1 a2 a3 a4 b1 b2 b3 b4
  subst a3 a4 b3 b4
  apply mem_ideal_of_mem_exch
  refine ⟨p₂, g₂, q₂ ++ p₁, g₁, q₁, ?_, ?_, ?_⟩
  · refine ⟨?_, b2, ?_, a1, a2, ?_, ?_⟩
    · rw [b1, ← wordAct_append]
      simp only [List.append_assoc]
    · simp only [List.append_assoc]
    · simp only [List.append_assoc]
    · rw [isDiag_nil_iff]
      simp only [List.append_assoc]
  · refine ⟨a1, a2, ?_, ?_, b2, ?_, ?_⟩
    · simp only [List.append_assoc]
    · rw [b1]
      simp only [wordAct_append]
      rw [← a1, a2]
    · simp only [List.append_assoc]
    · rw [isDiag_nil_iff]
      simp only [List.append_assoc]
  · simp only [whisk_ι, List.append_assoc, List.nil_append, List.append_nil]

/-- The interchange law for a layer on the right and a span of diagrams on the left, modulo
the relations. -/
theorem exchange_layer {a : X} {x y p q : List L} {l : Layer L G} {n : PreCell k L G}
    (h : IsDiag act reg dom cod a x y [l])
    (hn : n ∈ cells k act reg dom cod (wordAct act x a) p q) :
    whisk k [] x n * whisk k q [] (FreeAlgebra.ι k l) -
        whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y n ∈
      ideal k act reg dom cod R a (p ++ x) (q ++ y) := by
  induction hn using Submodule.span_induction with
  | mem n hn =>
    obtain ⟨e, he, rfl⟩ := hn
    induction e generalizing p with
    | nil =>
      rw [isDiag_nil_iff] at he
      subst he
      simp
    | cons l₂ e ih =>
      have h₂ : IsDiag act reg dom cod (wordAct act x a) p (l₂.1 ++ cod l₂.2.1 ++ l₂.2.2) [l₂] :=
        ⟨he.1, he.2.1, he.2.2.1, isDiag_nil _ _⟩
      have he' := he.2.2.2
      have hy : wordAct act y a = wordAct act x a := h.wordAct_eq.symm
      have key : whisk k [] x ((List.map (FreeAlgebra.ι k) (l₂ :: e)).prod) *
            whisk k q [] (FreeAlgebra.ι k l) -
          whisk k p [] (FreeAlgebra.ι k l) *
            whisk k [] y ((List.map (FreeAlgebra.ι k) (l₂ :: e)).prod) =
          whisk k [] x (FreeAlgebra.ι k l₂) *
            (whisk k [] x ((List.map (FreeAlgebra.ι k) e).prod) * whisk k q [] (FreeAlgebra.ι k l) -
              whisk k (l₂.1 ++ cod l₂.2.1 ++ l₂.2.2) [] (FreeAlgebra.ι k l) *
                whisk k [] y ((List.map (FreeAlgebra.ι k) e).prod)) +
          (whisk k [] x (FreeAlgebra.ι k l₂) *
              whisk k (l₂.1 ++ cod l₂.2.1 ++ l₂.2.2) [] (FreeAlgebra.ι k l) -
            whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y (FreeAlgebra.ι k l₂)) *
            whisk k [] y ((List.map (FreeAlgebra.ι k) e).prod) := by
        rw [List.map_cons, List.prod_cons, map_mul, map_mul]
        noncomm_ring
      rw [key]
      refine add_mem (mul_mem_ideal_of_mem_cells' ?_ (ih he')) (mul_mem_ideal_of_mem_cells
        (exchange_layer_layer h h₂) ?_)
      · exact whisk_right_mem_cells x rfl (ι_mem_cells h₂)
      · exact whisk_right_mem_cells y hy (prod_mem_cells he')
  | zero => simp
  | add n n' _ _ ih ih' =>
    have e := add_mem ih ih'
    have key : whisk k [] x (n + n') * whisk k q [] (FreeAlgebra.ι k l) -
          whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y (n + n') =
        whisk k [] x n * whisk k q [] (FreeAlgebra.ι k l) -
            whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y n +
          (whisk k [] x n' * whisk k q [] (FreeAlgebra.ι k l) -
            whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y n') := by
      rw [map_add, map_add]
      noncomm_ring
    rw [key]
    exact e
  | smul c n _ ih =>
    have e := Submodule.smul_mem _ c ih
    have key : whisk k [] x (c • n) * whisk k q [] (FreeAlgebra.ι k l) -
          whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y (c • n) =
        c • (whisk k [] x n * whisk k q [] (FreeAlgebra.ι k l) -
            whisk k p [] (FreeAlgebra.ι k l) * whisk k [] y n) := by
      rw [map_smul, map_smul, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [key]
    exact e

/-- The interchange law modulo the relations: for a span of diagrams `m` from `x` to `y` and a
span of diagrams `n` from `p` to `q` to its left, applying `n` and then `m` differs from
applying `m` and then `n` by a relation. -/
theorem exchange_mem_ideal {a : X} {x y p q : List L} {m n : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y)
    (hn : n ∈ cells k act reg dom cod (wordAct act x a) p q) :
    whisk k [] x n * whisk k q [] m - whisk k p [] m * whisk k [] y n ∈
      ideal k act reg dom cod R a (p ++ x) (q ++ y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp
    | cons l d ih =>
      have h₁ : IsDiag act reg dom cod a x (l.1 ++ cod l.2.1 ++ l.2.2) [l] :=
        ⟨hd.1, hd.2.1, hd.2.2.1, isDiag_nil _ _⟩
      have hd' := hd.2.2.2
      have hx : wordAct act x a = wordAct act (l.1 ++ cod l.2.1 ++ l.2.2) a := h₁.wordAct_eq
      have hn' : n ∈ cells k act reg dom cod (wordAct act (l.1 ++ cod l.2.1 ++ l.2.2) a) p q := by
        rw [← hx]
        exact hn
      have key : whisk k [] x n * whisk k q [] ((List.map (FreeAlgebra.ι k) (l :: d)).prod) -
          whisk k p [] ((List.map (FreeAlgebra.ι k) (l :: d)).prod) * whisk k [] y n =
          (whisk k [] x n * whisk k q [] (FreeAlgebra.ι k l) -
              whisk k p [] (FreeAlgebra.ι k l) *
                whisk k [] (l.1 ++ cod l.2.1 ++ l.2.2) n) *
            whisk k q [] ((List.map (FreeAlgebra.ι k) d).prod) +
          whisk k p [] (FreeAlgebra.ι k l) *
            (whisk k [] (l.1 ++ cod l.2.1 ++ l.2.2) n *
                whisk k q [] ((List.map (FreeAlgebra.ι k) d).prod) -
              whisk k p [] ((List.map (FreeAlgebra.ι k) d).prod) * whisk k [] y n) := by
        rw [List.map_cons, List.prod_cons, map_mul, map_mul]
        noncomm_ring
      rw [key]
      refine add_mem (mul_mem_ideal_of_mem_cells (exchange_layer h₁ hn) ?_)
        (mul_mem_ideal_of_mem_cells' ?_ (ih hn' hd'))
      · exact whisk_left_mem_cells q (prod_mem_cells hd')
      · exact whisk_left_mem_cells p (ι_mem_cells h₁)
  | zero => simp
  | add m m' _ _ ih ih' =>
    have e := add_mem ih ih'
    have key : whisk k [] x n * whisk k q [] (m + m') - whisk k p [] (m + m') * whisk k [] y n =
        whisk k [] x n * whisk k q [] m - whisk k p [] m * whisk k [] y n +
          (whisk k [] x n * whisk k q [] m' - whisk k p [] m' * whisk k [] y n) := by
      rw [map_add, map_add]
      noncomm_ring
    rw [key]
    exact e
  | smul c m _ ih =>
    have e := Submodule.smul_mem _ c ih
    have key : whisk k [] x n * whisk k q [] (c • m) - whisk k p [] (c • m) * whisk k [] y n =
        c • (whisk k [] x n * whisk k q [] m - whisk k p [] m * whisk k [] y n) := by
      rw [map_smul, map_smul, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [key]
    exact e

end Lemmas

/-- The `k`-module of 2-morphisms from the word `x` to the word `y` with source object `a`:
spans of diagrams modulo the relations. -/
def Hom₂ (a : X) (x y : List L) : Type (max u₂ u₃ u₄) :=
  ↥(cells k act reg dom cod a x y) ⧸
    (ideal k act reg dom cod R a x y).comap (cells k act reg dom cod a x y).subtype

namespace Hom₂

variable (a : X) (x y : List L)

instance addCommGroup : AddCommGroup (Hom₂ k act reg dom cod R a x y) :=
  Submodule.Quotient.addCommGroup _

instance module : Module k (Hom₂ k act reg dom cod R a x y) :=
  Submodule.Quotient.module _

variable {k act reg dom cod R}
variable {a : X} {x y z w : List L}

/-- The class of a span of diagrams. -/
def mk (R : X → List L → List L → Set (PreCell k L G)) (m : PreCell k L G)
    (hm : m ∈ cells k act reg dom cod a x y) : Hom₂ k act reg dom cod R a x y :=
  Submodule.Quotient.mk ⟨m, hm⟩

/-- Two spans of diagrams have the same class exactly when they differ by a relation. -/
theorem mk_eq_mk_iff {m m' : PreCell k L G} {hm : m ∈ cells k act reg dom cod a x y}
    {hm' : m' ∈ cells k act reg dom cod a x y} :
    mk R m hm = mk R m' hm' ↔ m - m' ∈ ideal k act reg dom cod R a x y :=
  (Submodule.Quotient.eq
    ((ideal k act reg dom cod R a x y).comap (cells k act reg dom cod a x y).subtype)).trans Iff.rfl

/-- Equal spans of diagrams have equal classes. -/
theorem mk_congr {m m' : PreCell k L G} (h : m = m') {hm : m ∈ cells k act reg dom cod a x y}
    {hm' : m' ∈ cells k act reg dom cod a x y} : mk R m hm = mk R m' hm' := by
  subst h
  rfl

/-- The class of a relation is zero. -/
theorem mk_eq_zero_iff {m : PreCell k L G} {hm : m ∈ cells k act reg dom cod a x y} :
    mk R m hm = 0 ↔ m ∈ ideal k act reg dom cod R a x y :=
  (Submodule.Quotient.mk_eq_zero
    ((ideal k act reg dom cod R a x y).comap (cells k act reg dom cod a x y).subtype)).trans Iff.rfl

/-- Every 2-morphism is the class of a span of diagrams. -/
theorem exists_mk (f : Hom₂ k act reg dom cod R a x y) :
    ∃ (m : PreCell k L G) (hm : m ∈ cells k act reg dom cod a x y), f = mk R m hm := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨m, hm, rfl⟩

/-- The class of a sum. -/
theorem mk_add {m m' : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y)
    (hm' : m' ∈ cells k act reg dom cod a x y) :
    mk R (m + m') (add_mem hm hm') = mk R m hm + mk R m' hm' :=
  rfl

/-- The class of a scalar multiple. -/
theorem mk_smul (c : k) {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y) :
    mk R (c • m) (Submodule.smul_mem _ c hm) = c • mk R m hm :=
  rfl

/-- The class of zero. -/
theorem mk_zero : mk R (0 : PreCell k L G) (zero_mem (cells k act reg dom cod a x y)) = 0 :=
  rfl

/-- The identity 2-morphism of the word `x`: the class of the empty diagram. -/
def one (R : X → List L → List L → Set (PreCell k L G)) (a : X) (x : List L) :
    Hom₂ k act reg dom cod R a x x :=
  mk R 1 (one_mem_cells a x)

/-- Vertical composition of classes does not depend on the representatives. -/
theorem mk_mul_congr {m₁ m₂ : ↥(cells k act reg dom cod a x y)}
    {n₁ n₂ : ↥(cells k act reg dom cod a y z)}
    (hm : m₁ - m₂ ∈ (ideal k act reg dom cod R a x y).comap (cells k act reg dom cod a x y).subtype)
    (hn : n₁ - n₂ ∈ (ideal k act reg dom cod R a y z).comap (cells k act reg dom cod a y z).subtype) :
    mk R (m₁.1 * n₁.1) (mul_mem_cells m₁.2 n₁.2) = mk R (m₂.1 * n₂.1) (mul_mem_cells m₂.2 n₂.2) := by
  rw [mk_eq_mk_iff]
  have e : m₁.1 * n₁.1 - m₂.1 * n₂.1 = (m₁.1 - m₂.1) * n₁.1 + m₂.1 * (n₁.1 - n₂.1) := by
    noncomm_ring
  rw [e]
  exact add_mem (mul_mem_ideal_of_mem_cells hm n₁.2) (mul_mem_ideal_of_mem_cells' m₂.2 hn)

/-- Vertical composition of 2-morphisms: first `f`, then `g`. It is induced by the product of the
free algebra on the layers. -/
def comp (f : Hom₂ k act reg dom cod R a x y) (g : Hom₂ k act reg dom cod R a y z) :
    Hom₂ k act reg dom cod R a x z :=
  Quotient.liftOn₂' f g (fun m n => mk R (m.1 * n.1) (mul_mem_cells m.2 n.2))
    fun _ _ _ _ hm hn =>
      mk_mul_congr ((Submodule.quotientRel_def _).1 hm) ((Submodule.quotientRel_def _).1 hn)

/-- Vertical composition on classes. -/
theorem comp_mk {m n : PreCell k L G} (hm : m ∈ cells k act reg dom cod a x y)
    (hn : n ∈ cells k act reg dom cod a y z) :
    comp (mk R m hm) (mk R n hn) = mk R (m * n) (mul_mem_cells hm hn) :=
  rfl

/-- Whiskering lands in the spans of diagrams between the whiskered words. -/
theorem whisk_mem_cells_of_eq (u v : List L) {b : X} (hb : wordAct act v a = b)
    {x' y' : List L} (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod b x y) :
    whisk k u v m ∈ cells k act reg dom cod a x' y' := by
  subst hb hx hy
  exact whisk_mem_cells u v hm

/-- Whiskering of classes does not depend on the representative. -/
theorem mk_whisk_congr (u v : List L) {b : X} (hb : wordAct act v a = b)
    {x' y' : List L} (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y')
    {m₁ m₂ : ↥(cells k act reg dom cod b x y)}
    (hm : m₁ - m₂ ∈ (ideal k act reg dom cod R b x y).comap (cells k act reg dom cod b x y).subtype) :
    mk R (whisk k u v m₁.1) (whisk_mem_cells_of_eq u v hb hx hy m₁.2) =
      mk R (whisk k u v m₂.1) (whisk_mem_cells_of_eq u v hb hx hy m₂.2) := by
  subst hb hx hy
  rw [mk_eq_mk_iff, ← map_sub]
  exact whisk_mem_ideal u v hm

/-- Whiskering of 2-morphisms: the 2-morphism `f` from `x` to `y` over the object
`b = wordAct act v a` gives the 2-morphism from `u ++ x ++ v` to `u ++ y ++ v` over `a` in
which the word `u` is written before and `v` after `f`. -/
def whisker (u v : List L) {b : X} (hb : wordAct act v a = b) {x' y' : List L}
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') (f : Hom₂ k act reg dom cod R b x y) :
    Hom₂ k act reg dom cod R a x' y' :=
  Quotient.liftOn' f
    (fun m => mk R (whisk k u v m.1) (whisk_mem_cells_of_eq u v hb hx hy m.2))
    fun _ _ hm => mk_whisk_congr u v hb hx hy ((Submodule.quotientRel_def _).1 hm)

/-- Whiskering on classes. -/
theorem whisker_mk (u v : List L) {b : X} (hb : wordAct act v a = b) {x' y' : List L}
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod b x y) :
    whisker u v hb hx hy (mk R m hm) =
      mk R (whisk k u v m) (whisk_mem_cells_of_eq u v hb hx hy hm) :=
  rfl

/-- The identity 2-morphism is a left unit. -/
theorem one_comp (f : Hom₂ k act reg dom cod R a x y) : comp (one R a x) f = f := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  exact mk_congr (one_mul m)

/-- The identity 2-morphism is a right unit. -/
theorem comp_one (f : Hom₂ k act reg dom cod R a x y) : comp f (one R a y) = f := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  exact mk_congr (mul_one m)

/-- Vertical composition is associative. -/
theorem comp_assoc (f : Hom₂ k act reg dom cod R a x y) (g : Hom₂ k act reg dom cod R a y z)
    (h : Hom₂ k act reg dom cod R a z w) : comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  obtain ⟨p, hp, rfl⟩ := exists_mk h
  exact mk_congr (mul_assoc m n p)

/-- Vertical composition is additive in the first argument. -/
theorem add_comp (f f' : Hom₂ k act reg dom cod R a x y) (g : Hom₂ k act reg dom cod R a y z) :
    comp (f + f') g = comp f g + comp f' g := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨m', hm', rfl⟩ := exists_mk f'
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  rw [← mk_add, comp_mk, comp_mk, comp_mk, ← mk_add]
  exact mk_congr (add_mul m m' n)

/-- Vertical composition is additive in the second argument. -/
theorem comp_add (f : Hom₂ k act reg dom cod R a x y) (g g' : Hom₂ k act reg dom cod R a y z) :
    comp f (g + g') = comp f g + comp f g' := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  obtain ⟨n', hn', rfl⟩ := exists_mk g'
  rw [← mk_add, comp_mk, comp_mk, comp_mk, ← mk_add]
  exact mk_congr (mul_add m n n')

/-- Vertical composition commutes with scalars in the first argument. -/
theorem smul_comp (c : k) (f : Hom₂ k act reg dom cod R a x y)
    (g : Hom₂ k act reg dom cod R a y z) : comp (c • f) g = c • comp f g := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  rw [← mk_smul, comp_mk, comp_mk, ← mk_smul]
  exact mk_congr (smul_mul_assoc c m n)

/-- Vertical composition commutes with scalars in the second argument. -/
theorem comp_smul (c : k) (f : Hom₂ k act reg dom cod R a x y)
    (g : Hom₂ k act reg dom cod R a y z) : comp f (c • g) = c • comp f g := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  rw [← mk_smul, comp_mk, comp_mk, ← mk_smul]
  exact mk_congr (mul_smul_comm c m n)

/-- Whiskering is additive. -/
theorem whisker_add (u v : List L) {b : X} (hb : wordAct act v a = b) {x' y' : List L}
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') (f f' : Hom₂ k act reg dom cod R b x y) :
    whisker u v hb hx hy (f + f') = whisker u v hb hx hy f + whisker u v hb hx hy f' := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨m', hm', rfl⟩ := exists_mk f'
  rw [← mk_add, whisker_mk, whisker_mk, whisker_mk, ← mk_add]
  exact mk_congr (map_add _ m m')

/-- Whiskering commutes with scalars. -/
theorem whisker_smul (u v : List L) {b : X} (hb : wordAct act v a = b) {x' y' : List L}
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') (c : k)
    (f : Hom₂ k act reg dom cod R b x y) :
    whisker u v hb hx hy (c • f) = c • whisker u v hb hx hy f := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  rw [← mk_smul, whisker_mk, whisker_mk, ← mk_smul]
  exact mk_congr (map_smul _ c m)

/-- Whiskering preserves vertical composition. -/
theorem whisker_comp (u v : List L) {b : X} (hb : wordAct act v a = b) {x' y' z' : List L}
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') (hz : u ++ z ++ v = z')
    (f : Hom₂ k act reg dom cod R b x y) (g : Hom₂ k act reg dom cod R b y z) :
    whisker u v hb hx hz (comp f g) = comp (whisker u v hb hx hy f) (whisker u v hb hy hz g) := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  exact mk_congr (map_mul _ m n)

/-- The interchange law: for `f` from `x` to `y` over `a` and `g` from `p` to `q` over the
common target `b` of `x` and `y`, writing `g` to the left of `x` and then `f` to the right of
`q` is the same as writing `f` to the right of `p` and then `g` to the left of `y`. -/
theorem whisker_exchange {b : X} {p q : List L} (hb : wordAct act x a = b)
    (hb' : wordAct act y a = b) (f : Hom₂ k act reg dom cod R a x y)
    (g : Hom₂ k act reg dom cod R b p q) :
    comp (whisker [] x hb (rfl : [] ++ p ++ x = p ++ x) (rfl : [] ++ q ++ x = q ++ x) g)
        (whisker q [] (wordAct_nil a) (List.append_nil (q ++ x)) (List.append_nil (q ++ y)) f) =
      comp (whisker p [] (wordAct_nil a) (List.append_nil (p ++ x)) (List.append_nil (p ++ y)) f)
        (whisker [] y hb' (rfl : [] ++ p ++ y = p ++ y) (rfl : [] ++ q ++ y = q ++ y) g) := by
  obtain ⟨m, hm, rfl⟩ := exists_mk f
  obtain ⟨n, hn, rfl⟩ := exists_mk g
  subst hb
  rw [whisker_mk, whisker_mk, whisker_mk, whisker_mk, comp_mk, comp_mk, mk_eq_mk_iff]
  exact exchange_mem_ideal hm hn

end Hom₂

end PresentedBicategory
