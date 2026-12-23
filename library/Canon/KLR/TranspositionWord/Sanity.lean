import Canon.KLR.TranspositionWord
import Canon.KLR.ViolatedDiagram
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Tests for the transposition word of a Stendhal diagram

The word `KLR.StendhalAlgebra.transpositionWord` is evaluated on the diagrams with a single
piece and on stacks of two crossings, where the lower crossing comes first and a double crossing
gives two entries; a crossing with a red strand gives none. Stacking concatenates the words, the
word of the lower diagram first. The entries are the simple transpositions of the crossings of
black strands of the diagram. For a diagram whose pieces fit on top of each other, the labels
of the black strands along the top are those along the bottom permuted by the product of the
word. Exchanging the heights of two crossings of different pairs of strands changes the word.
-/

namespace KLR.TranspositionWordSanity

open KLRAlgebra (Seq lo hi)
open StendhalAlgebra (Gen genCrossing transpositionWord genBottom genTop)

universe u

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-! ### The generating diagrams -/

/-- The diagram without dots and crossings whose strands are arranged as in `s`. -/
def idemG (s : StendhalTriple lam ν) : Gen lam ν :=
  Sum3.in₀ s

/-- The diagram with a single dot, on the black strand `a`, over the arrangement `s`. -/
def dotG (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) : Gen lam ν :=
  Sum3.in₁ (a, s)

/-- The diagram with a single crossing, of the neighbouring black strands `a` and `a + 1`, over
the arrangement `s`. -/
def crossG (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    Gen lam ν :=
  Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩)

/-- The diagram with a single crossing, in which a black strand passes from the right of the
`m`-th red strand to its left, from the arrangement `s` to `t`. -/
def upG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : Gen lam ν :=
  Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)

/-- The diagram with a single crossing, in which a black strand passes from the left of the
`m`-th red strand to its right, from the arrangement `t` to `s`. -/
def downG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : Gen lam ν :=
  Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)

/-! ### Values -/

/-- The diagram without pieces has the empty word. -/
theorem transpositionWord_nil : transpositionWord ([] : List (Gen lam ν)) = [] :=
  rfl

/-- Straight strands and dots give no entry. -/
theorem transpositionWord_idemG_dotG (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    transpositionWord [idemG s] = [] ∧ transpositionWord [dotG a s] = [] :=
  ⟨rfl, rfl⟩

/-- A crossing of a black strand with a red strand gives no entry, in either direction. -/
theorem transpositionWord_upG_downG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    transpositionWord [upG h] = [] ∧ transpositionWord [downG h] = [] :=
  ⟨rfl, rfl⟩

/-- A crossing of the black strands `a` and `a + 1` gives the transposition of `a` and
`a + 1`. -/
theorem transpositionWord_crossG (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : transpositionWord [crossG a s h] = [Equiv.swap (lo a) (hi a)] :=
  rfl

/-- Two crossings: the word begins with the lower one. -/
theorem transpositionWord_two (a b : Fin (Multiset.card ν - 1)) (s s' : StendhalTriple lam ν)
    (ha : s'.Adjacent a) (hb : s.Adjacent b) :
    transpositionWord [crossG a s' ha, crossG b s hb] =
      [Equiv.swap (lo b) (hi b), Equiv.swap (lo a) (hi a)] :=
  rfl

/-- A double crossing of two black strands gives its transposition twice. -/
theorem transpositionWord_double (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) (h' : (s.swap a).Adjacent a) :
    transpositionWord [crossG a (s.swap a) h', crossG a s h] =
      [Equiv.swap (lo a) (hi a), Equiv.swap (lo a) (hi a)] :=
  rfl

/-- Two black strands cross and then the left one passes to the left of a red strand: only the
crossing of the black strands is recorded. -/
theorem transpositionWord_upG_crossG (a : Fin (Multiset.card ν - 1))
    (s : StendhalTriple lam ν) (ha : s.Adjacent a) {m : Fin l} {t : StendhalTriple lam ν}
    (h : (s.swap a).Step m t) :
    transpositionWord [upG h, crossG a s ha] = [Equiv.swap (lo a) (hi a)] :=
  rfl

/-! ### Stacking and the entries -/

/-- The word of a stack is the word of the lower diagram followed by that of the upper one. -/
theorem transpositionWord_append (D D' : List (Gen lam ν)) :
    transpositionWord (D ++ D') = transpositionWord D' ++ transpositionWord D := by
  unfold transpositionWord
  rw [List.reverse_append, List.filterMap_append, List.map_append]

/-- The entries of the word are the transpositions of the crossings of black strands of the
diagram. -/
theorem mem_transpositionWord_iff (D : List (Gen lam ν))
    (σ : Equiv.Perm (Fin (Multiset.card ν))) :
    σ ∈ transpositionWord D ↔
      ∃ a s h, crossG a s h ∈ D ∧ σ = Equiv.swap (lo a) (hi a) := by
  unfold transpositionWord
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    obtain ⟨g, hg, hga⟩ := List.mem_filterMap.1 ha
    rcases g with s | ⟨b, s⟩ | ⟨⟨b, s⟩, hb⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact absurd hga (Option.some_ne_none a).symm
    · exact absurd hga (Option.some_ne_none a).symm
    · obtain rfl : b = a := Option.some.inj hga
      exact ⟨b, s, hb, List.mem_reverse.1 hg, rfl⟩
    · exact absurd hga (Option.some_ne_none a).symm
    · exact absurd hga (Option.some_ne_none a).symm
  · rintro ⟨a, s, h, hD, rfl⟩
    exact List.mem_map.2 ⟨a, List.mem_filterMap.2 ⟨_, List.mem_reverse.2 hD, rfl⟩, rfl⟩

/-- The word has at most as many entries as the diagram has pieces. -/
theorem length_transpositionWord_le (D : List (Gen lam ν)) :
    (transpositionWord D).length ≤ D.length := by
  unfold transpositionWord
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans (le_of_eq List.length_reverse)

/-- A diagram with at most one black strand has the empty word. -/
theorem transpositionWord_eq_nil_of_card_le_one (hν : Multiset.card ν ≤ 1)
    (D : List (Gen lam ν)) : transpositionWord D = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun σ hσ => ?_
  obtain ⟨a, -⟩ := (mem_transpositionWord_iff D σ).1 hσ
  exact absurd a.isLt (by omega)

/-- The transpositions of different pairs of neighbouring strands are different. -/
theorem swap_ne_swap {a b : Fin (Multiset.card ν - 1)} (hab : a ≠ b) :
    Equiv.swap (lo a) (hi a) ≠ (Equiv.swap (lo b) (hi b) : Equiv.Perm (Fin (Multiset.card ν))) := by
  intro h
  have h1 := DFunLike.congr_fun h (lo a)
  rw [Equiv.swap_apply_left] at h1
  have hne : (a : ℕ) ≠ b := fun h2 => hab (Fin.ext h2)
  by_cases h2 : lo a = lo b
  · exact hne (congrArg (fun x : Fin (Multiset.card ν) => x.val) h2)
  · by_cases h3 : lo a = hi b
    · rw [h3, Equiv.swap_apply_right] at h1
      have e1 := congrArg (fun x : Fin (Multiset.card ν) => x.val) h1
      have e2 := congrArg (fun x : Fin (Multiset.card ν) => x.val) h3
      simp only [lo, hi] at e1 e2
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h3] at h1
      have e1 := congrArg (fun x : Fin (Multiset.card ν) => x.val) h1
      simp only [lo, hi] at e1
      omega

/-- The word depends on the heights of the crossings: exchanging the heights of two crossings of
different pairs of black strands exchanges the two entries and so changes the word. -/
theorem transpositionWord_exchange_ne {a b : Fin (Multiset.card ν - 1)} (hab : a ≠ b)
    (s s' t t' : StendhalTriple lam ν) (ha : s'.Adjacent a) (hb : s.Adjacent b)
    (hb' : t'.Adjacent b) (ha' : t.Adjacent a) :
    transpositionWord [crossG a s' ha, crossG b s hb] ≠
      transpositionWord [crossG b t' hb', crossG a t ha'] := fun h =>
  swap_ne_swap hab (List.cons.inj h).1.symm

/-! ### The permutation of the black strands -/

/-- The pieces of `D` fit on top of each other, and `D` is a diagram from the triple `s` along
its bottom to the triple `t` along its top. -/
def Fits : List (Gen lam ν) → StendhalTriple lam ν → StendhalTriple lam ν → Prop
  | [], s, t => s = t
  | g :: D, s, t => genTop g = t ∧ Fits D s (genBottom g)

/-- For a single piece, the label of the black strand at a position along the top is the label
along the bottom at the position that the word of the piece assigns to it. -/
theorem seq_genTop (g : Gen lam ν) (p : Fin (Multiset.card ν)) :
    (genTop g).seq p = (genBottom g).seq ((transpositionWord [g]).prod p) := by
  rcases g with s | ⟨b, s⟩ | ⟨⟨b, s⟩, hb⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · rfl
  · exact KLRAlgebra.Seq.swap_apply b s.seq p
  · exact congrArg (fun i : Seq ν => i p) h.1
  · exact congrArg (fun i : Seq ν => i p) h.1.symm

/-- For a diagram whose pieces fit on top of each other, the labels of the black strands along
the top are the labels along the bottom, permuted by the product of the transposition word. -/
theorem seq_top_eq {D : List (Gen lam ν)} {s t : StendhalTriple lam ν} (h : Fits D s t)
    (p : Fin (Multiset.card ν)) : t.seq p = s.seq ((transpositionWord D).prod p) := by
  induction D generalizing t p with
  | nil =>
    rw [show s = t from h]
    rfl
  | cons g D ih =>
    obtain ⟨rfl, h'⟩ := h
    have e : transpositionWord (g :: D) = transpositionWord D ++ transpositionWord [g] :=
      transpositionWord_append [g] D
    rw [e, List.prod_append, Equiv.Perm.mul_apply, ← ih h' ((transpositionWord [g]).prod p)]
    exact seq_genTop g p

end KLR.TranspositionWordSanity
