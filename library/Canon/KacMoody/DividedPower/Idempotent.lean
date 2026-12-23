/-
Words and idempotents of the divided-power 1-morphisms of Kac–Moody 2-categories.
-/
import Canon.KacMoody.TwoCategory
import Canon.QuantumGroup.SignedSequence

/-!
# The word and the idempotent of a divided-power 1-morphism

Let `w = [(ε₁, i₁, a₁), …, (εₘ, iₘ, aₘ)]` be a signed sequence with divided powers. In a
2-category presented with the generators `KacMoody.Gen` (Rouquier's `KacMoody.A`, Khovanov and
Lauda's `KacMoody.U`), its plain signed sequence `ŵ`, in which the letter `(ε, i)` is repeated
`a` times, gives the 1-morphism `E_ŵ 1_λ`. Khovanov and Lauda define the divided-power
1-morphism `E_w 1_λ` as the image of an idempotent `e_w` on `E_ŵ 1_λ`, with a grading shift:
on a block of `a` strands of colour `i`, the idempotent is the crossing of all the strands
followed by a staircase of dots.

* `KacMoody.U.word`: the 1-morphism `E_ŵ 1_λ` of `U`.
* `KacMoody.U.divIdem`: the idempotent `e_w` of Khovanov and Lauda on `E_ŵ 1_λ` in `U`. Its
  diagram is the same in any 2-category presented with these generators
  (`KacMoody.divIdem`), which also gives it in Rouquier's 2-category.
* `KacMoody.A.word`: the 1-morphism of the plain sequence in Rouquier's 2-category `A`.
* `KacMoody.A.divIdem`: the idempotent on it whose image is the product of Rouquier's divided
  powers `E_i^{(a)}` and `F_i^{(a)}`. On a block of `a` letters `E_i` it is the idempotent
  `b_a` of the nil affine Hecke algebra, the staircase of dots followed by the crossing of all
  the strands (`KacMoody.divPowBlock`); on a block of letters `F_i` it is the mate of `b'_a`,
  the same two factors in the dots and crossings of `F_i` read from the other end of the
  block.

That `e_w` is an idempotent of degree zero is proved in
`Canon/Lemmas/KacMoody/DividedPowerIdempotent.lean`, and the same for Rouquier's idempotents
in `Canon/Lemmas/KacMoody/DivPowIdempotent.lean`, where their images are shown isomorphic to
those of `e_w`; the classes of the divided-power 1-morphisms are in
`Canon/KacMoody/DividedPower.lean`.
-/

universe u v w w'

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The plain signed sequence of a signed sequence with divided powers: the letter `(ε, i, a)`
is replaced by `a` copies of the letter `(ε, i)`. -/
def plainWord (w : List (ℤˣ × I × ℕ)) : List (Letter I) :=
  w.flatMap fun s => List.replicate s.2.2 (s.1, s.2.1)

section Diagrams

variable (k : Type w) [CommRing k] (α : I → X) {Ex : Type w'}

/-- The dot on a strand of colour `i` standing between the words `u` and `v`, over the base
weight `lam`. On an upward strand (`ε = 1`, the letter `E_i`) it is the generating dot; on a
downward strand (the letter `F_i`) it is the dot on `E_i` turned around by a unit on its left
and a counit on its right. -/
def strandDot (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  if ε = 1 then gen k α lam u (Gen.dot i) v
  else gen k α lam u (Gen.unit i) ((-1, i) :: v) *
    gen k α lam (u ++ [(-1, i)]) (Gen.dot i) ((-1, i) :: v) *
    gen k α lam (u ++ [(-1, i)]) (Gen.counit i) v

/-- The crossing of two neighbouring strands of the same colour `i` standing between the words
`u` and `v`, over the base weight `lam`. On upward strands it is the generating crossing; on
downward strands it is the crossing of two strands `E_i` turned around by two units on its
left and two counits on its right. -/
def strandCross (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  if ε = 1 then gen k α lam u (Gen.cross i i) v
  else gen k α lam u (Gen.unit i) ((-1, i) :: (-1, i) :: v) *
    gen k α lam (u ++ [(-1, i)]) (Gen.unit i) ((1, i) :: (-1, i) :: (-1, i) :: v) *
    gen k α lam (u ++ [(-1, i), (-1, i)]) (Gen.cross i i) ((-1, i) :: (-1, i) :: v) *
    gen k α lam (u ++ [(-1, i), (-1, i), (1, i)]) (Gen.counit i) ((-1, i) :: v) *
    gen k α lam (u ++ [(-1, i), (-1, i)]) (Gen.counit i) v

/-- The staircase of dots on `m` parallel strands of sign `ε` and colour `i` standing between
the words `u` and `v`: the strand number `r`, counted from the left starting at `0`, carries
`m - 1 - r` dots. -/
def stairDots (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  ((List.range m).map fun r =>
    strandDot k α lam ε i (u ++ List.replicate r (ε, i))
      (List.replicate (m - 1 - r) (ε, i) ++ v) ^ (m - 1 - r)).prod

/-- The crossing of `m` parallel strands of sign `ε` and colour `i`, standing between the words
`u` and `v`, in which every two strands cross once: writing `T r` for the crossing of the
strands number `r` and `r + 1`, it is the product of the `T 0 * T 1 * ⋯ * T (j - 1)` for
`j = m - 1, …, 1`, a reduced word of the longest permutation. -/
def longCross (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  ((List.range m).reverse.map fun j =>
    ((List.range j).map fun r =>
      strandCross k α lam ε i (u ++ List.replicate r (ε, i))
        (List.replicate (m - 2 - r) (ε, i) ++ v)).prod).prod

/-- The diagram of the idempotent `e_{ε i, m}` on `m` parallel strands of sign `ε` and colour
`i` standing between the words `u` and `v`: first the crossing `longCross` of all the strands
and then the staircase of dots `stairDots`; on downward strands it is multiplied by the sign
`(-1) ^ (m (m - 1) / 2)`. -/
def blockIdem (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  (if ε = 1 then (1 : k) else (-1) ^ m.choose 2) •
    (longCross k α lam ε i m u v * stairDots k α lam ε i m u v)

/-- The diagram of the idempotent `e_w` of a signed sequence with divided powers `w`, standing
after the word `u`: the product of the idempotents `e_{ε i, a}` of the letters `(ε, i, a)` of
`w`, each on its own block of `a` parallel strands. -/
def seqIdem (lam : X) : List (ℤˣ × I × ℕ) → List (Letter I) → PreCell k (Letter I) (Gen I X Ex)
  | [], _ => 1
  | s :: w, u => blockIdem k α lam s.1 s.2.1 s.2.2 u (plainWord w) *
      seqIdem lam w (u ++ List.replicate s.2.2 (s.1, s.2.1))

/-- The staircase of dots on `m` parallel downward strands of colour `i` standing between the
words `u` and `v`, read from the other end of the block: the strand number `p`, counted from the
left starting at `0`, carries `p` dots. It is the mate of the staircase `stairDots` of `m`
upward strands. -/
def mateStairDots (lam : X) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  ((List.range m).map fun r =>
    strandDot k α lam (-1) i (u ++ List.replicate (m - 1 - r) (-1, i))
      (List.replicate r (-1, i) ++ v) ^ (m - 1 - r)).prod

/-- The crossing of `m` parallel downward strands of colour `i`, standing between the words `u`
and `v`, in which every two strands cross once, read from the other end of the block: writing
`T p` for the crossing of the strands number `p` and `p + 1`, it is the product of the
`T (m - 2) * T (m - 3) * ⋯ * T (m - 1 - j)` for `j = m - 1, …, 1`. It is the mate of the crossing
`longCross` of `m` upward strands. -/
def mateLongCross (lam : X) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  ((List.range m).reverse.map fun j =>
    ((List.range j).map fun r =>
      strandCross k α lam (-1) i (u ++ List.replicate (m - 2 - r) (-1, i))
        (List.replicate r (-1, i) ++ v)).prod).prod

/-- The diagram of the idempotent of a divided power on `m` parallel strands of sign `ε` and
colour `i` standing between the words `u` and `v`. On upward strands it is the idempotent `b_m`
of the nil affine Hecke algebra: first the staircase of dots `stairDots` and then the crossing
`longCross` of all the strands. On downward strands it is the mate of `b'_m`, the crossing
followed by the staircase on upward strands: first the staircase `mateStairDots` and then the
crossing `mateLongCross`. -/
def divPowBlock (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    PreCell k (Letter I) (Gen I X Ex) :=
  if ε = 1 then stairDots k α lam 1 i m u v * longCross k α lam 1 i m u v
  else mateStairDots k α lam i m u v * mateLongCross k α lam i m u v

/-- The diagram of the idempotent of a product of divided powers, for a signed sequence with
divided powers `w` standing after the word `u`: the product of the diagrams `divPowBlock` of
the letters `(ε, i, a)` of `w`, each on its own block of `a` parallel strands. -/
def divPowSeq (lam : X) :
    List (ℤˣ × I × ℕ) → List (Letter I) → PreCell k (Letter I) (Gen I X Ex)
  | [], _ => 1
  | s :: w, u => divPowBlock k α lam s.1 s.2.1 s.2.2 u (plainWord w) *
      divPowSeq lam w (u ++ List.replicate s.2.2 (s.1, s.2.1))

end Diagrams

section Membership

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}

omit [AddCommGroup X] in
/-- A product of spans of diagrams from a word to itself is such a span. -/
theorem list_prod_mem_cells {L : Type*} {G : Type*} {act : L → X → X} {reg : G → X}
    {dom cod : G → List L} {a : X} {x : List L} (l : List (PreCell k L G))
    (hl : ∀ m ∈ l, m ∈ cells k act reg dom cod a x x) :
    l.prod ∈ cells k act reg dom cod a x x := by
  induction l with
  | nil => simpa using one_mem_cells (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod) a x
  | cons m l ih =>
    rw [List.prod_cons]
    exact mul_mem_cells (hl m (by simp)) (ih fun n hn => hl n (by simp [hn]))

/-- The dot on a strand between the words `u` and `v` is a span of diagrams. -/
theorem strandDot_mem_cells (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    strandDot k α lam ε i u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ (ε, i) :: v) (u ++ (ε, i) :: v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [strandDot, if_pos rfl]
    have h := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam u i v
    simpa using h
  · rw [strandDot, if_neg (by decide)]
    have h1 := gen_unit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam u i ((-1, i) :: v)
    have h2 := gen_dot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (u ++ [(-1, i)]) i ((-1, i) :: v)
    have h3 := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (u ++ [(-1, i)]) i v
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 h3
    exact mul_mem_cells (mul_mem_cells h1 h2) h3

/-- The crossing of two neighbouring strands between the words `u` and `v` is a span of
diagrams. -/
theorem strandCross_mem_cells (lam : X) (ε : ℤˣ) (i : I) (u v : List (Letter I)) :
    strandCross k α lam ε i u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ (ε, i) :: (ε, i) :: v) (u ++ (ε, i) :: (ε, i) :: v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [strandCross, if_pos rfl]
    have h := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam u i i v
    simpa using h
  · rw [strandCross, if_neg (by decide)]
    have h1 := gen_unit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam u i ((-1, i) :: (-1, i) :: v)
    have h2 := gen_unit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (u ++ [(-1, i)]) i ((1, i) :: (-1, i) :: (-1, i) :: v)
    have h3 := gen_cross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (u ++ [(-1, i), (-1, i)]) i i ((-1, i) :: (-1, i) :: v)
    have h4 := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (u ++ [(-1, i), (-1, i), (1, i)]) i ((-1, i) :: v)
    have h5 := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam (u ++ [(-1, i), (-1, i)]) i v
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 h3 h4 h5
    exact mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells h1 h2) h3) h4) h5

omit [AddCommGroup X] in
/-- A word with `m` equal letters in the middle, split at the letter number `r`. -/
theorem replicate_append_cons_append {L : Type*} (x : L) (u v : List L) {r m : ℕ} (hr : r < m) :
    (u ++ List.replicate r x) ++ x :: (List.replicate (m - 1 - r) x ++ v) =
      u ++ List.replicate m x ++ v := by
  have h : List.replicate m x = List.replicate r x ++ x :: List.replicate (m - 1 - r) x := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  rw [h]
  simp

omit [AddCommGroup X] in
/-- A word with `m` equal letters in the middle, split at the letters number `r` and `r + 1`. -/
theorem replicate_append_cons_cons_append {L : Type*} (x : L) (u v : List L) {r m : ℕ}
    (hr : r + 1 < m) :
    (u ++ List.replicate r x) ++ x :: x :: (List.replicate (m - 2 - r) x ++ v) =
      u ++ List.replicate m x ++ v := by
  have h : List.replicate m x =
      List.replicate r x ++ x :: x :: List.replicate (m - 2 - r) x := by
    rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  rw [h]
  simp

/-- The staircase of dots is a span of diagrams. -/
theorem stairDots_mem_cells (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    stairDots k α lam ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (ε, i) ++ v) (u ++ List.replicate m (ε, i) ++ v) := by
  refine list_prod_mem_cells _ fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have h := strandDot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i (u ++ List.replicate r (ε, i))
    (List.replicate (m - 1 - r) (ε, i) ++ v)
  rw [replicate_append_cons_append _ _ _ (List.mem_range.1 hr)] at h
  exact pow_mem_cells h _

/-- The crossing of all the strands of a block is a span of diagrams. -/
theorem longCross_mem_cells (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    longCross k α lam ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (ε, i) ++ v) (u ++ List.replicate m (ε, i) ++ v) := by
  refine list_prod_mem_cells _ fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj' : j < m := List.mem_range.1 (List.mem_reverse.1 hj)
  refine list_prod_mem_cells _ fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  have hr' : r < j := List.mem_range.1 hr
  have h := strandCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam ε i (u ++ List.replicate r (ε, i))
    (List.replicate (m - 2 - r) (ε, i) ++ v)
  rw [replicate_append_cons_cons_append _ _ _ (by omega : r + 1 < m)] at h
  exact h

/-- The diagram of the idempotent of a block is a span of diagrams. -/
theorem blockIdem_mem_cells (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    blockIdem k α lam ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (ε, i) ++ v) (u ++ List.replicate m (ε, i) ++ v) :=
  Submodule.smul_mem _ _ (mul_mem_cells (longCross_mem_cells lam ε i m u v)
    (stairDots_mem_cells lam ε i m u v))

/-- The diagram of the idempotent of a signed sequence with divided powers is a span of
diagrams from its plain signed sequence to itself. -/
theorem seqIdem_mem_cells (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    seqIdem k α lam w u ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ plainWord w) (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => exact one_mem_cells _ _
  | cons s w ih =>
    have h2 : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    have h3 := blockIdem_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam s.1 s.2.1 s.2.2 u (plainWord w)
    have h4 := ih (u ++ List.replicate s.2.2 (s.1, s.2.1))
    rw [h2, ← List.append_assoc]
    exact mul_mem_cells h3 h4

/-- The staircase of dots of a block of downward strands, read from the other end, is a span of
diagrams. -/
theorem mateStairDots_mem_cells (lam : X) (i : I) (m : ℕ) (u v : List (Letter I)) :
    mateStairDots k α lam i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (-1, i) ++ v) (u ++ List.replicate m (-1, i) ++ v) := by
  refine list_prod_mem_cells _ fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hr' : r < m := List.mem_range.1 hr
  have h := strandDot_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i (u ++ List.replicate (m - 1 - r) (-1, i))
    (List.replicate (m - 1 - (m - 1 - r)) (-1, i) ++ v)
  rw [replicate_append_cons_append _ _ _ (by omega : m - 1 - r < m),
    show m - 1 - (m - 1 - r) = r by omega] at h
  exact pow_mem_cells h _

/-- The crossing of all the strands of a block of downward strands, read from the other end, is
a span of diagrams. -/
theorem mateLongCross_mem_cells (lam : X) (i : I) (m : ℕ) (u v : List (Letter I)) :
    mateLongCross k α lam i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (-1, i) ++ v) (u ++ List.replicate m (-1, i) ++ v) := by
  refine list_prod_mem_cells _ fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have hj' : j < m := List.mem_range.1 (List.mem_reverse.1 hj)
  refine list_prod_mem_cells _ fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  have hr' : r < j := List.mem_range.1 hr
  have h := strandCross_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i (u ++ List.replicate (m - 2 - r) (-1, i))
    (List.replicate (m - 2 - (m - 2 - r)) (-1, i) ++ v)
  rw [replicate_append_cons_cons_append _ _ _ (by omega : m - 2 - r + 1 < m),
    show m - 2 - (m - 2 - r) = r by omega] at h
  exact h

/-- The diagram of the idempotent of a divided power on a block is a span of diagrams. -/
theorem divPowBlock_mem_cells (lam : X) (ε : ℤˣ) (i : I) (m : ℕ) (u v : List (Letter I)) :
    divPowBlock k α lam ε i m u v ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ List.replicate m (ε, i) ++ v) (u ++ List.replicate m (ε, i) ++ v) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [divPowBlock, if_pos rfl]
    exact mul_mem_cells (stairDots_mem_cells lam 1 i m u v) (longCross_mem_cells lam 1 i m u v)
  · rw [divPowBlock, if_neg (by decide)]
    exact mul_mem_cells (mateStairDots_mem_cells lam i m u v)
      (mateLongCross_mem_cells lam i m u v)

/-- The diagram of the idempotent of a product of divided powers is a span of diagrams from
the plain signed sequence to itself. -/
theorem divPowSeq_mem_cells (lam : X) (w : List (ℤˣ × I × ℕ)) (u : List (Letter I)) :
    divPowSeq k α lam w u ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        (u ++ plainWord w) (u ++ plainWord w) := by
  induction w generalizing u with
  | nil => exact one_mem_cells _ _
  | cons s w ih =>
    have h2 : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    have h3 := divPowBlock_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
      (codEx := codEx) lam s.1 s.2.1 s.2.2 u (plainWord w)
    have h4 := ih (u ++ List.replicate s.2.2 (s.1, s.2.1))
    rw [h2, ← List.append_assoc]
    exact mul_mem_cells h3 h4

end Membership

/-- The plain signed sequence of `w` takes the weight `lam` to `lam + wtDiv α w`. -/
theorem wordAct_plainWord (α : I → X) (w : List (ℤˣ × I × ℕ)) (lam : X) :
    wordAct (act α) (plainWord w) lam = lam + QuantumGroup.Udot.wtDiv α w := by
  induction w with
  | nil => simp [plainWord, QuantumGroup.Udot.wtDiv]
  | cons s w ih =>
    have h1 : ∀ (n : ℕ) (mu : X), wordAct (act α) (List.replicate n (s.1, s.2.1)) mu =
        mu + ((n : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2.1 := by
      intro n mu
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.replicate_succ, wordAct_cons, ihn, act]
        push_cast
        rw [add_mul, add_smul, one_mul]
        abel
    have h2 : plainWord (s :: w) = List.replicate s.2.2 (s.1, s.2.1) ++ plainWord w := by
      simp [plainWord]
    rw [h2, wordAct_append, ih, h1]
    simp only [QuantumGroup.Udot.wtDiv, List.map_cons, List.sum_cons]
    abel

section Classes

open Bicategory

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {regEx : Ex → X}
  {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The 1-morphism `E_ŵ 1_λ` of the plain signed sequence `ŵ` of a signed sequence with divided
powers `w`, from the weight `lam` to the weight `mu = lam + wtDiv α w`, in any 2-category
presented with the generators `KacMoody.Gen`. -/
def divHom (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (PresentedBicategory.mk lam :
      PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶
      PresentedBicategory.mk mu :=
  homMk (plainWord w) ((wordAct_plainWord α w lam).trans hw)

/-- The 2-endomorphism `e_w` of the 1-morphism `E_ŵ 1_λ` attached to a signed sequence with
divided powers `w`, in any 2-category presented with the generators `KacMoody.Gen`: the class of
the diagram `seqIdem`, the horizontal product of the diagrams `blockIdem` of the letters of `w`.
It is the common form of the idempotents `KacMoody.U.divIdem` of `U` and `KacMoody.A.divIdem`
of `A`. -/
def divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom w lam mu hw :=
  cell _ _ (seqIdem k α lam w []) (id (seqIdem_mem_cells lam w []))

/-- The 2-endomorphism of the 1-morphism `E_ŵ 1_λ` whose image is the product of the divided
powers of the letters of a signed sequence with divided powers `w`, in any 2-category presented
with the generators `KacMoody.Gen`: the class of the diagram `divPowSeq`, the horizontal product
of the diagrams `divPowBlock` of the letters of `w`. In Rouquier's 2-category it is
`KacMoody.A.divIdem`. -/
def divPowIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    (divHom w lam mu hw : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu) ⟶
      divHom w lam mu hw :=
  cell _ _ (divPowSeq k α lam w []) (id (divPowSeq_mem_cells lam w []))

end Classes

namespace U

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- The 1-morphism `E_ŵ 1_λ` of `U` attached to a signed sequence with divided powers
`w = [(ε₁, i₁, a₁), …, (εₘ, iₘ, aₘ)]`, from the weight `lam` to the weight
`mu = lam + wtDiv α w`: the word of the plain signed sequence `ŵ`, in which each letter
`(ε, i)` is repeated `a` times, `E_{+i} = E_i` and `E_{-i} = F_i`. The one-letter sequences
`[(1, i, 1)]` and `[(-1, i, 1)]` give `E_i 1_λ` and `F_i 1_λ`, and the empty sequence gives the
identity of `λ`.

See more: khovanov-lauda-iii p.41
See more: khovanov-lauda-iii p.40
Convention: only the word `E_ŵ 1_λ` of the plain sequence `ŵ`, with grading shift `0`: of the source's pair `(E_ŵ 1_λ, e_w)` the idempotent is `U.divIdem`, and the pair with its shift enters in `U.divClass`; a letter with exponent `0` is allowed and contributes no letter. -/
def word (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    obj k α h Q c lam ⟶ obj k α h Q c mu :=
  divHom w lam mu hw

/-- The idempotent `e_w` of Khovanov and Lauda on the 1-morphism `E_ŵ 1_λ` of `U` attached to a
signed sequence with divided powers `w = [(ε₁, i₁, a₁), …, (εₘ, iₘ, aₘ)]`: the horizontal
product of the 2-morphisms `e_{ε i, a}` of its letters. On a block of `a` upward strands of
colour `i`, `e_{+i, a}` is the crossing of all the strands (each two cross once) followed by the
staircase of dots with `a - 1`, `a - 2`, …, `0` dots on the strands from left to right; on a
block of downward strands, `e_{-i, a}` is the same diagram in the dots and crossings of downward
strands, times the sign `(-1) ^ (a (a - 1) / 2)`.

See more: khovanov-lauda-iii p.40
See more: khovanov-lauda-iii p.41
Convention: dots and crossings of downward strands are those of upward strands turned around by units and counits of the duality in which `F_i` is right dual to `E_i`; a letter with exponent `0` or `1` contributes an identity 2-morphism. -/
def divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    word k α h Q c w lam mu hw ⟶ word k α h Q c w lam mu hw :=
  KacMoody.divIdem w lam mu hw

end U

namespace A

open Bicategory

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The 1-morphism of Rouquier's 2-category `A` attached to a signed sequence with divided
powers `w = [(ε₁, i₁, a₁), …, (εₘ, iₘ, aₘ)]`, from the weight `lam` to the weight
`mu = lam + wtDiv α w`: the product of the generating 1-morphisms `E_i` (letters with
`ε = 1`) and `F_i` (letters with `ε = -1`), each repeated `a` times. The one-letter sequences
`[(1, i, 1)]` and `[(-1, i, 1)]` give `E_i 1_λ` and `F_i 1_λ`, and the empty sequence gives the
identity of `λ`.

See more: rouquier-2-kac-moody p.34 -/
def word (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    obj k α h Q lam ⟶ obj k α h Q mu :=
  divHom w lam mu hw

/-- The idempotent that cuts the product of divided powers
`E_{ε₁ i₁}^(a₁) ⋯ E_{εₘ iₘ}^(aₘ) 1_λ`, with `E_{+i} = E_i` and `E_{-i} = F_i`, out of the
1-morphism `word w` of Rouquier's 2-category `A`: the horizontal product of one 2-morphism for
each letter `(ε, i, a)` of the signed sequence with divided powers `w`. On a block of `a`
letters `E_i` it is the idempotent `b_a = T_{w[1,a]} X_1^{a-1} X_2^{a-2} ⋯ X_{a-1}` of the nil
affine Hecke algebra: first the staircase of dots, with `a - 1`, `a - 2`, …, `0` dots on the
strands, then the crossing `T_{w[1,a]}` of all the strands, in which every two strands cross
once; its image is the divided power `E_i^{(a)} 1_λ`. On a block of `a` letters `F_i` it is the
image of the same element of the opposite algebra, which acts on `F_i^a` by mates: the mate of
`b'_a = X_1^{a-1} X_2^{a-2} ⋯ X_{a-1} T_{w[1,a]}`, that is the staircase with `0`, `1`, …,
`a - 1` dots on the strands of `F_i` followed by the crossing of all of them; its image is the
divided power `F_i^{(a)} 1_λ`. It is an idempotent when the diagonal of `Q` is zero.

See more: rouquier-2-kac-moody p.32
Convention: with the numbering of Remark 4.5 and relation (3) of `B`, `b_a` squares to `(-1)^(a(a-1)/2) b_a`, against `b_a² = b_a`. As in `KacMoody.B.divIdem` the numbering is therefore reversed (strands of `E_i^a` from the left, of `F_i^a` from the right), which makes `b_a` idempotent; its image, the divided power, is isomorphic to that of the sign-corrected element in the other numbering. A sequence gives the product over its letters. -/
def divIdem (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    word k α h Q w lam mu hw ⟶ word k α h Q w lam mu hw :=
  divPowIdem w lam mu hw

end A

end KacMoody
