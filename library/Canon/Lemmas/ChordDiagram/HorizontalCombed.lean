import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.NoncommRing

/-!
# Combed horizontal chord diagrams

Adding a bare strand after the last strand of a horizontal chord diagram on `n` strands gives
a diagram on `n + 1` strands. This is an algebra map `A_h(n) → A_h(n + 1)` that preserves the
number of chords, so it extends to the completions. It is compatible with the maps `strandFree`
from free algebras.

A horizontal chord diagram on `n + 1` strands is combed when all its chords that end on the
last strand lie above all the other chords. The four-term relation allows to move a chord that
ends on the last strand upwards past a chord that does not, at the cost of diagrams with more
chords on the last strand. Hence the combed diagrams with `d` chords span the space of all
diagrams with `d` chords: `ChordDiagram.HorizontalAlgebra.gradedPart_le_combedPart`.

The combed diagrams are also linearly independent. The algebra `A_h(n + 1)` acts on the tensor
product of the free algebra on the strands and `A_h(n)` (`combRep`), and applying a combed
diagram `i_n(t) * a` to `1 ⊗ 1` gives back `t ⊗ a`. So `t ⊗ a ↦ i_n(t) * a` is a linear
equivalence from the tensor product of the free algebra on `n` variables and `A_h(n)` onto
`A_h(n + 1)` (`combEquiv`), and by induction on the number of strands the products
`D_(n-1) * ⋯ * D_0`, with `D_j` the diagram of a word in the chords that have their right end
on the strand `j`, form a basis of `A_h(n)` (`exists_basis_combed`).
-/

namespace ChordDiagram

/-- The chord on `n + 1` strands that joins the same two strands as a chord on `n` strands. -/
def Chord.castSucc {n : ℕ} (c : Chord n) : Chord (n + 1) :=
  ⟨c.1.map Fin.castSucc, fun h => c.2 ((Sym2.isDiag_map (Fin.castSucc_injective n)).1 h)⟩

/-- The chord joining `i` and `j`, seen on `n + 1` strands, joins the same two strands. -/
@[simp]
theorem Chord.castSucc_mk {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (Chord.mk i j h).castSucc =
      Chord.mk i.castSucc j.castSucc fun e => h (Fin.castSucc_injective n e) :=
  rfl

namespace HorizontalAlgebra

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The algebra map `A_h(n) → A_h(n + 1)` that adds a bare strand after the last strand: the
chord joining `i` and `j` goes to the chord joining the same strands. -/
noncomputable def inclSucc : HorizontalAlgebra k n →ₐ[k] HorizontalAlgebra k (n + 1) :=
  lift (fun c => ι k c.castSucc)
    (fun i j l hij hil hjl => by
      simp only [Chord.castSucc_mk]
      exact ι_mul_add _ _ _ _ _ _)
    (fun i j l m hij hlm hil him hjl hjm => by
      simp only [Chord.castSucc_mk]
      exact ι_mul_ι_of_disjoint _ _ _ _ _ _
        (fun e => hil (Fin.castSucc_injective n e)) (fun e => him (Fin.castSucc_injective n e))
        (fun e => hjl (Fin.castSucc_injective n e)) (fun e => hjm (Fin.castSucc_injective n e)))

variable {k n}

/-- Adding a bare last strand sends the generator of a chord to the generator of the same
chord on `n + 1` strands. -/
@[simp]
theorem inclSucc_ι (c : Chord n) : inclSucc k n (ι k c) = ι k c.castSucc :=
  lift_ι _ _ _ _

/-- Adding a bare last strand sends the chord joining `i` and `j` to the chord joining the
same strands. -/
@[simp]
theorem inclSucc_chord (i j : Fin n) (h : i ≠ j) :
    inclSucc k n (chord k i j h) =
      chord k i.castSucc j.castSucc fun e => h (Fin.castSucc_injective n e) :=
  inclSucc_ι _

/-- Adding a bare last strand sends the diagram of a word of chords to the diagram of the
same word on `n + 1` strands. -/
theorem inclSucc_ofWord (w : List (Chord n)) :
    inclSucc k n (ofWord k w) = ofWord k (w.map Chord.castSucc) := by
  induction w with
  | nil => simp
  | cons c w ih => simp [ih]

/-- Adding a strand preserves the number of chords. -/
theorem inclSucc_mem_gradedPart {d : ℕ} {a : HorizontalAlgebra k n} (ha : a ∈ gradedPart k n d) :
    inclSucc k n a ∈ gradedPart k (n + 1) d := by
  have h : Submodule.map (inclSucc k n).toLinearMap (gradedPart k n d) ≤
      gradedPart k (n + 1) d := by
    rw [gradedPart, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w.map Chord.castSucc, by simpa using hw, (inclSucc_ofWord w).symm⟩
  exact h (Submodule.mem_map_of_mem ha)

/-- Adding a strand commutes with the maps from the free algebras: a diagram whose chords all
end on the strand `j` stays such a diagram. -/
theorem inclSucc_strandFree (j : Fin n) (x : FreeAlgebra k (Fin j)) :
    inclSucc k n (strandFree k j x) = strandFree k j.castSucc x := by
  have h : (inclSucc k n).comp (strandFree k j) = strandFree k j.castSucc := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, strandFree, FreeAlgebra.lift_ι_apply,
      inclSucc_chord]
    rfl
  exact AlgHom.congr_fun h x

variable (k n)

/-- The extension to the completions of the map that adds a bare last strand. -/
noncomputable def inclSuccCompletion :
    GradedCompletion (gradedPart k n) →ₐ[k] GradedCompletion (gradedPart k (n + 1)) :=
  GradedCompletion.map (inclSucc k n) fun _ _ ha => inclSucc_mem_gradedPart ha

variable {k n}

/-- The map of completions that adds a bare last strand acts on each term of a series. -/
@[simp]
theorem component_inclSuccCompletion (d : ℕ) (x : GradedCompletion (gradedPart k n)) :
    GradedCompletion.component (gradedPart k (n + 1)) d (inclSuccCompletion k n x) =
      inclSucc k n (GradedCompletion.component (gradedPart k n) d x) :=
  GradedCompletion.component_map _ _ _ _

/-- Adding a bare last strand commutes with the maps from the completed free algebras: a
series of diagrams whose chords all end on the strand `j` stays such a series. -/
theorem inclSuccCompletion_strandFreeCompletion (j : Fin n)
    (x : GradedCompletion (FreeAlgebra.gradedPart k (Fin j))) :
    inclSuccCompletion k n (strandFreeCompletion k j x) = strandFreeCompletion k j.castSucc x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_inclSuccCompletion, strandFreeCompletion, strandFreeCompletion,
    GradedCompletion.component_map, GradedCompletion.component_map, inclSucc_strandFree]
  rfl

end HorizontalAlgebra

end ChordDiagram

open TensorProduct

namespace ChordDiagram

namespace HorizontalAlgebra

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The chord joining the strand `i` to the last strand of `n + 1` strands. -/
noncomputable def lastChord (i : Fin n) : HorizontalAlgebra k (n + 1) :=
  chord k i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne

/-- The diagram whose chords all end on the last strand and start at the strands listed in
`l`, from top to bottom. -/
noncomputable def lastWord (l : List (Fin n)) : HorizontalAlgebra k (n + 1) :=
  (l.map (lastChord k n)).prod

/-- The span of the diagrams with `a` chords, all ending on the last strand. -/
noncomputable def lastPart (a : ℕ) : Submodule k (HorizontalAlgebra k (n + 1)) :=
  Submodule.span k (lastWord k n '' {l | l.length = a})

/-- The span of the combed diagrams with `d` chords: products of a diagram whose chords all
end on the last strand and a diagram without chords on the last strand. -/
noncomputable def combedPart (d : ℕ) : Submodule k (HorizontalAlgebra k (n + 1)) :=
  Submodule.span k {x | ∃ (l : List (Fin n)) (b : ℕ) (v : HorizontalAlgebra k n),
    v ∈ gradedPart k n b ∧ l.length + b = d ∧ x = lastWord k n l * inclSucc k n v}

variable {k n}

/-- The diagram of the empty list of strands is the empty diagram. -/
@[simp]
theorem lastWord_nil : lastWord k n [] = 1 :=
  rfl

/-- The diagram of a list of strands starts with the chord from the first strand of the list
to the last strand. -/
@[simp]
theorem lastWord_cons (i : Fin n) (l : List (Fin n)) :
    lastWord k n (i :: l) = lastChord k n i * lastWord k n l := by
  rw [lastWord, List.map_cons, List.prod_cons, lastWord]

/-- The map `strandFree` at the last strand sends the variable `i` to the chord joining the
strand `i` to the last strand. -/
theorem strandFree_last_ι (i : Fin n) :
    strandFree k (Fin.last n) (FreeAlgebra.ι k i) = lastChord k n i := by
  rw [strandFree, FreeAlgebra.lift_ι_apply]
  rfl

/-- The image of a word in the variables under `strandFree` at the last strand. -/
theorem strandFree_last_prod (l : List (Fin n)) :
    strandFree k (Fin.last n) (l.map (FreeAlgebra.ι k)).prod = lastWord k n l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, lastWord_cons, strandFree_last_ι]

/-- The diagram of a list of `a` strands lies in the span of the diagrams with `a` chords on
the last strand. -/
theorem lastWord_mem_lastPart (l : List (Fin n)) : lastWord k n l ∈ lastPart k n l.length :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

/-- A chord on the last strand times a diagram on the last strand. -/
theorem lastChord_mul_mem_lastPart (i : Fin n) {a : ℕ} {y : HorizontalAlgebra k (n + 1)}
    (hy : y ∈ lastPart k n a) : lastChord k n i * y ∈ lastPart k n (a + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    obtain rfl : l.length = a := hl
    rw [← lastWord_cons]
    exact lastWord_mem_lastPart (i :: l)
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- The commutator of a chord away from the last strand with a chord on the last strand is a
combination of diagrams with two chords on the last strand. -/
theorem comm_lastChord_mul_lastWord (c : Chord n) (i : Fin n) (l : List (Fin n)) :
    (ι k c.castSucc * lastChord k n i - lastChord k n i * ι k c.castSucc) * lastWord k n l ∈
      lastPart k n (l.length + 2) := by
  obtain ⟨j, m, hjm, rfl⟩ := Chord.exists_eq_mk c
  rw [Chord.castSucc_mk]
  have key : ∀ (i m : Fin n) (him : i ≠ m),
      chord k i.castSucc m.castSucc (fun e => him (Fin.castSucc_injective n e)) *
          lastChord k n i - lastChord k n i *
          chord k i.castSucc m.castSucc (fun e => him (Fin.castSucc_injective n e)) =
        lastChord k n i * lastChord k n m - lastChord k n m * lastChord k n i := by
    intro i m him
    have h := chord_mul_add (k := k) i.castSucc (Fin.last n) m.castSucc
      (Fin.castSucc_lt_last i).ne (fun e => him (Fin.castSucc_injective n e))
      (Fin.castSucc_lt_last m).ne'
    rw [chord_comm k (Fin.last n) m.castSucc] at h
    change lastChord k n i * (_ + lastChord k n m) = (_ + lastChord k n m) * lastChord k n i at h
    rw [mul_add, add_mul] at h
    rw [sub_eq_sub_iff_add_eq_add]
    exact h.symm.trans (add_comm _ _)
  have fin : ∀ i m : Fin n, (lastChord k n i * lastChord k n m -
      lastChord k n m * lastChord k n i) * lastWord k n l ∈ lastPart k n (l.length + 2) := by
    intro i m
    rw [sub_mul, mul_assoc, mul_assoc, ← lastWord_cons, ← lastWord_cons, ← lastWord_cons,
      ← lastWord_cons]
    exact Submodule.sub_mem _ (lastWord_mem_lastPart (i :: m :: l))
      (lastWord_mem_lastPart (m :: i :: l))
  by_cases hij : i = j
  · subst hij
    change (chord k i.castSucc m.castSucc _ * lastChord k n i -
      lastChord k n i * chord k i.castSucc m.castSucc _) * _ ∈ _
    rw [key i m hjm]
    exact fin i m
  · by_cases him : i = m
    · subst him
      change (chord k j.castSucc i.castSucc _ * lastChord k n i -
        lastChord k n i * chord k j.castSucc i.castSucc _) * _ ∈ _
      rw [chord_comm k j.castSucc i.castSucc, key i j (Ne.symm hjm)]
      exact fin i j
    · have h := chord_mul_chord_of_disjoint (k := k) j.castSucc m.castSucc i.castSucc
        (Fin.last n) (fun e => hjm (Fin.castSucc_injective n e)) (Fin.castSucc_lt_last i).ne
        (fun e => hij (Fin.castSucc_injective n e).symm) (Fin.castSucc_lt_last j).ne
        (fun e => him (Fin.castSucc_injective n e).symm) (Fin.castSucc_lt_last m).ne
      change (chord k j.castSucc m.castSucc _ * lastChord k n i -
        lastChord k n i * chord k j.castSucc m.castSucc _) * _ ∈ _
      change chord k j.castSucc m.castSucc _ * lastChord k n i =
        lastChord k n i * chord k j.castSucc m.castSucc _ at h
      rw [h, sub_self, zero_mul]
      exact zero_mem _

/-- The commutator of a chord away from the last strand with a diagram with `a` chords on the
last strand is a combination of diagrams with `a + 1` chords on the last strand. -/
theorem comm_lastWord (c : Chord n) (l : List (Fin n)) :
    ι k c.castSucc * lastWord k n l - lastWord k n l * ι k c.castSucc ∈
      lastPart k n (l.length + 1) := by
  induction l with
  | nil =>
    rw [lastWord_nil, mul_one, one_mul, sub_self]
    exact zero_mem _
  | cons i l ih =>
    have h : ι k c.castSucc * lastWord k n (i :: l) - lastWord k n (i :: l) * ι k c.castSucc =
        (ι k c.castSucc * lastChord k n i - lastChord k n i * ι k c.castSucc) * lastWord k n l +
          lastChord k n i * (ι k c.castSucc * lastWord k n l -
            lastWord k n l * ι k c.castSucc) := by
      rw [lastWord_cons]
      noncomm_ring
    rw [h, List.length_cons]
    exact add_mem (comm_lastChord_mul_lastWord c i l) (lastChord_mul_mem_lastPart i ih)

/-- A combination of diagrams on the last strand times a diagram away from the last strand is a
combination of combed diagrams. -/
theorem mul_inclSucc_mem_combedPart {a b : ℕ} {y : HorizontalAlgebra k (n + 1)}
    (hy : y ∈ lastPart k n a) {v : HorizontalAlgebra k n} (hv : v ∈ gradedPart k n b) :
    y * inclSucc k n v ∈ combedPart k n (a + b) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    obtain rfl : l.length = a := hl
    exact Submodule.subset_span ⟨l, b, v, hv, rfl, rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

/-- A chord on the last strand on top of a combed diagram. -/
theorem lastChord_mul_mem_combedPart (i : Fin n) {d : ℕ} {x : HorizontalAlgebra k (n + 1)}
    (hx : x ∈ combedPart k n d) : lastChord k n i * x ∈ combedPart k n (d + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, b, v, hv, hd, rfl⟩ := hx
    rw [← mul_assoc, ← lastWord_cons]
    exact Submodule.subset_span ⟨i :: l, b, v, hv, by rw [List.length_cons]; omega, rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- A chord away from the last strand on top of a combed diagram. -/
theorem ι_castSucc_mul_mem_combedPart (c : Chord n) {d : ℕ} {x : HorizontalAlgebra k (n + 1)}
    (hx : x ∈ combedPart k n d) : ι k c.castSucc * x ∈ combedPart k n (d + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, b, v, hv, hd, rfl⟩ := hx
    have h : ι k c.castSucc * (lastWord k n l * inclSucc k n v) =
        (ι k c.castSucc * lastWord k n l - lastWord k n l * ι k c.castSucc) * inclSucc k n v +
          lastWord k n l * inclSucc k n (ι k c * v) := by
      rw [map_mul, inclSucc_ι]
      noncomm_ring
    rw [h]
    refine add_mem ?_ ?_
    · have h1 := mul_inclSucc_mem_combedPart (comm_lastWord c l) hv
      rwa [show l.length + 1 + b = d + 1 by omega] at h1
    · have hc : ι k c ∈ gradedPart k n 1 := Submodule.subset_span ⟨[c], rfl, by simp⟩
      have h2 : ι k c * v ∈ gradedPart k n (1 + b) := SetLike.mul_mem_graded hc hv
      exact Submodule.subset_span ⟨l, 1 + b, _, h2, by omega, rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- Any chord on top of a combed diagram. -/
theorem ι_mul_mem_combedPart (c : Chord (n + 1)) {d : ℕ} {x : HorizontalAlgebra k (n + 1)}
    (hx : x ∈ combedPart k n d) : ι k c * x ∈ combedPart k n (d + 1) := by
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j =>
      rw [Chord.mk_comm]
      exact lastChord_mul_mem_combedPart j hx
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact lastChord_mul_mem_combedPart i hx
    | cast j =>
      exact ι_castSucc_mul_mem_combedPart
        (Chord.mk i j fun e => hij (congrArg Fin.castSucc e)) hx

/-- Every diagram is a combination of combed diagrams with the same number of chords. -/
theorem ofWord_mem_combedPart (w : List (Chord (n + 1))) :
    ofWord k w ∈ combedPart k n w.length := by
  induction w with
  | nil =>
    refine Submodule.subset_span ⟨[], 0, 1, SetLike.GradedOne.one_mem, rfl, ?_⟩
    simp
  | cons c w ih =>
    rw [ofWord_cons, List.length_cons]
    exact ι_mul_mem_combedPart c ih

/-- The combed diagrams with `d` chords span the diagrams with `d` chords. -/
theorem gradedPart_le_combedPart (d : ℕ) : gradedPart k (n + 1) d ≤ combedPart k n d := by
  rw [gradedPart, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain rfl : w.length = d := hw
  exact ofWord_mem_combedPart w

/-- Induction on diagrams with `d` chords on `n + 1` strands: a property that is preserved by
linear combinations and holds for the combed diagrams holds for all diagrams. -/
theorem combed_induction {d : ℕ} {C : HorizontalAlgebra k (n + 1) → Prop} (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (r : k) x, C x → C (r • x))
    (combed : ∀ (l : List (Fin n)) (b : ℕ) (v : HorizontalAlgebra k n), v ∈ gradedPart k n b →
      l.length + b = d → C (lastWord k n l * inclSucc k n v))
    {D : HorizontalAlgebra k (n + 1)} (hD : D ∈ gradedPart k (n + 1) d) : C D := by
  have hD' := gradedPart_le_combedPart d hD
  clear hD
  induction hD' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, b, v, hv, hd, rfl⟩ := hx
    exact combed l b v hv hd
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-- The chords joining the strands of a list to the last strand. -/
def lastChords (n : ℕ) (l : List (Fin n)) : List (Chord (n + 1)) :=
  l.map fun i => Chord.mk i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne

/-- There is one chord for each strand of the list. -/
@[simp]
theorem length_lastChords (l : List (Fin n)) : (lastChords n l).length = l.length :=
  List.length_map _

/-- A diagram whose chords all end on the last strand, as the diagram of a word. -/
theorem ofWord_lastChords (l : List (Fin n)) : ofWord k (lastChords n l) = lastWord k n l := by
  rw [ofWord, lastChords, List.map_map, lastWord]
  rfl

/-- A combed diagram, as the diagram of a word. -/
theorem ofWord_lastChords_append (l : List (Fin n)) (w : List (Chord n)) :
    ofWord k (lastChords n l ++ w.map Chord.castSucc) =
      lastWord k n l * inclSucc k n (ofWord k w) := by
  rw [ofWord_append, ofWord_lastChords, inclSucc_ofWord]

/-- Induction on diagrams with `d` chords on `n + 1` strands, in terms of words: a property
that is preserved by linear combinations and holds for the diagrams of the combed words holds
for all diagrams. -/
theorem combed_word_induction {d : ℕ} {C : HorizontalAlgebra k (n + 1) → Prop} (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y)) (smul : ∀ (r : k) x, C x → C (r • x))
    (combed : ∀ (l : List (Fin n)) (w : List (Chord n)), l.length + w.length = d →
      C (ofWord k (lastChords n l ++ w.map Chord.castSucc)))
    {D : HorizontalAlgebra k (n + 1)} (hD : D ∈ gradedPart k (n + 1) d) : C D := by
  refine combed_induction zero add smul (fun l b v hv hd => ?_) hD
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    obtain rfl : w.length = b := hw
    rw [← ofWord_lastChords_append]
    exact combed l w hd
  | zero => rw [map_zero, mul_zero]; exact zero
  | add y z _ _ hy hz => rw [map_add, mul_add]; exact add _ _ hy hz
  | smul r y _ hy => rw [map_smul, mul_smul_comm]; exact smul r _ hy

section Combed

variable (k n)

/-- The representation of `A_h(n + 1)` on the tensor product of the free algebra on the strands
and `A_h(n)`: a chord `u` acts as `ρ u ⊗ 1 + 1 ⊗ π u`, where `ρ` is the representation
`strandRep` attached to the last strand and `π u`, the diagram `u` without its last strand,
acts by left multiplication. -/
noncomputable def combRep : HorizontalAlgebra k (n + 1) →ₐ[k]
    Module.End k (FreeAlgebra k (Fin (n + 1)) ⊗[k] HorizontalAlgebra k n) :=
  liftAdd
    ((Module.End.rTensorAlgHom k (FreeAlgebra k (Fin (n + 1))) (HorizontalAlgebra k n)).comp
      (strandRep k (Fin.last n)))
    ((Module.End.lTensorAlgHom k (HorizontalAlgebra k n) (FreeAlgebra k (Fin (n + 1)))).comp
      ((Algebra.lmul k (HorizontalAlgebra k n)).comp
        (restrict k Fin.castSucc (Fin.castSucc_injective n))))
    (fun x y => by
      change LinearMap.rTensor _ _ ∘ₗ LinearMap.lTensor _ _ =
        LinearMap.lTensor _ _ ∘ₗ LinearMap.rTensor _ _
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor])

variable {k n}

/-- The action of a chord under `combRep`. -/
theorem combRep_ι_tmul (c : Chord (n + 1)) (t : FreeAlgebra k (Fin (n + 1)))
    (a : HorizontalAlgebra k n) :
    combRep k n (ι k c) (t ⊗ₜ a) = strandRep k (Fin.last n) (ι k c) t ⊗ₜ a +
      t ⊗ₜ (restrict k Fin.castSucc (Fin.castSucc_injective n) (ι k c) * a) := by
  rw [combRep, liftAdd_ι, LinearMap.add_apply]
  rfl

/-- Under `combRep`, a diagram without chords on the last strand sends `1 ⊗ v` to `1 ⊗ a v`. -/
theorem combRep_inclSucc_one_tmul (a v : HorizontalAlgebra k n) :
    combRep k n (inclSucc k n a) (1 ⊗ₜ v) = 1 ⊗ₜ (a * v) := by
  induction a using induction_on generalizing v with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def,
      TensorProduct.tmul_smul]
  | ι c =>
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    rw [inclSucc_ι, combRep_ι_tmul, Chord.castSucc_mk]
    change strandRep k (Fin.last n) (chord k i.castSucc j.castSucc _) 1 ⊗ₜ[k] v +
      1 ⊗ₜ[k] (restrict k Fin.castSucc (Fin.castSucc_injective n)
        (chord k i.castSucc j.castSucc _) * v) = 1 ⊗ₜ[k] (chord k i j hij * v)
    rw [strandRep_chord, strandOperator_of_ne (Fin.castSucc_lt_last i).ne
      (Fin.castSucc_lt_last j).ne, strandDerivation,
      (FreeAlgebra.isLeibniz_derivation _).map_one, TensorProduct.zero_tmul, zero_add,
      restrict_chord]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_mul, TensorProduct.tmul_add]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_assoc]

/-- Under `combRep`, a diagram all of whose chords end on the last strand acts on the first
factor by left multiplication. -/
theorem combRep_strandFree_tmul (t : FreeAlgebra k (Fin (Fin.last n)))
    (s : FreeAlgebra k (Fin (n + 1))) (v : HorizontalAlgebra k n) :
    combRep k n (strandFree k (Fin.last n) t) (s ⊗ₜ v) =
      (strandIncl k (Fin.last n) t * s) ⊗ₜ v := by
  have h : (combRep k n).comp (strandFree k (Fin.last n)) =
      ((Module.End.rTensorAlgHom k (FreeAlgebra k (Fin (n + 1))) (HorizontalAlgebra k n)).comp
        (Algebra.lmul k (FreeAlgebra k (Fin (n + 1))))).comp (strandIncl k (Fin.last n)) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    refine LinearMap.ext fun m => ?_
    change combRep k n (strandFree k (Fin.last n) (FreeAlgebra.ι k i)) m =
      LinearMap.rTensor _ (Algebra.lmul k _ (strandIncl k (Fin.last n) (FreeAlgebra.ι k i))) m
    induction m using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul s v =>
      rw [strandFree_ι, chord, combRep_ι_tmul]
      change strandRep k (Fin.last n) (chord k _ _ _) s ⊗ₜ[k] v +
        s ⊗ₜ[k] (restrict k Fin.castSucc (Fin.castSucc_injective n) (chord k _ _ _) * v) = _
      rw [strandRep_chord, strandOperator_right, restrict_chord_of_notMem _ _ _ _ _
        (Or.inr fun ⟨a, ha⟩ => (Fin.castSucc_lt_last a).ne ha), zero_mul, TensorProduct.tmul_zero,
        add_zero, LinearMap.rTensor_tmul, strandIncl, FreeAlgebra.lift_ι_apply]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h' := LinearMap.congr_fun (AlgHom.congr_fun h t) (s ⊗ₜ[k] v)
  rw [AlgHom.comp_apply] at h'
  rw [h']
  rfl

variable (k n) in
/-- The linear map that sends `t ⊗ a` to the combed diagram `i_n(t) * a`: the diagram of `t`
with all its chords on the last strand, above the diagram `a` on the first `n` strands. -/
noncomputable def combMul :
    FreeAlgebra k (Fin n) ⊗[k] HorizontalAlgebra k n →ₗ[k] HorizontalAlgebra k (n + 1) :=
  TensorProduct.lift
    ((LinearMap.lcomp k (HorizontalAlgebra k (n + 1)) (inclSucc k n).toLinearMap).comp
      ((Algebra.lmul k (HorizontalAlgebra k (n + 1))).toLinearMap.comp
        (strandFree k (Fin.last n)).toLinearMap))

/-- The value of `combMul` at a pure tensor. -/
theorem combMul_tmul (t : FreeAlgebra k (Fin n)) (a : HorizontalAlgebra k n) :
    combMul k n (t ⊗ₜ a) = strandFree k (Fin.last n) t * inclSucc k n a :=
  rfl

variable (k n) in
/-- The linear map that recovers `t ⊗ a` from the combed diagram `i_n(t) * a`. -/
noncomputable def combInv :
    HorizontalAlgebra k (n + 1) →ₗ[k] FreeAlgebra k (Fin n) ⊗[k] HorizontalAlgebra k n :=
  (LinearMap.rTensor (HorizontalAlgebra k n) (strandRetr k (Fin.last n)).toLinearMap).comp
    ((LinearMap.applyₗ (1 ⊗ₜ[k] 1)).comp (combRep k n).toLinearMap)

/-- The map `combInv` undoes `combMul`. -/
theorem combInv_combMul (x : FreeAlgebra k (Fin n) ⊗[k] HorizontalAlgebra k n) :
    combInv k n (combMul k n x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul t a =>
    rw [combMul_tmul]
    change LinearMap.rTensor _ (strandRetr k (Fin.last n)).toLinearMap
      (combRep k n (strandFree k (Fin.last n) t * inclSucc k n a) (1 ⊗ₜ[k] 1)) = _
    rw [map_mul, Module.End.mul_apply, combRep_inclSucc_one_tmul, combRep_strandFree_tmul,
      LinearMap.rTensor_tmul, mul_one, mul_one]
    change strandRetr k (Fin.last n) (strandIncl k (Fin.last n) t) ⊗ₜ[k] a = _
    rw [strandRetr_strandIncl]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Every horizontal chord diagram is a combination of combed diagrams. -/
theorem combMul_surjective : Function.Surjective (combMul k n) := by
  rw [← LinearMap.range_eq_top]
  refine top_unique ?_
  rw [← (DirectSum.Decomposition.isInternal (gradedPart k (n + 1))).submodule_iSup_eq_top]
  refine iSup_le fun d => (gradedPart_le_combedPart d).trans ?_
  rw [combedPart, Submodule.span_le]
  rintro _ ⟨l, b, v, -, -, rfl⟩
  exact ⟨(l.map (FreeAlgebra.ι k)).prod ⊗ₜ v, by rw [combMul_tmul, strandFree_last_prod]⟩

variable (k n) in
/-- The combed decomposition: `A_h(n + 1)` is, as a module, the tensor product of the free
algebra on `n` variables and `A_h(n)`, the tensor `t ⊗ a` corresponding to the combed diagram
`i_n(t) * a`. -/
noncomputable def combEquiv :
    FreeAlgebra k (Fin n) ⊗[k] HorizontalAlgebra k n ≃ₗ[k] HorizontalAlgebra k (n + 1) :=
  LinearEquiv.ofBijective (combMul k n)
    ⟨Function.LeftInverse.injective combInv_combMul, combMul_surjective⟩

/-- The combed decomposition sends `t ⊗ a` to `i_n(t) * a`. -/
theorem combEquiv_tmul (t : FreeAlgebra k (Fin n)) (a : HorizontalAlgebra k n) :
    combEquiv k n (t ⊗ₜ a) = strandFree k (Fin.last n) t * inclSucc k n a :=
  rfl

end Combed

section Basis

variable (k) in
/-- Combed diagrams form a basis of `A_h(n)`: the products `D_(n-1) * ⋯ * D_0` in which `D_j`
is a diagram all of whose chords have their right end on the strand `j`, given by a word in the
strands to the left of `j`. -/
theorem exists_basis_combed (n : ℕ) :
    ∃ b : Module.Basis ((j : Fin n) → FreeMonoid (Fin j)) k (HorizontalAlgebra k n),
      ∀ w, b w = ((List.finRange n).reverse.map fun j =>
        strandFree k j (FreeMonoid.lift (FreeAlgebra.ι k) (w j))).prod := by
  induction n with
  | zero =>
    refine ⟨(Module.Basis.singleton ((j : Fin 0) → FreeMonoid (Fin j)) k).map
      (LinearEquiv.ofBijective (Algebra.linearMap k (HorizontalAlgebra k 0))
        (bijective_algebraMap_of_le_one k 0 (Nat.zero_le 1))), fun w => ?_⟩
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply, List.finRange_zero,
      List.reverse_nil, List.map_nil, List.prod_nil]
    exact map_one (algebraMap k (HorizontalAlgebra k 0))
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨(((FreeAlgebra.basisFreeMonoid k (Fin n)).tensorProduct b).map
      (combEquiv k n)).reindex (Fin.snocEquiv fun j : Fin (n + 1) => FreeMonoid (Fin j)),
      fun w => ?_⟩
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change combEquiv k n (((FreeAlgebra.basisFreeMonoid k (Fin n)).tensorProduct b)
      (w (Fin.last n), fun j : Fin n => w j.castSucc)) = _
    rw [Module.Basis.tensorProduct_apply, combEquiv_tmul, hb,
      FreeAlgebra.basisFreeMonoid_apply, map_list_prod, List.map_map, List.finRange_succ_last,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, ← List.map_reverse, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ => ?_
    exact inclSucc_strandFree j _

end Basis

end HorizontalAlgebra

end ChordDiagram
