/-
The values of an extended Calabi–Yau category at cyclic words of objects.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.ArcsLength
import Canon.Lemmas.ChainFactorization.ClosedSector.Placed
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Values at cyclic words

A based cyclic word is written as a list of objects whose first and last members agree, so that
its intervals are `arcs`.  On the sum of the values at all these words there are the internal
differential, the rotation, the operations on blocks and the insertion of units, with the signs of
the suspension: for a word of `n` intervals the differential has the sign `(-1)^(n-1)`, so has the
rotation, and the operation on the `s` intervals from position `i` has `(-1)^(i + s (n-i-s))`.

* `UnitalExtendedCalabiYau.WordValues`, `wordIncl`: the sum and its summands.
* `wordD`, `wordRot`, `wordOp`, `wordUnit`: the operators, with lemmas `wordD_incl` and the like that evaluate them
  on a summand from any splitting of the intervals.
-/

universe w u v

open scoped DirectSum

namespace ChainFactorization

variable {Λ : Type u}

/-- Equal sequences of intervals split at the same length split into the same pieces. -/
theorem append_inj_of_length {P P' Q Q' : List (Λ × Λ)} (h : P ++ Q = P' ++ Q')
    (hP : P.length = P'.length) : P = P' ∧ Q = Q' :=
  List.append_inj h hP

variable (Λ) in
/-- A based cyclic word, with its first object repeated at the end. -/
abbrev ClosedWord : Type u := {L : List Λ // 2 ≤ L.length ∧ L.head? = L.getLast?}

namespace ClosedWord

variable (W : ClosedWord Λ)

/-- The number of intervals of a word. -/
def size : ℕ := W.1.length - 1

theorem length_eq : W.1.length = W.size + 1 := by
  have := W.2.1
  simp only [size]
  omega

theorem one_le_size : 1 ≤ W.size := by
  have := W.2.1
  simp only [size]
  omega

theorem length_arcs_val : (arcs W.1).length = W.size := length_arcs W.1

theorem getElem?_size : W.1[W.size]? = W.1[0]? := by
  rw [← List.head?_eq_getElem?, W.2.2, List.getLast?_eq_getElem?]
  rfl

theorem ne_nil : W.1 ≠ [] := List.ne_nil_of_length_pos (by have := W.2.1; omega)

theorem dropLast_ne_nil : W.1.dropLast ≠ [] :=
  List.ne_nil_of_length_pos (by have := W.2.1; rw [List.length_dropLast]; omega)

/-- The word with the last interval first. -/
def rot : ClosedWord Λ :=
  ⟨W.1.dropLast.getLast W.dropLast_ne_nil :: W.1.dropLast, by
    have := W.2.1
    rw [List.length_cons, List.length_dropLast]
    omega, by
    simp [List.getLast?_cons, List.getLast?_eq_some_getLast W.dropLast_ne_nil]⟩

/-- The word left when a block has become one interval. -/
def merge (i s : ℕ) (h : i + s ≤ W.size) : ClosedWord Λ :=
  ⟨outer W.1 i s, by
    have := W.length_eq
    rw [outer, List.length_append, List.length_take, List.length_drop]
    omega, by
    have := W.length_eq
    have h₁ : W.1.drop (i + s) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    rw [outer, List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos
        (by rw [List.length_take]; omega)),
      List.getLast?_append_of_ne_nil _ h₁, List.head?_take, if_neg (by omega), List.getLast?_drop,
      if_neg (by omega), W.2.2]⟩

/-- The word with the object at place `p` repeated. -/
def insertUnit (p : ℕ) (h : p ≤ W.size) : ClosedWord Λ :=
  ⟨W.1.take (p + 1) ++ W.1.drop p, by
    have := W.length_eq
    rw [List.length_append, List.length_take, List.length_drop]
    omega, by
    have := W.length_eq
    have h₁ : W.1.drop p ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
    rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos
        (by rw [List.length_take]; omega)),
      List.getLast?_append_of_ne_nil _ h₁, List.head?_take, if_neg (by omega), List.getLast?_drop,
      if_neg (by omega), W.2.2]⟩

theorem arcs_rot :
    arcs W.rot.1 = (W.1.dropLast.getLast W.dropLast_ne_nil, W.1.getLast W.ne_nil) ::
      arcs W.1.dropLast := by
  have h : W.1.dropLast.head W.dropLast_ne_nil = W.1.getLast W.ne_nil := by
    rw [List.head_dropLast]
    exact Option.some_injective _
      ((List.head?_eq_some_head W.ne_nil).symm.trans
        (W.2.2.trans (List.getLast?_eq_some_getLast W.ne_nil)))
  have key : ∀ (D : List Λ) (hD : D ≠ []) (z : Λ), arcs (z :: D) = (z, D.head hD) :: arcs D := by
    rintro (_ | ⟨c, D⟩) hD z
    · exact absurd rfl hD
    · rfl
  exact (key _ W.dropLast_ne_nil _).trans (by rw [h])

theorem arcs_eq_dropLast :
    arcs W.1 = arcs W.1.dropLast ++
      [(W.1.dropLast.getLast W.dropLast_ne_nil, W.1.getLast W.ne_nil)] := by
  conv_lhs => rw [← List.dropLast_concat_getLast W.ne_nil,
    arcs_append _ _ W.dropLast_ne_nil (List.cons_ne_nil _ _)]
  rfl

theorem arcs_merge (i s : ℕ) (h : i + s ≤ W.size) :
    (arcs (W.1.take (i + 1)) ++
        [span (block W.1 i s) (block_ne_nil W.1 i s (by have := W.length_eq; omega))]) ++
      arcs (W.1.drop (i + s)) = arcs (W.merge i s h).1 :=
  arcs_outer W.1 i s (by have := W.length_eq; omega)

theorem arcs_insertUnit (p : ℕ) (h : p ≤ W.size) :
    (arcs (W.1.take (p + 1)) ++ [(W.1[p]'(by have := W.length_eq; omega),
        W.1[p]'(by have := W.length_eq; omega))]) ++ arcs (W.1.drop p) =
      arcs (W.insertUnit p h).1 := by
  have hp : p < W.1.length := by have := W.length_eq; omega
  show _ = arcs (_ ++ _)
  rw [arcs_append _ _ (List.ne_nil_of_length_pos (by rw [List.length_take]; omega))
    (List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)), List.append_assoc,
    List.getLast_take, List.head_drop]
  simp [List.getElem?_eq_getElem hp]

end ClosedWord

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- The sum of the values at all based cyclic words. -/
abbrev WordValues : Type max u v := ⨁ W : ClosedWord Λ, Φ.obj (arcs W.1)

open Classical in
/-- The summand of a word. -/
noncomputable def wordIncl (W : ClosedWord Λ) : Φ.obj (arcs W.1) →ₗ[K] Φ.WordValues :=
  DirectSum.lof K _ (fun W : ClosedWord Λ => Φ.obj (arcs W.1)) W

open Classical in
/-- A linear map given on every summand. -/
noncomputable def onWords {N : Type*} [AddCommGroup N] [Module K N]
    (f : ∀ W : ClosedWord Λ, Φ.obj (arcs W.1) →ₗ[K] N) : Φ.WordValues →ₗ[K] N :=
  DirectSum.toModule K _ N f

theorem onWords_incl {N : Type*} [AddCommGroup N] [Module K N]
    (f : ∀ W : ClosedWord Λ, Φ.obj (arcs W.1) →ₗ[K] N) (W : ClosedWord Λ)
    (x : Φ.obj (arcs W.1)) : Φ.onWords f (Φ.wordIncl W x) = f W x := by
  classical
  rw [onWords, wordIncl, DirectSum.toModule_lof]

/-- Two linear maps agree if they do on every summand. -/
theorem words_ext {N : Type*} [AddCommGroup N] [Module K N] {f g : Φ.WordValues →ₗ[K] N}
    (h : ∀ W x, f (Φ.wordIncl W x) = g (Φ.wordIncl W x)) : f = g := by
  classical
  exact DirectSum.linearMap_ext K fun W => LinearMap.ext (h W)

/-- The internal differential, with the sign of the suspension. -/
noncomputable def wordD : Module.End K Φ.WordValues :=
  Φ.onWords fun W =>
    ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • (Φ.wordIncl W ∘ₗ Φ.d (arcs W.1))

/-- Moving the last interval to the front, with the sign of the suspension. -/
noncomputable def wordRot : Module.End K Φ.WordValues :=
  Φ.onWords fun W => ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • (Φ.wordIncl W.rot ∘ₗ
    Φ.perm ((IntervalPerm.ofEq W.arcs_eq_dropLast).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq W.arcs_rot.symm))))

/-- The operation on the `s` intervals from position `i`, with the sign of the suspension. -/
noncomputable def wordOp (i s : ℕ) : Module.End K Φ.WordValues :=
  Φ.onWords fun W =>
    if h : 2 ≤ s ∧ i + s ≤ W.size then
      ((((i : ℤ) + s * ((W.size : ℤ) - i - s)).negOnePow : ℤˣ) : ℤ) •
        (Φ.wordIncl (W.merge i s h.2) ∘ₗ Φ.perm (IntervalPerm.ofEq (W.arcs_merge i s h.2)) ∘ₗ
          Φ.place (.mult (block W.1 i s)
            (length_block W.1 i s (by have := W.length_eq; omega) h.1))
            (arcs (W.1.take (i + 1))) (arcs (W.1.drop (i + s))) ∘ₗ
          Φ.perm (IntervalPerm.ofEq (arcs_eq_block W.1 i s (by have := W.length_eq; omega))))
    else 0

/-- Putting the unit at place `p`, with the sign of the suspension. -/
noncomputable def wordUnit (p : ℕ) : Module.End K Φ.WordValues :=
  Φ.onWords fun W =>
    if h : p ≤ W.size then
      (((p : ℤ).negOnePow : ℤˣ) : ℤ) • (Φ.wordIncl (W.insertUnit p h) ∘ₗ
        Φ.perm (IntervalPerm.ofEq (W.arcs_insertUnit p h)) ∘ₗ
          Φ.place (.unit (W.1[p]'(by have := W.length_eq; omega)))
            (arcs (W.1.take (p + 1))) (arcs (W.1.drop p)) ∘ₗ
          Φ.perm (IntervalPerm.ofEq (show arcs W.1 =
            (arcs (W.1.take (p + 1)) ++ []) ++ arcs (W.1.drop p) by
            rw [List.append_nil, arcs_append_drop W.1 p (by have := W.length_eq; omega)])))
    else 0

theorem wordD_incl (W : ClosedWord Λ) (x : Φ.obj (arcs W.1)) :
    Φ.wordD (Φ.wordIncl W x) =
      ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • Φ.wordIncl W (Φ.d _ x) := by
  rw [wordD, onWords_incl]
  rfl

/-- The rotation, by any permutation that moves the positions one on. -/
theorem wordRot_incl {W W' : ClosedWord Λ} (hW : W'.1 = W.rot.1)
    {σ : IntervalPerm (arcs W.1) (arcs W'.1)}
    (hσ : ∀ i, i < W.size → σ.dest i = if i + 1 < W.size then i + 1 else 0)
    (x : Φ.obj (arcs W.1)) :
    Φ.wordRot (Φ.wordIncl W x) =
      ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • Φ.wordIncl W' (Φ.perm σ x) := by
  obtain rfl : W' = W.rot := Subtype.ext hW
  rw [wordRot, onWords_incl, LinearMap.smul_apply, LinearMap.comp_apply]
  refine congrArg (fun y => _ • Φ.wordIncl _ y) (Φ.perm_eq_perm (fun i hi => ?_) x)
  have h₁ : (arcs W.1.dropLast).length = W.size - 1 := by
    rw [length_arcs, List.length_dropLast]
    rfl
  rw [W.length_arcs_val] at hi
  rw [hσ i hi]
  simp only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swap, h₁,
    List.length_singleton]
  split_ifs <;> omega

/-- The operation on a block, from any splitting of the intervals at that block. -/
theorem wordOp_incl {i s : ℕ} {W W' : ClosedWord Λ} (hs : 2 ≤ s) (hi : i + s ≤ W.size)
    {B : List Λ} (hB : 3 ≤ B.length) (hb : block W.1 i s = B) (hW : outer W.1 i s = W'.1)
    {A C : List (Λ × Λ)} (hA : A.length = i) (e : arcs W.1 = (A ++ arcs B) ++ C)
    (e' : (A ++ [span B (List.ne_nil_of_length_pos (by omega))]) ++ C = arcs W'.1)
    (x : Φ.obj (arcs W.1)) :
    Φ.wordOp i s (Φ.wordIncl W x) =
      ((((i : ℤ) + s * ((W.size : ℤ) - i - s)).negOnePow : ℤˣ) : ℤ) •
        Φ.wordIncl W' (Φ.perm (IntervalPerm.ofEq e')
          (Φ.place (.mult B hB) A C (Φ.perm (IntervalPerm.ofEq e) x))) := by
  subst hb
  obtain rfl : W.merge i s hi = W' := Subtype.ext hW
  have hl := W.length_eq
  have e₂ := arcs_eq_block W.1 i s (by omega)
  obtain ⟨h₁, rfl⟩ := append_inj_of_length (e.symm.trans e₂) (by
    rw [List.length_append, List.length_append, length_arcs (W.1.take (i + 1)),
      List.length_take, hA]
    omega)
  obtain rfl : A = arcs (W.1.take (i + 1)) := List.append_cancel_right h₁
  rw [wordOp, onWords_incl, dif_pos ⟨hs, hi⟩]
  rfl

/-- The unit at a place, from any splitting of the intervals at that place. -/
theorem wordUnit_incl {p : ℕ} {W W' : ClosedWord Λ} (hp : p ≤ W.size) {a : Λ}
    (ha : W.1[p]'(by have := W.length_eq; omega) = a)
    (hW : W.1.take (p + 1) ++ W.1.drop p = W'.1) {A C : List (Λ × Λ)} (hA : A.length = p)
    (e : arcs W.1 = (A ++ []) ++ C) (e' : (A ++ [(a, a)]) ++ C = arcs W'.1)
    (x : Φ.obj (arcs W.1)) :
    Φ.wordUnit p (Φ.wordIncl W x) =
      (((p : ℤ).negOnePow : ℤˣ) : ℤ) •
        Φ.wordIncl W' (Φ.perm (IntervalPerm.ofEq e')
          (Φ.place (.unit a) A C (Φ.perm (IntervalPerm.ofEq e) x))) := by
  subst ha
  obtain rfl : W.insertUnit p hp = W' := Subtype.ext hW
  have hl := W.length_eq
  have e₂ : (A ++ []) ++ C = (arcs (W.1.take (p + 1)) ++ []) ++ arcs (W.1.drop p) := by
    rw [← e, List.append_nil, arcs_append_drop W.1 p (by omega)]
  obtain ⟨h₁, rfl⟩ := append_inj_of_length e₂ (by
    rw [List.append_nil, List.append_nil, length_arcs (W.1.take (p + 1)), List.length_take, hA]
    omega)
  obtain rfl : A = arcs (W.1.take (p + 1)) := List.append_cancel_right h₁
  rw [wordUnit, onWords_incl, dif_pos hp]
  rfl

open Classical in
/-- The values at words of `n` intervals. -/
noncomputable def wordLength (n : ℕ) : Submodule K Φ.WordValues :=
  ⨅ W : ClosedWord Λ, ⨅ (_ : W.size ≠ n),
    LinearMap.ker (DirectSum.component K _ (fun W : ClosedWord Λ => Φ.obj (arcs W.1)) W)

theorem wordIncl_mem (W : ClosedWord Λ) (x : Φ.obj (arcs W.1)) :
    Φ.wordIncl W x ∈ Φ.wordLength W.size := by
  classical
  simp only [wordLength, Submodule.mem_iInf, LinearMap.mem_ker]
  intro V hV
  rw [wordIncl, DirectSum.component.of]
  exact dif_neg fun (h : W = V) => hV (congrArg ClosedWord.size h.symm)

/-- A map given on the summands of the words of `n` intervals is given on all their values. -/
theorem wordLength_induction {n : ℕ} {P : Φ.WordValues → Prop} (h₀ : P 0)
    (hadd : ∀ y z, P y → P z → P (y + z))
    (hincl : ∀ W : ClosedWord Λ, W.size = n → ∀ x, P (Φ.wordIncl W x))
    {x : Φ.WordValues} (hx : x ∈ Φ.wordLength n) : P x := by
  classical
  rw [← DFinsupp.sum_single (f := x)]
  refine Finset.sum_induction _ P hadd h₀ fun W hW => ?_
  by_cases h : W.size = n
  · exact hincl W h _
  · simp only [wordLength, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact absurd (hx W h) (DFinsupp.mem_support_iff.1 hW)

theorem isInternal_wordLength : DirectSum.IsInternal Φ.wordLength := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun n => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    refine DirectSum.ext_component K fun W => ?_
    simp only [wordLength, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    rw [map_zero]
    by_cases h : W.size = n
    · have : (⨆ (m) (_ : m ≠ n), Φ.wordLength m) ≤ LinearMap.ker
          (DirectSum.component K _ (fun W : ClosedWord Λ => Φ.obj (arcs W.1)) W) :=
        iSup₂_le fun m hm => iInf₂_le W (h ▸ fun e => hm e.symm)
      exact this hx'
    · exact hx W h
  · induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of W y => exact Submodule.mem_iSup_of_mem W.size (Φ.wordIncl_mem W y)
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)

end UnitalExtendedCalabiYau

end ChainFactorization
