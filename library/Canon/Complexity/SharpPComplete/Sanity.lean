import Canon.Complexity.SharpPComplete
import Canon.Complexity.ClassFP.Sanity
import Canon.Complexity.ClassSharpP.Sanity
import Canon.Lemmas.Polynomial.EvalLtTwoPow

/-!
# Tests for #P-hard and #P-complete problems

For `Complexity.IsSharpPHard`: it is `Complexity.SharpPHard` for problems given on words; the
values of a hard problem are written over a finite alphabet; hardness passes along reductions;
a hard problem in FP puts #P into FP, and a problem in FP is hard exactly when #P is contained
in FP; the universal problem of a list of all functions in #P, written on binary words, is hard.

For `Complexity.IsSharpPComplete`: two complete problems reduce to each other; a problem of #P
to which a complete problem reduces is complete, and any function problem to which a complete
problem reduces is hard; a complete problem is in FP exactly when #P is
contained in FP, and then every problem of #P is complete; the zero function is complete exactly
when #P is contained in FP; the doubly exponential function is not complete; the universal
problem is hard and not complete, as it is not in #P. That some problem is complete is a theorem
of Valiant, which is not proved here. The function problem that writes the numeral of the
doubly exponential function is not in `Computability.sharpP` either.
-/

namespace Complexity

open Turing

variable {Γ Γ' Δ Δ' : Type}

section Hard

/-- Link with `Complexity.SharpPHard`: a function problem on words is #P-hard exactly when it is
so as a problem whose instances are their own codes and whose values are their own words. -/
theorem isSharpPHard_iff_sharpPHard (f : List Γ → List Γ') :
    IsSharpPHard f ↔ SharpPHard (fun w : List Γ => w) (fun v : List Γ' => v) f :=
  forall_congr' fun g => by rw [mem_classSharpP_iff]

/-- Link with `Complexity.SharpPHard` for coded problems: if a problem with instances coded by
`enc` and values written by `out` is #P-hard, then so is every function on words that sends the
code of each instance to the word of its value. -/
theorem SharpPHard.isSharpPHard_of_forall_eq {α β : Type} {enc : α → List Γ}
    {out : β → List Γ'} {f : α → β} (h : SharpPHard enc out f) (F : List Γ → List Γ')
    (hF : ∀ a, F (enc a) = out (f a)) : IsSharpPHard F := by
  refine (isSharpPHard_iff_sharpPHard F).2 (SharpPHard.of_subproblem enc ?_ fun a b e => by rw [e])
  have e : (fun a => F (enc a)) = fun a => out (f a) := funext hF
  rw [e]
  exact h

/-- Property: the values of a #P-hard problem are written over a finite alphabet. -/
theorem IsSharpPHard.finite_answer {f : List Γ → List Γ'} (h : IsSharpPHard f) : Finite Γ' :=
  (h _ zero_mem_classSharpP).finite_answer

/-- Property: hardness passes along reductions: a function problem to which a #P-hard problem is
polynomial-time Turing reducible is #P-hard. -/
theorem IsSharpPHard.of_reducible {f : List Γ → List Γ'} {f' : List Δ → List Δ'}
    (h : IsSharpPHard f)
    (hred : PolyTimeTuringReducible (fun w : List Γ => w) (fun v : List Γ' => v) f
      (fun w : List Δ => w) (fun v : List Δ' => v) f') : IsSharpPHard f' :=
  fun g hg => (h g hg).trans Function.surjective_id hred

/-- Property: if a #P-hard problem is in FP, then every counting problem of #P, with its values
written in binary, is in FP: the reduction runs the machine of the problem instead of asking. -/
theorem IsSharpPHard.mem_classFP_of_mem_classFP {f : List Γ → List Γ'} (h : IsSharpPHard f)
    (hf : f ∈ classFP (fun w : List Γ => w) (fun v : List Γ' => v)) {g : List Bool → ℕ}
    (hg : g ∈ classSharpP) : g ∈ classFP (fun x : List Bool => x) Computability.encodeNat :=
  (mem_classFP_iff_inFP _ _ _).2 ((h g hg).inFP Function.injective_id
    Computability.encodingNatBool.encode_injective Function.surjective_id
    ((mem_classFP_iff_inFP _ _ _).1 hf))

/-- Property: if every counting problem of #P is in FP, then every function problem with a
finite alphabet of values is #P-hard: the reductions need no oracle. -/
theorem isSharpPHard_of_forall_mem_classFP [Finite Γ'] (f : List Γ → List Γ')
    (h : ∀ g ∈ classSharpP, g ∈ classFP (fun x : List Bool => x) Computability.encodeNat) :
    IsSharpPHard f :=
  fun g hg => polyTimeTuringReducible_of_inFP _ _ f ((mem_classFP_iff_inFP _ _ _).1 (h g hg))

/-- Non-example, as far as one can be proved: a function problem in FP is #P-hard exactly when
every counting problem of #P is in FP. -/
theorem isSharpPHard_iff_of_mem_classFP [Finite Γ'] {f : List Γ → List Γ'}
    (hf : f ∈ classFP (fun w : List Γ => w) (fun v : List Γ' => v)) :
    IsSharpPHard f ↔
      ∀ g ∈ classSharpP, g ∈ classFP (fun x : List Bool => x) Computability.encodeNat :=
  ⟨fun h _ hg => h.mem_classFP_of_mem_classFP hf hg, isSharpPHard_of_forall_mem_classFP f⟩

/-- Example: for every polynomial `p`, the number of all binary words of length `p |x|` is a
counting problem of #P: the verifier accepts every certificate. -/
theorem two_pow_eval_length_mem_classSharpP (p : Polynomial ℕ) :
    (fun x : List Bool => 2 ^ p.eval x.length) ∈ classSharpP := by
  refine ⟨p, fun _ _ => true, inFP_pair_const true, fun x => ?_⟩
  rw [List.card_length_eq_and_of_forall Bool (p.eval x.length) _ fun _ _ => rfl,
    Fintype.card_bool]

/-- The word `1ⁿ 0 x` has `n` leading letters `true`, and `x` behind the first letter `false`. -/
theorem takeWhile_dropWhile_replicate_append_cons (n : ℕ) (x : List Bool) :
    ((List.replicate n true ++ false :: x).takeWhile id).length = n ∧
      ((List.replicate n true ++ false :: x).dropWhile id).tail = x := by
  have h : ∀ b ∈ List.replicate n true, id b = true := fun b hb => List.eq_of_mem_replicate hb
  rw [List.takeWhile_append_of_pos h, List.dropWhile_append_of_pos h]
  simp

/-- Example: a universal problem is #P-hard. If the list `G` contains every counting problem of
#P, then the function problem on binary words that sends `1ⁿ 0 x` to the binary numeral of
`G n x`, and a word `1ⁿ` without the letter `false` to that of `G n []`, is #P-hard: the
reduction of the `n`-th problem writes `1ⁿ 0` in front of its input, asks once and copies the
answer. -/
theorem isSharpPHard_universal (G : ℕ → List Bool → ℕ) (hG : ∀ g ∈ classSharpP, ∃ n, G n = g) :
    IsSharpPHard fun w : List Bool =>
      Computability.encodeNat (G (w.takeWhile id).length (w.dropWhile id).tail) := by
  refine (sharpPHard_of_forall_exists_eq G fun g hg =>
    hG g ((mem_classSharpP_iff g).2 hg)).isSharpPHard_of_forall_eq _ fun a => ?_
  obtain ⟨h₁, h₂⟩ := takeWhile_dropWhile_replicate_append_cons a.1 a.2
  rw [h₁, h₂]

/-- Example: there is a #P-hard function problem on binary words, the universal problem of a
list of all counting problems of #P. -/
theorem exists_isSharpPHard : ∃ f : List Bool → List Bool, IsSharpPHard f := by
  obtain ⟨G, hG⟩ := exists_enumeration_sharpP
  exact ⟨_, isSharpPHard_universal G fun g hg => (hG g).1 ((mem_classSharpP_iff g).1 hg)⟩

end Hard

section Complete

/-- A counting problem is in FP, its values written in binary, exactly when the function problem
of writing the binary numeral of its value is in FP. -/
theorem encodeNat_comp_mem_classFP_iff (g : List Bool → ℕ) :
    (fun x => Computability.encodeNat (g x)) ∈
        classFP (fun x : List Bool => x) (fun v : List Bool => v) ↔
      g ∈ classFP (fun x : List Bool => x) Computability.encodeNat := by
  rw [mem_classFP_iff_exists_outputsWithin, mem_classFP_iff_exists_outputsWithin]
  exact ⟨fun ⟨h₁, _, h⟩ => ⟨h₁, Computability.encodingNatBool.encode_injective, h⟩,
    fun ⟨h₁, _, h⟩ => ⟨h₁, Function.injective_id, h⟩⟩

/-- Property: a #P-complete problem is #P-hard, its values written in binary. -/
theorem IsSharpPComplete.isSharpPHard {g : List Bool → ℕ} (h : IsSharpPComplete g) :
    IsSharpPHard fun x => Computability.encodeNat (g x) :=
  h.1

/-- Property: a #P-complete problem is in #P. -/
theorem IsSharpPComplete.mem_classSharpP {g : List Bool → ℕ} (h : IsSharpPComplete g) :
    g ∈ classSharpP :=
  h.2

/-- Property: every counting problem of #P is polynomial-time Turing reducible to a #P-complete
problem; in particular any two #P-complete problems reduce to each other. -/
theorem IsSharpPComplete.reducible {g g' : List Bool → ℕ} (hg : g ∈ classSharpP)
    (h' : IsSharpPComplete g') :
    PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g
      (fun x : List Bool => x) Computability.encodeNat g' :=
  h'.1 g hg

/-- Property, the usual way to completeness: a counting problem of #P to which a #P-complete
problem is polynomial-time Turing reducible is #P-complete. -/
theorem IsSharpPComplete.of_reducible_of_mem {g g' : List Bool → ℕ} (h : IsSharpPComplete g)
    (hg' : g' ∈ classSharpP)
    (hred : PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g
      (fun x : List Bool => x) Computability.encodeNat g') : IsSharpPComplete g' :=
  ⟨fun f hf => (h.1 f hf).trans Function.surjective_id hred, hg'⟩

/-- Property, the usual way to hardness: a function problem to which a #P-complete problem is
polynomial-time Turing reducible is #P-hard. -/
theorem IsSharpPComplete.isSharpPHard_of_reducible {g : List Bool → ℕ}
    {f' : List Δ → List Δ'} (h : IsSharpPComplete g)
    (hred : PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g
      (fun w : List Δ => w) (fun v : List Δ' => v) f') : IsSharpPHard f' :=
  fun f hf => (h.1 f hf).trans Function.surjective_id hred

/-- Property: if a #P-complete problem is in FP, its values written in binary, then so is every
counting problem of #P. -/
theorem IsSharpPComplete.forall_mem_classFP {g : List Bool → ℕ} (h : IsSharpPComplete g)
    (hg : g ∈ classFP (fun x : List Bool => x) Computability.encodeNat) {g' : List Bool → ℕ}
    (hg' : g' ∈ classSharpP) : g' ∈ classFP (fun x : List Bool => x) Computability.encodeNat :=
  h.1.mem_classFP_of_mem_classFP ((encodeNat_comp_mem_classFP_iff g).2 hg) hg'

/-- Property: if every counting problem of #P is in FP, then the #P-complete problems are the
counting problems of #P. -/
theorem isSharpPComplete_iff_mem_classSharpP_of_forall_mem_classFP
    (h : ∀ g ∈ classSharpP, g ∈ classFP (fun x : List Bool => x) Computability.encodeNat)
    (g : List Bool → ℕ) : IsSharpPComplete g ↔ g ∈ classSharpP :=
  ⟨fun hg => hg.2, fun hg => ⟨isSharpPHard_of_forall_mem_classFP _ h, hg⟩⟩

/-- Non-example, as far as one can be proved: a counting problem of #P that is in FP is
#P-complete exactly when every counting problem of #P is in FP. -/
theorem isSharpPComplete_iff_of_mem_classFP {g : List Bool → ℕ} (hg : g ∈ classSharpP)
    (hg' : g ∈ classFP (fun x : List Bool => x) Computability.encodeNat) :
    IsSharpPComplete g ↔
      ∀ g' ∈ classSharpP, g' ∈ classFP (fun x : List Bool => x) Computability.encodeNat :=
  ⟨fun h _ h' => h.forall_mem_classFP hg' h',
    fun h => (isSharpPComplete_iff_mem_classSharpP_of_forall_mem_classFP h g).2 hg⟩

/-- Non-example, as far as one can be proved: the zero function is #P-complete exactly when
every counting problem of #P is in FP. -/
theorem isSharpPComplete_zero_iff :
    IsSharpPComplete (fun _ => 0) ↔
      ∀ g ∈ classSharpP, g ∈ classFP (fun x : List Bool => x) Computability.encodeNat :=
  isSharpPComplete_iff_of_mem_classFP zero_mem_classSharpP
    (const_mem_classFP _ _ Function.injective_id
      Computability.encodingNatBool.encode_injective 0)

/-- Non-example: the doubly exponential function `x ↦ 2 ^ 2 ^ |x|` is not #P-complete, as it is
not in #P. -/
theorem not_isSharpPComplete_two_pow_two_pow :
    ¬ IsSharpPComplete fun x : List Bool => 2 ^ 2 ^ x.length :=
  fun h => two_pow_two_pow_notMem_classSharpP h.2

/-- Non-example: the universal problem of a list `G` of all counting problems of #P, which sends
the word `1ⁿ 0 x` to `G n x`, is not in #P: no single polynomial bounds the lengths of the
certificates of all problems of the list. -/
theorem universal_notMem_classSharpP (G : ℕ → List Bool → ℕ)
    (hG : ∀ g ∈ classSharpP, ∃ n, G n = g) :
    (fun w : List Bool => G (w.takeWhile id).length (w.dropWhile id).tail) ∉ classSharpP := by
  intro hU
  obtain ⟨q, hq⟩ := exists_le_two_pow_of_mem_classSharpP hU
  obtain ⟨n, hn⟩ := hG _ (two_pow_eval_length_mem_classSharpP
    (q.comp (2 * Polynomial.X + 1) + 1))
  have h := hq (List.replicate n true ++ false :: List.replicate n true)
  obtain ⟨h₁, h₂⟩ := takeWhile_dropWhile_replicate_append_cons n (List.replicate n true)
  rw [h₁, h₂, hn] at h
  have hlen : (List.replicate n true ++ false :: List.replicate n true).length = 2 * n + 1 := by
    rw [List.length_append, List.length_cons, List.length_replicate]
    omega
  rw [hlen] at h
  simp only [List.length_replicate, Polynomial.eval_add, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at h
  exact absurd ((Nat.pow_le_pow_iff_right (by norm_num)).1 h) (by omega)

/-- Non-example: #P-hardness alone is not #P-completeness. The universal problem of a list of
all counting problems of #P is #P-hard and not #P-complete. -/
theorem exists_isSharpPHard_not_isSharpPComplete :
    ∃ g : List Bool → ℕ,
      IsSharpPHard (fun x => Computability.encodeNat (g x)) ∧ ¬ IsSharpPComplete g := by
  obtain ⟨G, hG⟩ := exists_enumeration_sharpP
  have hG' : ∀ g ∈ classSharpP, ∃ n, G n = g := fun g hg =>
    (hG g).1 ((mem_classSharpP_iff g).1 hg)
  exact ⟨_, isSharpPHard_universal G hG', fun h => universal_notMem_classSharpP G hG' h.2⟩

/-- Link with `Computability.sharpP`, the class for counting problems that are given as function
problems writing a numeral: the doubly exponential function is in neither class, so that it is
not #P-complete. -/
theorem not_isSharpPComplete_powerNumeral_two_pow :
    (powerNumeral fun n => 2 ^ n) ∉ Computability.sharpP ∧
      ¬ IsSharpPComplete fun x : List Bool =>
        (powerNumeral fun n => 2 ^ n).countValue fun i : Fin x.length =>
          if x.get i then (1 : Fin 2) else 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, hq⟩ := h.1
    obtain ⟨n, hn⟩ := q.exists_eval_lt_two_pow
    have h1 : 2 ^ n + 1 = q.eval n := hq n
    omega
  · have h1 : (fun x : List Bool => (powerNumeral fun n => 2 ^ n).countValue
        fun i : Fin x.length => if x.get i then (1 : Fin 2) else 0) =
          fun x : List Bool => 2 ^ 2 ^ x.length :=
      funext fun x => countValue_powerNumeral _ _
    rw [h1] at h
    exact not_isSharpPComplete_two_pow_two_pow h

end Complete

end Complexity
