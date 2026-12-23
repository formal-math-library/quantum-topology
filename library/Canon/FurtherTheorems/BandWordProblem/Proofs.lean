import Canon.Lemmas.FurtherTheorems.BandWordProblem.Halts
import Canon.FurtherTheorems.BandWordProblem.Statements

/-!
# Proof: the left-canonical form in quadratic time

The programs are those of `Canon.Lemmas.FurtherTheorems.BandWordProblem.Halts`: a prologue that moves
the word out of the way of the variables, the algorithm of Birman, Ko and Lee in the language of
`Canon.Lemmas.RAM.Code`, and the output of the left-canonical form or of the answer.
-/

namespace FurtherTheorems.BandWordProblem

open Braid Braid.BraidGroup

/-- **The left-canonical form, and with it the word problem, in quadratic time** (Birman, Ko and
Lee), proved, with the programs `formProgram` and `equalProgram`.

Route: the algorithm of Birman, Ko and Lee. A canonical factor is kept as the table of its
permutation, which determines it (`toPerm_injOn_simples`) and runs through its cycles downwards
(`isDescending_toPerm`). An inverse letter is written `a⁻¹ = δ⁻¹ * (δ * a⁻¹)`, and the powers of `δ`
are collected on the left, which shifts the strands of the letters (`dualGarside_pow_mul_band`,
`exists_letterFactor`). The greatest canonical factor in front of a product `C * A` of two canonical
factors is `C * t`, for the greatest common prefix `t` of `A` and of the complement of `C`
(`isHead_mul_of_isMeet`); the cycles of `t` are the intersections of the cycles of these two
(`exists_meet`), and they are found in time linear in `n` (`meetTable_spec`). Hence a canonical
factor passes through a list of canonical factors in time linear in `n` and in the length of the
list (`IsPadded.push`, `push_spec`), and the list gives the left-canonical form
(`IsPadded.isLeftCanonicalForm`), which is unique (`Braid.isLeftCanonicalForm_band_unique`). On the
machine, the algorithm is written in a language with variables and arrays (`main`, `main_spec`),
whose translation to instructions keeps results and times (`RAM.Run.exec`). Departures: the word is
read from the right, so that one passage through the list suffices for each letter; the factors `δ`
and `1` stay in the list until the end; the intersections of the cycles are found with an array
indexed by pairs of labels; and two words `V` and `W` are compared through the left-canonical form
of `V⁻¹ * W`, which has the exponent `0` and no factors exactly when they represent the same
braid. -/
theorem leftCanonicalForm_quadratic_time_proved :
    (∃ (P : List (Σ f, RAM.Instruction f)) (C : ℕ), ∀ n : ℕ, 2 ≤ n →
      ∀ W : List ((Fin n × Fin n) × Bool), (∀ x ∈ W, x.1.2 < x.1.1) →
        ∀ m : ℕ → ℤ,
          (∀ a, m a = ((n : ℤ) :: (W.length : ℤ) :: W.flatMap fun x =>
            [(x.1.1 : ℤ) + 1, (x.1.2 : ℤ) + 1, cond x.2 1 (-1)]).getD a 0) →
          ∃ (t : ℕ) (m' : ℕ → ℤ) (u : ℤ) (A : List (List (Fin n × Fin n))),
            RAM.HaltsIn P m t m' ∧ t ≤ C * (W.length ^ 2 * n + 1) ∧
            (∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)), RAM.exec P m k = some s →
              ∀ a : ℕ, (s.2 a).natAbs ≤ (n + W.length) ^ C) ∧
            (∀ w ∈ A, ∀ x ∈ w, x.2 < x.1) ∧
            Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n)
              (bandMk n (FreeGroup.mk W)) u
              (A.map fun w => (w.map fun x => band x.1 x.2).prod) ∧
            ∀ (a : ℕ) (v : ℤ), (u :: (A.length : ℤ) :: A.flatMap fun w =>
              (w.length : ℤ) :: w.flatMap fun x => [(x.1 : ℤ) + 1, (x.2 : ℤ) + 1])[a]? = some v →
                m' a = v) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (V W : BraidGroup n) (u v : ℤ) (l l' : List (BraidGroup n)),
      Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) V u l →
      Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W v l' →
        (V = W ↔ u = v ∧ l = l')) ∧
    ∃ (Q : List (Σ f, RAM.Instruction f)) (C : ℕ), ∀ n : ℕ, 2 ≤ n →
      ∀ V W : List ((Fin n × Fin n) × Bool), (∀ x ∈ V ++ W, x.1.2 < x.1.1) →
        ∀ m : ℕ → ℤ,
          (∀ a, m a = ((n : ℤ) :: (V.length : ℤ) :: (W.length : ℤ) :: (V ++ W).flatMap fun x =>
            [(x.1.1 : ℤ) + 1, (x.1.2 : ℤ) + 1, cond x.2 1 (-1)]).getD a 0) →
          ∃ (t : ℕ) (m' : ℕ → ℤ),
            RAM.HaltsIn Q m t m' ∧ t ≤ C * ((V.length + W.length) ^ 2 * n + 1) ∧
            (∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)), RAM.exec Q m k = some s →
              ∀ a : ℕ, (s.2 a).natAbs ≤ (n + V.length + W.length) ^ C) ∧
            (m' 0 = 1 ∨ m' 0 = 0) ∧
            (m' 0 = 1 ↔ bandMk n (FreeGroup.mk V) = bandMk n (FreeGroup.mk W)) := by
  refine ⟨⟨formProgram, 250, fun n hn W _ m hm => ?_⟩, fun n hn V W u v l l' hV hW => ?_,
    equalProgram, 250, fun n hn V W _ m hm => ?_⟩
  · obtain ⟨t, m', u, L, ⟨hh, hb⟩, ht, hL, hout⟩ := haltsWithin_formProgram hn W hm
    have hmap : (L.map fun A => descents (toPerm n A) n).map
        (fun w => (w.map fun x => band x.1 x.2).prod) = L := by
      rw [List.map_map]
      exact (List.map_congr_left fun A hA => prod_descents (hL.1 A hA).1).trans (List.map_id L)
    refine ⟨t, m', u, L.map fun A => descents (toPerm n A) n, hh, ht, hb, ?_, by rwa [hmap],
      fun a v ha => ?_⟩
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ A - rfl x hx
      exact lt_of_mem_descents hx
    · have e : (u :: ((L.map fun A => descents (toPerm n A) n).length : ℤ) ::
          (L.map fun A => descents (toPerm n A) n).flatMap fun w => (w.length : ℤ) ::
            w.flatMap fun x => [(x.1 : ℤ) + 1, (x.2 : ℤ) + 1]) =
          u :: (L.length : ℤ) :: formEntries L := by
        rw [List.length_map, List.flatMap_map]
        rfl
      rw [e] at ha
      have hlt := (List.getElem?_eq_some_iff.1 ha).1
      rw [List.length_cons, List.length_cons] at hlt
      rw [hout a (by omega), List.getD_eq_getElem?_getD, ha, Option.getD_some]
  · refine ⟨?_, ?_⟩
    · rintro rfl
      exact isLeftCanonicalForm_band_unique hn hV hW
    · rintro ⟨rfl, rfl⟩
      exact hV.2.2.trans hW.2.2.symm
  · obtain ⟨t, m', ⟨hh, hb⟩, ht, h01, h1⟩ := haltsWithin_equalProgram hn V W hm
    exact ⟨t, m', hh, ht, hb, h01, h1⟩

end FurtherTheorems.BandWordProblem
