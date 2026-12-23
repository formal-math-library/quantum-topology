import Canon.Lemmas.ChordDiagram.HorizontalCombed
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Horizontal chord diagrams act faithfully by derivations

The chord joining the strands `i` and `j` acts on the noncommutative polynomials in `x_1, …, x_n`
as the derivation with `x_i ↦ [x_i, x_j]` and `x_j ↦ [x_j, x_i]`.  This is the map of the Lie
algebra of infinitesimal pure braids to the tangential derivations.  It extends to the algebra of
horizontal chord diagrams, and the extension is injective, over every commutative ring.

The proof is by induction on the number of strands.  Combing writes a diagram as a sum of products
of a word `v` of chords on the last strand and a diagram on the other strands.  At `g x_(n+1)`, with
`g` a polynomial in the other variables, such a product has the term `g' x_(n+1) v`, with `g'` the
value at `g` of the second factor, and no other word with one letter `x_(n+1)` ends on a word as
long.

## Main results

* `ChordDiagram.HorizontalAlgebra.derivationRep`: the action.
* `ChordDiagram.HorizontalAlgebra.derivationRep_injective`: it is faithful.
-/

open TensorProduct

namespace ChordDiagram.HorizontalAlgebra

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The action of the horizontal chord diagrams on `n` strands on the noncommutative polynomials in
`n` variables: the chord joining the strands `i` and `j` acts as the derivation with
`x_i ↦ [x_i, x_j]`, `x_j ↦ [x_j, x_i]` that kills the other variables. -/
noncomputable def derivationRep (n : ℕ) :
    HorizontalAlgebra k n →ₐ[k] Module.End k (FreeAlgebra k (Fin n)) :=
  liftFamily (strandDerivation k) strandDerivation_comm
    (fun _ _ _ hij hil hjl => LinearMap.ext (strandDerivation_comp_add hij hil hjl))
    (fun _ _ _ _ _ _ hil him hjl hjm =>
      LinearMap.ext (strandDerivation_comp_comm hil.symm hjl.symm him.symm hjm.symm))

/-- The product of the variables in a list. -/
private noncomputable def word {n : ℕ} (s : List (Fin n)) : FreeAlgebra k (Fin n) :=
  (s.map (FreeAlgebra.ι k)).prod

/-- The coefficient of the product of the variables in a list. -/
private noncomputable def coeff {n : ℕ} (s : List (Fin n)) : FreeAlgebra k (Fin n) →ₗ[k] k :=
  (FreeAlgebra.basisFreeMonoid k (Fin n)).coord (FreeMonoid.ofList s)

/-- The polynomials all of whose words contain the last variable at least `m` times. -/
private noncomputable def deepPart (n m : ℕ) : Submodule k (FreeAlgebra k (Fin (n + 1))) :=
  Submodule.span k (word k '' {s | m ≤ s.count (Fin.last n)})

/-- A polynomial in the first `n` variables as one in `n + 1` variables. -/
private noncomputable def emb (n : ℕ) : FreeAlgebra k (Fin n) →ₐ[k] FreeAlgebra k (Fin (n + 1)) :=
  FreeAlgebra.lift k fun i => FreeAlgebra.ι k i.castSucc

variable {k}

/-- The action of the chord joining two strands. -/
theorem derivationRep_chord (i j : Fin n) (h : i ≠ j) :
    derivationRep k n (chord k i j h) = strandDerivation k i j :=
  liftFamily_chord _ _ _ _ i j h

/-- The word of a concatenation. -/
private theorem word_append (s t : List (Fin n)) : word k (s ++ t) = word k s * word k t := by
  rw [word, List.map_append, List.prod_append, word, word]

/-- The words are the basis of the free algebra. -/
private theorem word_eq_basis (s : List (Fin n)) :
    word k s = FreeAlgebra.basisFreeMonoid k (Fin n) (FreeMonoid.ofList s) := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList, word]

/-- The coefficients of a word. -/
private theorem coeff_word (s t : List (Fin n)) :
    coeff k s (word k t) = if t = s then 1 else 0 := by
  classical
  rw [coeff, word_eq_basis, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr FreeMonoid.ofList.injective.eq_iff rfl rfl

/-- A polynomial without coefficients is zero. -/
private theorem eq_zero_of_coeff {f : FreeAlgebra k (Fin n)} (h : ∀ s, coeff k s f = 0) : f = 0 :=
  (FreeAlgebra.basisFreeMonoid k (Fin n)).ext_elem fun s => (h s).trans (by simp)

/-- A word in the first `n` variables as one in `n + 1` variables. -/
private theorem emb_word (s : List (Fin n)) : emb k n (word k s) = word k (s.map Fin.castSucc) := by
  rw [word, map_list_prod, List.map_map, word, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  exact FreeAlgebra.lift_ι_apply _ i

/-- The derivation of a chord kills `1`. -/
private theorem strandDerivation_one (i j : Fin n) : strandDerivation k i j 1 = 0 :=
  FreeAlgebra.IsLeibniz.map_one (strandDerivation_mul i j)

/-- The derivation of a chord kills the constants. -/
theorem strandDerivation_algebraMap (i j : Fin n) (r : k) :
    strandDerivation k i j (algebraMap k _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (LinearMap.map_smul _ r 1).trans (by rw [strandDerivation_one, smul_zero])

/-- The derivation of a chord raises the degree by one. -/
private theorem strandDerivation_mem_gradedPart (i j : Fin n) {m : ℕ} {f : FreeAlgebra k (Fin n)}
    (hf : f ∈ FreeAlgebra.gradedPart k (Fin n) m) :
    strandDerivation k i j f ∈ FreeAlgebra.gradedPart k (Fin n) (m + 1) := by
  have hι : ∀ l : Fin n, FreeAlgebra.ι k l ∈ FreeAlgebra.gradedPart k (Fin n) 1 := fun l => by
    rw [FreeAlgebra.gradedPart, pow_one]
    exact Submodule.subset_span ⟨l, rfl⟩
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hf
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf
  | mem f hf =>
    obtain ⟨w, rfl, rfl⟩ := hf
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [FreeAlgebra.basisFreeMonoid_apply, map_one, strandDerivation_one]
      exact Submodule.zero_mem _
    | of_mul l w ih =>
      rw [← FreeAlgebra.basisFreeMonoid_mul, strandDerivation_mul,
        FreeAlgebra.basisFreeMonoid_apply k (Fin n) (FreeMonoid.of l), FreeMonoid.lift_eval_of,
        strandDerivation_ι, FreeMonoid.length_mul, FreeMonoid.length_of]
      have h1 := SetLike.mul_mem_graded (hι l) ih
      have h2 : strandValue k i j l ∈ FreeAlgebra.gradedPart k (Fin n) (1 + 1) := by
        rw [strandValue]
        have h (a b : Fin n) := SetLike.mul_mem_graded (hι a) (hι b)
        split_ifs
        · exact sub_mem (h i j) (h j i)
        · exact sub_mem (h j i) (h i j)
        · exact Submodule.zero_mem _
      have h3 := SetLike.mul_mem_graded h2 (FreeAlgebra.basisFreeMonoid_mem_gradedPart w)
      rw [show 1 + 1 + w.length = 1 + (w.length + 1) by ring] at h3
      exact add_mem h1 h3

/-- A combination of diagrams with `d` chords raises the degree by `d`. -/
theorem derivationRep_mem_gradedPart {d m : ℕ} {x : HorizontalAlgebra k n}
    (hx : x ∈ gradedPart k n d) {f : FreeAlgebra k (Fin n)}
    (hf : f ∈ FreeAlgebra.gradedPart k (Fin n) m) :
    derivationRep k n x f ∈ FreeAlgebra.gradedPart k (Fin n) (m + d) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => rwa [ofWord_nil, map_one]
    | cons c w ih =>
      obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
      rw [ofWord_cons, map_mul (derivationRep k n), Module.End.mul_apply, ← chord,
        derivationRep_chord]
      exact strandDerivation_mem_gradedPart i j ih

/-! ### Words that contain the last variable -/

/-- The numbers of letters `x_(n+1)` add up in a product. -/
private theorem mul_mem_deepPart {a b : ℕ} {f g : FreeAlgebra k (Fin (n + 1))}
    (hf : f ∈ deepPart k n a) (hg : g ∈ deepPart k n b) : f * g ∈ deepPart k n (a + b) := by
  have h : deepPart k n a * deepPart k n b ≤ deepPart k n (a + b) := by
    rw [deepPart, deepPart, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s ++ t, by simpa using Nat.add_le_add hs ht, word_append s t⟩
  exact h (Submodule.mul_mem_mul hf hg)

/-- Every polynomial has words with at least no letter `x_(n+1)`. -/
private theorem mem_deepPart_zero (f : FreeAlgebra k (Fin (n + 1))) : f ∈ deepPart k n 0 := by
  have h : deepPart k n 0 = ⊤ := by
    refine top_unique ?_
    rw [← (FreeAlgebra.basisFreeMonoid k (Fin (n + 1))).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨FreeMonoid.toList s, Nat.zero_le _, word_eq_basis _⟩
  rw [h]
  trivial

/-- The last variable has one letter `x_(n+1)`. -/
private theorem ι_last_mem_deepPart : FreeAlgebra.ι k (Fin.last n) ∈ deepPart k n 1 :=
  Submodule.subset_span ⟨[Fin.last n], by simp, by simp [word]⟩

/-- The coefficients of words with fewer letters `x_(n+1)` vanish. -/
private theorem coeff_eq_zero_of_mem_deepPart {m : ℕ} {f : FreeAlgebra k (Fin (n + 1))}
    (hf : f ∈ deepPart k n m) {s : List (Fin (n + 1))} (hs : s.count (Fin.last n) < m) :
    coeff k s f = 0 := by
  induction hf using Submodule.span_induction with
  | zero => exact map_zero _
  | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
  | smul c f _ hf => rw [map_smul, hf, smul_zero]
  | mem f hf =>
    obtain ⟨t, ht, rfl⟩ := hf
    rw [coeff_word, if_neg]
    rintro rfl
    exact absurd ht (not_le.2 hs)

/-- The values of a chord on the last strand have a letter `x_(n+1)` in every word. -/
private theorem strandDerivation_mem_deepPart_one (i : Fin n) (f : FreeAlgebra k (Fin (n + 1))) :
    strandDerivation k i.castSucc (Fin.last n) f ∈ deepPart k n 1 := by
  have hz : ∀ a b : FreeAlgebra k (Fin (n + 1)), a ∈ deepPart k n 1 →
      a * b ∈ deepPart k n 1 ∧ b * a ∈ deepPart k n 1 := fun a b ha => by
    have h1 := mul_mem_deepPart ha (mem_deepPart_zero b)
    have h2 := mul_mem_deepPart (mem_deepPart_zero b) ha
    rw [add_zero] at h1
    rw [zero_add] at h2
    exact ⟨h1, h2⟩
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    rw [strandDerivation_algebraMap]
    exact Submodule.zero_mem _
  | grade1 c =>
    rw [strandDerivation_ι, strandValue]
    split_ifs with h1 h2
    · exact sub_mem (hz _ _ ι_last_mem_deepPart).2 (hz _ _ ι_last_mem_deepPart).1
    · exact sub_mem (hz _ _ ι_last_mem_deepPart).1 (hz _ _ ι_last_mem_deepPart).2
    · exact Submodule.zero_mem _
  | mul a b ha hb =>
    rw [strandDerivation_mul]
    exact add_mem (hz _ _ hb).2 (hz _ _ ha).1
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- A chord on the last strand does not remove letters `x_(n+1)`. -/
private theorem strandDerivation_mem_deepPart (i : Fin n) {m : ℕ} {f : FreeAlgebra k (Fin (n + 1))}
    (hf : f ∈ deepPart k n m) : strandDerivation k i.castSucc (Fin.last n) f ∈ deepPart k n m := by
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    induction s generalizing m with
    | nil =>
      rw [show word k ([] : List (Fin (n + 1))) = 1 from rfl, strandDerivation_one]
      exact Submodule.zero_mem _
    | cons c s ih =>
      have e : word k (c :: s) = FreeAlgebra.ι k c * word k s := by simp [word]
      rw [e, strandDerivation_mul]
      by_cases hc : c = Fin.last n
      · subst hc
        have hs' : m - 1 ≤ s.count (Fin.last n) := by
          have := hs
          simp only [Set.mem_ofPred_eq, List.count_cons_self] at this
          omega
        have hm : m ≤ 1 + (m - 1) := by omega
        have hle : ∀ {a b : ℕ}, a ≤ b → deepPart k n b ≤ deepPart k n a := fun h =>
          Submodule.span_mono (Set.image_mono fun t ht => h.trans ht)
        refine hle hm (add_mem (mul_mem_deepPart ι_last_mem_deepPart (ih hs'))
          (mul_mem_deepPart (strandDerivation_mem_deepPart_one i _)
            (Submodule.subset_span ⟨s, hs', rfl⟩)))
      · have hs' : m ≤ s.count (Fin.last n) := by
          have := hs
          simpa [List.count_cons_of_ne hc] using this
        have h1 := mul_mem_deepPart (mem_deepPart_zero (FreeAlgebra.ι k c)) (ih hs')
        have h2 := mul_mem_deepPart (mem_deepPart_zero
          (strandDerivation k i.castSucc (Fin.last n) (FreeAlgebra.ι k c)))
            (Submodule.subset_span ⟨s, hs', rfl⟩ : word k s ∈ deepPart k n m)
        rw [zero_add] at h1 h2
        exact add_mem h1 h2

/-! ### The action of the chords on the last strand -/

/-- The action of a chord on the last strand. -/
private theorem derivationRep_lastChord (i : Fin n) : derivationRep k (n + 1) (lastChord k n i) =
    strandDerivation k i.castSucc (Fin.last n) :=
  derivationRep_chord _ _ _

/-- The diagram of a concatenation of words of chords on the last strand. -/
private theorem lastWord_append (u v : List (Fin n)) :
    lastWord k n (u ++ v) = lastWord k n u * lastWord k n v := by
  rw [lastWord, List.map_append, List.prod_append, lastWord, lastWord]

/-- Chords on the last strand do not remove letters `x_(n+1)`. -/
private theorem derivationRep_lastWord_mem (u : List (Fin n)) {m : ℕ}
    {f : FreeAlgebra k (Fin (n + 1))} (hf : f ∈ deepPart k n m) :
    derivationRep k (n + 1) (lastWord k n u) f ∈ deepPart k n m := by
  induction u with
  | nil => rwa [lastWord_nil, map_one, Module.End.one_apply]
  | cons i u ih =>
    rw [lastWord_cons, map_mul, Module.End.mul_apply, derivationRep_lastChord]
    exact strandDerivation_mem_deepPart i ih

/-- Up to words with two letters `x_(n+1)`, the chord from the strand `i` to the last strand puts
the letter `x_i` behind the letter `x_(n+1)`, or before it with a sign. -/
private theorem strandDerivation_mul_last (i : Fin n) (g q : FreeAlgebra k (Fin n)) :
    ∃ r ∈ deepPart k n 2, strandDerivation k i.castSucc (Fin.last n)
        (emb k n g * FreeAlgebra.ι k (Fin.last n) * emb k n q) =
      emb k n g * FreeAlgebra.ι k (Fin.last n) * emb k n (FreeAlgebra.ι k i * q) -
        emb k n (g * FreeAlgebra.ι k i) * FreeAlgebra.ι k (Fin.last n) * emb k n q + r := by
  refine ⟨emb k n g * FreeAlgebra.ι k (Fin.last n) *
      strandDerivation k i.castSucc (Fin.last n) (emb k n q) +
    strandDerivation k i.castSucc (Fin.last n) (emb k n g) * FreeAlgebra.ι k (Fin.last n) *
      emb k n q, add_mem ?_ ?_, ?_⟩
  · have h := mul_mem_deepPart (mul_mem_deepPart (mem_deepPart_zero (emb k n g))
      ι_last_mem_deepPart) (strandDerivation_mem_deepPart_one i (emb k n q))
    rwa [zero_add, one_add_one_eq_two] at h
  · have h := mul_mem_deepPart (mul_mem_deepPart (strandDerivation_mem_deepPart_one i (emb k n g))
      ι_last_mem_deepPart) (mem_deepPart_zero (emb k n q))
    rwa [add_zero, one_add_one_eq_two] at h
  · have hi : emb k n (FreeAlgebra.ι k i) = FreeAlgebra.ι k i.castSucc :=
      FreeAlgebra.lift_ι_apply _ i
    rw [strandDerivation_mul, strandDerivation_mul, strandDerivation_ι, strandValue_right, map_mul,
      map_mul, hi]
    noncomm_ring

/-- The words of the form `p x_(n+1) v` in the image of `g x_(n+1) q` under the chords of a word `u`
on the last strand, if `v` is not shorter than `u q`. -/
private theorem coeff_derivationRep_lastWord (p v u : List (Fin n)) :
    ∀ (q : List (Fin n)) (g : FreeAlgebra k (Fin n)), u.length + q.length ≤ v.length →
      coeff k (p.map Fin.castSucc ++ Fin.last n :: v.map Fin.castSucc)
          (derivationRep k (n + 1) (lastWord k n u)
            (emb k n g * FreeAlgebra.ι k (Fin.last n) * emb k n (word k q))) =
        if u ++ q = v then coeff k p g else 0 := by
  have hcount : ∀ s : List (Fin n), (s.map Fin.castSucc).count (Fin.last n) = 0 := fun s =>
    List.count_eq_zero.2 fun h => by
      obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact (Fin.castSucc_lt_last i).ne hi
  induction u using List.reverseRecOn with
  | nil =>
    intro q g _
    rw [lastWord_nil, map_one, Module.End.one_apply, List.nil_append]
    have key : coeff k (p.map Fin.castSucc ++ Fin.last n :: v.map Fin.castSucc) ∘ₗ
        LinearMap.mulRight k (FreeAlgebra.ι k (Fin.last n) * emb k n (word k q)) ∘ₗ
          (emb k n).toLinearMap = if q = v then coeff k p else 0 := by
      refine (FreeAlgebra.basisFreeMonoid k (Fin n)).ext fun t => ?_
      obtain ⟨t, rfl⟩ := FreeMonoid.ofList.surjective t
      rw [← word_eq_basis]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply]
      have e : emb k n (word k t) * (FreeAlgebra.ι k (Fin.last n) * emb k n (word k q)) =
          word k (t.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) := by
        rw [emb_word, emb_word, word_append]
        simp [word]
      rw [e, coeff_word]
      have hinj := List.map_injective_iff.2 (Fin.castSucc_injective n)
      have h : t.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc =
          p.map Fin.castSucc ++ Fin.last n :: v.map Fin.castSucc ↔ t = p ∧ q = v := by
        rw [List.append_cons_inj_of_notMem (List.count_eq_zero.1 (hcount t))
          (List.count_eq_zero.1 (hcount q)), and_iff_right rfl, hinj.eq_iff, hinj.eq_iff]
      by_cases hqv : q = v
      · rw [if_pos hqv, coeff_word]
        exact if_congr (h.trans (and_iff_left hqv)) rfl rfl
      · rw [if_neg hqv, LinearMap.zero_apply, if_neg fun e' => hqv (h.1 e').2]
    have h := LinearMap.congr_fun key g
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply] at h
    rw [mul_assoc, h]
    split_ifs
    · rfl
    · rfl
  | append_singleton u i ih =>
    intro q g hq
    obtain ⟨r, hr, e⟩ := strandDerivation_mul_last (k := k) i g (word k q)
    have hi : FreeAlgebra.ι k i * word k q = word k (i :: q) := by simp [word]
    rw [List.length_append, List.length_singleton] at hq
    rw [lastWord_append, map_mul (derivationRep k (n + 1)), Module.End.mul_apply,
      show lastWord k n [i] = lastChord k n i by simp, derivationRep_lastChord, e, hi, map_add,
      map_sub, map_add, map_sub, ih (i :: q) g (by simp only [List.length_cons]; omega),
      ih q (g * FreeAlgebra.ι k i) (by omega),
      coeff_eq_zero_of_mem_deepPart (derivationRep_lastWord_mem u hr), add_zero]
    · rw [if_neg (c := u ++ q = v), sub_zero, List.append_assoc, List.singleton_append]
      rintro rfl
      rw [List.length_append] at hq
      omega
    · rw [List.count_append, List.count_cons_self, hcount, hcount]
      norm_num

/-- The chords between the first `n` strands act on the polynomials in the first `n` variables. -/
private theorem strandDerivation_emb (i j : Fin n) (g : FreeAlgebra k (Fin n)) :
    strandDerivation k i.castSucc j.castSucc (emb k n g) = emb k n (strandDerivation k i j g) := by
  induction g using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, strandDerivation_algebraMap, strandDerivation_algebraMap, map_zero]
  | grade1 c =>
    have hi : ∀ l, emb k n (FreeAlgebra.ι k l) = FreeAlgebra.ι k l.castSucc :=
      FreeAlgebra.lift_ι_apply _
    rw [hi, strandDerivation_ι, strandDerivation_ι, strandValue, strandValue,
      apply_ite (emb k n), apply_ite (emb k n), map_zero, map_sub, map_sub, map_mul, map_mul, hi,
      hi]
    simp only [Fin.castSucc_inj]
  | mul a b ha hb =>
    rw [map_mul, strandDerivation_mul, strandDerivation_mul, ha, hb, map_add, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The chords between the first `n` strands act on the part before the last variable. -/
private theorem derivationRep_inclSucc (a : HorizontalAlgebra k n) (g : FreeAlgebra k (Fin n)) :
    derivationRep k (n + 1) (inclSucc k n a) (emb k n g * FreeAlgebra.ι k (Fin.last n)) =
      emb k n (derivationRep k n a g) * FreeAlgebra.ι k (Fin.last n) := by
  obtain ⟨y, rfl⟩ := mk_surjective a
  induction y using FreeAlgebra.induction generalizing g with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, smul_mul_assoc]
  | grade1 c =>
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    change derivationRep k (n + 1) (inclSucc k n (chord k i j h)) _ =
      emb k n (derivationRep k n (chord k i j h) g) * _
    rw [inclSucc_chord, derivationRep_chord, derivationRep_chord, strandDerivation_mul,
      strandDerivation_ι, strandValue_of_ne (Fin.castSucc_lt_last i).ne'
        (Fin.castSucc_lt_last j).ne', mul_zero, zero_add, strandDerivation_emb]
  | mul a b ha hb =>
    rw [map_mul (mk k n), map_mul (inclSucc k n), map_mul (derivationRep k (n + 1)),
      map_mul (derivationRep k n), Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb,
      map_add, add_mul]

/-- **Horizontal chord diagrams act faithfully by derivations.** A combination of horizontal chord
diagrams on `n` strands is determined by the operator by which it acts on the noncommutative
polynomials in `n` variables.  In particular the Lie algebra of infinitesimal pure braids embeds
into the tangential derivations. -/
theorem derivationRep_injective (n : ℕ) : Function.Injective (derivationRep k n) := by
  classical
  induction n with
  | zero =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := mk_surjective x
    obtain ⟨r, rfl⟩ : ∃ r, algebraMap k _ r = y := by
      clear hx
      induction y using FreeAlgebra.induction with
      | grade0 r => exact ⟨r, rfl⟩
      | grade1 c => exact c.exists_eq_mk.choose.elim0
      | mul a b ha hb =>
        obtain ⟨r, rfl⟩ := ha
        obtain ⟨s, rfl⟩ := hb
        exact ⟨r * s, map_mul _ _ _⟩
      | add a b ha hb =>
        obtain ⟨r, rfl⟩ := ha
        obtain ⟨s, rfl⟩ := hb
        exact ⟨r + s, map_add _ _ _⟩
    have h := LinearMap.congr_fun hx 1
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.zero_apply,
      ← Algebra.algebraMap_eq_smul_one] at h
    rw [(injective_iff_map_eq_zero _).1 FreeAlgebra.algebraMap_leftInverse.injective r h, map_zero,
      map_zero]
  | succ n ih =>
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (combEquiv k n).surjective x
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (FreeAlgebra.basisFreeMonoid k (Fin n)) y
    by_contra hne
    have hc : c.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      exact hne (by simp)
    obtain ⟨v, hv, hmax⟩ := c.support.exists_max_image FreeMonoid.length hc
    refine Finsupp.mem_support_iff.1 hv (ih ?_)
    rw [map_zero]
    refine LinearMap.ext fun g => eq_zero_of_coeff fun p => ?_
    have key : ∀ u ∈ c.support, coeff k (p.map Fin.castSucc ++ Fin.last n ::
        (FreeMonoid.toList v).map Fin.castSucc) (derivationRep k (n + 1)
          (combEquiv k n (FreeAlgebra.basisFreeMonoid k (Fin n) u ⊗ₜ c u))
          (emb k n g * FreeAlgebra.ι k (Fin.last n))) =
        if u = v then coeff k p (derivationRep k n (c u) g) else 0 := by
      intro u hu
      have h1 : strandFree k (Fin.last n) (FreeAlgebra.basisFreeMonoid k (Fin n) u) =
          lastWord k n (FreeMonoid.toList u) := by
        rw [← strandFree_last_prod]
        exact congrArg _ (word_eq_basis (FreeMonoid.toList u)).symm
      have h2 := coeff_derivationRep_lastWord p (FreeMonoid.toList v) (FreeMonoid.toList u) []
        (derivationRep k n (c u) g) (hmax u hu)
      rw [show word k ([] : List (Fin n)) = 1 from rfl, map_one, mul_one, List.append_nil] at h2
      rw [combEquiv_tmul, h1, map_mul (derivationRep k (n + 1)), Module.End.mul_apply,
        derivationRep_inclSucc, h2]
      exact if_congr FreeMonoid.toList.injective.eq_iff rfl rfl
    have h := congrArg (fun T => coeff k (p.map Fin.castSucc ++ Fin.last n ::
      (FreeMonoid.toList v).map Fin.castSucc) (T (emb k n g * FreeAlgebra.ι k (Fin.last n)))) hx
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, LinearMap.zero_apply, map_zero] at h
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' c.support v, if_pos hv] at h
    exact h

end ChordDiagram.HorizontalAlgebra
