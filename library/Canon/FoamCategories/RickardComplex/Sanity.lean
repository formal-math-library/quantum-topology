/-
Tests for Rickard complexes.
-/
import Canon.FoamCategories.RickardComplex
import Canon.FoamCategories.BlockCups.Sanity
import Canon.FoamCategories.CategorifiedGl
import Canon.KacMoody.CompletedShift
import Canon.Lemmas.FoamCategories.Invariance.NormalSlides
import Canon.Lemmas.FoamCategories.Invariance.SpareInverse
import Canon.Lemmas.FoamCategories.Rickard.OtherForm
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Tests for Rickard complexes

* The terms are the shifted products of two divided powers, with `F_i` on the left of `T_i 1_λ`
  for `⟨h_i, λ⟩ ≥ 0` and `E_i` for `⟨h_i, λ⟩ < 0`, and the other way round for the inverse; one
  complex is zero in negative and the other in positive degrees.
* The differentials are `FoamCat.blocksCup` and `FoamCat.blocksCap`.
* Over a field the choice of the form at `⟨h_i, λ⟩ = 0` is harmless: the forms with `E_i` on the
  left are isomorphic complexes.
* For `gl_3` with a label `n` right of the node the two complexes are inverse up to homotopy once
  the weights with a label above `n` are killed, as they are in foams.
* For `gl_m` both complexes go from a weight to the weight with two coordinates exchanged.
* For `sl₂` at the weight `0` the differentials next to degree zero are not zero, so the terms
  of degree `1` and `-1` are not zero objects and the two complexes differ.
* For `sl₂`, at every weight, none of the differentials between terms of either complex is zero.
-/

namespace FoamCat.RickardComplexSanity

open KacMoody CategoryTheory Bicategory

universe u v w

noncomputable section

section General

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) (lam : X) (n s : ℕ)

/-- The shifted divided powers of a sequence from `lam` to its reflection. -/
abbrev shiftedPower (w : List (ℤˣ × I × ℕ))
    (hw : lam + QuantumGroup.Udot.wtDiv α w = lam - h i lam • α i) (t : ℤ) :
    ReflectHom k α h Q c C hα hQ0 hQ i lam :=
  (U.completedShift k α h Q c C hα hQ0 hQ lam _ t).obj
    (U.dividedPower k α h Q c C hα hQ0 hQ w lam _ hw)

/-- Two products of two divided powers with the same signs, exponents and shift are equal. -/
theorem blocksObj_eq {ε ε' : ℤˣ} {a a' b b' : ℕ} {t t' : ℤ} (hε : ε = ε') (ha : a = a')
    (hb : b = b') (ht : t = t') {hab : (ε : ℤ) * h i lam = (b : ℤ) - a}
    (hw : lam + QuantumGroup.Udot.wtDiv α [(ε', i, a'), (-ε', i, b')] = lam - h i lam • α i) :
    blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(ε', i, a'), (-ε', i, b')] hw t' := by
  subst hε ha hb ht
  exact (U.translate_dividedPower C hα hQ0 hQ _ _ _ hw t).symm

/-- For `⟨h_i, λ⟩ = n ≥ 0` the term of degree `s` of `T_i 1_λ` is `F_i^(n + s) E_i^(s) 1_λ`
shifted by `-d_i s`. -/
theorem rickardComplex_X_of_nonneg (hn : h i lam = n)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, n + s), (1, i, s)] = lam - h i lam • α i) :
    (rickardComplex k α h Q c C hα hQ0 hQ i lam).X s =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(-1, i, n + s), (1, i, s)] hw
        (-((C.d i : ℤ) * s)) :=
  blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := rickardSign_mul _ s)
    (by simp [rickardSign, hn]) (by simp [hn]) rfl rfl hw

/-- For `⟨h_i, λ⟩ = -n < 0` the term of degree `s` of `T_i 1_λ` is `E_i^(n + s) F_i^(s) 1_λ`
shifted by `-d_i s`. -/
theorem rickardComplex_X_of_neg (hn : h i lam = -n) (hn0 : 0 < n)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, n + s), (-1, i, s)] = lam - h i lam • α i) :
    (rickardComplex k α h Q c C hα hQ0 hQ i lam).X s =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(1, i, n + s), (-1, i, s)] hw
        (-((C.d i : ℤ) * s)) :=
  blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := rickardSign_mul _ s)
    (by simp only [rickardSign, hn]; rw [if_neg (by omega)]) (by simp [hn]) rfl rfl hw

/-- For `⟨h_i, λ⟩ = n > 0` the term of degree `-s` of `T_i^{-1} 1_λ` is
`E_i^(s) F_i^(n + s) 1_λ` shifted by `d_i s`. -/
theorem rickardComplexInv_X_of_pos (hn : h i lam = n) (hn0 : 0 < n)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, s), (-1, i, n + s)] = lam - h i lam • α i) :
    (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).X (-(s : ℤ)) =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(1, i, s), (-1, i, n + s)] hw
        ((C.d i : ℤ) * s) := by
  have he : rickardInvSign (h i lam) = 1 := by
    simp only [rickardInvSign, hn]; rw [if_pos (by omega)]
  rcases s with _ | s
  · exact blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := rickardInvSign_mul _ 0) he rfl
      (by simp [hn]) (by simp) hw
  · exact blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := rickardInvSign_mul _ (s + 1)) he rfl
      (by simp [hn]) rfl hw

/-- For `⟨h_i, λ⟩ = -n ≤ 0` the term of degree `-s` of `T_i^{-1} 1_λ` is
`F_i^(s) E_i^(n + s) 1_λ` shifted by `d_i s`. -/
theorem rickardComplexInv_X_of_nonpos (hn : h i lam = -n)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, s), (1, i, n + s)] = lam - h i lam • α i) :
    (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).X (-(s : ℤ)) =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(-1, i, s), (1, i, n + s)] hw
        ((C.d i : ℤ) * s) := by
  have he : rickardInvSign (h i lam) = -1 := by
    simp only [rickardInvSign, hn]; rw [if_neg (by omega)]
  rcases s with _ | s
  · exact blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := rickardInvSign_mul _ 0) he rfl
      (by simp [hn]) (by simp) hw
  · exact blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := rickardInvSign_mul _ (s + 1)) he rfl
      (by simp [hn]) rfl hw

/-- `T_i 1_λ` is zero in negative degrees and `T_i^{-1} 1_λ` in positive ones. -/
theorem isZero_outside (hs : 0 < s) :
    Limits.IsZero ((rickardComplex k α h Q c C hα hQ0 hQ i lam).X (-(s : ℤ))) ∧
      Limits.IsZero ((rickardComplexInv k α h Q c C hα hQ0 hQ i lam).X s) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact ⟨isZero_reflectZero k α h Q c C hα hQ0 hQ i lam,
    isZero_reflectZero k α h Q c C hα hQ0 hQ i lam⟩

/-- The differential of `T_i 1_λ` out of degree `s` is the cup between the blocks. -/
theorem rickardComplex_d (x : PUnit) (y : PUnit) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (((rickardComplex k α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s) (Int.ofNat (s + 1))).f
        x y).1 =
      blocksCup k α h Q c (rickardSign (h i lam)) i lam ((h i lam).natAbs + s) s
        (rickardSign_mul _ s) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [show (rickardComplex k α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s) (Int.ofNat (s + 1)) =
      rickardDiff k α h Q c C hα hQ0 hQ i lam (Int.ofNat s) from CochainComplex.of_d _ _ _]
  rfl

/-- The differential of `T_i^{-1} 1_λ` into degree `0` is the cap between the blocks. -/
theorem rickardComplexInv_d (x : PUnit) (y : PUnit) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (((rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc 0) (Int.ofNat 0)).f
        x y).1 =
      blocksCap k α h Q c (rickardInvSign (h i lam)) i lam 0 (h i lam).natAbs
        (rickardInvSign_mul _ 0) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [show (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc 0) (Int.ofNat 0) =
      rickardInvDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc 0) from
        CochainComplex.of_d _ _ (Int.negSucc 0)]
  rfl

/-- The differential of `T_i^{-1} 1_λ` from degree `-(s + 2)` to degree `-(s + 1)` is the cap
between the blocks. -/
theorem rickardComplexInv_d_succ (x : PUnit) (y : PUnit) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (((rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc (s + 1)) (Int.negSucc s)).f
        x y).1 =
      blocksCap k α h Q c (rickardInvSign (h i lam)) i lam (s + 1) ((h i lam).natAbs + (s + 1))
        (rickardInvSign_mul _ (s + 1)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  rw [show (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc (s + 1))
        (Int.negSucc s) =
      rickardInvDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc (s + 1)) from
        CochainComplex.of_d _ _ (Int.negSucc (s + 1))]
  rfl

/-- A differential of either complex is not zero if the cup or the cap between the blocks is
not. -/
theorem d_ne_zero_of_blocks :
    (blocksCup k α h Q c (rickardSign (h i lam)) i lam ((h i lam).natAbs + s) s
        (rickardSign_mul _ s) ≠ 0 →
      (rickardComplex k α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s) (Int.ofNat (s + 1)) ≠ 0) ∧
    (blocksCap k α h Q c (rickardInvSign (h i lam)) i lam 0 (h i lam).natAbs
        (rickardInvSign_mul _ 0) ≠ 0 →
      (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc 0) (Int.ofNat 0) ≠ 0) ∧
    (blocksCap k α h Q c (rickardInvSign (h i lam)) i lam (s + 1) ((h i lam).natAbs + (s + 1))
        (rickardInvSign_mul _ (s + 1)) ≠ 0 →
      (rickardComplexInv k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc (s + 1)) (Int.negSucc s) ≠
        0) := by
  refine ⟨fun hne h0 => hne ?_, fun hne h0 => hne ?_, fun hne h0 => hne ?_⟩
  · rw [← rickardComplex_d k α h Q c C hα hQ0 hQ i lam s ⟨⟩ ⟨⟩, h0]
    rfl
  · rw [← rickardComplexInv_d k α h Q c C hα hQ0 hQ i lam ⟨⟩ ⟨⟩, h0]
    rfl
  · let _ := U.grading k α h Q c C hα hQ0 hQ
    have hd : rickardInvDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc (s + 1)) = 0 :=
      (CochainComplex.of_d _ _ (Int.negSucc (s + 1))).symm.trans h0
    exact congrArg (fun d => (d.f ⟨⟩ ⟨⟩).1) hd

end General

/-- For `gl_m` the target weight of both complexes has the coordinates `i` and `i + 1`
exchanged. -/
theorem gl_target {m : ℕ} (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    lam - (QuantumGroup.ReductiveDatum.gl m).coroot i lam •
        (QuantumGroup.ReductiveDatum.gl m).root i =
      lam ∘ Equiv.swap ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ := by
  funext a
  simp [QuantumGroup.ReductiveDatum.gl, Pi.single_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- For `gl_2` at the weight `(1, 1)` the term of degree `1` of `T 1_λ` is `F E 1_λ` shifted by
`-1`, from `(1, 1)` to itself. -/
theorem gl_two_one (k : Type) [CommRing k]
    (hw : (![1, 1] : Fin 2 → ℤ) + QuantumGroup.Udot.wtDiv (QuantumGroup.ReductiveDatum.gl 2).root
      [(-1, (0 : Fin (2 - 1)), 1), (1, 0, 1)] = ![1, 1] -
        (QuantumGroup.ReductiveDatum.gl 2).coroot 0 ![1, 1] •
          (QuantumGroup.ReductiveDatum.gl 2).root 0) :
    (rickardComplex k (QuantumGroup.ReductiveDatum.gl 2).root
        (QuantumGroup.ReductiveDatum.gl 2).coroot (glQ k 2) (glBubble k 2) (QuantumGroup.glCartan 2)
        (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
        (glQ_isWeightedHomogeneous k) 0 ![1, 1]).X (1 : ℕ) =
      shiftedPower k (QuantumGroup.ReductiveDatum.gl 2).root
        (QuantumGroup.ReductiveDatum.gl 2).coroot (glQ k 2) (glBubble k 2) (QuantumGroup.glCartan 2)
        (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
        (glQ_isWeightedHomogeneous k) 0 ![1, 1] [(-1, 0, 1), (1, 0, 1)] hw (-1) :=
  rickardComplex_X_of_nonneg k _ _ _ _ _ _ _ _ 0 ![1, 1] 0 1 rfl hw

section Choice

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [Field k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (i : I) (lam : X) (s : ℕ)

/-- At `⟨h_i, λ⟩ = 0` the alternative complexes have the terms `E_i^(s) F_i^(s) 1_λ` of the
source's other choice, with the same shifts. -/
theorem other_choice_X (hn : h i lam = 0)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, s), (-1, i, s)] = lam - h i lam • α i) :
    (rickardComplexOtherForm k α h Q c C hα hQ0 hQ i lam).X s =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(1, i, s), (-1, i, s)] hw
        (-((C.d i : ℤ) * s)) :=
  blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := neg_rickardSign_mul _ s)
    (by simp [rickardSign, hn]) rfl (by simp [hn]) rfl hw

/-- The same for the inverse. -/
theorem other_choice_inv_X (hn : h i lam = 0)
    (hw : lam + QuantumGroup.Udot.wtDiv α [(1, i, s), (-1, i, s)] = lam - h i lam • α i) :
    (rickardComplexInvOtherForm k α h Q c C hα hQ0 hQ i lam).X (-(s : ℤ)) =
      shiftedPower k α h Q c C hα hQ0 hQ i lam [(1, i, s), (-1, i, s)] hw
        ((C.d i : ℤ) * s) := by
  have he : -rickardInvSign (h i lam) = 1 := by simp [rickardInvSign, hn]
  rcases s with _ | s
  · exact blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := neg_rickardInvSign_mul _ 0) he
      (by simp [hn]) rfl (by simp) hw
  · exact blocksObj_eq k α h Q c C hα hQ0 hQ i lam (hab := neg_rickardInvSign_mul _ (s + 1)) he
      (by simp [hn]) rfl rfl hw

/-- Over a field the choice is harmless: either choice gives isomorphic complexes, hence
homotopy equivalent ones. -/
theorem choice_harmless :
    Nonempty (rickardComplexOtherForm k α h Q c C hα hQ0 hQ i lam ≅
        rickardComplex k α h Q c C hα hQ0 hQ i lam) ∧
      Nonempty (rickardComplexInv k α h Q c C hα hQ0 hQ i lam ≅
        rickardComplexInvOtherForm k α h Q c C hα hQ0 hQ i lam) :=
  ⟨nonempty_iso_rickardComplexOtherForm C hα hQ0 hQ i lam,
    nonempty_iso_rickardComplexInvOtherForm C hα hQ0 hQ i lam⟩

end Choice

/-- For `gl_3`, at a weight `(a, b, n)`, `T` followed by `T^{-1}` and `T^{-1}` followed by `T` are
homotopy equivalent to the identity where weights with a label above `n` are killed. -/
theorem inverse_up_to_homotopy (k : Type) [Field k] (n : ℕ) (a b : ℤ) (inverse : Bool) :
    Nonempty (HomotopyEquiv
      (hcompComplex
        (killedRickard (k := k) n (0 : Fin (3 - 1)) ![a, b, (n : ℤ)] _ rfl inverse)
        (killedRickard n (0 : Fin (3 - 1)) _ ![a, b, (n : ℤ)] (glReflect_glReflect _ _)
          (!inverse))).1
      (identityComplex (killedWeight n ![a, b, (n : ℤ)])).1) :=
  nonempty_killedRickard_inverse crossingPairsCommute 0 inverse rfl (glReflect_glReflect _ _) 2
    (by decide) rfl

section Model

open SlTwoModel (root coroot zeroQ)

variable (r : ℚˣ)

/-- The complex `T 1_0` of `sl₂`. -/
abbrev slComplex := rickardComplex ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum
  (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 (0 : ℤ)

/-- The complex `T^{-1} 1_0` of `sl₂`. -/
abbrev slComplexInv := rickardComplexInv ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum
  (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 (0 : ℤ)

/-- For `sl₂` at the weight `0` the differentials next to degree zero are not zero. -/
theorem d_ne_zero :
    (slComplex r).d (Int.ofNat 0) (Int.ofNat 1) ≠ 0 ∧
      (slComplexInv r).d (Int.negSucc 0) (Int.ofNat 0) ≠ 0 := by
  refine ⟨fun h0 => (BlockCupsSanity.blocks_ne_zero r (-1)).1 ?_,
    fun h0 => (BlockCupsSanity.blocks_ne_zero r (-1)).2 ?_⟩
  · refine (rickardComplex_d ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      0 (0 : ℤ) 0 ⟨⟩ ⟨⟩).symm.trans ?_
    rw [h0]
    rfl
  · refine (rickardComplexInv_d ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum
      (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      0 (0 : ℤ) ⟨⟩ ⟨⟩).symm.trans ?_
    rw [h0]
    rfl

/-- For `sl₂` at the weight `0` the term of degree `1` of `T` and that of degree `-1` of its
inverse are not zero objects, so neither complex is the other or is in one degree alone. -/
theorem not_isZero :
    ¬ Limits.IsZero ((slComplex r).X (Int.ofNat 1)) ∧
      ¬ Limits.IsZero ((slComplexInv r).X (Int.negSucc 0)) :=
  ⟨fun hz => (d_ne_zero r).1 (hz.eq_of_tgt _ _), fun hz => (d_ne_zero r).2 (hz.eq_of_src _ _)⟩

/-- In `sl₂`, at every weight, no differential between terms of `T 1_λ`, or of its inverse, is
zero. -/
theorem d_all_ne_zero (lam : ℤ) (s : ℕ) :
    (rickardComplex ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum (fun _ _ => rfl)
        (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 lam).d
          (Int.ofNat s) (Int.ofNat (s + 1)) ≠ 0 ∧
      (rickardComplexInv ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum (fun _ _ => rfl)
        (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 lam).d
          (Int.negSucc 0) (Int.ofNat 0) ≠ 0 ∧
      (rickardComplexInv ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum (fun _ _ => rfl)
        (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 lam).d
          (Int.negSucc (s + 1)) (Int.negSucc s) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := d_ne_zero_of_blocks ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum
    (fun _ _ => rfl) (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij) 0 lam s
  exact ⟨h1 (BlockCupsSanity.blocks_all_ne_zero r _ lam _ s _).1,
    h2 (BlockCupsSanity.blocks_all_ne_zero r _ lam _ _ _).2,
    h3 (BlockCupsSanity.blocks_all_ne_zero r _ lam _ _ _).2⟩

end Model

end

end FoamCat.RickardComplexSanity
