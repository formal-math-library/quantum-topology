import Canon.KLR.CupCap
import Canon.KLR.LowestWeightProjective
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.KLR.CoevaluationUnit
import Canon.Lemmas.KLR.CupCapExamples
import Canon.Lemmas.KLR.Extremal.SimpleQuotient
import Canon.Lemmas.KLR.StandardKernel
import Canon.Lemmas.KLR.UpperDerivedCategory
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Canon.Lemmas.FurtherTheory.Webster.LetterPair
import Canon.Lemmas.FurtherTheory.Webster.VectorPair
import Canon.Lemmas.RootSystem.LongestWords
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.Tactic.FinCases

/-!
# Tests for the categorified coevaluation and evaluation

For the types `A₁`, `A₂` and `B₂` the sequence `i^λ`, the weight `λ*` and the numbers `2⟨λ, ρ⟩`
and `2ρ^∨(λ)` have the values of the source. For weight `2` the box is the reflection of the
divided power, which it annihilates from the right. For a word of one letter and weight `1`, as for
`𝔰𝔩₂`, the module `L_λ` is one-dimensional in degree `0`, the coevaluation of the ground field is
one nonzero space in homological degree `1` and internal degree `-D d_i`, and no constant functor
is the evaluation. The evaluation is unique up to isomorphism, and it exists for `λ = 0`.

In general the coevaluation of the ground field is the graded dual of `L_λ`, in homological degree
`2ρ^∨(λ)`; its degrees are computed for `𝔰𝔩₂` and `λ = 2` and for the vector representation of
`𝔰𝔩₃`, where `λ*` is the weight of the dual representation.

For every finite type, every reduced word of the longest element and every dominant weight, the
module `L_λ` is simple. It is the only simple quotient of the box, with the kernel of the source,
and the only invariant simple module.

For a word of one letter and any weight, as for `𝔰𝔩₂` and `λ = n`, the module `L_λ` is self-dual and
has the normalisation of the source. Its graded dimension is the quantum factorial `[n]!`. For the
vector representation of `𝔰𝔩_(n + 1)` it is a line.
-/

namespace KLR.CupCapSanity

open CategoryTheory QuantumGroup CupCap

universe u v

section Values

/-- The two reflections of type `A₂`. -/
theorem reflection_a2 (x : Fin 2 → ℤ) :
    (CartanDatum.typeA 2).simpleReflection 0 x = ![-x 0, x 0 + x 1] ∧
      (CartanDatum.typeA 2).simpleReflection 1 x = ![x 0 + x 1, -x 1] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, CartanDatum.typeA,
      CartanDatum.ofSymm, CartanMatrix.A] <;> ring

/-- The two reflections of type `B₂`, the first simple root short. -/
theorem reflection_b2 (x : Fin 2 → ℤ) :
    CartanDatum.typeB2.simpleReflection 0 x = ![-x 0, x 0 + x 1] ∧
      CartanDatum.typeB2.simpleReflection 1 x = ![x 0 + 2 * x 1, -x 1] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, CartanDatum.typeB2,
      CartanMatrix.B] <;> ring

/-- For `𝔰𝔩₂` and `λ = n`: `i^λ = 1^(n)`, `λ* = n` and `2⟨λ, ρ⟩ = 2ρ^∨(λ) = n`. -/
theorem values_sl2 (n : ℕ) :
    extremalSequence (CartanDatum.typeA 1) [0] (fun _ => (n : ℤ)) = [(0, n)] ∧
      dualWeight (CartanDatum.typeA 1) [0] (fun _ => n) = (fun _ => n) ∧
        twoRho (CartanDatum.typeA 1) [0] (fun _ => n) = n ∧
          twoRhoCheck (CartanDatum.typeA 1) [0] (fun _ => n) = n := by
  refine ⟨rfl, funext fun j => ?_, ?_, ?_⟩
  · fin_cases j
    simp [dualWeight, CartanDatum.simpleReflection, CartanDatum.simpleRoot, CartanDatum.typeA,
      CartanDatum.ofSymm, CartanMatrix.A]
    omega
  · simp [twoRho, extremalSequence, CartanDatum.typeA, CartanDatum.ofSymm]
  · simp [twoRhoCheck, extremalSequence]

/-- For `𝔰𝔩₃`, `λ = a ω₁ + b ω₂` and the word `(1, 2, 1)`, as in the source: `i^λ = (1^(a), 2^(a+b), 1^(b))`; and `λ* = b ω₁ + a ω₂`. -/
theorem values_sl3 (a b : ℕ) :
    extremalSequence (CartanDatum.typeA 2) [0, 1, 0] (fun j => ((![a, b] j : ℕ) : ℤ)) =
        [(0, a), (1, a + b), (0, b)] ∧
      dualWeight (CartanDatum.typeA 2) [0, 1, 0] ![a, b] = ![b, a] := by
  refine ⟨?_, funext fun j => ?_⟩
  · simp [extremalSequence, reflection_a2]
    omega
  · fin_cases j <;> simp [dualWeight, reflection_a2]

/-- For `𝔰𝔩₂` and `λ = 3` the box is lowered by `3 = 3 (3 - 1) / 2`. -/
theorem values_sl2_box : boxShift (CartanDatum.typeA 1) [0] (fun _ => 3) = 3 := by decide

/-- For type `B₂` the values `2⟨λ, ρ⟩` and `2ρ^∨(λ)` differ, and `λ* = λ`. -/
theorem values_b2 (a b : ℕ) :
    extremalSequence CartanDatum.typeB2 [0, 1, 0, 1] (fun j => ((![a, b] j : ℕ) : ℤ)) =
        [(0, a), (1, a + b), (0, a + 2 * b), (1, b)] ∧
      twoRho CartanDatum.typeB2 [0, 1, 0, 1] ![a, b] = 4 * a + 6 * b ∧
        twoRhoCheck CartanDatum.typeB2 [0, 1, 0, 1] ![a, b] = 3 * a + 4 * b ∧
          dualWeight CartanDatum.typeB2 [0, 1, 0, 1] ![a, b] = ![a, b] := by
  have hd : CartanDatum.typeB2.d = ![1, 2] := rfl
  refine ⟨?_, ?_, ?_, funext fun j => ?_⟩
  · simp [extremalSequence, reflection_b2]
    omega
  · simp [twoRho, extremalSequence, reflection_b2, hd]
    omega
  · simp [twoRhoCheck, extremalSequence, reflection_b2]
    omega
  · fin_cases j <;> simp [dualWeight, reflection_b2] <;> omega

end Values

section Block

open TensorProductAlgebra (idem)
open StendhalTriple (onePos)
open scoped TensorProduct

variable {I : Type u} [Fintype I] (C : CartanDatum I) (i : I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (mu : I → ℕ)

omit [Fintype I] in
/-- For one letter and weight `1` the box is the idempotent of the black strand between the two red ones. -/
theorem boxIdem_one : boxIdem C Q [i] (fun _ => 1) mu =
    (idem Q ![fun _ => 1, mu] (onePos ![fun _ => 1, mu] i 1) :
      TensorProductAlgebra Q ![fun _ => 1, mu] ({i} : Multiset I)) := by
  classical
  let w : List (I × ℕ) := extremalSequence C [i] fun _ => ((1 : ℕ) : ℤ)
  let κ := redPlaces C [i] (fun _ => 1)
  let ν : Fin 3 → Multiset I := fun j =>
    KLRAlgebra.divContent (StendhalAlgebra.dividedIdem.block w κ j)
  let s : StendhalTriple ![fun _ => 1, mu] (∑ j, ν j) := onePos ![fun _ => 1, mu] i 1
  have hs : s ∈ StendhalAlgebra.ofTensorKLR.splitTriples ![fun _ => 1, mu] ν :=
    StendhalAlgebra.ofTensorKLR.mem_splitTriples.2
      ⟨fun m => by fin_cases m <;> rfl, fun j => by fin_cases j <;> rfl⟩
  have hb : ∀ j, StendhalAlgebra.dividedIdem.block w κ j = [] ∨
      ∃ a, StendhalAlgebra.dividedIdem.block w κ j = [(a, 1)] := fun j => by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl rfl
  have hall : ∀ j, ∀ x ∈ ν j, ∀ y ∈ ν j, x = y := fun j x hx y hy => by
    fin_cases j
    · exact absurd hx (Multiset.notMem_zero x)
    · exact (Multiset.mem_singleton.1 (show x ∈ ({i} : Multiset I) from hx)).trans
        (Multiset.mem_singleton.1 (show y ∈ ({i} : Multiset I) from hy)).symm
    · exact absurd hx (Multiset.notMem_zero x)
  have h1 : StendhalAlgebra.dividedIdem Q ![fun _ => 1, mu] w κ =
      StendhalAlgebra.idem Q ![fun _ => 1, mu] s := by
    refine (StendhalAlgebra.ofTensorKLR_tprod_dividedSeqIdem_of_forall_single Q _
      (StendhalAlgebra.dividedIdem.block w κ) hb).trans ?_
    exact Finset.sum_eq_single_of_mem s hs fun t ht hts =>
      absurd (StendhalAlgebra.ofTensorKLR.eq_of_mem_splitTriples hs ht fun j a =>
        hall j _ ((StendhalAlgebra.ofTensorKLR.isBlock_splitTriples _ ν j).seq_blockPos_mem ht a) _
          ((StendhalAlgebra.ofTensorKLR.isBlock_splitTriples _ ν j).seq_blockPos_mem hs a)) hts
  change TensorProductAlgebra.flip Q ![fun _ => 1, mu] (TensorProductAlgebra.mk Q
    ![fun _ => 1, mu] (StendhalAlgebra.dividedIdem Q ![fun _ => 1, mu] w κ)) = _
  rw [h1]
  exact TensorProductAlgebra.flip_idem Q _ s

omit [Fintype I] in
/-- Example. For one letter and weight `2`, where the divided power is a dot times a crossing,
the box is its reflection, a crossing times a dot: the divided power times the box is zero, the
square of the crossing of equal labels being zero. -/
theorem dividedIdem_mul_boxIdem_two :
    (show Block C Q [i] (fun _ => 2) mu from TensorProductAlgebra.mk Q ![fun _ => 2, mu]
        (StendhalAlgebra.dividedIdem Q ![fun _ => 2, mu]
          (extremalSequence C [i] fun _ => ((2 : ℕ) : ℤ)) (redPlaces C [i] fun _ => 2))) *
      boxIdem C Q [i] (fun _ => 2) mu = 0 := by
  classical
  let lam : Fin 2 → I → ℕ := ![fun _ => 2, mu]
  let w : List (I × ℕ) := extremalSequence C [i] fun _ => ((2 : ℕ) : ℤ)
  let κ := redPlaces C [i] (fun _ => 2)
  let b := StendhalAlgebra.dividedIdem.block w κ
  let ν : Fin 3 → Multiset I := fun j => KLRAlgebra.divContent (b j)
  have hall : ∀ j, ∀ x ∈ ν j, x = i := fun j x hx => by
    fin_cases j
    · exact absurd hx (Multiset.notMem_zero x)
    · have hx' : x ∈ (2 • ({i} : Multiset I) + 0) := hx
      rw [add_zero, Multiset.mem_nsmul] at hx'
      exact Multiset.mem_singleton.1 hx'.2
    · exact absurd hx (Multiset.notMem_zero x)
  obtain ⟨q₀⟩ := KLRAlgebra.Seq.nonempty (ν 1)
  obtain ⟨s, hs, -⟩ := StendhalAlgebra.ofTensorKLR.exists_mem_splitTriples (lam := lam)
    (ν := ν) fun j => (KLRAlgebra.Seq.nonempty (ν j)).some
  have huniq : ∀ t ∈ StendhalAlgebra.ofTensorKLR.splitTriples lam ν, t = s := fun t ht =>
    StendhalAlgebra.ofTensorKLR.eq_of_mem_splitTriples hs ht fun j a =>
      have h := StendhalAlgebra.ofTensorKLR.isBlock_splitTriples lam ν j
      (hall j _ (h.seq_blockPos_mem ht a)).trans (hall j _ (h.seq_blockPos_mem hs a)).symm
  have hbl := StendhalAlgebra.ofTensorKLR.isBlock_splitTriples lam ν 1
  have hν : (2 : ℕ) • ({i} : Multiset I) = ν 1 := (add_zero (2 • ({i} : Multiset I))).symm
  let a' : Fin (Multiset.card (ν 1) - 1) := ⟨0, by rw [← hν]; simp⟩
  have hD : ∃ (a : Fin (Multiset.card (∑ j, ν j) - 1)) (h : s.Adjacent a),
      StendhalAlgebra.dividedIdem Q lam w κ = StendhalAlgebra.dot Q lam (KLRAlgebra.lo a) s *
        StendhalAlgebra.cross Q lam a s h := by
    have hx : (fun j => KLRAlgebra.dividedSeqIdem Q (b j)) =
        Pi.mulSingle (M := fun j => KLRAlgebra Q (ν j)) (1 : Fin 3)
          (KLRAlgebra.dot Q (KLRAlgebra.lo a') q₀ * KLRAlgebra.cross Q a' q₀) := by
      funext j
      fin_cases j
      · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q (ν j)) (i := (1 : Fin 3))
          (i' := (0 : Fin 3)) (by decide) _).symm
      · exact (KLRAlgebra.dividedSeqIdem_singleton Q _).trans
          ((KLRAlgebra.dot_lo_mul_cross_eq_congr_nilIdem_two Q i hν a' q₀).symm.trans
            (Pi.mulSingle_eq_same (M := fun j => KLRAlgebra Q (ν j)) (1 : Fin 3) _).symm)
      · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q (ν j)) (i := (1 : Fin 3))
          (i' := (2 : Fin 3)) (by decide) _).symm
    refine ⟨StendhalAlgebra.blockPair _ hbl.le a', hbl.adjacent s hs a', ?_⟩
    change StendhalAlgebra.ofTensorKLR Q lam ν
      (PiTensorProduct.tprod k fun j => KLRAlgebra.dividedSeqIdem Q (b j)) = _
    rw [hx, StendhalAlgebra.ofTensorKLR_mulSingle, map_mul]
    change StendhalAlgebra.blockHom Q hbl _ * StendhalAlgebra.blockHom Q hbl _ = _
    rw [StendhalAlgebra.blockHom_dot, StendhalAlgebra.blockHom_cross]
    have hs' := (StendhalAlgebra.mem_blockTriples
      (S := StendhalAlgebra.ofTensorKLR.splitTriples lam ν) (hp := hbl.le) (i := q₀) (s := s)).2 ⟨hs, fun a =>
        (hall 1 _ (hbl.seq_blockPos_mem hs a)).trans (hall 1 _ (q₀.mem a)).symm⟩
    rw [Finset.sum_eq_single_of_mem s hs' fun t ht hts =>
        absurd (huniq t (StendhalAlgebra.mem_blockTriples.1 ht).1) hts,
      Finset.sum_eq_single_of_mem ⟨s, hs'⟩ (Finset.mem_attach _ _) fun t _ hts =>
        absurd (Subtype.ext (huniq t (StendhalAlgebra.mem_blockTriples.1 t.2).1)) hts]
    rfl
  obtain ⟨a, h, hD⟩ := hD
  have heq : ∀ c, s.seq c = i := fun c => by
    obtain ⟨j, d, rfl⟩ := StendhalAlgebra.ofTensorKLR.exists_blockPos_eq ν c
    exact hall j _ ((StendhalAlgebra.ofTensorKLR.isBlock_splitTriples _ ν j).seq_blockPos_mem hs d)
  have hswap : s.swap a = s := StendhalTriple.swap_eq_self (by rw [heq, heq])
  change TensorProductAlgebra.mk Q lam (StendhalAlgebra.dividedIdem Q lam w κ) *
    TensorProductAlgebra.flip Q lam (TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.dividedIdem Q lam w κ)) = 0
  rw [TensorProductAlgebra.flip_mk, ← map_mul, hD, StendhalAlgebra.flip_mul,
    StendhalAlgebra.flip_dot, StendhalAlgebra.flip_cross]
  have h0 := StendhalAlgebra.cross_mul_cross_of_eq Q lam h (by rw [heq, heq])
  simp only [hswap] at h0 ⊢
  rw [mul_assoc, ← mul_assoc (StendhalAlgebra.cross Q lam a s h), h0, zero_mul, mul_zero, map_zero]

end Block


section Pair

open TensorProductAlgebra (idem)
open StendhalTriple (onePos)

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (w : List I) (lam mu : I → ℕ)

/-- The image in `pairModule` of an element of the block. -/
noncomputable def toPair (x : Block C Q w lam mu) : pairModule C Q D w lam mu :=
  Submodule.mkQ (Submodule.span (Block C Q w lam mu)
    (killed C Q D w lam mu : Set (Block C Q w lam mu))) x

omit [Fintype I] in
/-- Property. For `D = 1` the complexes are those of `C↑` with integer degrees. -/
theorem scaledComplexes_one {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) :
    scaledComplexes C Q 1 ls ν =
      TensorProductAlgebra.upperComplexes (form C 1) (symmetrizer C 1) Q ls ν := by
  funext K
  simp [scaledComplexes, TensorProductAlgebra.upperComplexes]

omit [Fintype I] in
/-- Property. With degrees in units of `1 / D` the bound is on `i + j / D`: shifting by `[1]`
and lowering the degrees by `D` at once does not change it. -/
theorem scaledComplexes_iff_bound {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)
    (K : CochainComplex (TensorProductAlgebra.FMod (form C D) (symmetrizer C D) Q ls ν) ℤ) :
    scaledComplexes C Q D ls ν K ↔ ∃ M N : ℤ, ∀ i j : ℤ,
      (K.X i).obj.deg (j - D * i) ≠ ⊥ → i < N ∧ M < j := by
  constructor
  · rintro ⟨M, N, h⟩
    refine ⟨M, N, fun i j hij => ?_⟩
    by_contra hc
    refine hij (h i _ ?_)
    by_cases hN : N ≤ i
    · exact Or.inl hN
    · exact Or.inr (by omega)
  · rintro ⟨M, N, h⟩
    refine ⟨M, N, fun i j hij => by_contra fun hne => ?_⟩
    obtain ⟨h1, h2⟩ := h i (j + D * i) (by rwa [add_sub_cancel_right])
    omega

omit [Fintype I] in
/-- Every element of `L_λ` is the image of an element of the block. -/
theorem exists_toPair_eq (z : pairModule C Q D w lam mu) : ∃ x, toPair C Q D w lam mu x = z :=
  Submodule.mkQ_surjective _ z

omit [Fintype I] in
/-- An element of the block is zero in `L_λ` exactly when it is in the span of what is killed. -/
theorem toPair_eq_zero_iff (x : Block C Q w lam mu) :
    toPair C Q D w lam mu x = 0 ↔
      x ∈ Submodule.span (Block C Q w lam mu)
        (killed C Q D w lam mu : Set (Block C Q w lam mu)) :=
  Submodule.Quotient.mk_eq_zero _

omit [Fintype I] in
/-- In `L_λ` the box is the class of `1`. -/
theorem toPair_boxIdem : toPair C Q D w lam mu (boxIdem C Q w lam mu) = toPair C Q D w lam mu 1 :=
  ((Submodule.Quotient.eq _).2 (Submodule.subset_span (R := Block C Q w lam mu)
    (s := (killed C Q D w lam mu : Set (Block C Q w lam mu))) (Or.inl rfl))).symm

omit [Fintype I] in
/-- The generator of `L_λ` has degree `-∑ d_i m (m - 1) / 2`, in units of `1 / D`. -/
theorem toPair_one_mem_deg :
    toPair C Q D w lam mu 1 ∈
      (pairModule C Q D w lam mu).deg (-(D * boxShift C w lam : ℤ)) := by
  refine ⟨(1 : Block C Q w lam mu), ?_, rfl⟩
  rw [sub_self]
  exact TensorProductAlgebra.one_mem_grading Q _ _ _

variable (i : I)

omit [Fintype I] in
/-- With one black strand, only one triple has a black strand on the right of the second red strand. -/
theorem kappa_one_lt_iff {lam : Fin 2 → I → ℕ} (s : StendhalTriple lam ({i} : Multiset I)) :
    (s.kappa 1 : ℕ) < 1 ↔ s = onePos lam i 2 := by
  have h1 : s.pos ≤ 2 := s.pos_le
  have h2 : (s.kappa 1 : ℕ) = if 1 < s.pos then 0 else 1 := by
    conv_lhs => rw [s.eq_onePos]
    exact StendhalTriple.onePos_kappa s.pos 1
  constructor
  · intro h
    rw [h2] at h
    have h3 : s.pos = 2 := by split_ifs at h with h4 <;> omega
    rw [s.eq_onePos, h3]
  · rintro rfl
    rw [StendhalTriple.onePos_kappa]
    exact Nat.one_pos

omit [Fintype I] in
/-- Example. For one letter and weight `2` the generator of `L_λ` is the reflected box, a
crossing times a dot, so the divided power itself, a dot times a crossing, is zero in `L_λ`. -/
theorem toPair_dividedIdem_two :
    toPair C Q D [i] (fun _ => 2) mu
      (TensorProductAlgebra.mk Q ![fun _ => 2, mu] (StendhalAlgebra.dividedIdem Q ![fun _ => 2, mu]
        (extremalSequence C [i] fun _ => ((2 : ℕ) : ℤ)) (redPlaces C [i] fun _ => 2))) = 0 := by
  rw [toPair_eq_zero_iff]
  let d : Block C Q [i] (fun _ => 2) mu := TensorProductAlgebra.mk Q ![fun _ => 2, mu]
    (StendhalAlgebra.dividedIdem Q ![fun _ => 2, mu]
      (extremalSequence C [i] fun _ => ((2 : ℕ) : ℤ)) (redPlaces C [i] fun _ => 2))
  have h : d * (1 - boxIdem C Q [i] (fun _ => 2) mu) = d := by
    rw [mul_sub, mul_one, sub_eq_self]
    exact dividedIdem_mul_boxIdem_two C i Q mu
  change d ∈ _
  rw [← h]
  exact (Submodule.span (Block C Q [i] (fun _ => 2) mu)
    (killed C Q D [i] (fun _ => 2) mu : Set (Block C Q [i] (fun _ => 2) mu))).smul_mem d
      (Submodule.subset_span (Or.inl rfl))

omit [Fintype I] in
/-- `L_λ` is not zero for one letter, weight `1` and a right weight not `0` at it. -/
theorem toPair_one_ne_zero (h : 1 ≤ mu i) : toPair C Q D [i] (fun _ => 1) mu 1 ≠ 0 := by
  rw [Ne, toPair_eq_zero_iff]
  intro h1
  refine TensorProductAlgebra.one_notMem_span Q ![fun _ => 1, mu] i rfl h (Submodule.span_mono ?_ h1)
  rintro z (rfl | ⟨s, hs, n, y, -, rfl⟩)
  · rw [boxIdem_one]
    exact Or.inl rfl
  · rw [boxIdem_one, (kappa_one_lt_iff i s).1 hs]
    exact Or.inr ⟨y, rfl⟩

omit [Fintype I] in
/-- `L_λ` is spanned by its generator for one letter and weight `1`. -/
theorem exists_smul_toPair_one (z : pairModule C Q D [i] (fun _ => 1) mu) :
    ∃ r : k, z = algebraMap k (Block C Q [i] (fun _ => 1) mu) r •
      toPair C Q D [i] (fun _ => 1) mu 1 := by
  obtain ⟨x, rfl⟩ := exists_toPair_eq C Q D [i] (fun _ => 1) mu z
  obtain ⟨r, hr⟩ :=
    TensorProductAlgebra.exists_sub_smul_one_mem_span Q ![fun _ => 1, mu] i rfl (form C D) (symmetrizer C D) x
  refine ⟨r, ?_⟩
  have h : toPair C Q D [i] (fun _ => 1) mu x =
      toPair C Q D [i] (fun _ => 1) mu
        (algebraMap k (Block C Q [i] (fun _ => 1) mu) r * 1) := by
    refine (Submodule.Quotient.eq _).2 ?_
    rw [← Algebra.smul_def]
    refine Submodule.span_mono ?_ hr
    rintro y (rfl | ⟨n, y, hy, rfl⟩)
    · exact Or.inl (by rw [boxIdem_one]; rfl)
    · exact Or.inr ⟨onePos _ i 2, (kappa_one_lt_iff i _).2 rfl, n, y, hy, by rw [boxIdem_one]; rfl⟩
  rw [h]
  exact (Submodule.mkQ (Submodule.span (Block C Q [i] (fun _ => 1) mu)
      (killed C Q D [i] (fun _ => 1) mu : Set (Block C Q [i] (fun _ => 1) mu)))).map_smul _ _

omit [Fintype I] in
/-- For one letter and weight `1` the generator has degree `0`. -/
theorem toPair_one_mem_deg_zero :
    toPair C Q D [i] (fun _ => 1) mu 1 ∈ (pairModule C Q D [i] (fun _ => 1) mu).deg 0 := by
  have h := toPair_one_mem_deg C Q D [i] (fun _ => 1) mu
  have hb : boxShift C [i] (fun _ => 1) = 0 := Nat.mul_zero (C.d i)
  rwa [hb, Nat.cast_zero, mul_zero, neg_zero] at h

omit [Fintype I] in
/-- For one letter and weight `1` the module `L_λ` is concentrated in degree `0`. -/
theorem deg_pairModule_one (j : ℤ) (hj : j ≠ 0) :
    (pairModule C Q D [i] (fun _ => 1) mu).deg j = ⊥ := by
  have h0 := toPair_one_mem_deg_zero C Q D mu i
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  obtain ⟨r, rfl⟩ := exists_smul_toPair_one C Q D mu i z
  have h1 := (pairModule C Q D [i] (fun _ => 1) mu).smul_mem
    (SetLike.algebraMap_mem_graded (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![fun _ => 1, mu] (content C [i] fun _ => 1)) r) h0
  rw [add_zero] at h1
  rw [← GradedModule.component_of_mem (pairModule C Q D [i] (fun _ => 1) mu).isInternal hz]
  exact GradedModule.component_of_mem_ne _ h1 (Ne.symm hj)

end Pair



section Functors

open TensorProductAlgebra (regularZero)
open GradedModuleCatB (fdZero)

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

section General

variable (w : List I) (lam mu : I → ℕ) (M : EmptyMod C Q D)

omit [Fintype I] in
/-- The derived functor is computed termwise. -/
theorem derivedHom_obj (a t : ℤ)
    (K : (scaledComplexes C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0).FullSubcategory) :
    (derivedHom C Q D w lam mu a t).obj ((scaledQuasiIso C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0).Q.obj K) =
      (scaledQuasiIso C Q D ![lam, mu] (content C w lam)).Q.obj
        ((homComplex C Q D w lam mu a t).obj K) :=
  rfl

omit [Fintype I] in
/-- A map has degree `j` in `Hom_k(L_λ, M)(a)` exactly when it raises degrees by `j + a`. -/
theorem mem_homFunctor_deg_iff (a j : ℤ) (f : ((homFunctor C Q D w lam mu a).obj M).obj) :
    f ∈ ((homFunctor C Q D w lam mu a).obj M).obj.deg j ↔
      ∀ n, ∀ x ∈ (pairModule C Q D w lam mu).deg n, f.1 x ∈ M.obj.deg (n + (j + a)) := by
  refine forall₃_congr fun n x hx => ?_
  rw [sub_neg_eq_add]

omit [Fintype I] in
/-- The algebra acts on linear maps through the reflection of diagrams. -/
theorem smul_homFunctor_apply (a : ℤ) (b : Block C Q w lam mu)
    (f : ((homFunctor C Q D w lam mu a).obj M).obj) (x : pairModule C Q D w lam mu) :
    (b • f).1 x = f.1 (TensorProductAlgebra.flip Q ![lam, mu] b • x) :=
  rfl

end General

variable (i : I) (mu : I → ℕ)

/-- The unit of graded vector spaces in homological degree `0`. -/
noncomputable def unitComplex :
    (scaledComplexes C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0).FullSubcategory :=
  ⟨CochainComplex.zeroDiff fun p : ℤ =>
    if p = 0 then regularZero (form C D) (symmetrizer C D) Q Fin.elim0 else fdZero k _, by
    refine ⟨-1, 1, fun p j h => ?_⟩
    show (if p = 0 then regularZero (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ)
      else fdZero k _).obj.deg j = ⊥
    by_cases hp : p = 0
    · rw [if_pos hp]
      exact TensorProductAlgebra.regularZero_deg_of_ne _ _ Q _ (by
        subst hp
        rw [mul_zero] at h
        omega)
    · rw [if_neg hp]
      rfl⟩

omit [Fintype I] in
/-- Example. A ground field in every homological degree `p ≤ 0` at degree `-D p`, that is `-p`
in the source, lies in `C↑`: a complex there may have no bound below. -/
theorem scaledComplexes_diagonal :
    scaledComplexes C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0 (CochainComplex.zeroDiff fun p : ℤ =>
      if p ≤ 0 then
        GradedModuleCatB.fdShift (regularZero (form C D) (symmetrizer C D) Q Fin.elim0) (-(D * p))
      else GradedModuleCatB.fdZero k _) := by
  refine ⟨-1, 1, fun p j hj => ?_⟩
  show (if p ≤ 0 then GradedModuleCatB.fdShift
    (regularZero (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ)) (-(D * p))
    else GradedModuleCatB.fdZero k _).obj.deg j = ⊥
  by_cases hp : p ≤ 0
  · rw [if_pos hp, GradedModuleCatB.fdShift_obj_deg_eq_bot_iff]
    exact TensorProductAlgebra.regularZero_deg_of_ne _ _ Q _ (by omega)
  · rw [if_neg hp]
    rfl

omit [Fintype I] in
/-- Non-example. For `D ≥ 2` a ground field in every homological degree `p ≤ 0` at degree `-p`,
that is `-p / D` in the source, is outside `C↑`. -/
theorem not_scaledComplexes_antidiagonal (hD : 2 ≤ D) :
    ¬ scaledComplexes C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0 (CochainComplex.zeroDiff fun p : ℤ =>
      if p ≤ 0 then
        GradedModuleCatB.fdShift (regularZero (form C D) (symmetrizer C D) Q Fin.elim0) (-p)
      else GradedModuleCatB.fdZero k _) := by
  rintro ⟨M, N, h⟩
  let p := min 0 M
  have hp : p ≤ 0 := min_le_left _ _
  have h1 := h p (-p) (Or.inr (by
    have h2 : p ≤ M := min_le_right _ _
    have h3 : (D : ℤ) * p ≤ 2 * p := mul_le_mul_of_nonpos_right (by exact_mod_cast hD) hp
    omega))
  change (if p ≤ 0 then GradedModuleCatB.fdShift
    (regularZero (form C D) (symmetrizer C D) Q Fin.elim0) (-p) else _).obj.deg (-p) = ⊥ at h1
  rw [if_pos hp, GradedModuleCatB.fdShift_obj_deg_eq_bot_iff, sub_self] at h1
  exact TensorProductAlgebra.regularZero_deg_zero_ne_bot _ _ Q _ h1

omit [Fintype I] in
/-- A functional on `L_λ` takes the value `1` on the generator. -/
theorem exists_functional (h : 1 ≤ mu i) :
    ∃ f : GradedModuleCatB.linearMaps k (Block C Q [i] (fun _ => 1) mu)
        (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0)
        (pairModule C Q D [i] (fun _ => 1) mu)
        (regularZero (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ)).obj,
      f.1 (toPair C Q D [i] (fun _ => 1) mu 1) =
        (1 : TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0) := by
  classical
  let A := Block C Q [i] (fun _ => 1) mu
  let g := toPair C Q D [i] (fun _ => 1) mu 1
  have hinj : ∀ r r' : k, algebraMap k A r • g = algebraMap k A r' • g → r = r' :=
    fun r r' e => by
      by_contra hne
      refine toPair_one_ne_zero C Q D mu i h ?_
      have h2 : algebraMap k A (r - r') • g = 0 := by rw [map_sub, sub_smul, e, sub_self]
      have h3 := congrArg (fun z => algebraMap k A (r - r')⁻¹ • z) h2
      simp only [smul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hne), map_one, one_smul,
        smul_zero] at h3
      exact h3
  choose c hc using exists_smul_toPair_one C Q D mu i
  refine ⟨⟨AddMonoidHom.mk' (fun z => algebraMap k
    (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0) (c z)) fun z z' => ?_, fun r z => ?_⟩, ?_⟩
  · exact (congrArg (algebraMap k (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0))
      (hinj (c (z + z')) (c z + c z') (by rw [← hc, map_add, add_smul, ← hc, ← hc]))).trans
      (map_add _ _ _)
  · show algebraMap k (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0)
      (c (algebraMap k A r • z)) = algebraMap k _ r * algebraMap k _ (c z)
    rw [← map_mul]
    exact congrArg _ (hinj (c (algebraMap k A r • z)) (r * c z) (by
      rw [← hc, map_mul]
      exact (congrArg (algebraMap k A r • ·) (hc z)).trans (smul_smul _ _ _)))
  · show algebraMap k (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0) (c g) = 1
    rw [hinj (c g) 1 (by rw [← hc, map_one, one_smul]), map_one]

omit [Fintype I] in
/-- The maps `L_λ → k`, shifted by `(a)`, are concentrated in degree `-a`. -/
theorem homFunctor_unit_deg (h : 1 ≤ mu i) (a j : ℤ) :
    ((homFunctor C Q D [i] (fun _ => 1) mu a).obj
        (regularZero (form C D) (symmetrizer C D) Q Fin.elim0)).obj.deg j ≠ ⊥ ↔ j = -a := by
  constructor
  · intro hne
    by_contra hj
    refine hne ((AddSubgroup.eq_bot_iff_forall _).2 fun f hf => ?_)
    rw [mem_homFunctor_deg_iff] at hf
    refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    obtain ⟨r, rfl⟩ := exists_smul_toPair_one C Q D mu i x
    have h0 : toPair C Q D [i] (fun _ => 1) mu 1 ∈
        (pairModule C Q D [i] (fun _ => 1) mu).deg 0 := toPair_one_mem_deg_zero C Q D mu i
    have h1 := hf 0 _ h0
    rw [TensorProductAlgebra.regularZero_deg_of_ne _ _ Q _ (by omega), AddSubgroup.mem_bot] at h1
    refine (f.2 r _).trans ?_
    rw [h1, smul_zero]
    rfl
  · intro hj hb
    obtain ⟨f, hf⟩ := exists_functional C Q D i mu h
    have hmem : (f : ((homFunctor C Q D [i] (fun _ => 1) mu a).obj
        (regularZero (form C D) (symmetrizer C D) Q Fin.elim0)).obj) ∈
        ((homFunctor C Q D [i] (fun _ => 1) mu a).obj
          (regularZero (form C D) (symmetrizer C D) Q Fin.elim0)).obj.deg j := by
      refine (mem_homFunctor_deg_iff C Q D [i] (fun _ => 1) mu _ a j _).2 ?_
      intro n x hx
      rw [hj, neg_add_cancel, add_zero]
      by_cases hn : n = 0
      · subst hn
        obtain ⟨r, rfl⟩ := exists_smul_toPair_one C Q D mu i x
        rw [f.2, hf]
        have h2 := (regularZero (form C D) (symmetrizer C D) Q
          (Fin.elim0 : Fin 0 → I → ℕ)).obj.smul_mem
            (SetLike.algebraMap_mem_graded (TensorProductAlgebra.grading (form C D)
              (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ) 0) r)
            (show (1 : TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0) ∈ _ from
              TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D))
        rwa [add_zero] at h2
      · rw [(AddSubgroup.eq_bot_iff_forall _).1 (deg_pairModule_one C Q D mu i n hn) x hx, map_zero]
        exact zero_mem _
    have hz := (AddSubgroup.eq_bot_iff_forall _).1 hb _ hmem
    have hz1 := congrArg (fun e : GradedModuleCatB.linearMaps k (Block C Q [i] (fun _ => 1) mu)
        (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0)
        (pairModule C Q D [i] (fun _ => 1) mu)
        (regularZero (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ)).obj =>
          e.1 (toPair C Q D [i] (fun _ => 1) mu 1)) hz
    have : Nontrivial (TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0) :=
      (TensorProductAlgebra.algebraMap_zero_bijective Q _).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0)
      (hf.symm.trans hz1)

omit [Fintype I] in
/-- The shifts `(a)[t]` put the maps `L_λ → k` in homological degree `-t` and internal degree `-a`. -/
theorem homComplex_unit_deg (h : 1 ≤ mu i) (a t p j : ℤ) :
    (((homComplex C Q D [i] (fun _ => 1) mu a t).obj (unitComplex C Q D)).obj.X p).obj.deg j ≠ ⊥ ↔
      p = -t ∧ j = -a := by
  show ((homFunctor C Q D [i] (fun _ => 1) mu a).obj (if p + t = 0 then
    regularZero (form C D) (symmetrizer C D) Q Fin.elim0 else fdZero k _)).obj.deg j ≠ ⊥ ↔ _
  by_cases hp : p + t = 0
  · rw [if_pos hp, homFunctor_unit_deg C Q D i mu h a j]
    exact ⟨fun hj => ⟨by omega, hj⟩, fun hj => hj.2⟩
  · rw [if_neg hp]
    refine ⟨fun hne => (hne ((AddSubgroup.eq_bot_iff_forall _).2 fun f _ => ?_)).elim,
      fun hj => absurd hj.1 (by omega)⟩
    exact Subtype.ext (AddMonoidHom.ext fun x =>
      show f.1 x = (0 : GradedModuleCatB.zeroObj _) from Subsingleton.elim (α := PUnit) _ _)

omit [Fintype I] in
/-- For one letter and weight `1` the dual weight is `1` at the letter. -/
theorem dualWeight_one_self : dualWeight C [i] (fun _ => 1) i = 1 := by
  simp [dualWeight, CartanDatum.simpleReflection, CartanDatum.simpleRoot, C.cartan_diag i]

omit [Fintype I] in
/-- Value. For one letter and weight `1`, as for `𝔰𝔩₂`, the coevaluation of the ground field is not zero exactly in homological degree `1` and internal degree `-D d_i`. -/
theorem coevaluationFunctor_unit :
    ∃ K' : (scaledComplexes C Q D
        ![fun _ => 1, dualWeight C [i] (fun _ => 1)] (content C [i] fun _ => 1)).FullSubcategory,
      (coevaluationFunctor C Q D [i] (fun _ => 1)).obj ((scaledQuasiIso C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0).Q.obj (unitComplex C Q D)) =
          (scaledQuasiIso C Q D _ _).Q.obj K' ∧
        ∀ p j : ℤ, (K'.obj.X p).obj.deg j ≠ ⊥ ↔ p = 1 ∧ j = -((D : ℤ) * C.d i) := by
  refine ⟨(homComplex C Q D [i] (fun _ => 1) _ _ _).obj (unitComplex C Q D), rfl, fun p j => ?_⟩
  refine (homComplex_unit_deg C Q D i _ (dualWeight_one_self C i).ge _ _ p j).trans ?_
  have h1 : twoRho C [i] (fun _ => 1) = C.d i := by simp [twoRho, extremalSequence]
  have h2 : twoRhoCheck C [i] (fun _ => 1) = 1 := by simp [twoRhoCheck, extremalSequence]
  rw [h1, h2]
  simp

omit [Fintype I] in
/-- The complex of maps into the ground field has zero differentials. -/
theorem homComplex_unit_d (a t p q : ℤ) :
    ((homComplex C Q D [i] (fun _ => 1) mu a t).obj (unitComplex C Q D)).obj.d p q = 0 := by
  show (homFunctor C Q D [i] (fun _ => 1) mu a).map
    (t.negOnePow • (0 : (unitComplex C Q D).obj.X (p + t) ⟶
      (unitComplex C Q D).obj.X (q + t))) = 0
  rw [smul_zero, Functor.map_zero]

omit [Fintype I] in
/-- No constant functor is left adjoint to the derived maps out of `L_λ`. -/
theorem isEmpty_adjunction_const (h : 1 ≤ mu i)
    (P : ScaledDerivedCategory C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0) :
    IsEmpty ((Functor.const _).obj P ⊣ derivedHom C Q D [i] (fun _ => 1) mu 0 0) := by
  refine ⟨fun adj => ?_⟩
  let K' := (homComplex C Q D [i] (fun _ => 1) mu 0 0).obj (unitComplex C Q D)
  have hne : Nontrivial (K'.obj.X 0).obj :=
    GradedModuleCatB.nontrivial_of_deg_ne_bot _ ((homComplex_unit_deg C Q D i mu h 0 0 0 0).2 ⟨rfl, rfl⟩)
  exact TensorProductAlgebra.Q_map_zero_ne_id (form C D) (symmetrizer C D) Q ![fun _ => 1, mu]
    (content C [i] fun _ => 1) _ (scaledQuasiIso C Q D _ _) (fun _ _ _ hf => hf) K'
    (homComplex_unit_d C Q D i mu 0 0) 0
    (Adjunction.eq_id_of_const adj
      (derivedHom_obj C Q D [i] (fun _ => 1) mu 0 0 (unitComplex C Q D)) _)

omit [Fintype I] in
/-- A constant functor is not the evaluation, for one letter with `λ* = 1`. -/
theorem not_isEvaluationFunctor_const (lam : I → ℕ)
    (hd : dualWeight C [i] lam = fun _ => 1) (hl : 1 ≤ lam i)
    (P : ScaledDerivedCategory C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0) :
    ¬ IsEvaluationFunctor C Q D [i] lam ((Functor.const _).obj P) := by
  suffices H : ∀ (m : I → ℕ), m = (fun _ => 1) →
      ∀ (P : ScaledDerivedCategory C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0),
      ¬ Nonempty ((Functor.const _).obj P ⊣ derivedHom C Q D [i] m lam 0 0) from H _ hd P
  intro m hm
  subst hm
  intro P ⟨adj⟩
  exact (isEmpty_adjunction_const C Q D i lam hl P).false adj

end Functors

section Evaluation

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (w : List I) (lam : I → ℕ)

omit [Fintype I] in
/-- Property. Two evaluations are isomorphic. -/
theorem isEvaluationFunctor_unique
    {E E' : ScaledDerivedCategory C Q D
        ![dualWeight C w lam, lam] (content C w (dualWeight C w lam)) ⥤
      ScaledDerivedCategory C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0}
    (h : IsEvaluationFunctor C Q D w lam E) (h' : IsEvaluationFunctor C Q D w lam E') :
    Nonempty (E ≅ E') :=
  ⟨h.some.leftAdjointUniq h'.some⟩

omit [Fintype I] in
/-- Property. A functor isomorphic to the evaluation is the evaluation. -/
theorem isEvaluationFunctor_of_iso
    {E E' : ScaledDerivedCategory C Q D
        ![dualWeight C w lam, lam] (content C w (dualWeight C w lam)) ⥤
      ScaledDerivedCategory C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0}
    (h : IsEvaluationFunctor C Q D w lam E) (e : E ≅ E') :
    IsEvaluationFunctor C Q D w lam E' :=
  ⟨h.some.ofNatIsoLeft e⟩

omit [Fintype I] in
/-- Property. Maps out of the evaluation of `N` into a complex `K` are the maps from `N` to `Hom_k(L_λ*, K)`, without shifts. -/
theorem isEvaluationFunctor_homEquiv
    {E : ScaledDerivedCategory C Q D
        ![dualWeight C w lam, lam] (content C w (dualWeight C w lam)) ⥤
      ScaledDerivedCategory C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0}
    (h : IsEvaluationFunctor C Q D w lam E)
    (N : ScaledDerivedCategory C Q D
      ![dualWeight C w lam, lam] (content C w (dualWeight C w lam)))
    (K : (scaledComplexes C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0).FullSubcategory) :
    Nonempty ((E.obj N ⟶ (scaledQuasiIso C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0).Q.obj K) ≃
      (N ⟶ (scaledQuasiIso C Q D _ _).Q.obj
        ((homComplex C Q D w (dualWeight C w lam) lam 0 0).obj K))) :=
  ⟨h.some.homEquiv _ _⟩

end Evaluation

section SLTwo

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

/-- For `𝔰𝔩₂` and `λ = 1` no constant functor, in particular not zero, is the evaluation. -/
theorem not_isEvaluationFunctor_sl2
    (P : ScaledDerivedCategory (CartanDatum.typeA 1) Q D (Fin.elim0 : Fin 0 → Fin 1 → ℕ) 0) :
    ¬ IsEvaluationFunctor (CartanDatum.typeA 1) Q D [0] (fun _ => 1)
      ((Functor.const _).obj P) :=
  not_isEvaluationFunctor_const (CartanDatum.typeA 1) Q D 0 _ (values_sl2 1).2.1 le_rfl P

end SLTwo



section DerivedEquivalence

open GradedModuleCatB


variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (w : List I) (lam mu : I → ℕ)

omit [Fintype I] in
/-- When `L_λ` is a line in degree `0` and the block is the ground field, the derived maps out of `L_λ` form an equivalence. -/
theorem isEquivalence_derivedHom {g : pairModule C Q D w lam mu}
    (hA : Function.Surjective (algebraMap k (Block C Q w lam mu))) (hne : g ≠ 0)
    (hspan : ∀ x : pairModule C Q D w lam mu, ∃ r : k,
      x = algebraMap k (Block C Q w lam mu) r • g)
    (hg : g ∈ (pairModule C Q D w lam mu).deg 0) :
    (derivedHom C Q D w lam mu 0 0).IsEquivalence := by
  let T₀ := TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0
  have hA₀ : Function.Surjective (algebraMap k T₀) :=
    (TensorProductAlgebra.algebraMap_zero_bijective Q _).2
  have : Nontrivial T₀ := (TensorProductAlgebra.algebraMap_zero_bijective Q _).1.nontrivial
  let R := TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q
    (Fin.elim0 : Fin 0 → I → ℕ)
  have : Module.Finite k (RestrictScalars k T₀ R.obj) := R.property
  have : (linearMapsFunctor (𝒜' := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      (Fin.elim0 : Fin 0 → I → ℕ) 0) (TensorProductAlgebra.flipHom Q ![lam, mu])
      (unop_flipHom_mem_grading C Q D w lam mu) (pairModule C Q D w lam mu)).IsEquivalence :=
    isEquivalence_linearMapsFunctor _ _ hA hA₀ hne hspan hg
      (TensorProductAlgebra.flipHom Q (Fin.elim0 : Fin 0 → I → ℕ))
      (fun n a ha => TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D)
        (fun i j => by simp only [form, CartanDatum.pairing, C.symm i j]) ha)
      (L' := R.obj) (g' := (1 : T₀)) (one_ne_zero (α := T₀))
      (fun x => by
        obtain ⟨r, hr⟩ := hA₀ x
        exact ⟨r, hr.symm.trans (mul_one _).symm⟩)
      (TensorProductAlgebra.one_mem_grading Q _ (form C D) (symmetrizer C D))
  have : (homFunctor C Q D w lam mu 0).IsEquivalence := by
    unfold homFunctor
    have := isEquivalence_finiteShift (𝒜 := TensorProductAlgebra.grading (form C D) (symmetrizer C D)
      Q ![lam, mu] (content C w lam)) hA (neg_zero (G := ℤ))
    infer_instance
  let E := (homFunctor C Q D w lam mu 0).asEquivalence.mapHomologicalComplex (ComplexShape.up ℤ)
  have hdeg : ∀ (M : EmptyMod C Q D) (j : ℤ), M.obj.deg j = ⊥ ↔
      ((homFunctor C Q D w lam mu 0).obj M).obj.deg j = ⊥ := fun M j => by
    rw [AddSubgroup.eq_bot_iff_forall, AddSubgroup.eq_bot_iff_forall]
    constructor
    · intro h f hf
      refine (bijective_eval hne hspan M.obj).1 ?_
      have h1 := (eval_mem_deg_iff hspan hg M _ f).1 hf
      rw [neg_zero, sub_zero] at h1
      exact h _ h1
    · intro h m hm
      obtain ⟨f, rfl⟩ := (bijective_eval (A' := T₀) hne hspan M.obj).2 m
      exact congrArg (fun F : linearMaps k (Block C Q w lam mu) T₀ _ _ => F.1 g)
        (h f ((eval_mem_deg_iff hspan hg M _ f).2 (by simpa using hm)))
  have : ((homComplex C Q D w lam mu 0 0).comp
      (scaledComplexes C Q D ![lam, mu] (content C w lam)).ι).Full :=
    inferInstanceAs ((scaledComplexes C Q D _ _).ι ⋙
      shiftFunctor (CochainComplex (EmptyMod C Q D) ℤ) (0 : ℤ) ⋙ E.functor).Full
  have : ((homComplex C Q D w lam mu 0 0).comp
      (scaledComplexes C Q D ![lam, mu] (content C w lam)).ι).Faithful :=
    inferInstanceAs ((scaledComplexes C Q D _ _).ι ⋙
      shiftFunctor (CochainComplex (EmptyMod C Q D) ℤ) (0 : ℤ) ⋙ E.functor).Faithful
  have : (homComplex C Q D w lam mu 0 0).IsEquivalence :=
    { full := Functor.Full.of_comp_faithful _
        (scaledComplexes C Q D ![lam, mu] (content C w lam)).ι
      faithful := Functor.Faithful.of_comp _
        (scaledComplexes C Q D ![lam, mu] (content C w lam)).ι
      essSurj := ⟨fun K => by
        let K₀ := E.inverse.obj K.obj
        let e₀ : E.functor.obj K₀ ≅ K.obj := E.counitIso.app K.obj
        have hK₀ : scaledComplexes C Q D
            (Fin.elim0 : Fin 0 → I → ℕ) 0 K₀ := by
          obtain ⟨M, N, h⟩ := K.property
          refine ⟨M, N, fun i j hij => (hdeg _ j).2 ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_)⟩
          let f := (HomologicalComplex.eval _ _ i).mapIso e₀
          have h1 : f.hom.hom.1 x = 0 :=
            (AddSubgroup.eq_bot_iff_forall _).1 (h i j hij) _ (f.hom.hom.2 j x hx)
          have h2 := congrArg (fun q => q.hom.1 x) f.hom_inv_id
          exact h2.symm.trans ((congrArg f.inv.hom.1 h1).trans (map_zero _))
        exact ⟨⟨K₀, hK₀⟩, ⟨ObjectProperty.isoMk _
          (E.functor.mapIso ((shiftFunctorZero (CochainComplex (EmptyMod C Q D) ℤ) ℤ).app K₀) ≪≫
            e₀)⟩⟩⟩ }
  have : ((homComplex C Q D w lam mu 0 0) ⋙ (scaledQuasiIso C Q D
      ![lam, mu] (content C w lam)).Q).IsLocalization
      (scaledQuasiIso C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0) := by
    let H := homComplex C Q D w lam mu 0 0
    let W := scaledQuasiIso C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0
    let W' := scaledQuasiIso C Q D ![lam, mu] (content C w lam)
    refine Functor.IsLocalization.of_equivalence_source W'.Q W' (H ⋙ W'.Q) W
      H.asEquivalence.symm (fun X Y f hf => ?_) (fun X Y f hf => Localization.inverts W'.Q W' _
        (homComplex_map_mem_scaledQuasiIso C Q D w lam mu 0 0 f hf))
      (Functor.isoWhiskerRight H.asEquivalence.counitIso W'.Q ≪≫ W'.Q.leftUnitor)
    refine MorphismProperty.le_isoClosure _ _ ?_
    let p := H.asEquivalence.inverse.map f
    have hp : W' (H.map p) :=
      ((HomologicalComplex.quasiIso _ _).inverseImage
        ((scaledComplexes C Q D ![lam, mu] (content C w lam)).ι ⋙
          (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ![lam, mu]
            (content C w lam)).mapHomologicalComplex (ComplexShape.up ℤ))).arrow_mk_iso_iff
        (Arrow.isoOfNatIso H.asEquivalence.counitIso (Arrow.mk f)) |>.2 hf
    let φ := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q
      (Fin.elim0 : Fin 0 → I → ℕ) 0
    let Φ := linearMapsModuleFunctor (A'' := T₀)
      (TensorProductAlgebra.flipHom Q ![lam, mu] (ν := content C w lam))
      (ModuleCat.of (Block C Q w lam mu) (pairModule C Q D w lam mu))
    have : Φ.Faithful := linearMapsModuleFunctor_faithful _ _ hne hspan
    have h1 : QuasiIso ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CategoryTheory.shiftFunctor _ (0 : ℤ)).map p.hom)) :=
      (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ Φ).1 hp
    exact ((HomologicalComplex.quasiIso _ _).arrow_mk_iso_iff (Arrow.isoOfNatIso
      (Functor.isoWhiskerRight (shiftFunctorZero (CochainComplex (EmptyMod C Q D) ℤ) ℤ)
        (φ.mapHomologicalComplex (ComplexShape.up ℤ))) (Arrow.mk p.hom))).1 h1
  exact this.isEquivalence

end DerivedEquivalence

section Trivial

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (i : I) (mu : I → ℕ)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- For weight `0` there is no black strand and the box is the unit. -/
theorem boxIdem_zero : boxIdem C Q [i] 0 mu = 1 := by
  let w : List (I × ℕ) := extremalSequence C [i] fun j => (((0 : I → ℕ) j : ℕ) : ℤ)
  let κ := redPlaces C [i] (0 : I → ℕ)
  have hb : ∀ j, StendhalAlgebra.dividedIdem.block w κ j = [] ∨
      StendhalAlgebra.dividedIdem.block w κ j = [(i, 0)] := fun j =>
    List.sublist_singleton.1 ((List.drop_sublist _ _).trans (List.take_sublist _ _))
  have h1 : ∀ j, KLRAlgebra.dividedSeqIdem Q (StendhalAlgebra.dividedIdem.block w κ j) = 1 :=
    fun j => by
      rcases hb j with h | h <;> rw [h]
      · rfl
      · exact KLRAlgebra.dividedSeqIdem_single_zero Q i
  have h2 : ∀ j, KLRAlgebra.divContent (StendhalAlgebra.dividedIdem.block w κ j) = 0 := fun j => by
    rcases hb j with h | h <;> rw [h]
    · rfl
    · exact (add_zero _).trans (zero_nsmul _)
  have h3 : StendhalAlgebra.dividedIdem Q ![0, mu] w κ = 1 := by
    change StendhalAlgebra.ofTensorKLR Q _ _ (PiTensorProduct.tprod k fun j =>
      KLRAlgebra.dividedSeqIdem Q (StendhalAlgebra.dividedIdem.block w κ j)) = 1
    rw [funext h1]
    exact StendhalAlgebra.ofTensorKLR_one_of_forall_eq_zero Q _ _ h2
  change TensorProductAlgebra.flip Q ![0, mu] (TensorProductAlgebra.mk Q ![0, mu]
    (StendhalAlgebra.dividedIdem Q ![0, mu] w κ)) = 1
  rw [h3, map_one, TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one]

omit [Fintype I] in
/-- For weight `0` the module `L_0` is not zero. -/
theorem toPair_one_ne_zero_zero : toPair C Q D [i] 0 mu 1 ≠ 0 := by
  have : Nontrivial (Block C Q [i] (0 : I → ℕ) mu) :=
    (TensorProductAlgebra.algebraMap_zero_bijective Q ![0, mu]).1.nontrivial
  rw [Ne, toPair_eq_zero_iff]
  intro h
  have h1 : Submodule.span (Block C Q [i] 0 mu)
      (killed C Q D [i] 0 mu : Set (Block C Q [i] 0 mu)) ≤ ⊥ := by
    refine le_of_eq (Submodule.span_eq_bot.2 fun (z : Block C Q [i] 0 mu) hz => ?_)
    rcases hz with hz | ⟨s, hs, -⟩
    · exact (Set.mem_singleton_iff.1 hz).trans (by rw [boxIdem_zero, sub_self]; rfl)
    · exact absurd hs (Nat.not_lt_zero _)
  exact one_ne_zero (α := Block C Q [i] 0 mu) ((Submodule.mem_bot _).1 (h1 h))

omit [Fintype I] in
/-- For weight `0` the derived maps out of `L_0` form an equivalence. -/
theorem isEquivalence_derivedHom_zero :
    (derivedHom C Q D [i] 0 mu 0 0).IsEquivalence := by
  have hA : Function.Surjective (algebraMap k (Block C Q [i] (0 : I → ℕ) mu)) :=
    (TensorProductAlgebra.algebraMap_zero_bijective Q ![0, mu]).2
  refine isEquivalence_derivedHom C Q D [i] 0 mu hA (toPair_one_ne_zero_zero C Q D i mu)
    (fun z => ?_) ?_
  · obtain ⟨x, rfl⟩ := exists_toPair_eq C Q D [i] 0 mu z
    obtain ⟨r, rfl⟩ := hA x
    refine ⟨r, ?_⟩
    conv_lhs => rw [← mul_one (algebraMap k (Block C Q [i] (0 : I → ℕ) mu) r)]
    exact (Submodule.mkQ (Submodule.span (Block C Q [i] 0 mu)
      (killed C Q D [i] 0 mu : Set (Block C Q [i] 0 mu)))).map_smul _ _
  · have h := toPair_one_mem_deg C Q D [i] 0 mu
    have hb : boxShift C [i] (0 : I → ℕ) = 0 := Nat.mul_zero (C.d i)
    rwa [hb, Nat.cast_zero, mul_zero, neg_zero] at h

omit [Fintype I] in
/-- The dual of the weight `0` is `0`. -/
theorem dualWeight_zero : dualWeight C [i] (0 : I → ℕ) = 0 := by
  funext j
  simp [dualWeight, CartanDatum.simpleReflection]

omit [Fintype I] in
/-- Example. For the trivial representation, `λ = 0`, the evaluation exists: it is an inverse of the derived maps out of `L_0 = k`. -/
theorem exists_isEvaluationFunctor_zero : ∃ E, IsEvaluationFunctor C Q D [i] 0 E := by
  suffices H : ∀ (m : I → ℕ), m = 0 →
      ∃ E, Nonempty (E ⊣ derivedHom C Q D [i] m 0 0 0) from H _ (dualWeight_zero C i)
  rintro m rfl
  have := isEquivalence_derivedHom_zero C Q D i 0
  exact ⟨_, ⟨(derivedHom C Q D [i] 0 0 0 0).asEquivalence.symm.toAdjunction⟩⟩

end Trivial

section RootDatum

open KLR.lowestWeightProjective

variable {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base) (C : CartanDatum b.support)

/-- Link. For a root datum whose Cartan matrix is that of the Cartan datum, the sequence is that
of `RootPairing.Base.extremalSequence`, with natural numbers for the powers. -/
theorem extremalSequence_eq (hC : ∀ i j : b.support, C.cartan i j = P.pairing j i) :
    ∀ (w : List b.support) (μ : X),
      extremalSequence C w (fun j => P.toLinearMap μ (P.coroot j)) =
        (b.extremalSequence w μ).map fun x => (x.1, x.2.toNat)
  | [], _ => rfl
  | a :: w, μ => by
    have h : C.simpleReflection a (fun j => P.toLinearMap μ (P.coroot j)) =
        fun j : b.support => P.toLinearMap (P.reflection a μ) (P.coroot j) := by
      funext j
      simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, hC,
        RootPairing.reflection_apply, RootPairing.coroot']
    simp only [extremalSequence, RootPairing.Base.extremalSequence, List.map_cons]
    rw [h, extremalSequence_eq hC w]

/-- The reflections of the Cartan datum follow those of the root datum. -/
theorem foldl_simpleReflection_eq (hC : ∀ i j : b.support, C.cartan i j = P.pairing j i) :
    ∀ (w : List b.support) (μ : X),
      w.foldl (fun μ a => C.simpleReflection a μ) (fun j => P.toLinearMap μ (P.coroot j)) =
        fun j : b.support =>
          P.toLinearMap (w.foldl (fun μ (a : b.support) => P.reflection a μ) μ) (P.coroot j)
  | [], _ => rfl
  | a :: w, μ => by
    rw [List.foldl_cons, List.foldl_cons, ← foldl_simpleReflection_eq hC w]
    congr 1
    funext j
    simp [CartanDatum.simpleReflection, CartanDatum.simpleRoot, hC,
      RootPairing.reflection_apply, RootPairing.coroot']

/-- Link. On a dominant weight of such a root datum the sequence and the weights of the red
strands are those of `KLR.lowestWeightProjective`. -/
theorem blackSequence_and_redWeights_eq
    (hC : ∀ i j : b.support, C.cartan i j = P.pairing j i) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support) :
    extremalSequence C w (fun j => (coefficients b lam j : ℤ)) = blackSequence b lam w ∧
      ![coefficients b lam, dualWeight C w (coefficients b lam)] = redWeights b lam w := by
  have hc : (fun j => (coefficients b lam j : ℤ)) =
      fun j : b.support => P.toLinearMap lam (P.coroot j) :=
    funext fun j => Int.toNat_of_nonneg (hlam j)
  refine ⟨by rw [hc]; exact extremalSequence_eq b C hC w lam, ?_⟩
  have hd : dualWeight C w (coefficients b lam) =
      coefficients b (-(w.foldl (fun μ (a : b.support) => P.reflection a μ) lam)) := by
    funext j
    simp only [dualWeight]
    rw [hc, foldl_simpleReflection_eq b C hC w lam]
    simp [coefficients]
  rw [hd]
  unfold redWeights
  congr 3
  simp

end RootDatum

section LongestWord

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] {w : List I}
  (hw : C.IsLongestWord w) {lam mu : I → ℕ} (hmu : ∀ i, dualWeight C w lam i ≤ mu i)

include hw hmu

/-- Property. The module `L_λ` is simple, for every Cartan datum of finite type, every reduced word
of the longest element and every dominant weight `λ`; here `μ` is `λ*` or a larger weight. -/
theorem isSimpleModule_pairModule :
    IsSimpleModule (Block C Q w lam mu) (pairModule C Q D w lam mu) :=
  KLR.Extremal.isSimpleModule_pairModule C Q D hw hmu

/-- Property. Lemma 7.3 of the source: `L_λ` is the only simple quotient of the projective module of
the box.  The kernel of the projection onto `L_λ` is the only maximal left ideal that contains the
complement of the box. -/
theorem isCoatom_iff_mem_iff_toPair_eq_zero
    (M : Submodule (Block C Q w lam mu) (Block C Q w lam mu))
    (hM : (1 - boxIdem C Q w lam mu : Block C Q w lam mu) ∈ M) :
    IsCoatom M ↔ ∀ x, x ∈ M ↔ toPair C Q D w lam mu x = 0 :=
  (KLR.Extremal.isCoatom_iff_eq_span_killed C Q D hw hmu hM).trans (Submodule.ext_iff.trans
    (forall_congr' fun x => iff_congr Iff.rfl (toPair_eq_zero_iff C Q D w lam mu x).symm))

/-- Property. A simple module of the block is isomorphic to `L_λ` exactly when it is invariant: the
triples with a black strand on the right of the second red strand act by zero. -/
theorem nonempty_equiv_pairModule_iff_idem_smul {N : Type*} [AddCommGroup N]
    [Module (Block C Q w lam mu) N] [IsSimpleModule (Block C Q w lam mu) N] :
    Nonempty (N ≃ₗ[Block C Q w lam mu] pairModule C Q D w lam mu) ↔
      ∀ s : StendhalTriple ![lam, mu] (content C w lam),
        (s.kappa 1 : ℕ) < Multiset.card (content C w lam) →
          ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0 :=
  KLR.Extremal.nonempty_equiv_pairModule_iff C Q D hw hmu

end LongestWord

section SimpleQuotient

open TensorProductAlgebra (idem)
open StendhalTriple (onePos)

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  (i : I) (mu : I → ℕ)

omit [Fintype I] in
/-- Property. For one letter and weight `1` the module `L_λ` is the only simple quotient of the
projective module of the box, as the source defines it: what is killed is the only maximal left
ideal that contains the complement of the box. -/
theorem isCoatom_iff_eq_killed (h : 1 ≤ mu i)
    (M : Submodule (Block C Q [i] (fun _ => 1) mu) (Block C Q [i] (fun _ => 1) mu))
    (hM : (1 - boxIdem C Q [i] (fun _ => 1) mu : Block C Q [i] (fun _ => 1) mu) ∈ M) :
    IsCoatom M ↔ M = Submodule.span (Block C Q [i] (fun _ => 1) mu)
      (killed C Q D [i] (fun _ => 1) mu : Set (Block C Q [i] (fun _ => 1) mu)) := by
  refine (TensorProductAlgebra.isCoatom_iff_eq_span Q ![fun _ => 1, mu] i rfl h (form C D)
    (symmetrizer C D) M ?_).trans (Eq.congr_right ?_)
  · rw [boxIdem_one] at hM
    exact hM
  refine congrArg (Submodule.span _) (Set.ext fun z => ?_)
  constructor
  · rintro (rfl | ⟨n, y, hy, rfl⟩)
    · exact Or.inl (by rw [boxIdem_one]; rfl)
    · exact Or.inr ⟨onePos _ i 2, (kappa_one_lt_iff i _).2 rfl, n, y, hy,
        by rw [boxIdem_one]; rfl⟩
  · rintro (rfl | ⟨s, hs, n, y, hy, rfl⟩)
    · exact Or.inl (by rw [boxIdem_one]; rfl)
    · exact Or.inr ⟨n, y, hy, by rw [boxIdem_one, (kappa_one_lt_iff i s).1 hs]; rfl⟩

end SimpleQuotient

section Letter

open LaurentPolynomial
open scoped LaurentPolynomial

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)] {i : I}
  {lam mu : I → ℕ} (h : lam i ≤ mu i)

include h

/-- Property. For one letter and any number of black strands, as for `𝔰𝔩₂` and `λ = n`, the module
`L_λ` is the only simple quotient of the projective module of the box, Lemma 7.3: the kernel of the
projection onto `L_λ` is the only maximal left ideal that contains the complement of the box. -/
theorem isCoatom_iff_toPair_eq_zero (M : Submodule (Block C Q [i] lam mu) (Block C Q [i] lam mu))
    (hM : (1 - boxIdem C Q [i] lam mu : Block C Q [i] lam mu) ∈ M) :
    IsCoatom M ↔ ∀ x, x ∈ M ↔ toPair C Q D [i] lam mu x = 0 :=
  (FurtherTheory.Webster.isCoatom_iff_eq_span_killed C Q D h hM).trans (Submodule.ext_iff.trans
    (forall_congr' fun x => iff_congr Iff.rfl (toPair_eq_zero_iff C Q D [i] lam mu x).symm))

/-- Property. For one letter a simple module of the block is isomorphic to `L_λ` exactly when it is
invariant: the triples with a black strand on the right of the second red strand act by zero. -/
theorem nonempty_equiv_pairModule_iff {N : Type*} [AddCommGroup N] [Module (Block C Q [i] lam mu) N]
    [IsSimpleModule (Block C Q [i] lam mu) N] :
    Nonempty (N ≃ₗ[Block C Q [i] lam mu] pairModule C Q D [i] lam mu) ↔
      ∀ s : StendhalTriple ![lam, mu] (content C [i] lam),
        (s.kappa 1 : ℕ) < Multiset.card (content C [i] lam) →
          ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0 :=
  FurtherTheory.Webster.nonempty_equiv_pairModule_iff C Q D h

/-- Property. For one letter the module `L_λ` is self-dual: a pairing identifies it with its graded
dual, on which a diagram acts by its reflection. -/
theorem exists_pairModule_dual :
    ∃ δ : pairModule C Q D [i] lam mu →+ (RestrictScalars k (Block C Q [i] lam mu)
        (pairModule C Q D [i] lam mu) →ₗ[k] k),
      (∀ (b : Block C Q [i] lam mu) y (x : pairModule C Q D [i] lam mu), δ (b • y) x =
        δ y (TensorProductAlgebra.flip Q ![lam, mu] b • x : pairModule C Q D [i] lam mu)) ∧
        Function.Bijective δ ∧ ∀ m n, m + n ≠ 0 → ∀ y ∈ (pairModule C Q D [i] lam mu).deg m,
          ∀ x ∈ (pairModule C Q D [i] lam mu).deg n, δ y x = 0 :=
  FurtherTheory.Webster.exists_pairModule_dual C Q D h

/-- Property. The normalisation of the source: for one letter the image of the divided power of
`i^λ` on `L_λ` is a line in degree `D ∑ d_i m (m - 1) / 2`. The projective right module of the
divided power has its generator in the opposite degree, so its tensor product with `L_λ` is the
ground field in degree `0`. -/
theorem exists_line_dividedIdem_smul :
    ∃ v ∈ (pairModule C Q D [i] lam mu).deg (D * boxShift C [i] lam), v ≠ 0 ∧
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dividedIdem Q _
        (extremalSequence C [i] fun j => (lam j : ℤ)) (redPlaces C [i] lam)) :
          Block C Q [i] lam mu) • v = v ∧
      ∀ x : pairModule C Q D [i] lam mu, ∃ r : k,
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dividedIdem Q _
          (extremalSequence C [i] fun j => (lam j : ℤ)) (redPlaces C [i] lam)) :
            Block C Q [i] lam mu) • x = algebraMap k (Block C Q [i] lam mu) r • v := by
  have h1 := FurtherTheory.Webster.exists_line_pairModule C Q D h
  have e : TensorProductAlgebra.flip Q ![lam, mu] (boxIdem C Q [i] lam mu) =
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dividedIdem Q _
        (extremalSequence C [i] fun j => (lam j : ℤ)) (redPlaces C [i] lam)) :
          Block C Q [i] lam mu) := TensorProductAlgebra.flip_flip Q _ _
  rwa [e] at h1

/-- Example. For one letter and `n` black strands the module `L_λ` has a homogeneous basis, and its
graded dimension is the quantum factorial `[n]!`. -/
theorem exists_basis_pairModule :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι k (RestrictScalars k (Block C Q [i] lam mu)
        (pairModule C Q D [i] lam mu))) (δ : ι → ℤ),
      (∀ j, b j ∈ (pairModule C Q D [i] lam mu).deg (δ j)) ∧
        ∑ j, T (δ j) = ∏ j ∈ Finset.range (lam i), ∑ s ∈ Finset.range (j + 1),
          (T (D * C.d i * (2 * s - j)) : ℤ[T;T⁻¹]) :=
  FurtherTheory.Webster.exists_basis_pairModule C Q D h

omit h

variable (Q' : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q')]

/-- Example. For `𝔰𝔩₂` and `λ = n`, with `n` black strands, the module `L_λ` has dimension `n!`. -/
theorem finrank_pairModule_sl2 (n : ℕ) :
    Module.finrank k (RestrictScalars k
      (Block (CartanDatum.typeA 1) Q' [0] (fun _ => n) fun _ => n)
      (pairModule (CartanDatum.typeA 1) Q' D [0] (fun _ => n) fun _ => n)) = n.factorial :=
  FurtherTheory.Webster.finrank_pairModule (CartanDatum.typeA 1) Q' D le_rfl

/-- Example. For `𝔰𝔩₂` and `λ = 2`, with two black strands, the degrees of the module `L_λ` are
`-D`, that of the generator, and `D`. -/
theorem deg_pairModule_sl2_two {k : Type} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    (D : ℕ) [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)] (j : ℤ) :
    (pairModule (CartanDatum.typeA 1) Q D [0] (fun _ => 2) fun _ => 2).deg j ≠ ⊥ ↔
      j = -D ∨ j = D := by
  obtain ⟨ι, _, b, δ, hb, hδ⟩ := exists_basis_pairModule (CartanDatum.typeA 1) Q D
    (i := 0) (lam := fun _ => 2) (mu := fun _ => 2) le_rfl
  have h : (∑ j, T (δ j) : ℤ[T;T⁻¹]) = T (-(D : ℤ)) + T (D : ℤ) := by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [hδ]
    simp [Finset.prod_range_succ, Finset.sum_range_succ, hd]
  rw [FurtherTheory.Webster.deg_ne_bot_iff_of_basis _ b hb, h, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, T_apply, T_apply]
  split_ifs <;> omega

end Letter

/-- Example. For the vector representation of `𝔰𝔩_(n + 1)` and every reduced word of the longest
element the module `L_λ` is a line in degree `0`. -/
theorem exists_line_pairModule_vector {n : ℕ} {k : Type v} [Field k] (D : ℕ)
    (Q : Fin n → Fin n → MvPolynomial (Fin 2) k)
    [Fact (IsParameterPolynomials (CartanDatum.typeA n) Q)]
    {w : List (Fin n)} (hw : (CartanDatum.typeA n).IsLongestWord w) {lam mu : Fin n → ℕ}
    (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0)
    (hmu : ∀ i : Fin n, (i : ℕ) + 1 = n → 1 ≤ mu i) :
    ∃ v ∈ (pairModule (CartanDatum.typeA n) Q D w lam mu).deg 0, v ≠ 0 ∧
      ∀ x : pairModule (CartanDatum.typeA n) Q D w lam mu, ∃ r : k,
        x = algebraMap k (Block (CartanDatum.typeA n) Q w lam mu) r • v :=
  FurtherTheory.Webster.exists_line_pairModule_vector D Q hw hlam hmu

section Rational

/-- With one node there is nothing to choose: the parameters are zero. -/
theorem isParameterPolynomials_sl2 :
    IsParameterPolynomials (CartanDatum.typeA 1)
      (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) where
  diag _ := rfl
  isWeightedHomogeneous i j h := absurd (Subsingleton.elim i j) h
  isUnit_coeff i j h := absurd (Subsingleton.elim i j) h
  symm _ _ := (map_zero _).symm

instance : Fact (IsParameterPolynomials (CartanDatum.typeA 1)
    (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ))) :=
  ⟨isParameterPolynomials_sl2⟩

/-- Example. For `𝔰𝔩₂` over the rationals, `λ = 1` and `D = 2`, the determinant of the Cartan
matrix: the coevaluation of `ℚ` is not zero exactly in homological degree `1` and in degree
`-2`, which is `-1` in the units of the source. -/
theorem coevaluationFunctor_sl2 :
    ∃ K' : (scaledComplexes (CartanDatum.typeA 1)
        (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) 2
        ![fun _ => 1, dualWeight (CartanDatum.typeA 1) [0] (fun _ => 1)]
        (content (CartanDatum.typeA 1) [0] fun _ => 1)).FullSubcategory,
      (coevaluationFunctor (CartanDatum.typeA 1) (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) 2 [0]
          (fun _ => 1)).obj ((scaledQuasiIso _ _ _ _ _).Q.obj
            (unitComplex (CartanDatum.typeA 1) (fun _ _ => 0) 2)) =
          (scaledQuasiIso _ _ _ _ _).Q.obj K' ∧
        ∀ p j : ℤ, (K'.obj.X p).obj.deg j ≠ ⊥ ↔ p = 1 ∧ j = -2 :=
  coevaluationFunctor_unit (CartanDatum.typeA 1) (fun _ _ => 0) 2 0

/-- Example. For `𝔰𝔩₂` over the rationals and the trivial representation there is an
evaluation. -/
theorem exists_isEvaluationFunctor_sl2 :
    ∃ E, IsEvaluationFunctor (CartanDatum.typeA 1) (fun _ _ => (0 : MvPolynomial (Fin 2) ℚ)) 2 [0]
      0 E :=
  exists_isEvaluationFunctor_zero (CartanDatum.typeA 1) (fun _ _ => 0) 2 0

end Rational

/-- The box of `L_λ` follows the extremal vectors: for one letter of weight `1` the module sits
in degree `0`, for `𝔰𝔩₃` the labels of the box are `1^(a), 2^(a+b), 1^(b)`, each exponent read
after the earlier reflections, and for weight `3` of `𝔰𝔩₂` the generator is lowered by `3`. -/
theorem pairModule_extremalSequence :
    (∀ {I : Type} [Fintype I] (C : CartanDatum I) {k : Type} [Field k]
        (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ)
        (i : I) (mu : I → ℕ) (j : ℤ), j ≠ 0 →
        (pairModule C Q D [i] (fun _ => 1) mu).deg j = ⊥) ∧
      (∀ a b : ℕ, extremalSequence (CartanDatum.typeA 2) [0, 1, 0]
        (fun j => ((![a, b] j : ℕ) : ℤ)) = [(0, a), (1, a + b), (0, b)]) ∧
      boxShift (CartanDatum.typeA 1) [0] (fun _ => 3) = 3 :=
  ⟨fun C _ _ Q _ D i mu j hj => deg_pairModule_one C Q D mu i j hj, fun a b => (values_sl3 a b).1,
    values_sl2_box⟩

section UnitValues

open TensorProductAlgebra (regularZero)
open GradedModuleCatB (fdZero)

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] in
/-- Value. The coevaluation of the ground field is the graded dual of `L_λ`, in homological degree
`2ρ^∨(λ)` and with its degrees lowered by `2⟨λ, ρ⟩`. -/
theorem coevaluationFunctor_unit_dual (w : List I) (lam : I → ℕ) :
    ∃ K' : (scaledComplexes C Q D ![lam, dualWeight C w lam] (content C w lam)).FullSubcategory,
      (coevaluationFunctor C Q D w lam).obj
          ((scaledQuasiIso C Q D Fin.elim0 0).Q.obj (unitComplex C Q D)) =
        (scaledQuasiIso C Q D _ _).Q.obj K' ∧
      ∀ p j : ℤ, (K'.obj.X p).obj.deg j ≠ ⊥ ↔ p = twoRhoCheck C w lam ∧
        (pairModule C Q D w lam (dualWeight C w lam)).deg (-(j + D * twoRho C w lam)) ≠ ⊥ := by
  refine ⟨(homComplex C Q D w lam _ _ _).obj (unitComplex C Q D), rfl, fun p j => ?_⟩
  show ((homFunctor C Q D w lam (dualWeight C w lam) (D * twoRho C w lam)).obj
    (if p + -(twoRhoCheck C w lam : ℤ) = 0 then
      regularZero (form C D) (symmetrizer C D) Q Fin.elim0 else fdZero k _)).obj.deg j ≠ ⊥ ↔ _
  by_cases hp : p + -(twoRhoCheck C w lam : ℤ) = 0
  · rw [if_pos hp, homFunctor_regularZero_deg_ne_bot_iff]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · rw [if_neg hp]
    refine ⟨fun hne => (hne ((AddSubgroup.eq_bot_iff_forall _).2 fun f _ => ?_)).elim,
      fun hj => absurd hj.1 (by omega)⟩
    exact Subtype.ext (AddMonoidHom.ext fun x =>
      show f.1 x = (0 : GradedModuleCatB.zeroObj _) from Subsingleton.elim (α := PUnit) _ _)

/-- Example. For `𝔰𝔩₂` and `λ = 2` the dual weight is `2`, and the coevaluation of the ground field
is not zero exactly in homological degree `2` and the internal degrees `-D` and `-3D`. -/
theorem coevaluationFunctor_sl2_two {k : Type} [Field k] {Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k}
    (D : ℕ) {C : CartanDatum (Fin 1)} (hC : C = CartanDatum.typeA 1)
    [Fact (IsParameterPolynomials C Q)] {w : List (Fin 1)} (hw : w = [0]) {lam : Fin 1 → ℕ}
    (hlam : lam = fun _ => 2) :
    dualWeight C w lam = lam ∧
    ∃ K' : (scaledComplexes C Q D ![lam, dualWeight C w lam] (content C w lam)).FullSubcategory,
      (coevaluationFunctor C Q D w lam).obj
          ((scaledQuasiIso C Q D Fin.elim0 0).Q.obj (unitComplex C Q D)) =
        (scaledQuasiIso C Q D _ _).Q.obj K' ∧
      ∀ p j : ℤ, (K'.obj.X p).obj.deg j ≠ ⊥ ↔ p = 2 ∧ (j = -D ∨ j = -(3 * D)) := by
  subst hC hw hlam
  obtain ⟨-, h1, h2, h3⟩ := values_sl2 2
  refine ⟨h1, ?_⟩
  obtain ⟨K', hK, h⟩ := coevaluationFunctor_unit_dual (CartanDatum.typeA 1) Q D [0] fun _ => 2
  refine ⟨K', hK, fun p j => (h p j).trans ?_⟩
  rw [h2, h3]
  have h4 : ∀ mu : Fin 1 → ℕ, mu = (fun _ => 2) → ∀ i : ℤ,
      (pairModule (CartanDatum.typeA 1) Q D [0] (fun _ => 2) mu).deg i ≠ ⊥ ↔ i = -D ∨ i = D := by
    rintro _ rfl i
    exact deg_pairModule_sl2_two Q D i
  rw [h4 _ h1]
  push_cast
  refine and_congr Iff.rfl ?_
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- Example. For `𝔰𝔩₃` and the vector representation the dual weight is that of the dual
representation, and the coevaluation of the ground field is not zero exactly in homological degree
`2` and internal degree `-2D`. -/
theorem coevaluationFunctor_sl3 {k : Type} [Field k] {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    (D : ℕ) {C : CartanDatum (Fin 2)} (hC : C = CartanDatum.typeA 2)
    [Fact (IsParameterPolynomials C Q)] {w : List (Fin 2)} (hw : w = [0, 1, 0]) {lam : Fin 2 → ℕ}
    (hlam : lam = ![1, 0]) :
    dualWeight C w lam = ![0, 1] ∧
    ∃ K' : (scaledComplexes C Q D ![lam, dualWeight C w lam] (content C w lam)).FullSubcategory,
      (coevaluationFunctor C Q D w lam).obj
          ((scaledQuasiIso C Q D Fin.elim0 0).Q.obj (unitComplex C Q D)) =
        (scaledQuasiIso C Q D _ _).Q.obj K' ∧
      ∀ p j : ℤ, (K'.obj.X p).obj.deg j ≠ ⊥ ↔ p = 2 ∧ j = -(2 * D) := by
  subst hC hw hlam
  have h1 := (values_sl3 1 0).2
  have h2 : twoRho (CartanDatum.typeA 2) [0, 1, 0] ![1, 0] = 2 := by decide
  have h3 : twoRhoCheck (CartanDatum.typeA 2) [0, 1, 0] ![1, 0] = 2 := by decide
  refine ⟨h1, ?_⟩
  obtain ⟨K', hK, h⟩ := coevaluationFunctor_unit_dual (CartanDatum.typeA 2) Q D [0, 1, 0] ![1, 0]
  refine ⟨K', hK, fun p j => (h p j).trans ?_⟩
  rw [h2, h3]
  have h4 : ∀ i : ℤ, (pairModule (CartanDatum.typeA 2) Q D [0, 1, 0] ![1, 0]
      (dualWeight (CartanDatum.typeA 2) [0, 1, 0] ![1, 0])).deg i ≠ ⊥ ↔ i = 0 := by
    obtain ⟨v, hv, hv0, hx⟩ := exists_line_pairModule_vector D Q
      CartanDatum.isLongestWord_typeA_two (lam := ![1, 0])
      (mu := dualWeight (CartanDatum.typeA 2) [0, 1, 0] ![1, 0]) (fun i => by fin_cases i <;> rfl)
      fun i hi => by
        obtain rfl : i = 1 := Fin.ext (by simpa using hi)
        exact (congrFun h1 1).ge
    refine fun i => ⟨fun hi => by_contra fun h0 => hi ((AddSubgroup.eq_bot_iff_forall _).2
      fun x hxi => ?_), ?_⟩
    · obtain ⟨r, rfl⟩ := hx x
      refine GradedModuleCatB.eq_zero_of_mem_deg_of_mem_deg _ h0 hxi ?_
      simpa using GradedModuleCatB.smul_mem _ (SetLike.algebraMap_mem_graded _ r) hv
    · rintro rfl h
      exact hv0 ((AddSubgroup.eq_bot_iff_forall _).1 h v hv)
  rw [h4]
  push_cast
  exact and_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩

end UnitValues

end KLR.CupCapSanity
