/-
Vanishing of tensor product algebras left of the second red strand, in finite type.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.Crystal.Global.Star
import Canon.Lemmas.Crystal.LowestMonomials
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Factor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedDimension

/-!
# Vanishing of tensor product algebras in finite type

The idempotent of a triple is zero when its standard vector is zero, as the graded dimension of its
corner is the twisted Shapovalov form of that vector with itself. For a Cartan datum of finite
type, with `λ - ν₀` the weight of the lowest weight vector of `V(λ)`, this kills every triple with
a first red strand labelled `λ` followed by black strands whose content is not at most `ν₀`;
in particular `T^(λ)(ν) = 0` unless `ν ≤ ν₀`.

## Main results

* `Canon.TensorProductAlgebra.e_eq_zero_of_standardVector_eq_zero`,
  `Canon.TensorProductAlgebra.appendRed_ne_zero`.
* `Canon.TensorProductAlgebra.e_eq_zero_of_not_weight_le`,
  `Canon.TensorProductAlgebra.subsingleton_of_not_le`: the vanishing.
-/

noncomputable section

universe u v

namespace Canon

open Stendhal Canon.QuantumGroup Canon.QuantumGroup.HighestWeightTensor
open TensorProduct
open scoped Classical

namespace TensorProductAlgebra

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)

/-- The idempotent of a triple is zero exactly when the norm of its standard vector is zero. -/
theorem e_eq_zero_iff_quasiRTwistedForm_eq_zero {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}
    (w : Triple ν ℓ) :
    e P lam w = 0 ↔
      quasiRTwistedForm D lam (standardVector D lam w.1) (standardVector D lam w.1) = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : gdim P lam w w = 0 := by
      refine LaurentPolynomial.ext fun n => ?_
      rw [coeff_gdim, show corner P lam w w n = ⊥ from eq_bot_iff.2 fun x hx => by
        rw [Submodule.mem_bot, ← hx.2.1, h, zero_mul], finrank_bot]
      rfl
    rw [← eval₂_gdim P lam w w, h1, map_zero]
  · have h1 : gdim P lam w w = 0 := by
      apply integralLaurentHom_injective
      rw [map_zero, integralLaurentHom, eval₂_gdim, h]
    have h2 : Module.finrank k (corner P lam w w 0) = 0 := by
      have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 0) h1
      simpa using this
    have h3 : corner P lam w w 0 = ⊥ := Submodule.finrank_eq_zero.1 h2
    have h4 : e P lam w ∈ corner P lam w w 0 :=
      ⟨e_mem_degreePiece P lam w, e_mul_self P lam w, e_mul_self P lam w⟩
    rwa [h3, Submodule.mem_bot] at h4

/-- The idempotent of a triple whose standard vector is zero is zero. -/
theorem e_eq_zero_of_standardVector_eq_zero {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}
    (w : Triple ν ℓ) (h : standardVector D lam w.1 = 0) : e P lam w = 0 :=
  (e_eq_zero_iff_quasiRTwistedForm_eq_zero P w).2 (by rw [h, map_zero])

/-- An idempotent that generates the unit ideal of a nonzero algebra stays nonzero when a red
strand is appended. -/
theorem appendRed_ne_zero {ℓ : ℕ} {lam : Fin (ℓ + 1) → I → ℕ} {ν : I →₀ ℕ}
    {ε : TensorProductAlgebra P (Fin.init lam) ν} (hε : ε ≠ 0)
    (h1 : 1 ∈ GradedProjective.factorIdeal k ε) : appendRed P ν lam ε ≠ 0 := by
  intro h0
  have hone : appendRed P ν lam 1 = 0 := by
    refine Submodule.span_induction (p := fun b _ => appendRed P ν lam b = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [map_smul, ha, smul_zero]) h1
    rintro _ ⟨a, b, rfl⟩
    rw [map_mul, map_mul, h0, mul_zero, zero_mul]
  refine hε ?_
  have hsum : ∑ w : Triple ν ℓ, e P (Fin.init lam) w = 1 := by
    rw [← map_one (ofStendhal P (Fin.init lam) ν), ← StendhalAlgebra.sum_e P (Fin.init lam),
      map_sum]
    rfl
  suffices h : ∀ w : Triple ν ℓ, e P (Fin.init lam) w = 0 by
    rw [← mul_one ε, ← hsum, Finset.sum_eq_zero fun w _ => h w, mul_zero]
  intro w
  have h2 : e P lam ((Placement.lastRed ν lam).place ⟨⟩ w) = 0 := by
    rw [← appendRed_e, ← mul_one (e P (Fin.init lam) w), map_mul, hone, mul_zero]
  rw [e_eq_zero_iff_quasiRTwistedForm_eq_zero] at h2 ⊢
  rwa [show ((Placement.lastRed ν lam).place ⟨⟩ w).1 = w.1 ++ [none] by simp [Placement.lastRed],
    standardVector_append_none, quasiRTwistedForm_tmul_highestWeightVector] at h2

end TensorProductAlgebra

namespace QuantumGroup.HighestWeightTensor

variable {I : Type u} {D : CartanDatum I}

/-- The standard vector of one red strand followed by black strands is the monomial of their
colours, read from the right, on the highest weight vector. -/
theorem standardVector_none_cons_map_some (n : Fin 1 → I → ℕ) (u : List I) :
    standardVector D n (none :: u.map some) =
      snoc D n (empty D (Fin.init n) 1 ⊗ₜ
        ((u.reverse.map fun i => (F i : QuantumGroup D.rootLattice qVar)).prod •
          highestWeightVector D (n (Fin.last 0)))) := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, show ([none] : List (Option I)) = [] ++ [none] from rfl,
      standardVector_append_none, standardVector_nil]
    simp
  | append_singleton u i ih =>
    rw [List.map_append, ← List.cons_append, List.map_singleton, standardVector_append_some, ih,
      F_smul_snoc, smul_empty, counitHom_F, zero_mul, map_zero, zero_tmul, map_zero, zero_add,
      List.reverse_append, List.reverse_singleton, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_smul]

/-- Once the standard vector of the strands up to the second red one is zero, every standard
vector that starts with them is zero. -/
theorem standardVector_append_eq_zero (n : I → ℕ) {y : List (Option I)}
    (hy : ∀ m : Fin 1 → I → ℕ, m 0 = n → standardVector D m y = 0) (hy1 : redStrands y = 1)
    {ℓ : ℕ} (lam : Fin (ℓ + 1) → I → ℕ) (hlam : lam 0 = n) (z : List (Option I)) :
    standardVector D lam (y ++ z) = 0 := by
  induction z using List.reverseRecOn generalizing ℓ with
  | nil =>
    rw [List.append_nil]
    rcases ℓ with _ | ℓ
    · exact hy lam hlam
    · exact standardVector_eq_zero lam (by omega)
  | append_singleton z s ih =>
    rw [← List.append_assoc]
    cases s with
    | some i => rw [standardVector_append_some, ih lam hlam, smul_zero]
    | none =>
      rcases ℓ with _ | ℓ
      · refine standardVector_eq_zero lam ?_
        simp [redStrands, List.countP_append] at hy1 ⊢
        omega
      · rw [standardVector_append_none, ih (Fin.init lam) hlam, zero_tmul, map_zero]

end QuantumGroup.HighestWeightTensor

end Canon

namespace QuantumGroup.IntegrableModule.RootForm

variable {I : Type u} (C : CartanDatum I) (n : I → ℕ)

/-- The monomials on the highest weight vectors of the two parts of the library correspond. -/
theorem ofOther_prod_F_smul (u : List I) :
    ofOther C n ((u.map fun i =>
        (Canon.QuantumGroup.F i : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar)).prod •
      Canon.QuantumGroup.highestWeightVector C.toOther n) =
      (u.map (opF C n)).prod (vector C n) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ofOther_F_smul, ih, List.map_cons,
      List.prod_cons, Module.End.mul_apply]

end QuantumGroup.IntegrableModule.RootForm

namespace Canon.TensorProductAlgebra

open QuantumGroup.IntegrableModule.RootForm Canon.QuantumGroup.HighestWeightTensor

variable {I : Type u} [Fintype I] [DecidableEq I] {C : _root_.QuantumGroup.CartanDatum I}
  {k : Type v} [Field k] (P : KLRParameters C.toOther k)

omit [Fintype I] [DecidableEq I] in
/-- The multiset of the content of a word is that of its letters. -/
theorem toMultiset_weight (u : List I) :
    Finsupp.toMultiset (_root_.QuantumGroup.LusztigFree.weight u) = u := by
  induction u with
  | nil => simp [_root_.QuantumGroup.LusztigFree.weight_nil]
  | cons i u ih => simp [_root_.QuantumGroup.LusztigFree.weight_cons, ih]

omit [Fintype I] [DecidableEq I] in
open scoped Classical in
/-- A triple with one red strand is violated or starts with it. -/
theorem exists_eq_none_cons_map_some_or_isViolated {ν : I →₀ ℕ} (w : Stendhal.Triple ν 1) :
    (∃ u : List I, w.1 = none :: u.map some ∧ _root_.QuantumGroup.LusztigFree.weight u = ν) ∨
      w.IsViolated := by
  have hm := w.2
  rcases hw : w.1 with _ | ⟨_ | i, z⟩
  · rw [hw] at hm
    have h := congrArg Multiset.card hm
    simp at h
  · rw [hw, Multiset.replicate_one, ← Multiset.cons_coe, add_comm, Multiset.singleton_add,
      Multiset.cons_inj_right] at hm
    obtain ⟨u, rfl⟩ : z ∈ Set.range (List.map (some : I → Option I)) := by
      rw [Set.range_list_map]
      intro s hs
      rw [← Multiset.mem_coe, hm, Multiset.mem_map] at hs
      obtain ⟨i, -, rfl⟩ := hs
      exact ⟨i, rfl⟩
    rw [← Multiset.map_coe, (Multiset.map_injective (Option.some_injective I)).eq_iff,
      ← toMultiset_weight] at hm
    exact Or.inl ⟨u, rfl, by simpa using congrArg Multiset.toFinsupp hm⟩
  · exact Or.inr ⟨i, z, hw⟩

/-- **Vanishing.** In finite type, a triple with a first red strand labelled `n` whose next black
strands have content not at most that of the lowest weight of `V(n)` has idempotent zero. -/
theorem e_eq_zero_of_not_weight_le (hC : C.IsFiniteType) {l : List I} (hl : C.IsLongestWord l)
    {n : I → ℕ} {ν₀ : I →₀ ℕ} (hν₀ : extremalVector C n l ∈ weightSpace C n ν₀) {ℓ : ℕ}
    (lam : Fin (ℓ + 1) → I → ℕ) (hlam : lam 0 = n) {ν : I →₀ ℕ} (w : Stendhal.Triple ν (ℓ + 1))
    {u : List I} {z : List (Option I)} (hw : w.1 = none :: (u.map some ++ z))
    (hu : ¬_root_.QuantumGroup.LusztigFree.weight u ≤ ν₀) : e P lam w = 0 := by
  refine e_eq_zero_of_standardVector_eq_zero P w ?_
  rw [hw, ← List.cons_append]
  refine standardVector_append_eq_zero n (fun m hm => ?_)
    (by simp [redStrands, List.countP_map]) lam hlam z
  rw [standardVector_none_cons_map_some]
  have h0 : (u.reverse.map fun i =>
      (Canon.QuantumGroup.F i : Canon.QuantumGroup C.toOther.rootLattice Canon.qVar)).prod •
      Canon.QuantumGroup.highestWeightVector C.toOther n = 0 := by
    apply (ofOther C n).injective
    rw [ofOther_prod_F_smul, map_zero, prod_map_opF_vector_eq_zero C n hC hl hν₀
      (by rwa [_root_.QuantumGroup.LusztigFree.weight_reverse])]
  subst hm
  exact (congrArg (fun y => snoc C.toOther m (empty C.toOther (Fin.init m) 1 ⊗ₜ y)) h0).trans
    (by simp)

/-- The cyclotomic algebra of a content that is not at most that of the lowest weight is zero. -/
theorem subsingleton_of_not_le (hC : C.IsFiniteType) {l : List I} (hl : C.IsLongestWord l)
    {lam : Fin 1 → I → ℕ} {ν₀ : I →₀ ℕ}
    (hν₀ : extremalVector C (lam 0) l ∈ weightSpace C (lam 0) ν₀)
    {ν : I →₀ ℕ} (hν : ¬ν ≤ ν₀) : Subsingleton (TensorProductAlgebra P lam ν) := by
  refine subsingleton_of_zero_eq_one ?_
  have h1 : ∑ w : Stendhal.Triple ν 1, e P lam w = 1 := by
    rw [← map_one (ofStendhal P lam ν), ← StendhalAlgebra.sum_e P lam, map_sum]
    rfl
  rw [← h1]
  refine (Finset.sum_eq_zero fun w _ => ?_).symm
  rcases exists_eq_none_cons_map_some_or_isViolated w with ⟨u, hw, hu⟩ | h
  · exact e_eq_zero_of_not_weight_le P hC hl hν₀ lam rfl w (z := [])
      (by rw [hw, List.append_nil]) (by rwa [hu])
  · exact e_eq_zero_of_isViolated P lam h

end Canon.TensorProductAlgebra

end
