/-
The shift of the crossing of one red strand past all black ones.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.ReversalShift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedDimension
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Components
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylLattice

/-!
# The norm bound for a nonzero block with one red strand

If the block of colour content `ν` of the cyclotomic quotient of a dominant weight `λ` is not
zero then `λ - ν` is a weight of `V(λ)`, so `(ν, ν) ≤ 2 (λ, ν)`. The diagram that
takes the red strand past the black ones and reverses these has degree `c`, the sum of the
`d i λ i` less the `(i, j)` of the pairs of black strands, so `c` is at least the sum of the
symmetrisers of the black strands.

## Main results

* `FloerLinks.Webster.OneRed.form_le_of_nontrivial`
* `FloerLinks.Webster.OneRed.sum_d_le_of_nontrivial`
-/

noncomputable section

universe u v

open Finsupp

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal Canon.QuantumGroup Canon.QuantumGroup.HighestWeightTensor
open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ)

/-- The colour content of a list of strands. -/
def strandContent (z : List (Option I)) : I →₀ ℤ :=
  (z.map fun s => s.elim 0 fun i => single i 1).sum

/-- The content of a triple is its colour content. -/
theorem strandContent_triple {ν : I →₀ ℕ} {ℓ : ℕ} (w : Triple ν ℓ) :
    strandContent w.1 = ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero := by
  classical
  have h : strandContent w.1 = (((w.1 : List (Option I)) : Multiset (Option I)).map
      fun s => s.elim (0 : I →₀ ℤ) fun i => single i 1).sum := rfl
  rw [h, w.2, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_replicate,
    Multiset.sum_replicate]
  simp only [Option.elim, smul_zero, add_zero, Function.comp_def]
  have hm : ∀ m : Multiset I, ∀ j,
      (m.map fun i => (single i 1 : I →₀ ℤ)).sum j = (m.count j : ℤ) := fun m j => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [Multiset.count_cons, Finsupp.single_apply, ih, eq_comm, add_comm]
  exact Finsupp.ext fun j => by rw [hm, Finsupp.count_toMultiset, Finsupp.mapRange_apply]

/-- The standard vector of a list of strands of one red strand comes from a vector of the module
of singular vectors of its weight. -/
theorem exists_standardVector_eq (z : List (Option I)) :
    ∃ (f : DominantModule D qVar (fun i => (lam (Fin.last 0) i : ℤ)) →ₗ[
        Canon.QuantumGroup D.rootLattice qVar] HighestWeightModule D (lam (Fin.last 0)))
      (y : DominantModule D qVar fun i => (lam (Fin.last 0) i : ℤ)),
      y ∈ weightSpace D qVar (DominantModule D qVar fun i => (lam (Fin.last 0) i : ℤ))
          ((fun i => (lam (Fin.last 0) i : ℤ)) - D.weightLattice.rootHom (strandContent z)) ∧
      standardVector D lam z = snoc D lam (HighestWeightTensor.empty D _ 1 ⊗ₜ f y) := by
  set l : I → ℤ := fun i => (lam (Fin.last 0) i : ℤ)
  have hv : highestWeightVector D (lam (Fin.last 0)) ∈
      weightSpace D qVar (HighestWeightModule D (lam (Fin.last 0))) l :=
    mem_weightSpace.2 fun i => Ki_smul_highestWeightVector i
  have hker : singularSubmodule D qVar l ≤
      LinearMap.ker (Verma.desc hv E_smul_highestWeightVector) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show Verma.desc hv E_smul_highestWeightVector (singularVector D qVar l i) = 0
    rw [singularVector, Verma.desc_mk, negHom_theta_pow, Int.toNat_natCast]
    exact F_pow_smul_highestWeightVector i
  refine ⟨(singularSubmodule D qVar l).liftQ _ hker, ?_⟩
  induction z using List.reverseRecOn with
  | nil =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [standardVector_eq_zero lam (by simp), map_zero, TensorProduct.tmul_zero, map_zero]
  | append_singleton z s ih =>
    cases s with
    | none =>
      rcases z with _ | ⟨a, z⟩
      · refine ⟨(singularSubmodule D qVar l).mkQ (Verma.mk D qVar l 1), ?_, ?_⟩
        · simpa [strandContent] using (generator_spec (D := D) (q := qVar) (l := l)).1
        · rw [standardVector_append_none, standardVector_nil, Submodule.mkQ_apply,
            Submodule.liftQ_apply, Verma.desc_mk, map_one (negHom D qVar), one_smul]
      · refine ⟨0, zero_mem _, ?_⟩
        rw [standardVector_append_none, map_zero, TensorProduct.tmul_zero, map_zero]
        suffices h : standardVector D (Fin.init lam) (a :: z) = 0 by
          rw [h, TensorProduct.zero_tmul, map_zero]
        rcases List.eq_nil_or_concat (a :: z) with h | ⟨L, b, h⟩
        · exact absurd h (List.cons_ne_nil a z)
        · rw [h, List.concat_eq_append]
          rcases b with _ | i
          · exact standardVector_eq_zero _ (by simp [redStrands])
          · rw [standardVector_append_some]
            obtain ⟨c, hc⟩ :=
              (HighestWeightTensor.empty D (Fin.init lam)).surjective (standardVector D _ L)
            rw [← hc, smul_empty, counitHom_F, zero_mul, map_zero]
    | some i =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨(F i : Canon.QuantumGroup D.rootLattice qVar) • y, ?_, ?_⟩
      · rw [show strandContent (z ++ [some i]) = strandContent z + single i 1 by
          simp [strandContent], map_add, ← sub_sub, RootDatum.rootHom_single, one_smul]
        exact F_smul_mem_weightSpace hy i
      · rw [standardVector_append_some, e, F_smul_snoc, smul_empty, counitHom_F, zero_mul,
          map_zero, TensorProduct.zero_tmul, map_zero, zero_add, map_smul]

/-- In a nonzero block with one red strand the norm of the content is at most twice its value on
the weight. -/
theorem form_le_of_nontrivial (hD : D.IsFiniteType) {ν : I →₀ ℕ}
    [Nontrivial (TensorProductAlgebra P lam ν)] :
    D.form (ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) (ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) ≤
      2 * D.weightPairing (fun i => (lam (Fin.last 0) i : ℤ))
        (ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) := by
  classical
  have : Finite I := hD.1
  obtain ⟨w, hw⟩ : ∃ w : Triple ν 1, TensorProductAlgebra.e P lam w ≠ 0 := by
    by_contra! h
    refine one_ne_zero (α := TensorProductAlgebra P lam ν) ?_
    rw [← Stendhal.Components.sum_e (P := P) (lam := lam)]
    exact Finset.sum_eq_zero fun w _ => h w
  have hg : TensorProductAlgebra.gdim P lam w w ≠ 0 := fun h => by
    have h0 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 0) h
    simp only [TensorProductAlgebra.coeff_gdim, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, Nat.cast_eq_zero] at h0
    have hmem : TensorProductAlgebra.e P lam w ∈ TensorProductAlgebra.corner P lam w w 0 :=
      ⟨TensorProductAlgebra.e_mem_degreePiece P lam w, TensorProductAlgebra.e_mul_self P lam w,
        TensorProductAlgebra.e_mul_self P lam w⟩
    rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at hmem
    exact hw hmem
  have hv : standardVector D lam w.1 ≠ 0 := fun h => by
    refine hg (integralLaurentHom_injective ?_)
    rw [map_zero]
    refine (TensorProductAlgebra.eval₂_gdim P lam w w).trans ?_
    simp [h]
  obtain ⟨f, y, hy, e⟩ := exists_standardVector_eq (D := D) lam w.1
  have hy0 : y ≠ 0 := fun h => hv (by
    rw [e, h, map_zero, TensorProduct.tmul_zero, map_zero])
  rw [strandContent_triple w] at hy
  obtain ⟨hgv, hgE, hgen⟩ :=
    generator_spec (D := D) (q := qVar) (l := fun i => (lam (Fin.last 0) i : ℤ))
  refine form_le_of_weight NegativeHalf.qVar_pow_ne_one hD
    (isIntegrable_dominantModule NegativeHalf.qVar_pow_ne_one hD)
    (fun i => Int.natCast_nonneg _)
    (hasWeightsBelow_of_generated hgv hgE hgen NegativeHalf.qVar_pow_ne_one) _ (fun i => ?_)
    ((Submodule.ne_bot_iff _).2 ⟨y, hy, hy0⟩)
  simp

/-- Twice the shift of the reversal is twice the value of the weight minus the norm, plus twice
the sum of the symmetrisers. -/
theorem two_mul_reversalShift (L : List I) :
    2 * reversalShift D lam L =
      2 * (L.map fun i => (D.d i : ℤ) * lam 0 i).sum + 2 * (L.map fun i => (D.d i : ℤ)).sum -
        D.form (L.map fun i => single i (1 : ℤ)).sum (L.map fun i => single i (1 : ℤ)).sum := by
  induction L with
  | nil => simp [reversalShift]
  | cons i L ih =>
    have h : ∀ j, D.form (single j 1) (L.map fun i => single i (1 : ℤ)).sum =
        (L.map (D.dot j)).sum := fun j => by
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun b _ => by simp)
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, reversalShift]
    rw [D.form_comm (List.map (fun i => single i (1 : ℤ)) L).sum (single i 1), h, D.form_single,
      D.dot_self]
    linear_combination ih

/-- In a nonzero block with one red strand the shift of the reversal is at least the sum of the
symmetrisers of the black strands. -/
theorem sum_d_le_of_nontrivial (hD : D.IsFiniteType) {ν : I →₀ ℕ}
    [Nontrivial (TensorProductAlgebra P lam ν)] (L : List I)
    (hL : (L : Multiset I) = Finsupp.toMultiset ν) :
    (L.map fun i => (D.d i : ℤ)).sum ≤ reversalShift D lam L := by
  classical
  have e : (L.map fun i => single i (1 : ℤ)).sum = ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero := by
    rw [← strandContent_triple (⟨L.map some ++ [none], by
      rw [← hL, Multiset.map_coe]; rfl⟩ : Triple ν 1)]
    simp [strandContent, Function.comp_def]
  have h := form_le_of_nontrivial P lam hD (ν := ν)
  rw [← e] at h
  have h2 := two_mul_reversalShift (D := D) lam L
  have hp : D.weightPairing (fun i => (lam (Fin.last 0) i : ℤ))
      (L.map fun i => single i (1 : ℤ)).sum = (L.map fun i => (D.d i : ℤ) * lam 0 i).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun b _ => by simp)
  rw [hp] at h
  linarith

/-- When all symmetrisers are at least `s`, that shift is at least `s` times the number of black
strands. -/
theorem mul_size_le_of_nontrivial (hD : D.IsFiniteType) {ν : I →₀ ℕ}
    [Nontrivial (TensorProductAlgebra P lam ν)] (L : List I)
    (hL : (L : Multiset I) = Finsupp.toMultiset ν) {s : ℤ} (hs : ∀ i, s ≤ (D.d i : ℤ)) :
    s * KLR.size ν ≤ reversalShift D lam L := by
  refine le_trans ?_ (sum_d_le_of_nontrivial P lam hD L hL)
  rw [KLR.size, ← hL, Multiset.coe_card, mul_comm, ← smul_eq_mul, Nat.cast_smul_eq_nsmul,
    show L.length = (L.map fun i => (D.d i : ℤ)).length from (L.length_map _).symm]
  exact List.card_nsmul_le_sum _ s fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hs i

end FloerLinks.Webster.OneRed
