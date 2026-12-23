/-
A countable set of states which spans all states.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.ClosedValue
import Canon.Bridge.Proofs.TQFT.Reconstruction.FamilyCup
import Mathlib.Data.Countable.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A countable spanning set of states

For a positive value the forms of the states of a family span a space of at most as many
dimensions as the family has indices: the dual basis of independent states, mirrored in the cup,
makes a state whose form with the cup is their number.  So countably many states span all of them
up to vanishing combinations, if there are countably many colours.

## Main results

* `TensorReconstruction.Seed.card_le_of_linearIndependent`,
  `TensorReconstruction.Seed.exists_countable_spanning`.
-/

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type} {X : G → C}

namespace Seed

variable (S : Seed X)

/-- Positivity for a finite family. -/
theorem re_sum_pair_nonneg {ι : Type*} [Fintype ι] {A : C} (w : ι → (𝟙_ C ⟶ A)) (z : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, z i * conj (z j) * S.pair (w i) (w j)).re := by
  let e := Fintype.equivFin ι
  refine (S.re_nonneg A _ (w ∘ e.symm) (z ∘ e.symm)).trans_eq (congrArg Complex.re ?_)
  simp only [Function.comp_apply, ← pair.eq_def]
  exact (Finset.sum_congr rfl fun i _ =>
    e.symm.sum_comp fun j => z (e.symm i) * conj (z j) * S.pair (w (e.symm i)) (w j)).trans
      (e.symm.sum_comp fun i => ∑ j, z i * conj (z j) * S.pair (w i) (w j))

/-- States with independent forms are at most as many as the indices of their family. -/
theorem card_le_of_linearIndependent {L : Type} [Fintype L] [DecidableEq L] {c : L → G} {m : ℕ}
    {x : Fin m → State X c} (hx : LinearIndependent ℂ fun i => S.pair (x i)) :
    m ≤ Fintype.card (Index S.dim c) := by
  classical
  obtain ⟨cup, hcup, hpair⟩ := S.exists_isCup c
  let H : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => S.pair (x i) (x j)
  have hH : Invertible H := by
    refine Matrix.invertibleOfIsUnitDet H ((Matrix.isUnit_iff_isUnit_det H).1 ?_)
    refine Matrix.vecMul_injective_iff_isUnit.1
      ((injective_iff_map_eq_zero (Matrix.vecMulLinear H)).2 fun a ha => ?_)
    have hnull : ∑ i, ∑ j, a i * conj (a j) * S.pair (x i) (x j) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h : ∑ i, a i * S.pair (x i) (x j) = 0 := congrFun ha j
      calc ∑ i, a i * conj (a j) * S.pair (x i) (x j) =
          conj (a j) * ∑ i, a i * S.pair (x i) (x j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [h, mul_zero]
    exact funext (Fintype.linearIndependent_iff.1 hx a (funext fun y => by
      simpa using S.eq_zero_of_null x a hnull y))
  have hHerm : ∀ i j, conj (⅟H i j) = ⅟H j i := by
    have hs : H.IsHermitian := Matrix.IsHermitian.ext fun i j => S.conj_pair _ _
    have h' : (⅟H).IsHermitian := by
      rw [Matrix.invOf_eq_nonsing_inv]
      exact hs.inv
    exact fun i j => h'.apply j i
  let w : Option (Fin m × Fin m) → State X (Sum.elim c c) :=
    fun o => o.elim (cupState cup) fun p => mulState (x p.1) (S.mirror cup (x p.2))
  let z : Option (Fin m × Fin m) → ℂ := fun o => o.elim (-1) fun p => ⅟H p.2 p.1
  have hcross : ∀ i j, S.pair (mulState (x i) (S.mirror cup (x j))) (cupState cup) = H i j :=
    fun i j => S.pair_mulState_mirror hcup _ _
  have hcross' : ∀ i j, S.pair (cupState cup) (mulState (x i) (S.mirror cup (x j))) = H j i := by
    intro i j
    rw [← S.conj_pair, hcross]
    exact S.conj_pair _ _
  have hsq : ∀ i j k l, S.pair (mulState (x i) (S.mirror cup (x j)))
      (mulState (x k) (S.mirror cup (x l))) = H i k * H l j := by
    intro i j k l
    rw [S.pair_mulState, S.pair_mirror hcup]
    rfl
  have hone : ∀ A B : Matrix (Fin m) (Fin m) ℂ, A * B = 1 →
      ∑ p : Fin m × Fin m, A p.1 p.2 * B p.2 p.1 = m := by
    intro A B h
    rw [Fintype.sum_prod_type]
    simpa [Matrix.trace, Matrix.mul_apply] using congrArg Matrix.trace h
  have h1 : ∑ p : Fin m × Fin m, ⅟H p.2 p.1 * H p.1 p.2 = m :=
    (Finset.sum_congr rfl fun p _ => mul_comm _ _).trans (hone H (⅟H) (mul_invOf_self H))
  have h2 : ∀ k l, ∑ p : Fin m × Fin m, ⅟H p.2 p.1 * (H p.1 k * H l p.2) = H l k := by
    intro k l
    conv_rhs => rw [show H = H * ⅟H * H by rw [mul_invOf_self, one_mul]]
    rw [Fintype.sum_prod_type, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have htot : ∑ o, ∑ o', z o * conj (z o') * S.pair (w o) (w o') =
      (Fintype.card (Index S.dim c) : ℂ) - m := by
    have hd : S.pair (cupState cup) (cupState cup) = Fintype.card (Index S.dim c) := by
      rw [S.pair_eq_pairing hpair hpair, pairing_apply, ← Finset.card_univ, Finset.card_eq_sum_ones,
        Nat.cast_sum, Nat.cast_one]
      refine (Fintype.sum_of_injective (fun K : Index S.dim c => show Index S.dim (Sum.elim c c) from
        fun l => match l with | .inl a => K a | .inr a => K a)
        (fun K K' e => funext fun a => congrFun e (Sum.inl a)) _ _ (fun J hJ => ?_) fun K => ?_).symm
      · refine mul_eq_zero_of_left (if_neg fun hc => hJ ⟨fun a => J (Sum.inl a), funext ?_⟩) _
        rintro (a | a)
        · rfl
        · exact Fin.ext (hc (Sum.inl a)).symm
      · have h : matchTensor S.dim (Sum.elim c c) Sum.swap (show Index S.dim (Sum.elim c c) from
            fun l => match l with | .inl a => K a | .inr a => K a) = 1 :=
          if_pos (by rintro (a | a) <;> rfl)
        rw [h, one_mul]
    have e2 : ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
        ⅟H p.2 p.1 * conj (⅟H q.2 q.1) * (H p.1 q.1 * H q.2 p.2) = m := by
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hone (⅟H) H (invOf_mul_self H))
      rw [hHerm, ← h2 q.1 q.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [Fintype.sum_option, z, w, Option.elim_none, Option.elim_some, map_neg, map_one,
      hcross, hcross', hsq, hd, Finset.sum_add_distrib, neg_mul, mul_neg, one_mul, mul_one,
      Finset.sum_neg_distrib]
    have e1 : ∑ q : Fin m × Fin m, conj (⅟H q.2 q.1) * H q.2 q.1 = m :=
      (Finset.sum_congr rfl fun q _ => by rw [hHerm]).trans (hone (⅟H) H (invOf_mul_self H))
    rw [h1, e1, e2]
    ring
  have h := S.re_sum_pair_nonneg w z
  rw [htot, Complex.sub_re, Complex.natCast_re, Complex.natCast_re, sub_nonneg] at h
  exact_mod_cast h

/-- The states of a family are spanned by finitely many. -/
theorem exists_finite_spanning {L : Type} [Fintype L] (c : L → G) :
    ∃ (t : ℕ) (b : Fin t → State X c), ∀ x : State X c, ∃ β : Fin t → ℂ,
      S.Vanishes (Fin.cons x b) (Fin.cons (-1) β) := by
  classical
  let P : ℕ → Prop := fun m => ∃ x : Fin m → State X c, LinearIndependent ℂ fun i => S.pair (x i)
  let d := Fintype.card (Index S.dim c)
  obtain ⟨b, hb⟩ : P (Nat.findGreatest P d) :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le d) ⟨Fin.elim0, linearIndependent_empty_type⟩
  refine ⟨Nat.findGreatest P d, b, fun x => ?_⟩
  have hmem : S.pair x ∈ Submodule.span ℂ (Set.range fun i => S.pair (b i)) := by
    by_contra hx
    have hP : P (Nat.findGreatest P d + 1) := ⟨Fin.cons x b, by
      have e : (fun i => S.pair ((Fin.cons x b : Fin _ → State X c) i)) =
          Fin.cons (S.pair x) fun i => S.pair (b i) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [e, linearIndependent_finCons]
      exact ⟨hb, hx⟩⟩
    obtain ⟨y, hy⟩ := hP
    exact (Nat.lt_irrefl _ (Nat.le_findGreatest (P := P) (S.card_le_of_linearIndependent hy)
      ⟨y, hy⟩ : Nat.findGreatest P d + 1 ≤ Nat.findGreatest P d)).elim
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨β, fun z => ?_⟩
  have h := congrFun hβ z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simp [Fin.sum_univ_succ, h]

/-- Countably many states span all states up to vanishing combinations. -/
theorem exists_countable_spanning [Countable G] :
    ∃ B : Set (Generator X), B.Countable ∧ ∀ v : Generator X,
      ∃ (t : ℕ) (b : Fin t → State X v.colour) (β : Fin t → ℂ),
        (∀ j, (⟨v.arity, v.colour, b j⟩ : Generator X) ∈ B) ∧
          S.Vanishes (Fin.cons v.state b) (Fin.cons (-1) β) := by
  choose t b hb using fun w : Σ N, Fin N → G => S.exists_finite_spanning w.2
  refine ⟨⋃ w, Set.range fun j => ⟨w.1, w.2, b w j⟩,
    Set.countable_iUnion fun w => Set.countable_range _, fun v => ?_⟩
  obtain ⟨β, hβ⟩ := hb ⟨v.arity, v.colour⟩ v.state
  exact ⟨t _, b _, β, fun j => Set.mem_iUnion.2 ⟨⟨v.arity, v.colour⟩, j, rfl⟩, hβ⟩

end Seed

end TensorReconstruction
