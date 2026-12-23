/-
The contraction of the Čech chains of a family of pieces of a module by a finite partition.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Fin.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Čech chains and their contraction

A chain of length `p` is a finitely supported function from `(p + 1)`-tuples of indices to a
module.  Linear maps `L j` with sum the identity on the values of a chain contract it: every cycle
is the boundary of its image under `Cech.contraction`, and `L j` puts the values into the piece of
`j`.

## Main results

* `Cech.boundary_boundary`
* `Cech.boundary_contraction_add`, `Cech.exists_boundary_eq`
* `Cech.exists_augmentation_eq`
-/

noncomputable section

namespace Cech

variable {R ι V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {p : ℕ}

/-- Čech chains of length `p`. -/
abbrev Chain (ι V : Type*) [AddCommGroup V] (p : ℕ) : Type _ := (Fin (p + 1) → ι) →₀ V

variable (R) in
/-- The boundary: the alternating sum of the omissions of an index. -/
def boundary (p : ℕ) : Chain ι V (p + 1) →ₗ[R] Chain ι V p :=
  Finsupp.lsum R fun J => ∑ i : Fin (p + 2),
    ((-1 : R) ^ (i : ℕ)) • Finsupp.lsingle (J ∘ Fin.succAbove i)

variable (R) in
/-- The augmentation: the sum of the values. -/
def augmentation : Chain ι V 0 →ₗ[R] V := Finsupp.lsum R fun _ => LinearMap.id

/-- The contraction by the linear maps `L j`, `j ∈ t`: an index is put in front. -/
def contraction (t : Finset ι) (L : ι → V →ₗ[R] V) (p : ℕ) : Chain ι V p →ₗ[R] Chain ι V (p + 1) :=
  Finsupp.lsum R fun J => ∑ j ∈ t, (Finsupp.lsingle (Fin.cons j J)).comp (L j)

/-- The boundary of a chain at one tuple. -/
theorem boundary_single (J : Fin (p + 2) → ι) (a : V) :
    boundary R p (Finsupp.single J a) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ (i : ℕ)) • Finsupp.single (J ∘ Fin.succAbove i) a := by
  simp [boundary]

/-- The contraction of a chain at one tuple. -/
theorem contraction_single (t : Finset ι) (L : ι → V →ₗ[R] V) (J : Fin (p + 1) → ι) (a : V) :
    contraction t L p (Finsupp.single J a) = ∑ j ∈ t, Finsupp.single (Fin.cons j J) (L j a) := by
  simp [contraction]

/-- Omitting the index put in front gives the tuple back. -/
theorem cons_comp_succAbove_zero (j : ι) (J : Fin (p + 1) → ι) :
    (Fin.cons j J : Fin (p + 2) → ι) ∘ Fin.succAbove 0 = J :=
  funext fun i => by simp

/-- Omitting a later index commutes with putting one in front. -/
theorem cons_comp_succAbove_succ (j : ι) (J : Fin (p + 2) → ι) (i : Fin (p + 2)) :
    (Fin.cons j J : Fin (p + 3) → ι) ∘ Fin.succAbove i.succ =
      Fin.cons j (J ∘ Fin.succAbove i) :=
  funext fun k => Fin.cases (by simp) (fun k => by simp [Fin.succ_succAbove_succ]) k

/-- **The contraction identity** on chains whose values the maps `L j` decompose. -/
theorem boundary_contraction_add (t : Finset ι) (L : ι → V →ₗ[R] V) (f : Chain ι V (p + 1))
    (hL : ∀ J ∈ f.support, ∑ j ∈ t, L j (f J) = f J) :
    boundary R (p + 1) (contraction t L (p + 1) f) + contraction t L p (boundary R p f) = f := by
  classical
  conv_lhs => rw [← f.sum_single]
  conv_rhs => rw [← f.sum_single]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have h0 : Finsupp.single J (f J) = ∑ j ∈ t, Finsupp.single J (L j (f J)) := by
    rw [← Finsupp.single_finsetSum, hL J hJ]
  simp only [contraction_single, boundary_single, map_sum, map_smul, Finset.smul_sum]
  conv_rhs => rw [h0]
  rw [Finset.sum_comm (γ := Fin (p + 2)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_succ (n := p + 2)]
  simp only [Fin.val_zero, pow_zero, one_smul, cons_comp_succAbove_zero, cons_comp_succAbove_succ,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  abel

/-- **Cycles are boundaries**, with values in the pieces the maps `L j` land in: if the maps
decompose the values of a cycle `f`, it is the boundary of its contraction. -/
theorem boundary_contraction (t : Finset ι) (L : ι → V →ₗ[R] V) (f : Chain ι V (p + 1))
    (hL : ∀ J ∈ f.support, ∑ j ∈ t, L j (f J) = f J) (hf : boundary R p f = 0) :
    boundary R (p + 1) (contraction t L (p + 1) f) = f := by
  simpa [hf] using boundary_contraction_add t L f hL

/-- A cycle of length zero is the boundary of its contraction. -/
theorem boundary_contraction_zero (t : Finset ι) (L : ι → V →ₗ[R] V) (f : Chain ι V 0)
    (hL : ∀ J ∈ f.support, ∑ j ∈ t, L j (f J) = f J) (hf : augmentation R f = 0) :
    boundary R 0 (contraction t L 0 f) = f := by
  classical
  have h1 : ∀ j ∈ t, ∑ J ∈ f.support,
      Finsupp.single (fun _ : Fin 1 => j) (L j (f J)) = (0 : Chain ι V 0) := fun j _ => by
    rw [← Finsupp.single_finsetSum, ← map_sum,
      show (∑ J ∈ f.support, f J) = augmentation R f by simp [augmentation, Finsupp.sum], hf,
      map_zero, Finsupp.single_zero]
  conv_lhs => rw [← f.sum_single]
  conv_rhs => rw [← f.sum_single]
  simp only [Finsupp.sum, map_sum, contraction_single, boundary_single]
  have e : ∀ J ∈ f.support, (∑ j ∈ t, ∑ i : Fin 2, ((-1 : R) ^ (i : ℕ)) •
      Finsupp.single ((Fin.cons j J : Fin 2 → ι) ∘ Fin.succAbove i) (L j (f J))) =
      Finsupp.single J (f J) - ∑ j ∈ t, Finsupp.single (fun _ : Fin 1 => j) (L j (f J)) := by
    intro J hJ
    have h0 : Finsupp.single J (f J) = ∑ j ∈ t, Finsupp.single J (L j (f J)) := by
      rw [← Finsupp.single_finsetSum, hL J hJ]
    rw [h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (Fin.cons j J : Fin 2 → ι) ∘ Fin.succAbove (Fin.succ 0) = fun _ => j :=
      funext fun i => by rw [Subsingleton.elim i 0]; simp
    rw [Fin.sum_univ_two, ← Fin.succ_zero_eq_one', cons_comp_succAbove_zero, hc]
    simp [sub_eq_add_neg]
  have h2 : ∑ J ∈ f.support, ∑ j ∈ t,
      Finsupp.single (fun _ : Fin 1 => j) (L j (f J)) = (0 : Chain ι V 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero h1
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h2, sub_zero]

/-- The boundary followed by the augmentation is zero. -/
theorem augmentation_boundary (f : Chain ι V 1) :
    augmentation R (boundary R 0 f) = 0 := by
  classical
  conv_lhs => rw [← f.sum_single]
  have h : ∀ (J : Fin 1 → ι) (a : V), augmentation R (Finsupp.single J a) = a := fun J a => by
    simp [augmentation]
  simp [Finsupp.sum, boundary_single, Fin.sum_univ_two, h]

/-- The boundary squares to zero. -/
theorem boundary_boundary (f : Chain ι V (p + 2)) :
    boundary R p (boundary R (p + 1) f) = 0 := by
  classical
  conv_lhs => rw [← f.sum_single]
  simp only [Finsupp.sum, map_sum, boundary_single, map_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [← Finset.sum_product']
  -- the pairs of omissions cancel in twos
  refine Finset.sum_ninvolution (fun q : Fin (p + 3) × Fin (p + 2) =>
    (q.1.succAbove q.2, q.2.predAbove q.1)) (fun q => ?_) (fun q _ h => ?_)
    (fun q => Finset.mem_univ _) fun q => ?_
  · dsimp only
    rw [show ((J ∘ Fin.succAbove (q.1.succAbove q.2)) ∘ Fin.succAbove (q.2.predAbove q.1)) =
      (J ∘ Fin.succAbove q.1) ∘ Fin.succAbove q.2 from funext fun k => congrArg J
        (Fin.succAbove_succAbove_succAbove_predAbove q.1 q.2 k), ← add_smul, ← pow_add, ← pow_add]
    have := Fin.neg_one_pow_succAbove_add_predAbove (R := R) q.1 q.2
    rw [this]
    simp [pow_add]
  · exact Fin.succAbove_ne q.1 q.2 (congrArg Prod.fst h)
  · exact Prod.ext (Fin.succAbove_succAbove_predAbove q.1 q.2)
      (Fin.predAbove_predAbove_succAbove q.1 q.2)

end Cech
