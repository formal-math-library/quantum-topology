/-
The two sides of a sum over bipartite graphs.
-/
import Canon.Lemmas.Combinatorics.BipartiteGraphSum
import Mathlib.Data.List.Permutation
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Multiset.Filter

/-!
# The two sides of a sum over bipartite graphs

Once the data of the edges are fixed, the sum over graphs is a product of two independent sums,
one for each side: over the ways to distribute the incident values among the vertices.

## Main definitions

* `BipartiteGraphSum.sideSum`: the sum over the distributions of a family of values among
  vertices, divided by the factorials.

## Main results

* `BipartiteGraphSum.coeff_allSeries_eq_sum`: the factorisation.
* `BipartiteGraphSum.coeff_zero_allSeries`: without edges there is one side.
* `BipartiteGraphSum.coeff_zero_connectedSeries`: a connected graph without edges is one vertex.
-/

noncomputable section

open Finset

namespace BipartiteGraphSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {α γ D : Type*}

/-- The sum over the distributions of a family of values among vertices, each weighted by the
values it receives, divided by the factorial of the number of vertices. -/
def sideSum {X : Type*} [Fintype X] (φ : Multiset γ → R) (w : X → γ) : R :=
  letI := Classical.decEq X
  ∑ a ∈ range (Fintype.card X + 1), algebraMap ℚ R (a.factorial : ℚ)⁻¹ *
    ∑ f : X → Fin a, ∏ v : Fin a, φ (legsAt w f v)

/-- The sum over distributions, whatever the test of equality of labels. -/
theorem sideSum_eq {X : Type*} [Fintype X] [DecidableEq X] (φ : Multiset γ → R) (w : X → γ) :
    sideSum φ w = ∑ a ∈ range (Fintype.card X + 1), algebraMap ℚ R (a.factorial : ℚ)⁻¹ *
      ∑ f : X → Fin a, ∏ v : Fin a, φ (legsAt w f v) := by
  rw [sideSum]
  congr!

/-- A distribution of a sum of two families is a pair of distributions. -/
theorem legsAt_sum {X Y V : Type*} [Fintype X] [Fintype Y] (w : X → α) (d : Y → D) (f : X → V)
    (g : Y → V) (v : V) :
    legsAt (Sum.map w d) (Sum.elim f g) v =
      (legsAt w f v).map Sum.inl + (legsAt d g v).map Sum.inr := by
  classical
  simp only [legsAt, Multiset.map_map]
  rw [show (univ.filter fun x => Sum.elim f g x = v) =
      (univ.filter fun x => f x = v).disjSum (univ.filter fun y => g y = v) by
    ext (x | y) <;> simp]
  rw [Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- Discarding every value. -/
theorem filterMap_none {β : Type*} (M : Multiset γ) :
    M.filterMap (fun _ => (none : Option β)) = 0 := by
  induction M using Multiset.induction <;> simp [*]

/-- The left values of a mixed family. -/
theorem filterMap_getLeft_add (M : Multiset α) (N : Multiset D) :
    (M.map Sum.inl + N.map Sum.inr : Multiset (α ⊕ D)).filterMap Sum.getLeft? = M := by
  rw [Multiset.filterMap_add, Multiset.filterMap_map, Multiset.filterMap_map]
  simp [Function.comp_def, Multiset.filterMap_some, filterMap_none]

/-- The right values of a mixed family. -/
theorem filterMap_getRight_add (M : Multiset α) (N : Multiset D) :
    (M.map Sum.inl + N.map Sum.inr : Multiset (α ⊕ D)).filterMap Sum.getRight? = N := by
  rw [Multiset.filterMap_add, Multiset.filterMap_map, Multiset.filterMap_map]
  simp [Function.comp_def, Multiset.filterMap_some, filterMap_none]

/-- A weight of a vertex as a function of the mixed values. -/
def mixedWeight (φ : Multiset α → Multiset D → R) (M : Multiset (α ⊕ D)) : R :=
  φ (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?)

variable [Fintype D] {L : Type*} [Fintype L]
variable (φ : Multiset α → Multiset D → R) (ψ : Multiset D → R) (ε : D → R)

/-- **The factorisation**: with the data of the edges fixed the two sides are independent. -/
theorem coeff_allSeries_eq_sum (w : L → α) (e : ℕ) :
    PowerSeries.coeff e (allSeries φ ψ ε w) = algebraMap ℚ R (e.factorial : ℚ)⁻¹ *
      ∑ d : Fin e → D, (∏ x, ε (d x)) *
        (sideSum (mixedWeight φ) (Sum.map w d) * sideSum ψ d) := by
  classical
  have key : ∀ a b : ℕ, labelledSum φ ψ ε (E := Fin e) (A := Fin a) (B := Fin b) w =
      ∑ d : Fin e → D, (∏ x, ε (d x)) *
        ((∑ f : L ⊕ Fin e → Fin a, ∏ v, mixedWeight φ (legsAt (Sum.map w d) f v)) *
          ∑ g : Fin e → Fin b, ∏ u, ψ (legsAt d g u)) := fun a b => by
    rw [labelledSum]
    let K : (Fin e → D) × (L ⊕ Fin e → Fin a) × (Fin e → Fin b) →
        Graph L (Fin e) (Fin a) (Fin b) D :=
      fun t => ⟨fun x => t.2.1 (.inl x), fun x => t.2.1 (.inr x), t.2.2, t.1⟩
    have hK : Function.Bijective K := by
      refine ⟨fun t t' h => ?_, fun G => ⟨(G.deg, Sum.elim G.leg G.src, G.tgt), rfl⟩⟩
      simp only [K, Graph.mk.injEq] at h
      exact Prod.ext h.2.2.2 (Prod.ext (funext fun x => by
        cases x with
        | inl x => exact congrFun h.1 x
        | inr x => exact congrFun h.2.1 x) h.2.2.1)
    rw [← hK.sum_comp]
    simp only [Fintype.sum_prod_type, weight, K]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_comm]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (prod_congr rfl fun v _ => ?_) rfl)
    conv_rhs => rw [← Sum.elim_comp_inl_inr f]
    rw [legsAt_sum, mixedWeight, filterMap_getLeft_add, filterMap_getRight_add]
    rfl
  simp only [allSeries, PowerSeries.coeff_mk, allCoeff, key, sideSum_eq, Fintype.card_sum,
    Fintype.card_fin, symFactor, mul_inv, map_mul]
  rw [mul_sum (univ : Finset (Fin e → D))]
  symm
  refine (sum_congr rfl fun d _ => ?_).trans sum_comm_cycle.symm |>.trans
    (sum_congr rfl fun a _ => sum_congr rfl fun b _ => (mul_sum _ _ _).symm)
  rw [sum_mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

/-- Without edges there is only the first side. -/
theorem coeff_zero_allSeries (w : L → α) :
    PowerSeries.coeff 0 (allSeries φ ψ ε w) = sideSum (fun M => φ M 0) w := by
  classical
  rw [coeff_allSeries_eq_sum, Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one, inv_one,
    map_one, one_mul, univ_eq_empty, prod_empty, one_mul]
  have h : sideSum ψ (default : Fin 0 → D) = 1 := by simp [sideSum]
  rw [h, mul_one]
  simp only [sideSum_eq]
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  refine Fintype.sum_equiv ((Equiv.sumEmpty L (Fin 0)).arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  refine prod_congr rfl fun v _ => ?_
  rw [← Sum.elim_comp_inl_inr f, legsAt_sum, mixedWeight, filterMap_getLeft_add,
    filterMap_getRight_add]
  simp [legsAt]

variable {φ ψ} in
/-- A connected graph without edges is a single vertex. -/
theorem coeff_zero_connectedSeries [DecidableEq L] (i : L) (w : L → α) :
    PowerSeries.coeff 0 (connectedSeries φ ψ ε i w) = φ ((univ : Finset L).val.map w) 0 := by
  classical
  simp only [connectedSeries, PowerSeries.coeff_mk, zero_add, range_one, sum_singleton]
  rw [sum_eq_single 1 (fun a _ ha => ?_) (fun h => absurd (by
    simp [Fintype.card_pos_iff.2 ⟨i⟩]) h)]
  · simp only [connectedCoeff, symFactor, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      mul_one, inv_one, map_one, one_mul, connectedSum]
    let G₀ : Graph L (Fin 0) (Fin 1) (Fin 0) D := ⟨fun _ => 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    have : Subsingleton (Graph L (Fin 0) (Fin 1) (Fin 0) D) := graphEquivProd.subsingleton
    rw [sum_eq_single G₀ (fun G _ h => absurd (Subsingleton.elim _ _) h) fun h =>
      absurd (mem_filter.2 ⟨mem_univ _, fun S T _ hi => ⟨Set.eq_univ_of_forall fun x =>
        Subsingleton.elim (G₀.leg i) x ▸ hi, Subsingleton.elim _ _⟩⟩) h]
    simp [weight, legsAt, G₀]
  · rw [connectedCoeff, connectedSum, sum_eq_zero, mul_zero]
    intro G hG
    obtain ⟨h, -⟩ := (mem_filter.1 hG).2 {G.leg i} ∅ (fun x => x.elim0) rfl
    have hcard : Fintype.card (Fin a) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨G.leg i, fun v => Set.eq_univ_iff_forall.1 h v⟩
    exact absurd (by simpa using hcard) ha

end BipartiteGraphSum
