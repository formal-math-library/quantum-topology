/-
The exponential formula for sums over graphs with data on the edges.
-/
import Canon.Lemmas.Combinatorics.GraphSum.SetPartition
import Canon.Lemmas.SymmetricFunction.Exponential

/-!
# The exponential formula for graphs with edge data

An edge carries a datum in a finite type `D`, which gives its weight and the values of its flags.
The sum over all graphs with `e` edges, divided by `e!`, is the `e`-th coefficient of the
exponential of the sum over connected graphs.  With monomials as weights of the edges this holds
separately for every curve class.

## Main definitions

* `GraphSum.allEdges`: all graphs with a given number of edges.
* `GraphSum.connectedEdges`: the connected ones.

## Main results

* `GraphSum.natCast_mul_allEdges`: the recursion.
* `GraphSum.allEdges_eq_completeOfPowerSum`: the exponential formula.
-/

noncomputable section

open Finset SymmetricFunction

namespace GraphSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {A B D : Type*} [Fintype B]

/-- Connectedness from one edge is connectedness from every edge. -/
theorem IsConnectedFrom.of_edge [Nonempty B] {E V : Type*} {f : E → B → V} {i j : E}
    (h : IsConnectedFrom f i) : IsConnectedFrom f j := by
  intro S hc hj
  by_cases hi : ∀ b, f i b ∈ S
  · exact h S hc hi
  · obtain ⟨b, hb⟩ := not_forall.1 hi
    have hu := h Sᶜ (fun e c d hce hde => hce (hc e d c hde)) fun c hcS => hb (hc i c b hcS)
    obtain ⟨c⟩ := ‹Nonempty B›
    exact absurd (hj c) (Set.eq_univ_iff_forall.1 hu (f j c))

/-- The sum over connected graphs does not depend on the marked edge. -/
theorem connectedSum_eq_of_edge [Nonempty B] {E : Type*} [Fintype E] (φ : Multiset A → R)
    (i j : E) (w : E → B → A) : connectedSum φ i w = connectedSum φ j w := by
  classical
  refine sum_congr rfl fun a _ => congrArg _ (sum_congr ?_ fun _ _ => rfl)
  exact filter_congr fun f _ => ⟨fun h => h.of_edge, fun h => h.of_edge⟩

variable [Fintype D] (φ : Multiset A → R) (val : D → B → A) (ε : D → R)

/-- The sum over data on given edges and all graphs on them. -/
def dataSum (E : Type*) [Fintype E] [DecidableEq E] : R :=
  ∑ d : E → D, (∏ x, ε (d x)) * setPartitionSum φ fun h : E × B => val (d h.1) h.2

/-- The sum over data on given edges and connected graphs on them. -/
def connectedDataSum (E : Type*) [Fintype E] [DecidableEq E] (i : E) : R :=
  ∑ d : E → D, (∏ x, ε (d x)) * connectedSum φ i fun x => val (d x)

/-- **All graphs with `e` numbered edges**, divided by `e!`. -/
def allEdges (e : ℕ) : R :=
  invFactorial e * dataSum φ val ε (Fin e)

/-- **Connected graphs with `e` numbered edges**, divided by `e!`, none for `e = 0`. -/
def connectedEdges : ℕ → R
  | 0 => 0
  | e + 1 => invFactorial (e + 1) * connectedDataSum φ val ε (Fin (e + 1)) 0

/-- Relabelling edges. -/
theorem dataSum_congr {E E' : Type*} [Fintype E] [Fintype E'] [DecidableEq E] [DecidableEq E']
    (x : E ≃ E') : dataSum φ val ε E' = dataSum φ val ε E := by
  refine (Fintype.sum_equiv (x.arrowCongr (Equiv.refl D)) _ _ fun d => ?_).symm
  rw [← x.prod_comp, setPartitionSum_congr φ (x.prodCongr (Equiv.refl B))
    fun h : E' × B => val (x.arrowCongr (Equiv.refl D) d h.1) h.2]
  simp [Equiv.arrowCongr]

/-- Relabelling edges of connected graphs. -/
theorem connectedDataSum_congr {E E' : Type*} [Fintype E] [Fintype E'] [DecidableEq E]
    [DecidableEq E'] (x : E ≃ E') (i : E) :
    connectedDataSum φ val ε E' (x i) = connectedDataSum φ val ε E i := by
  refine (Fintype.sum_equiv (x.arrowCongr (Equiv.refl D)) _ _ fun d => ?_).symm
  rw [← x.prod_comp, connectedSum_congr φ x i fun y => val (x.arrowCongr (Equiv.refl D) d y)]
  simp [Equiv.arrowCongr]

variable {φ} [Nonempty B] (hφ : φ 0 = 0)

include hφ in
/-- The data of a component and of the other edges are independent. -/
theorem dataSum_eq_sum {E : Type*} [Fintype E] [DecidableEq E] (i : E) :
    dataSum φ val ε E = ∑ U : Finset E, if hi : i ∈ U then
      connectedDataSum φ val ε ↥U ⟨i, hi⟩ * dataSum φ val ε ↥Uᶜ else 0 := by
  classical
  rw [dataSum, sum_congr rfl fun d _ => by
    rw [setPartitionSum_eq_sum_connectedSum hφ i fun x => val (d x), mul_sum], sum_comm]
  refine Fintype.sum_congr _ _ fun U => ?_
  by_cases hi : i ∈ U
  swap
  · simp [hi]
  simp only [dif_pos hi, connectedDataSum, dataSum]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.piEquivPiSubtypeProd (· ∈ U) fun _ => D).trans
    ((Equiv.refl _).prodCongr ((Equiv.subtypeEquivRight fun x => (mem_compl.symm :
      ¬x ∈ U ↔ x ∈ Uᶜ)).arrowCongr (Equiv.refl D)))) _ _ fun d => ?_
  rw [← prod_mul_prod_compl U, ← prod_coe_sort U, ← prod_coe_sort Uᶜ, mul_mul_mul_comm]
  simp [Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr, Equiv.subtypeEquivRight,
    Equiv.subtypeEquiv, Function.comp_def]
  congr!

include hφ in
/-- **The recursion**: the number of edges of the component is the multiplicity of a mark. -/
theorem natCast_mul_allEdges (e : ℕ) :
    (e : R) * allEdges φ val ε e = ∑ p ∈ antidiagonal e,
      (p.1 : R) * connectedEdges φ val ε p.1 * allEdges φ val ε p.2 := by
  classical
  set C : ℕ → R := fun k => match k with
    | 0 => 0
    | k + 1 => connectedDataSum φ val ε (Fin (k + 1)) 0 with hC
  have hconn : ∀ k, connectedEdges φ val ε k = invFactorial k * C k := fun k => by
    cases k <;> simp [connectedEdges, hC]
  have key : (e : R) * dataSum φ val ε (Fin e) = ∑ U : Finset (Fin e),
      (U.card : R) * C U.card * dataSum φ val ε (Fin Uᶜ.card) := by
    calc (e : R) * dataSum φ val ε (Fin e)
        = ∑ i : Fin e, ∑ U : Finset (Fin e), if hi : i ∈ U then
            connectedDataSum φ val ε ↥U ⟨i, hi⟩ * dataSum φ val ε ↥Uᶜ else 0 := by
          simp only [← dataSum_eq_sum val ε hφ, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = _ := by
          rw [sum_comm]
          refine Fintype.sum_congr _ _ fun U => ?_
          rw [← sum_subset (subset_univ U) fun i _ hi => dif_neg hi,
            sum_congr rfl fun i hi => show _ = C U.card * dataSum φ val ε (Fin Uᶜ.card) from ?_,
            sum_const, nsmul_eq_mul, mul_assoc]
          rw [dif_pos hi, dataSum_congr φ val ε Uᶜ.equivFin.symm]
          refine congrArg (· * _) ?_
          obtain ⟨k, hk⟩ : ∃ k, U.card = k + 1 := ⟨U.card - 1, by
            have := card_pos.2 ⟨i, hi⟩; omega⟩
          set x : ↥U ≃ Fin (k + 1) := U.equivFin.trans (finCongr hk)
          rw [← connectedDataSum_congr φ val ε x ⟨i, hi⟩, hk]
          simp only [hC, connectedDataSum]
          exact sum_congr rfl fun d _ => congrArg _ (connectedSum_eq_of_edge φ _ _ _)
  rw [allEdges, mul_left_comm, key, sum_finset_eq_sum_antidiagonal e
    fun j k => (j : R) * C j * dataSum φ val ε (Fin k)]
  refine sum_congr rfl fun p _ => ?_
  rw [hconn, allEdges]
  ring

include hφ in
/-- **The exponential formula**: all graphs are the exponential of the connected ones. -/
theorem allEdges_eq_completeOfPowerSum (n : ℕ) :
    allEdges φ val ε n =
      completeOfPowerSum (fun k => (k : R) * connectedEdges φ val ε k) n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp [allEdges, dataSum, completeOfPowerSum, invFactorial, setPartitionSum_empty]
    | succ k =>
      have h := natCast_mul_allEdges val ε hφ (k + 1)
      rw [Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (i : R) * connectedEdges φ val ε i * allEdges φ val ε j),
        sum_range_succ' _ (k + 1), Nat.cast_zero, zero_mul, zero_mul, add_zero] at h
      have h' := succ_mul_completeOfPowerSum (fun k => (k : R) * connectedEdges φ val ε k) k
      rw [← Nat.cast_succ] at h'
      have hu : IsUnit ((k + 1 : ℕ) : R) := by
        rw [← map_natCast (algebraMap ℚ R)]
        exact (isUnit_iff_ne_zero.2 (by positivity)).map _
      refine hu.mul_left_cancel ?_
      rw [h, h']
      refine sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub_succ, ih (k - i) (by omega)]

end GraphSum
