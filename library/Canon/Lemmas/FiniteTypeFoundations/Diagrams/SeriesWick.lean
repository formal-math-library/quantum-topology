import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianWick
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Gaussian gluing of series

A series with no strut between two glued colours is glued in pairs with weights degree by degree:
a term of the result needs only a truncation of the series.

## Main definitions and results

* `JacobiSeries.wick w P`: the gluing.
* `JacobiSeries.component_wick`: its terms.
* `JacobiSeries.component_wick_mul`: the terms of the gluing of a product.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C S : Type}

namespace DiagramSpace

/-- Truncating the factors of a product first does not change its truncation. -/
theorem degreeTrunc_mul_degreeTrunc (N : ℕ) (x y : DiagramSpace k C) :
    degreeTrunc k C N (degreeTrunc k C N x * degreeTrunc k C N y) =
      degreeTrunc k C N (x * y) := by
  have h : ∀ i < N, ∀ z : DiagramSpace k C, degreeProj i (degreeTrunc k C N z) = degreeProj i z := by
    intro i hi z
    simp only [degreeTrunc, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single i]
    · exact degreeProj_eq_self (degreeProj_mem i z)
    · exact fun j _ hj => degreeProj_eq_zero hj (degreeProj_mem j z)
    · exact fun hn => absurd (Finset.mem_range.mpr hi) hn
  simp only [degreeTrunc, LinearMap.sum_apply] at h ⊢
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [degreeProj_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [h p.1 (by omega), h p.2 (by omega)]

variable [Algebra ℚ k] [Fintype S] (w : Sym2 S → k)

/-- **Only bounded degrees contribute** to the gluing of a diagram without struts between glued
colours. -/
theorem degreeProj_wick_degreeTrunc {N n : ℕ} (hN : 4 * n < N) {x : DiagramSpace k (C ⊕ S)}
    (hx : x ∈ substantialPart k (Set.range Sum.inr)) :
    degreeProj n (wick 0 w (degreeTrunc k _ N x)) = degreeProj n (wick 0 w x) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, l, G, c, hG, rfl⟩ := hx
    rw [degreeTrunc_of]
    split_ifs with h
    · rfl
    · rw [map_zero, map_zero]
      set K := v + l + 1 with hK
      have hself : degreeTrunc k _ K (of k G c) = of k G c := by
        rw [degreeTrunc_of, if_pos (by simp only [Fintype.card_fin]; omega)]
      rw [← hself, ← pairing_expQuad w le_rfl, hself, degreeProj_recolour]
      rw [show degreeProj n (pairing k C Empty S (of k G c)
          (recolour k Sum.inr (expQuad w K))) = 0 from
        LinearMap.congr_fun (f := (degreeProj n).comp (pairing k C Empty S (of k G c))) (g := 0)
          (hom_ext fun m M _ _ H d => degreeProj_pairing_of G H hG (Or.inl (by omega))) _,
        map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]

end DiagramSpace

namespace JacobiSeries

variable [Algebra ℚ k] [Fintype S] (w : Sym2 S → k)

/-- Half of a weight of pairs, as a matrix. -/
def halfWeight : Matrix S S k :=
  Matrix.of fun i j => algebraMap ℚ k (1 / 2) * w s(i, j)

/-- A series glued in pairs along the colours in `S` with the weights `w`. -/
def wick (P : JacobiSeries k (C ⊕ S)) : JacobiSeries k C :=
  recolour k (Sum.elim id Empty.elim)
    (pairing k C Empty S P (recolour k Sum.inr (expStruts k (halfWeight w))))

/-- The truncations of the exponential of half the struts of a weight. -/
theorem truncation_expStruts_halfWeight (M : ℕ) :
    truncation (expStruts k (halfWeight w)) M = DiagramSpace.expQuad w M := by
  simp only [truncation, DiagramSpace.expQuad, expStruts]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq : DiagramSpace.strutsOfMatrix k (halfWeight w) =
      algebraMap ℚ k (1 / 2) • DiagramSpace.quadStruts w := by
    simp only [DiagramSpace.strutsOfMatrix, DiagramSpace.quadStruts, Finset.smul_sum, smul_smul,
      halfWeight, Matrix.of_apply]
  rw [component_exp_ofHomogeneous]
  simp only
  rw [hq, smul_pow, smul_smul, ← map_pow, ← map_mul]
  congr 2
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, one_div, mul_inv, mul_comm]

variable {P : JacobiSeries k (C ⊕ S)}

/-- **A term of a gluing** is that of the gluing of any long enough truncation. -/
theorem component_wick (hP : P ∈ substantial k (Set.range Sum.inr)) {n M : ℕ} (hM : 4 * n < M) :
    GradedCompletion.component _ n (wick w P) =
      DiagramSpace.degreeProj n (DiagramSpace.wick 0 w (truncation P M)) := by
  rw [wick, recolour, GradedCompletion.component_map, component_pairing_of_lt _ hP hM,
    truncation_recolour, truncation_expStruts_halfWeight, ← DiagramSpace.degreeProj_recolour]
  have h := DiagramSpace.pairing_expQuad w (le_refl M) (truncation P M)
  rw [degreeTrunc_truncation P le_rfl] at h
  rw [h]

/-- A term of the gluing of a product from truncations of the factors, the first of any length
beyond the bound. -/
theorem component_wick_mul {E : JacobiSeries k (C ⊕ S)}
    (hE : E ∈ substantial k (Set.range Sum.inr)) (hP : P ∈ substantial k (Set.range Sum.inr))
    {n N K : ℕ} (hK : 4 * n < K) (hN : K ≤ N) :
    GradedCompletion.component _ n (wick w (E * P)) = DiagramSpace.degreeProj n
      (DiagramSpace.wick 0 w (truncation E N * truncation P K)) := by
  rw [component_wick w (mul_mem_substantial hE hP) hK, truncation_mul,
    ← DiagramSpace.degreeTrunc_mul_degreeTrunc K (truncation E K),
    degreeTrunc_truncation E le_rfl, degreeTrunc_truncation P le_rfl,
    ← DiagramSpace.degreeProj_wick_degreeTrunc w hK
      (DiagramSpace.mul_mem_substantialPart (truncation_mem_substantialPart hE N)
        (truncation_mem_substantialPart hP K)),
    ← DiagramSpace.degreeTrunc_mul_degreeTrunc K (truncation E N),
    degreeTrunc_truncation E hN, degreeTrunc_truncation P le_rfl]

end JacobiSeries

end FiniteTypeFoundations

end
