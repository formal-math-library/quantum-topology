/-
Chains attached to a plumbing graph: trees, and the first homology of the surgery.
-/
import Canon.Lemmas.Checks.Plumbing.StarShaped
import Canon.Lemmas.GukovManolescu.SeifertFraming

/-!
# Chains attached to a plumbing graph

A tree with a chain attached is a tree.  A chain attached to a plumbing graph at a vertex performs a
rational surgery on the circle fibre over that vertex.  If the plumbed manifold is an integral
homology sphere, the first homology of the surgery with the coefficient `p / r`, in lowest terms and
from the Seifert longitude, has order `|p|`, and the surgery with coefficient `∞` is an integral
homology sphere again.

## Main results

* `AttachedChain.isTree_attachChain`: a tree with a chain attached is a tree.
* `AttachedChain.det_attachChain`: the determinant of the linking matrix with a chain attached.
* `AttachedChain.natAbs_det_attachChain`: the order of the first homology of the surgery.
-/

open Matrix Plumbing

namespace Checks.AttachedChain

variable {s n : ℕ} (Γ : Graph s) (v : Fin s) (k : Fin (n + 1) → ℤ)

/-- **A tree with a chain attached is a tree.** -/
theorem isTree_attachChain (h : Γ.graph.IsTree) : (Γ.attachChain v k).graph.IsTree := by
  classical
  set G := (Γ.attachChain v k).graph with hG
  let f : Γ.graph →g G := ⟨Fin.castAdd (n + 1), fun hab ↦
    (Graph.adj_attachChain_castAdd_castAdd ..).2 hab⟩
  have hr (a) : G.Reachable (Fin.castAdd (n + 1) v) a := by
    refine Fin.addCases (fun a ↦ (h.connected.preconnected v a).map f) (fun j ↦ ?_) a
    induction j using Fin.induction with
    | zero => exact ((Graph.adj_attachChain_castAdd_natAdd ..).2 ⟨rfl, rfl⟩ : G.Adj _ _).reachable
    | succ j ih =>
      exact ih.trans (((Graph.adj_attachChain_natAdd_natAdd ..).2 (Or.inl (by simp)) :
        G.Adj _ _).reachable)
  have : Nonempty (Fin (s + (n + 1))) := ⟨Fin.castAdd (n + 1) v⟩
  refine SimpleGraph.isTree_iff_connected_and_card.2
    ⟨⟨fun a b ↦ (hr a).symm.trans (hr b)⟩, ?_⟩
  have hT := (SimpleGraph.isTree_iff_connected_and_card.1 h).2
  have hdeg {m : ℕ} (Δ : Graph m) : ∑ i, Δ.degree i = 2 * Nat.card Δ.graph.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Graph.degree, Set.ncard_eq_toFinset_card', SimpleGraph.degree, SimpleGraph.neighborFinset]
  have h1 := hdeg (Γ.attachChain v k)
  rw [Fin.sum_univ_add] at h1
  simp only [Graph.degree_attachChain_castAdd, Graph.degree_attachChain_natAdd,
    Finset.sum_add_distrib, hdeg Γ, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last _).ne] at h1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, if_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  simp only [Nat.card_fin, ← hG] at hT h1 ⊢
  omega

/-- A number added to the first entry of a matrix changes the determinant by the minor there. -/
theorem det_add_single {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (t : ℚ) :
    (A + single 0 0 t).det = A.det + t * (A.submatrix Fin.succ Fin.succ).det := by
  have h (j : Fin (m + 1)) : (A + single 0 0 t).submatrix Fin.succ j.succAbove =
      A.submatrix Fin.succ j.succAbove := by
    ext a b
    simp [single, (Fin.succ_ne_zero a).symm]
  rw [det_succ_row_zero, det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [h]
  simp [single, (Fin.succ_ne_zero _).symm]
  ring

/-- Changing all signs changes numerator and denominator by the parity of the length. -/
theorem chainPair_neg (l : List ℤ) :
    chainPair (l.map fun x ↦ -x) =
      ((-1) ^ l.length * (chainPair l).1, -(-1) ^ l.length * (chainPair l).2) := by
  induction l with
  | nil => simp [chainPair]
  | cons x l ih =>
    simp only [List.map_cons, chainPair, ih, List.length_cons, pow_succ, Prod.mk.injEq]
    constructor <;> ring

/-- The minor at the first vertex of a chain is the denominator of the continued fraction. -/
theorem det_chainBlock_succ :
    ((StarShaped.chainBlock k).submatrix Fin.succ Fin.succ).det =
      ((chainPair (List.ofFn k)).2 : ℚ) := by
  cases n with
  | zero => simp [chainPair]
  | succ n =>
    rw [List.ofFn_succ, chainPair, ← StarShaped.det_chainBlock]
    congr 1
    ext i j
    simp [StarShaped.chainBlock]

/-- **The linking matrix with a chain attached.**  Its determinant is `det M (P - R m)`, where
`P / R` is the continued fraction of the chain and `m = (M⁻¹)_{vv}` the Seifert framing. -/
theorem det_attachChain (hM : Γ.linkingMatrix.det ≠ 0) :
    ((Γ.attachChain v k).linkingMatrix.det : ℚ) =
      Γ.linkingMatrix.det * ((chainPair (List.ofFn k)).1 - (chainPair (List.ofFn k)).2 *
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v) := by
  have hdet : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 hM
  have hinv := ((isUnit_iff_isUnit_det _).2 (IsUnit.mk0 _ hdet)).neg
  have := hinv.invertible
  have hschur : (-single 0 v 1 : Matrix (Fin (n + 1)) (Fin s) ℚ) *
      ⅟(-Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)) *
      (-single v 0 1 : Matrix (Fin s) (Fin (n + 1)) ℚ) =
        -single 0 0 ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v) := by
    rw [invOf_eq_nonsing_inv, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hneg : (-Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ =
        -(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul _ (IsUnit.mk0 _ hdet)]
    rw [hneg]
    simp
  have hblock := congrArg det (StarShaped.submatrix_attachChain Γ v (-k))
  have hk : List.ofFn (-k) = (List.ofFn k).map fun x ↦ -x := by
    simp [List.map_ofFn, Function.comp_def]
  rw [neg_neg, det_submatrix_equiv_self, det_neg, ← Int.cast_det, det_fromBlocks₁₁, det_neg,
    ← Int.cast_det, Fintype.card_fin, Fintype.card_fin, hschur, sub_neg_eq_add, det_add_single,
    det_chainBlock_succ, StarShaped.det_chainBlock, hk, chainPair_neg, List.length_ofFn] at hblock
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hblock
  refine mul_left_cancel₀ (pow_ne_zero (s + (n + 1)) (by norm_num : (-1 : ℚ) ≠ 0)) ?_
  rw [hblock, pow_add]
  ring

/-- In an integral homology sphere the Seifert framing of a fibre is an integer. -/
theorem exists_int_inv (hM : IsUnit Γ.linkingMatrix.det) :
    ∃ m : ℤ, (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v = m := by
  refine ⟨Γ.linkingMatrix⁻¹ v v, ?_⟩
  have h : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ =
      Γ.linkingMatrix⁻¹.map (Int.cast : ℤ → ℚ) := by
    refine inv_eq_left_inv ?_
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [nonsing_inv_mul _ hM]
    simp
  rw [h, map_apply]

/-- **The order of the first homology of a surgery.**  Let the plumbed manifold be an integral
homology sphere.  The surgery on the fibre with the coefficient `c`, from the Seifert longitude, has
first homology of order `|p|`, where `c = p / r` in lowest terms. -/
theorem natAbs_det_attachChain (hM : IsUnit Γ.linkingMatrix.det) {c : ℚ}
    (hc : Γ.seifertCoefficient v k = (c : WithTop ℚ)) :
    (Γ.attachChain v k).linkingMatrix.det.natAbs = c.num.natAbs := by
  obtain ⟨m, hm⟩ := exists_int_inv Γ v hM
  rw [Γ.seifertCoefficient_eq_of_det_ne_zero hM.ne_zero] at hc
  split_ifs at hc with h0
  · exact absurd hc WithTop.top_ne_coe
  rw [WithTop.coe_eq_coe, hm, chainFraction] at hc
  have hdet := det_attachChain Γ v k hM.ne_zero
  rw [hm] at hdet
  have hcop : IsCoprime (chainPair (List.ofFn k)).1 (chainPair (List.ofFn k)).2 := by
    rw [StarShaped.chainPair_eq]
    exact Greene.isCoprime_num_den _
  generalize chainPair (List.ofFn k) = P at *
  obtain ⟨P, R⟩ := P
  have hR : (R : ℚ) ≠ 0 := Int.cast_ne_zero.2 h0
  have hN : IsCoprime (P - R * m) R := by
    rw [sub_eq_add_neg, ← mul_neg]
    exact hcop.add_mul_left_left _
  have hdet' : (Γ.attachChain v k).linkingMatrix.det = Γ.linkingMatrix.det * (P - R * m) := by
    exact_mod_cast hdet
  have hcross : c.num * R = (P - R * m) * c.den := by
    have h1 : c * R = P - R * m := by
      rw [← hc]
      field_simp
    have h2 := Rat.num_div_den c
    have h3 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c.den_ne_zero
    rw [div_eq_iff h3] at h2
    have h4 : (c.num : ℚ) * R = (P - R * m) * c.den := by
      rw [h2, ← h1]
      ring
    exact_mod_cast h4
  rw [hdet', Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hM, one_mul]
  refine Int.natAbs_eq_of_dvd_dvd ?_ ?_
  · exact hN.dvd_of_dvd_mul_right ⟨c.den, hcross⟩
  · exact (Rat.isCoprime_num_den c).dvd_of_dvd_mul_right ⟨R, hcross.symm⟩

/-- The surgery with the coefficient `∞` is an integral homology sphere again. -/
theorem natAbs_det_attachChain_top (hM : IsUnit Γ.linkingMatrix.det)
    (hc : Γ.seifertCoefficient v k = ⊤) : (Γ.attachChain v k).linkingMatrix.det.natAbs = 1 := by
  rw [Γ.seifertCoefficient_eq_of_det_ne_zero hM.ne_zero] at hc
  split_ifs at hc with h0
  · have hdet := det_attachChain Γ v k hM.ne_zero
    have hcop : IsCoprime (chainPair (List.ofFn k)).1 (chainPair (List.ofFn k)).2 := by
      rw [StarShaped.chainPair_eq]
      exact Greene.isCoprime_num_den _
    rw [h0, isCoprime_zero_right] at hcop
    rw [h0, Int.cast_zero, zero_mul, sub_zero, ← Int.cast_mul, Int.cast_inj] at hdet
    rw [hdet]
    exact Int.isUnit_iff_natAbs_eq.1 (hM.mul hcop)
  · exact absurd hc WithTop.coe_ne_top

end Checks.AttachedChain
