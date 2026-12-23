/-
The state sum of the vector representation of types B, C and D is the invariant of a framed link.
-/
import Canon.Lemmas.SharedLemmasB.VectorWordTrace
import Canon.Lemmas.QuantumInvariant.LinkValueUnique

/-!
# The state sum of the vector representation and the invariant of a framed link

For a unit `s` that is not a root of unity and `q = (s ^ D) ^ scale`, with `D` the determinant of
the Cartan matrix, the state sum `YangBaxter.vectorFramedInvariant` on a braid word is the quantum
invariant of the framed link that closes the word, in the sense of `QuantumInvariant.IsLinkValue`:
the link invariant of the quantum group of `so_N` or `sp_N` with the vector representation on
every component.

## Main results

* `Checks.VectorLinkValue.vectorFramedInvariant_reverse`: the state sum of the reversed word.
* `Checks.VectorLinkValue.isHighestWeightSum_vector`: the vector representation is irreducible.
* `Checks.VectorLinkValue.isLinkValue_iff_eq_vectorFramedInvariant`: the comparison.
-/

open scoped Manifold Kronecker

open QuantumGroup QuantumInvariant Matrix FurtherTheory.ClassicalRMatrix YangBaxter

universe u

namespace Checks.VectorLinkValue

section Reverse

variable {K : Type*} [Field K] {N m : ℕ} {ε : ℤˣ} {q : K}

/-- The weights of the cup are not zero. -/
theorem vectorWeight_ne_zero (hq : q ≠ 0) (a : Fin N) : vectorWeight ε N q a ≠ 0 := by
  unfold vectorWeight
  split_ifs
  · exact one_ne_zero
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one (BMW.intCast_units_mul_self ε))
      (zpow_ne_zero _ hq)

/-- The vector braiding is conjugate to its transpose by the weights of the cup. -/
theorem vectorBraiding_mul_vectorWeight (hq : q ≠ 0) (p r : Fin N × Fin N) :
    vectorBraiding ε N q p r * (vectorWeight ε N q r.1 * vectorWeight ε N q r.2) =
      vectorWeight ε N q p.1 * vectorWeight ε N q p.2 * vectorBraiding ε N q r p := by
  obtain ⟨c, d⟩ := p
  obtain ⟨a, b⟩ := r
  have ha := vectorWeight_ne_zero (ε := ε) hq a
  simp only [vectorBraiding, Prod.mk.injEq, add_mul, mul_add, sub_mul, mul_sub]
  congr 1
  · congr 1
    · by_cases h : c = b ∧ d = a
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, if_true]
        rw [mul_comm, mul_comm (vectorWeight ε N q c)]
        congr 1
        rcases eq_or_ne c d with rfl | hcd
        · rfl
        · rw [if_neg hcd, if_neg hcd.symm]
          exact if_congr ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩ rfl rfl
      · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩, zero_mul, mul_zero]
    · by_cases h : (c = a ∧ d = b) ∧ a < b
      · obtain ⟨⟨rfl, rfl⟩, hlt⟩ := h
        rw [if_pos ⟨⟨rfl, rfl⟩, hlt⟩, mul_comm]
      · rw [if_neg h, if_neg fun h' => h ⟨⟨h'.1.1.symm, h'.1.2.symm⟩, by
          rw [h'.1.1, h'.1.2]; exact h'.2⟩, zero_mul, mul_zero]
  · by_cases h : b = a.rev ∧ c = d.rev ∧ a < d
    · obtain ⟨rfl, rfl, hlt⟩ := h
      rw [if_pos ⟨rfl, rfl, hlt⟩, if_pos ⟨by rw [Fin.rev_rev], by rw [Fin.rev_rev],
        Fin.rev_lt_rev.2 hlt⟩]
      have hd := vectorWeight_ne_zero (ε := ε) hq d.rev
      field_simp
    · rw [if_neg h, if_neg, zero_mul, mul_zero]
      rintro ⟨rfl, rfl, h3⟩
      exact h ⟨(Fin.rev_rev b).symm, (Fin.rev_rev c).symm, Fin.rev_lt_rev.2 h3⟩

/-- The transposed matrix of a word is the operator of the word for the transposed braiding. -/
theorem wordMatrix_transpose (c : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (w : List (Fin (m - 1) × Bool)) :
    (wordMatrix c c⁻¹ m w)ᵀ = IsLinkValue.wordOp cᵀ w := by
  induction w with
  | nil => rw [wordMatrix_nil, transpose_one]; rfl
  | cons l w ih =>
    rw [wordMatrix_cons, transpose_mul, ih, IsLinkValue.wordOp, ← transpose_nonsing_inv]
    congr 1
    obtain ⟨i, _ | _⟩ := l
    · exact siteOp_transpose i c⁻¹
    · exact siteOp_transpose i c

/-- The state sum of a braid word does not change when the word is reversed. -/
theorem vectorFramedInvariant_reverse (hq : q ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    vectorFramedInvariant ε N q m w.reverse = vectorFramedInvariant ε N q m w := by
  have h0 := fun a => vectorWeight_ne_zero (ε := ε) (N := N) hq a
  set c := vectorBraiding ε N q with hc
  set D := diagonal (vectorWeight ε N q)
  set D' := diagonal fun a => (vectorWeight ε N q a)⁻¹
  have h := tensorPow_mul_wordOp (n := m) (T := D) (T' := D') (c := cᵀ) (c' := c)
    (by simp [D, D', diagonal_mul_diagonal, h0]) (by simp [D, D', diagonal_mul_diagonal, h0])
    (by
      ext p r
      rw [diagonal_kronecker_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact (vectorBraiding_mul_vectorWeight hq p r).symm) w
  have hD : (tensorPow m D : Matrix (Fin m → Fin N) (Fin m → Fin N) K) =
      diagonal fun f => ∏ j, vectorWeight ε N q (f j) := by
    ext f g
    rcases eq_or_ne f g with rfl | hfg
    · simp [tensorPow, D]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hfg
      rw [diagonal_apply_ne _ hfg]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (diagonal_apply_ne _ hj)
  refine Finset.sum_congr rfl fun f _ => congrArg (· * _) ?_
  have e := congrFun (congrFun h f) f
  rw [hD, diagonal_mul, mul_diagonal, mul_comm, ← wordMatrix_transpose, transpose_apply] at e
  rw [SharedLemmasB.wordMatrix_eq_wordOp, List.reverse_reverse]
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => h0 _) e).symm

end Reverse

open ClassicalSeries (A)

variable {K : Type u} [Field K] {S : ClassicalSeries} {n : ℕ} {s : Kˣ}

/-- The highest weight is dominant. -/
theorem coordinate_last_nonneg (hS : S ≠ A) {top : Fin (S.dim n)}
    (htop : (top : ℕ) + 1 = S.dim n) (i : Fin (S.rank n)) : 0 ≤ coordinate S n top i := by
  refine Int.ediv_nonneg ?_ (Int.natCast_nonneg _)
  refine mul_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg fun l _ => ?_)
  have h2 := ClassicalSeries.two_mul_le_dim (n := n) hS
  have hl := l.isLt
  have hi := ClassicalSeries.lt_of_rankIndex hS i
  have hw : S.vectorWeight n top l = if (l : ℕ) = 0 then 1 else 0 := by
    simp only [ClassicalSeries.vectorWeight, Fin.val_rev]
    rw [if_neg (show ¬(S ≠ A ∧ (l : ℕ) = top) by rintro ⟨-, h⟩; omega), sub_zero]
    exact if_congr (by omega) rfl rfl
  rw [hw]
  split_ifs with h0
  · rw [mul_one]
    rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
      simp only [ClassicalSeries.simpleRoot] <;> split_ifs <;> omega
  · simp

/-- **The vector representation is the irreducible module of the first fundamental weight.** -/
theorem isHighestWeightSum_vector (hS : S ≠ A) (hn : S.minParam ≤ n) (hs : ¬ IsOfFinOrder s)
    {π : Uq K (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[K]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) K}
    (hπ : S.IsVectorRepresentation n (s ^ (S.cartanDatum n).index) π)
    {top : Fin (S.dim n)} (htop : (top : ℕ) + 1 = S.dim n) :
    IsLinkValue.IsHighestWeightSum (S.cartanDatum n) s π (fun _ => coordinate S n top) := by
  have hfin := ClassicalSeries.isFiniteType_cartanDatum hS hn
  have hq := pow_index_pow_ne_one (S.cartanDatum n) s hfin hs
  have : Nonempty (Fin (S.dim n)) := ⟨top⟩
  rw [isHighestWeightSum_const_iff_isSimpleModule]
  set b := (Pi.basisFun K (Fin (S.dim n))).map (RepModule.of (columnRep π)) with hbdef
  have hb : ∀ x a, x • b a = ∑ r, π x r a • b r := fun x a => by
    simp only [hbdef, Module.Basis.map_apply, Pi.basisFun_apply]
    rw [RepModule.smul_of, columnRep_apply, Matrix.mulVec_single_one]
    simp only [← map_smul, ← map_sum]
    congr 1
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hgen := span_eq_top (b := b) hb hπ hn (hq 4 four_ne_zero) htop
  have hE := E_smul_last (b := b) hb hπ hn htop
  have hw := basis_mem_weightSpace (b := b) hb hπ hn top
  have hprim : Uq.IsPrimitive (s ^ (S.cartanDatum n).index)
      (RootDatum.rootLattice (S.cartanDatum n)) (b top)
      (fun i => (((s ^ (S.cartanDatum n).index) ^
        (((S.cartanDatum n).d i : ℤ) * coordinate S n top i) : Kˣ) : K))
      (fun i => (coordinate S n top i).toNat) := by
    refine ⟨hE, fun i => ?_, fun i => ?_⟩
    · have h := mem_weightSpace_rootLattice_iff.1 hw i
      rw [CartanDatum.weight_single, one_mul] at h
      rw [LatticeDatum.rootLattice_root]
      exact h
    · rw [Int.toNat_of_nonneg (coordinate_last_nonneg hS htop i), ← Units.val_pow_eq_pow_val,
        ← zpow_natCast, ← _root_.zpow_mul]
      congr 2
      push_cast
      ring
  have hfd : FiniteDimensional K (RepModule (columnRep π)) := Module.Finite.of_basis b
  have hR : AddSubgroup.closure
      (Set.range (RootDatum.rootLattice (S.cartanDatum n)).root) = ⊤ := by
    convert closure_range_single_one (I := Fin (S.rank n)) using 3
    exact funext fun i => LatticeDatum.rootLattice_root (S.cartanDatum n) i
  have hsimple := Uq.isSimpleModule_span_singleton hfin hq hR hprim (b.ne_zero top)
  rw [hgen] at hsimple
  exact ⟨IsSimpleModule.congr Submodule.topEquiv.symm, b top, ⟨b.ne_zero top, hw, hE⟩, hgen⟩

/-- **The state sum of the vector representation is the invariant of the framed link.** -/
theorem isLinkValue_iff_eq_vectorFramedInvariant (hS : S ≠ A) (hn : S.minParam ≤ n)
    (hs : ¬ IsOfFinOrder s) {top : Fin (S.dim n)} (htop : (top : ℕ) + 1 = S.dim n) {m r : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {w : List (Fin (r - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hL : Braid.IsFramedClosure w L e) {x : K} :
    IsLinkValue (S.cartanDatum n) s L (fun _ => coordinate S n top) x ↔
      x = vectorFramedInvariant S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : Kˣ) : K) r w := by
  have hfin := ClassicalSeries.isFiniteType_cartanDatum hS hn
  have hq := pow_index_pow_ne_one (S.cartanDatum n) s hfin hs
  suffices h : IsLinkValue (S.cartanDatum n) s L (fun _ => coordinate S n top)
      (vectorFramedInvariant S.formParity (S.dim n)
        (((s ^ (S.cartanDatum n).index) ^ S.scale : Kˣ) : K) r w) from
    ⟨fun hx => hx.unique h, fun hx => hx ▸ h⟩
  obtain ⟨π, hπ, -⟩ := ClassicalSeries.exists_isVectorRepresentation hS hn (hq 4 four_ne_zero)
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff (S.cartanDatum n)).2 hfin
  refine ⟨hs, r, w, e, hL, S.dim n, π, _, isHighestWeightSum_vector hS hn hs hπ htop,
    fun _ => ⟨top, rfl⟩, w₀, hw₀, ?_⟩
  have h := SharedLemmasB.wordTrace_reverse_eq_vectorFramedInvariant hπ hS hn hq hw₀ w.reverse
  rw [List.reverse_reverse, vectorFramedInvariant_reverse (Units.ne_zero _)] at h
  rw [← h, wordTrace, IsLinkValue.braidValue]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [diag_apply, Finset.prod_eq_one fun j _ => ?_, one_mul]
  obtain ⟨c, hc⟩ := hL.bijective.2 (ReshetikhinTuraev.Component.mk w j)
  split_ifs with h₁ h₂
  · rfl
  · exact absurd ⟨c, hc, rfl⟩ h₂
  · rfl

end Checks.VectorLinkValue
