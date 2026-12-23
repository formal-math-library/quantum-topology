/-
Associativity of the fields on a module over a vertex operator algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Expansion
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Weights
import Mathlib.Algebra.Field.NegOnePow

/-!
# Associativity of the fields on a module

Let `a`, `b` be vectors of a vertex operator algebra, `u` a vector of a module over it and `w` a
functional on the module that sees finitely many weights. The products `Y(a, x) Y(b, y) u` converge
where `|x| > |y| > 0`, the iterates `Y(Y(a, x - y) b, y) u` converge where `|y| > |x - y| > 0`, and
where both converge they have the same value.

## Main results

* `ComplementaryLemmas.VertexAssociativity.hasSum_product_and_iterate`: convergence and the common value.
-/

open Set VertexOperator VertexOperator.Local

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V} {M : A.ModuleCat}

/-- The functional sees finitely many weights. -/
def SeesFinitelyMany (w : M.carrier →ₗ[ℂ] ℂ) : Prop :=
  {h : ℂ | ∃ v ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace h, w v ≠ 0}.Finite

variable {w : M.carrier →ₗ[ℂ] ℂ}

/-- The values of a product of two modes vanish unless the sum of the indices is in a finite set. -/
theorem SeesFinitelyMany.exists_finset (hw : SeesFinitelyMany w) (a b : V) (u : M.carrier) :
    ∃ T : Finset ℤ, ∀ m n, m + n ∉ T → w (ncoeff (M.Y a) m (ncoeff (M.Y b) n u)) = 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, ∀ h ∉ s,
      ∀ v ∈ ((M.Y A.conformalVector).stressCoeff 0).eigenspace h, w v = 0 :=
    ⟨hw.toFinset, fun h hh v hv => by_contra fun h0 => hh (hw.mem_toFinset.2 ⟨v, hv, h0⟩)⟩
  have ha : a ∈ ⨆ n : ℤ, ((A.Y A.conformalVector).stressCoeff 0).eigenspace (n : ℂ) :=
    A.iSup_eigenspace ▸ Submodule.mem_top
  have hb : b ∈ ⨆ n : ℤ, ((A.Y A.conformalVector).stressCoeff 0).eigenspace (n : ℂ) :=
    A.iSup_eigenspace ▸ Submodule.mem_top
  have hu : u ∈ ⨆ h : ℂ, ((M.Y A.conformalVector).stressCoeff 0).eigenspace h :=
    M.iSup_eigenspace ▸ Submodule.mem_top
  induction ha using Submodule.iSup_induction' with
  | zero => exact ⟨∅, fun m n _ => by simp⟩
  | add a a' _ _ h h' =>
    obtain ⟨T, hT⟩ := h
    obtain ⟨T', hT'⟩ := h'
    exact ⟨T ∪ T', fun m n hmn => by
      rw [Finset.notMem_union] at hmn
      simp [hT m n hmn.1, hT' m n hmn.2]⟩
  | mem α a ha =>
  induction hb using Submodule.iSup_induction' with
  | zero => exact ⟨∅, fun m n _ => by simp⟩
  | add a a' _ _ h h' =>
    obtain ⟨T, hT⟩ := h
    obtain ⟨T', hT'⟩ := h'
    exact ⟨T ∪ T', fun m n hmn => by
      rw [Finset.notMem_union] at hmn
      simp [hT m n hmn.1, hT' m n hmn.2]⟩
  | mem β b hb =>
  induction hu using Submodule.iSup_induction' with
  | zero => exact ⟨∅, fun m n _ => by simp⟩
  | add a a' _ _ h h' =>
    obtain ⟨T, hT⟩ := h
    obtain ⟨T', hT'⟩ := h'
    exact ⟨T ∪ T', fun m n hmn => by
      rw [Finset.notMem_union] at hmn
      simp [hT m n hmn.1, hT' m n hmn.2]⟩
  | mem ξ u hu =>
    refine ⟨s.preimage (fun k : ℤ => (α + (β + ξ) - k - 2 : ℂ)) (fun k _ l _ hkl => ?_),
      fun m n hmn => hs (α + (β + ξ) - (m + n : ℤ) - 2)
        (fun h => hmn (Finset.mem_preimage.2 h)) _ ?_⟩
    · have : (k : ℂ) = l := by linear_combination -hkl
      exact_mod_cast this
    · have h := ncoeff_mem_eigenspace M m ha (ncoeff_mem_eigenspace M n hb hu)
      convert h using 2
      push_cast
      ring

/-- The modes of the field of `a_(r) b`, from products of modes. -/
theorem ncoeff_ncoeff_eq (a b : V) (u : M.carrier) (r m n : ℤ) :
    ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j • ncoeff (M.Y (ncoeff (A.Y a) (r + j) b)) (m + n - j) u =
      commutatorExpansion (M.Y a) (M.Y b) r m n u := by
  have h := M.jacobi a b u m r n
  obtain ⟨N, hN⟩ := isBounded_comp (M.Y a) (M.Y b) u
  obtain ⟨N', hN'⟩ := isBounded_comp (M.Y b) (M.Y a) u
  dsimp only at hN hN'
  rw [Int.cast_id] at h
  rw [h, commutatorExpansion_apply,
    expansion_eq_sum hN r m n (M := (max (N - n) (N' - m)).toNat) (by omega),
    expansion_eq_sum hN' r n m (M := (max (N - n) (N' - m)).toNat) (by omega), Finset.smul_sum,
    ← Finset.sum_sub_distrib, finsum_eq_finsetSum_of_support_subset
      (s := Finset.range (max (N - n) (N' - m)).toNat) _ fun j hj => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hc : Ring.choose (r : ℂ) j = (Ring.choose r j : ℤ) :=
      (Ring.map_choose (Int.castRingHom ℂ) r j).symm
    rw [← Int.cast_negOnePow ℂ r, hc, Int.cast_id]
    simp only [← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    module
  · rw [Finset.coe_range, mem_Iio]
    by_contra hjM
    refine hj ?_
    dsimp only
    rw [hN _ _ (by omega), hN' _ _ (by omega), smul_zero, sub_zero, smul_zero]

/-- **Associativity.** Products and iterates of the fields converge, and have the same value where
both do. -/
theorem hasSum_product_and_iterate (hw : SeesFinitelyMany w) (a b : V) (u : M.carrier) {x y : ℂ}
    (hy : ‖y‖ < ‖x‖) (hxy : ‖x - y‖ < ‖y‖) :
    ∃ S : ℂ,
      HasSum (fun k : ℤ × ℤ => w (ncoeff (M.Y a) k.1 (ncoeff (M.Y b) k.2 u)) *
        (x ^ (-k.1 - 1) * y ^ (-k.2 - 1))) S ∧
      HasSum (fun k : ℤ × ℤ => w (ncoeff (M.Y (ncoeff (A.Y a) k.1 b)) k.2 u) *
        ((x - y) ^ (-k.1 - 1) * y ^ (-k.2 - 1))) S := by
  have h0 : y ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hxy)
  have hne : x ≠ y := fun h => by rw [h] at hy; exact lt_irrefl _ hy
  let c : ℤ → ℤ → ℂ := fun p q => w (ncoeff (M.Y a) p (ncoeff (M.Y b) q u))
  let d : ℤ → ℤ → ℂ := fun q p => w (ncoeff (M.Y b) q (ncoeff (M.Y a) p u))
  have hc : IsBounded c := isBounded_map w.toAddMonoidHom (isBounded_comp (M.Y a) (M.Y b) u)
  have hd : IsBounded d := isBounded_map w.toAddMonoidHom (isBounded_comp (M.Y b) (M.Y a) u)
  -- the iterates from the products
  have he (r m n : ℤ) : w (commutatorExpansion (M.Y a) (M.Y b) r m n u) =
      expansion c r m n - (r.negOnePow : ℤ) • expansion d r n m := by
    have h1 := map_expansion w.toAddMonoidHom (isBounded_comp (M.Y a) (M.Y b) u) r m n
    have h2 := map_expansion w.toAddMonoidHom (isBounded_comp (M.Y b) (M.Y a) u) r n m
    rw [commutatorExpansion_apply, map_sub, map_zsmul]
    exact congrArg₂ (fun v v' => v - (r.negOnePow : ℤ) • v') h1 h2
  -- a power of `x - y` that clears the poles
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero (A.Y a) b
  have hcd (m n : ℤ) : expansion c N m n = (N.negOnePow : ℤ) • expansion d N n m := by
    rw [← sub_eq_zero, ← he, ← ncoeff_ncoeff_eq, finsum_eq_zero_of_forall_eq_zero, map_zero]
    intro j
    rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  have hfin : (Function.support fun k : ℤ × ℤ => expansion c N k.1 k.2).Finite := by
    obtain ⟨K, hK⟩ := hc
    obtain ⟨K', hK'⟩ := hd
    obtain ⟨T, hT⟩ := hw.exists_finset a b u
    obtain ⟨B, hB⟩ := T.bddBelow
    refine ((finite_Icc (B - N - K) K').prod (finite_Icc (B - N - K') K)).subset fun k hk => ?_
    have h1 : k.2 < K := not_le.1 fun h => hk (expansion_eq_zero hK N k.1 h)
    have h2 : k.1 < K' := not_le.1 fun h => hk (by
      dsimp only
      rw [hcd, expansion_eq_zero hK' N k.2 h, smul_zero])
    have h3 : B ≤ k.1 + k.2 + N := not_lt.1 fun h => hk (by
      refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
      rw [show c (k.1 + N - j) (k.2 + j) = 0 from hT _ _ fun h' => ?_, smul_zero]
      have := hB h'
      omega)
    exact ⟨⟨by omega, h2.le⟩, ⟨by omega, h1.le⟩⟩
  let G : ℤ × ℤ →₀ ℂ := Finsupp.ofSupportFinite _ hfin
  have hG : (fun m n => G (m, n)) = expansion c N := rfl
  refine ⟨eval G x y * (x - y) ^ (-N), ?_, ?_⟩
  · refine (hasSum_expansion G (-N) h0 hy).congr_fun fun k => ?_
    rw [hG, expansion_expansion hc, add_neg_cancel, expansion_zero]
  · refine (hasSum_residue G (-N) hne hxy).congr_fun fun k => ?_
    have h1 := ncoeff_ncoeff_eq a b u k.1 0 k.2
    rw [finsum_eq_single _ 0 fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul],
      Ring.choose_zero_right, one_smul, Nat.cast_zero, add_zero, zero_add, sub_zero] at h1
    have h2 : (fun q p => G (p, q)) = fun q p =>
        (zsmulAddGroupHom (N.negOnePow : ℤ) : ℂ →+ ℂ) (expansion d N q p) := by
      funext q p
      exact hcd p q
    have h3 : (k.1.negOnePow : ℤ) = (k.1 + -N).negOnePow * N.negOnePow := by
      rw [← Units.val_mul, ← Int.negOnePow_add, neg_add_cancel_right]
    rw [h1, he, residue, hG, expansion_expansion hc, h2,
      ← map_expansion _ (isBounded_expansion hd N), expansion_expansion hd,
      add_comm k.1, add_neg_cancel_left, add_comm (-N), zsmulAddGroupHom_apply, smul_smul, h3]

end ComplementaryLemmas.VertexAssociativity
