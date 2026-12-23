import Canon.Lemmas.ColoredJones.WeightTrace
import Canon.Lemmas.YangBaxter.VectorKauffman
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.MelvinMorton.FiniteType

/-!
# The classical limit of the matrix of a braid word

At `T = 1` the braiding operators of the coloured Jones polynomial become the flip of the two
tensor factors, so the matrix of a braid word becomes the matrix that permutes the tensor factors
by the permutation of the braid.  Its diagonal entries count the labellings that are invariant
under the permutation; for a torus braid on `p` strands with `q` twists, `q` coprime to `p`, the
permutation is a `p`-cycle and the invariant labellings are the constant ones.

## Main results

* `ColoredJones.map_braidMatrix_one`: the matrix of a braid word at `T = 1`.
* `ColoredJones.eval₂_one_weightTrace_torusBraid`: at `T = 1` the trace of the matrix of a torus
  braid over the labellings of weight `μ` is the number of constant labellings of weight `μ`.
-/

open LaurentPolynomial QuantumGroup.Sl2RMatrix

namespace ColoredJones

/-- At `T = 1` the braiding operator sends `e_a ⊗ e_b` to `e_b ⊗ e_a`. -/
theorem eval₂_one_bPlus (N a b c d : ℕ) :
    eval₂ (RingHom.id ℤ) (1 : ℤˣ) (bPlus N N a b c d) = if c = b ∧ d = a then 1 else 0 := by
  by_cases h : c = b ∧ d = a
  · obtain ⟨rfl, rfl⟩ := h
    rw [bPlus, if_pos ⟨le_rfl, Nat.add_comm _ _⟩, Nat.sub_self, eval₂_one_fPlus, if_pos rfl,
      if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, bPlus]
    split_ifs with h1
    · rw [eval₂_one_fPlus, if_neg (by omega)]
    · rw [map_zero]

/-- At `T = 1` the inverse braiding operator sends `e_a ⊗ e_b` to `e_b ⊗ e_a`. -/
theorem eval₂_one_bMinus (N a b c d : ℕ) :
    eval₂ (RingHom.id ℤ) (1 : ℤˣ) (bMinus N N a b c d) = if c = b ∧ d = a then 1 else 0 := by
  by_cases h : c = b ∧ d = a
  · obtain ⟨rfl, rfl⟩ := h
    rw [bMinus, if_pos ⟨le_rfl, Nat.add_comm _ _⟩, Nat.sub_self, eval₂_one_fMinus, if_pos rfl,
      if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, bMinus]
    split_ifs with h1
    · rw [eval₂_one_fMinus, if_neg (by omega)]
    · rw [map_zero]

/-- At `T = 1` the matrix of the braiding operator is the flip of the two tensor factors. -/
theorem map_rPlus_one (N : ℕ) :
    (rPlus N).map ((Int.castRingHom ℚ).comp (eval₂ (RingHom.id ℤ) (1 : ℤˣ))) =
      YangBaxter.scaledFlip fun _ => (1 : ℚ) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [Matrix.map_apply, rPlus, RingHom.comp_apply, eval₂_one_bPlus, YangBaxter.scaledFlip]
  by_cases h : c = b ∧ d = a
  · rw [if_pos h, if_pos ⟨congrArg _ h.1, congrArg _ h.2⟩, map_one]
  · rw [if_neg h, if_neg fun h' => h ⟨Fin.ext h'.1, Fin.ext h'.2⟩, map_zero]

/-- At `T = 1` the matrix of the inverse braiding operator is the flip of the two tensor
factors. -/
theorem map_rMinus_one (N : ℕ) :
    (rMinus N).map ((Int.castRingHom ℚ).comp (eval₂ (RingHom.id ℤ) (1 : ℤˣ))) =
      YangBaxter.scaledFlip fun _ => (1 : ℚ) := by
  ext ⟨c, d⟩ ⟨a, b⟩
  simp only [Matrix.map_apply, rMinus, RingHom.comp_apply, eval₂_one_bMinus,
    YangBaxter.scaledFlip]
  by_cases h : c = b ∧ d = a
  · rw [if_pos h, if_pos ⟨congrArg _ h.1, congrArg _ h.2⟩, map_one]
  · rw [if_neg h, if_neg fun h' => h ⟨Fin.ext h'.1, Fin.ext h'.2⟩, map_zero]

/-- At `T = 1` the matrix of a braid word permutes the tensor factors by the inverse of the
permutation of the braid. -/
theorem map_braidMatrix_one (N p : ℕ) (w : List (Fin (p - 1) × Bool)) :
    (braidMatrix N p w).map ((Int.castRingHom ℚ).comp (eval₂ (RingHom.id ℤ) (1 : ℤˣ))) =
      YangBaxter.factorPerm N
        (Braid.BraidGroup.toPerm p (Braid.BraidGroup.mk p (FreeGroup.mk w)))⁻¹ := by
  rw [braidMatrix, ← YangBaxter.wordMatrix_map, map_rPlus_one, map_rMinus_one,
    YangBaxter.wordMatrix_scaledFlip_one]

/-- A labelling that is invariant under a permutation is constant on its cycles. -/
theorem apply_zpow_eq_of_eq_comp_inv {N p : ℕ} {σ : Equiv.Perm (Fin p)} {a : Fin p → Fin N}
    (h : a = a ∘ ⇑σ⁻¹) (i : ℤ) (x : Fin p) : a ((σ ^ i) x) = a x := by
  have h1 : ∀ y, a (σ⁻¹ y) = a y := fun y => (congrFun h y).symm
  have h2 : ∀ y, a (σ y) = a y := fun y => by
    simpa using (h1 (σ y)).symm
  induction i using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, h2]
  | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h1]

/-- The labellings invariant under the permutation of a torus braid on `p` strands with `q`
twists, `q` coprime to `p`, are the constant ones. -/
theorem eq_comp_toPerm_torusBraid_iff {N p : ℕ} {q : ℤ} (hpq : IsCoprime (p : ℤ) q)
    (a : Fin p → Fin N) :
    a = a ∘ ⇑(Braid.BraidGroup.toPerm p (Braid.torusBraid p q))⁻¹ ↔ ∀ x y, a x = a y := by
  constructor
  · intro h x y
    have hs : (Braid.BraidGroup.toPerm p (Braid.torusBraid p q)).SameCycle y x := by
      rw [Braid.sameCycle_toPerm_torusBraid_iff, Int.isCoprime_iff_gcd_eq_one.1 hpq]
      exact Nat.modEq_one
    obtain ⟨i, rfl⟩ := hs
    exact apply_zpow_eq_of_eq_comp_inv h i y
  · intro h
    funext x
    exact h _ _

/-- At `T = 1` the trace of the matrix of a torus braid on `p` strands with `q` twists,
`q` coprime to `p`, over the labellings of weight `μ` is the number of constant labellings of
weight `μ`. -/
theorem eval₂_one_weightTrace_torusBraid (n p : ℕ) (hp : 1 ≤ p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) (μ : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (weightTrace n p w μ) =
      ((Finset.univ.filter fun j : Fin (n + 1) =>
        (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = μ).card : ℤ) := by
  have hψ := map_braidMatrix_one (n + 1) p w
  rw [hw] at hψ
  have hconst : ∀ j : Fin (n + 1), weight n p (fun _ => j) =
      (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) := fun j => by
    rw [weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun a : Fin p → Fin (n + 1) => weight n p a = μ).filter
      fun a => a = a ∘ ⇑(Braid.BraidGroup.toPerm p (Braid.torusBraid p q))⁻¹).card =
      (Finset.univ.filter fun j : Fin (n + 1) =>
        (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = μ).card := by
    refine Finset.card_bij' (fun a _ => a ⟨0, hp⟩) (fun j _ _ => j) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_filter, eq_comp_toPerm_torusBraid_iff hpq] at ha
      have ha' : a = fun _ => a ⟨0, hp⟩ := funext fun x => ha.2 x _
      rw [Finset.mem_filter, ← hconst, ← ha']
      exact ⟨Finset.mem_univ _, ha.1.2⟩
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter, Finset.mem_filter, eq_comp_toPerm_torusBraid_iff hpq, hconst]
      exact ⟨⟨Finset.mem_univ _, hj.2⟩, fun _ _ => rfl⟩
    · intro a ha
      rw [Finset.mem_filter, eq_comp_toPerm_torusBraid_iff hpq] at ha
      exact funext fun x => ha.2 _ x
    · intro j _
      rfl
  have key : ((eval₂ (RingHom.id ℤ) (1 : ℤˣ) (weightTrace n p w μ) : ℤ) : ℚ) =
      (((Finset.univ.filter fun j : Fin (n + 1) =>
        (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = μ).card : ℤ) : ℚ) := by
    have h1 : ((eval₂ (RingHom.id ℤ) (1 : ℤˣ) (weightTrace n p w μ) : ℤ) : ℚ) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin p → Fin (n + 1) => weight n p a = μ),
          ((braidMatrix (n + 1) p w).map
            ((Int.castRingHom ℚ).comp (eval₂ (RingHom.id ℤ) (1 : ℤˣ)))) a a := by
      rw [weightTrace, map_sum, Int.cast_sum]
      rfl
    rw [h1, hψ]
    simp only [YangBaxter.factorPerm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Int.cast_natCast]
  exact_mod_cast key

end ColoredJones
