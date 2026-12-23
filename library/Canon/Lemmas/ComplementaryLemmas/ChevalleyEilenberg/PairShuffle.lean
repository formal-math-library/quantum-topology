import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# The exterior product with a form of degree two

The exterior product of an `m`-form with a form of degree two is the alternating sum over the pairs
of arguments that the second form gets.

## Main results

* `ComplementaryLemmas.ChevalleyEilenberg.domCoprod_two_apply`: that formula.
-/

open scoped TensorProduct

namespace ComplementaryLemmas.ChevalleyEilenberg

variable {m : ℕ}

/-- The arrangement of `m + 2` places in which the place `i`, and then the place `j` among those
left, come last. -/
def pairLast (i : Fin (m + 2)) (j : Fin (m + 1)) : Fin m ⊕ Fin 2 → Fin (m + 2) :=
  Sum.elim (fun k => i.succAbove (j.succAbove k)) ![i, i.succAbove j]

/-- Different places have different images. -/
theorem pairLast_injective (i : Fin (m + 2)) (j : Fin (m + 1)) :
    Function.Injective (pairLast i j) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Fin.succAbove_right_injective (Fin.succAbove_right_injective h))
  · exfalso
    fin_cases b
    · exact Fin.succAbove_ne _ _ h
    · exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h)
  · exfalso
    fin_cases a
    · exact Fin.succAbove_ne _ _ h.symm
    · exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h.symm)
  · refine congrArg Sum.inr ?_
    fin_cases a <;> fin_cases b
    · rfl
    · exact (Fin.succAbove_ne _ _ h.symm).elim
    · exact (Fin.succAbove_ne _ _ h).elim
    · rfl

/-- The arrangement is bijective. -/
theorem pairLast_bijective (i : Fin (m + 2)) (j : Fin (m + 1)) :
    Function.Bijective (pairLast i j) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨pairLast_injective i j, by simp⟩

/-- The permutation of `m + 2` places that puts the pair of `i` and `j` last. -/
noncomputable def pairShuffle (i : Fin (m + 2)) (j : Fin (m + 1)) : Equiv.Perm (Fin m ⊕ Fin 2) :=
  (Equiv.ofBijective (pairLast i j) (pairLast_bijective i j)).trans finSumFinEquiv.symm

/-- The places to which the permutation sends. -/
theorem finSumFinEquiv_pairShuffle (i : Fin (m + 2)) (j : Fin (m + 1)) (s : Fin m ⊕ Fin 2) :
    finSumFinEquiv (pairShuffle i j s) = pairLast i j s :=
  finSumFinEquiv.apply_symm_apply _

section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A form changes its sign when the first two arguments change places. -/
theorem map_cons_cons {n : ℕ} (g : M [⋀^Fin (n + 2)]→ₗ[R] N) (x y : M) (v : Fin n → M) :
    g (Matrix.vecCons x (Matrix.vecCons y v)) = -g (Matrix.vecCons y (Matrix.vecCons x v)) := by
  have h := g.curryLeft_same (x + y)
  simp only [map_add, AlternatingMap.curryLeft_add, LinearMap.add_apply,
    AlternatingMap.curryLeft_same, zero_add, add_zero] at h
  exact DFunLike.congr_fun (eq_neg_of_add_eq_zero_right h) v

/-- A form on the arguments in the arrangement that puts a pair last. -/
theorem map_pairLast (g : M [⋀^Fin (m + 2)]→ₗ[R] N) (v : Fin (m + 2) → M) (i : Fin (m + 2))
    (j : Fin (m + 1)) :
    g (fun k => v (pairLast i j (finSumFinEquiv.symm k))) = (-1 : ℤ) ^ (i + j : ℕ) • g v := by
  set x := v i with hx
  set y := v (i.succAbove j) with hy
  set w : Fin m → M := j.removeNth (i.removeNth v) with hw
  have h1 : (fun k => v (pairLast i j (finSumFinEquiv.symm k))) =
      (Fin.last (m + 1)).insertNth y ((Fin.last m).insertNth x w) := by
    funext k
    rw [Fin.insertNth_last', Fin.insertNth_last']
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · rw [finSumFinEquiv_symm_apply_castAdd]
      exact ((Fin.snoc_castSucc (α := fun _ => M) y (Fin.snoc w x) a.castSucc).trans
        (Fin.snoc_castSucc (α := fun _ => M) x w a)).symm
    · rw [finSumFinEquiv_symm_apply_natAdd]
      fin_cases b
      · exact ((Fin.snoc_castSucc (α := fun _ => M) y (Fin.snoc w x) (Fin.last m)).trans
          (Fin.snoc_last (α := fun _ => M) x w)).symm
      · exact (Fin.snoc_last (α := fun _ => M) y (Fin.snoc w x)).symm
  have h2 : v = i.insertNth x (j.insertNth y w) := by
    rw [hw, hy, ← Fin.removeNth_apply i v, Fin.insertNth_self_removeNth,
      Fin.insertNth_self_removeNth]
  have h3 : ∀ (p q : ℕ) (z : N), (-1 : ℤ) ^ p • (-1 : ℤ) ^ q • z = (-1 : ℤ) ^ (p + q) • z :=
    fun p q z => by rw [smul_smul, pow_add]
  have h4 : ∀ (a b : M) (k : Fin (m + 1)), g (Matrix.vecCons a (k.insertNth b w)) =
      (-1 : ℤ) ^ (k : ℕ) • g (Matrix.vecCons a (Matrix.vecCons b w)) :=
    fun a b k => (g.curryLeft a).map_insertNth k b w
  rw [h1]
  conv_rhs => rw [h2]
  rw [AlternatingMap.map_insertNth, AlternatingMap.map_insertNth, h4, h4, map_cons_cons g y x,
    h3, h3, h3, Fin.val_last, Fin.val_last, Odd.neg_one_pow ⟨m, by omega⟩,
    Even.neg_one_pow ⟨i + j, by omega⟩, smul_neg, neg_smul, neg_neg]

end

/-- The sign of the permutation that puts a pair last. -/
theorem sign_pairShuffle (i : Fin (m + 2)) (j : Fin (m + 1)) :
    (Equiv.Perm.sign (pairShuffle i j) : ℤ) = (-1) ^ (i + j : ℕ) := by
  let e := Pi.basisFun ℤ (Fin (m + 2))
  have h1 := map_pairLast e.det e i j
  have h2 := (e.det.domDomCongr finSumFinEquiv.symm).map_perm (fun s => e (finSumFinEquiv s))
    (pairShuffle i j)
  have h3 : ∀ s, finSumFinEquiv (pairShuffle i j s) = pairLast i j s :=
    finSumFinEquiv_pairShuffle i j
  simp only [AlternatingMap.domDomCongr_apply, Function.comp_def, h3,
    Equiv.apply_symm_apply] at h2
  have h4 : e.det e = 1 := e.det_self
  rw [h1] at h2
  simpa [h4, Units.smul_def] using h2.symm

/-- The last two places of the arrangement, for a pair in ascending order. -/
theorem pairLast_inr {i j : Fin (m + 1)} (h : i ≤ j) :
    (fun b => pairLast i.castSucc j (.inr b)) = ![i.castSucc, j.succ] := by
  rw [← Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.2 h)]
  rfl

/-- Two permutations that put the same places last agree up to permutations of the two groups. -/
theorem mk_eq_of_inr {σ τ : Equiv.Perm (Fin m ⊕ Fin 2)} (h : ∀ b, ∃ b', τ (.inr b) = σ (.inr b')) :
    (Quotient.mk'' σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2)) = Quotient.mk'' τ := by
  refine Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)
  refine Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr _).2 ?_)
  rintro _ ⟨b, rfl⟩
  obtain ⟨b', hb⟩ := h b
  exact ⟨b', by rw [Equiv.Perm.mul_apply, hb]; exact (σ.symm_apply_apply _).symm⟩

/-- A pair in ascending order is determined by its class of permutations. -/
theorem pair_ext {i j i' j' : Fin (m + 1)} (hij : i ≤ j) (hij' : i' ≤ j')
    (h : (Quotient.mk'' (pairShuffle i.castSucc j) : Equiv.Perm.ModSumCongr (Fin m) (Fin 2)) =
      Quotient.mk'' (pairShuffle i'.castSucc j')) : i = i' ∧ j = j' := by
  obtain ⟨⟨sl, sr⟩, h⟩ := QuotientGroup.leftRel_apply.1 (Quotient.exact' h)
  have h1 : ∀ b, ![i'.castSucc, j'.succ] b = ![i.castSucc, j.succ] (sr b) := fun b => by
    rw [← pairLast_inr hij, ← pairLast_inr hij']
    show pairLast _ _ _ = pairLast _ _ _
    rw [← finSumFinEquiv_pairShuffle, ← finSumFinEquiv_pairShuffle,
      inv_mul_eq_iff_eq_mul.1 h.symm]
    rfl
  have h2 : sr 0 ≠ sr 1 := sr.injective.ne zero_ne_one
  have h3 := congrArg Fin.val (h1 0)
  have h4 := congrArg Fin.val (h1 1)
  rw [Fin.le_def] at hij hij'
  rw [Fin.ext_iff, Fin.ext_iff]
  generalize sr 0 = b at *
  generalize sr 1 = c at *
  fin_cases b <;> fin_cases c <;> simp at h2 h3 h4 <;> omega

/-- Every class of permutations is that of a pair in ascending order. -/
theorem exists_pair (σ : Equiv.Perm (Fin m ⊕ Fin 2)) : ∃ i j : Fin (m + 1), i ≤ j ∧
    (Quotient.mk'' (pairShuffle i.castSucc j) : Equiv.Perm.ModSumCongr (Fin m) (Fin 2)) =
      Quotient.mk'' σ := by
  have key : ∀ (f : Fin 2 → Fin 2) (x y : Fin (m + 2)), x < y →
      (∀ b, finSumFinEquiv (σ (.inr b)) = ![x, y] (f b)) → ∃ i j : Fin (m + 1), i ≤ j ∧
    (Quotient.mk'' (pairShuffle i.castSucc j) : Equiv.Perm.ModSumCongr (Fin m) (Fin 2)) =
      Quotient.mk'' σ := by
    intro f x y h hf
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt h)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h)
    have hij : i ≤ j := Fin.castSucc_lt_succ_iff.1 h
    refine ⟨i, j, hij, mk_eq_of_inr fun b => ⟨f b, finSumFinEquiv.injective ?_⟩⟩
    rw [hf, finSumFinEquiv_pairShuffle, ← pairLast_inr hij]
  have h : finSumFinEquiv (σ (.inr 0)) ≠ finSumFinEquiv (σ (.inr 1)) := fun h => by
    simpa using σ.injective (finSumFinEquiv.injective h)
  rcases lt_or_gt_of_ne h with h | h
  · exact key id _ _ h fun b => by fin_cases b <;> rfl
  · exact key ![1, 0] _ _ h fun b => by fin_cases b <;> rfl

section

variable {R M N N' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup N'] [Module R N']

/-- **The exterior product with a form of degree two** is the alternating sum over the pairs of
arguments that the second form gets. The pair `(i, j)` stands for the arguments `i` and `j + 1`. -/
theorem domCoprod_two_apply (a : M [⋀^Fin m]→ₗ[R] N) (b : M [⋀^Fin 2]→ₗ[R] N')
    (v : Fin (m + 2) → M) : a.domCoprod b (fun s => v (finSumFinEquiv s)) =
      ∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j : ℕ) •
        (a (j.removeNth (i.castSucc.removeNth v)) ⊗ₜ[R] b ![v i.castSucc, v j.succ]) := by
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply, Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ => (Quotient.mk'' (pairShuffle p.1.castSucc p.2) :
    Equiv.Perm.ModSumCongr (Fin m) (Fin 2))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
    obtain ⟨rfl, rfl⟩ := pair_ext (by simpa using hp) (by simpa using hp') h
    rfl
  · intro q _
    induction q using Quotient.inductionOn' with | _ σ
    obtain ⟨i, j, hij, h⟩ := exists_pair σ
    exact ⟨⟨i, j⟩, by simpa using hij, h⟩
  · rintro ⟨i, j⟩ hp
    have h : (fun k => v (pairLast i.castSucc j (.inr k))) = ![v i.castSucc, v j.succ] := by
      funext k
      rw [show pairLast i.castSucc j (.inr k) = ![i.castSucc, j.succ] k from
        congrFun (pairLast_inr (by simpa using hp)) k]
      fin_cases k <;> rfl
    rw [AlternatingMap.domCoprod.summand_mk'']
    show _ = (Equiv.Perm.sign (pairShuffle i.castSucc j) : ℤ) •
      (a (fun k => v (finSumFinEquiv (pairShuffle i.castSucc j (.inl k)))) ⊗ₜ[R]
        b fun k => v (finSumFinEquiv (pairShuffle i.castSucc j (.inr k))))
    simp only [finSumFinEquiv_pairShuffle, sign_pairShuffle, h]
    rfl

end

end ComplementaryLemmas.ChevalleyEilenberg
