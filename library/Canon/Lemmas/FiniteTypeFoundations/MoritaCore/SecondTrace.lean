/-
The trace of the contracted displacement of an automorphism trivial modulo the third term.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BlockTwist
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdOrder
import Canon.Lemmas.GroupTheory.LowerCentralCommutator

/-!
# The trace of the second order displacement

An automorphism of the free group that is trivial modulo the third term of the lower central
series moves a word by an element of that term, whose contracted third order part is linear in
the class of the word.  The trace of this linear map is additive and invariant under conjugation
by the stabiliser of the surface word; on the twist of the first `h` handles it is
`-4 h (2 h + 1)`, and it vanishes on what is trivial modulo the fourth term.

## Main results

* `FiniteTypeFoundations.MoritaCore.secondTrace_conj`: the invariance.
* `FiniteTypeFoundations.MoritaCore.secondTrace_blockTwist`: the values.
-/

open Matrix
open scoped commutatorElement

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer genA genB)
open ThirdOrderGroup

variable {g : ℕ}

/-- The second order part of a commutator. -/
theorem thirdLift_second_commutator (u v : FreeGroup (Fin g ⊕ Fin g)) :
    (thirdLift ⁅u, v⁆).second = vecMulVec (cl u) (cl v) - vecMulVec (cl v) (cl u) := by
  have h : u * v = ⁅u, v⁆ * (v * u) := by simp [commutatorElement_def, mul_assoc]
  have h2 := congrArg (fun x => (thirdLift x).second) h
  simp only [map_mul, mul_second, thirdLift_first, cl_commutator, zero_vecMulVec, add_zero] at h2
  linear_combination (norm := abel) -h2

/-- The contracted third order part of a commutator with an entry of class zero. -/
theorem thirdLift_third_commutator {c : FreeGroup (Fin g ⊕ Fin g)} (hc : cl c = 0)
    (z : FreeGroup (Fin g ⊕ Fin g)) : (thirdLift ⁅c, z⁆).third =
      rightMul (thirdLift c).second (cl z) - leftMul (cl z) (thirdLift c).second := by
  rw [map_commutatorElement, commutator_third]
  simp [hc]

/-- The bracket of a matrix and a vector is equivariant. -/
theorem rightMul_sub_leftMul_congr (α : wordStabilizer g)
    (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (v : Vec g) :
    let M := classMatrix (α : Aut g)
    rightMul (M * S * Mᵀ) (M *ᵥ v) - leftMul (M *ᵥ v) (M * S * Mᵀ) =
      M *ᵥ (rightMul S v - leftMul v S) := by
  intro M
  have hf := contractForm_congr (M := M) (fun u w => omega_mulVec α u w) S
  have hv : ∀ T : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      contractVec (M * T * Mᵀ) (M *ᵥ v) = M *ᵥ contractVec T v := fun T => by
    simp only [contractVec, LinearMap.mk₂_apply, ← Matrix.mulVec_mulVec]
    congr 2
    funext q
    have hq : omega (M *ᵥ v) (M *ᵥ Pi.single q 1) = omega v (Pi.single q 1) :=
      omega_mulVec α v _
    rw [← hq, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply]
    conv_rhs => rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, Matrix.mulVec_single, mul_comm]
    simp [mul_comm]
  simp only [rightMul, leftMul, LinearMap.mk₂_apply, hf, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← Matrix.mul_assoc, hv, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_neg]

/-- The second order part on the derived subgroup: additive and equivariant. -/
theorem thirdLift_second_apply {c : FreeGroup (Fin g ⊕ Fin g)}
    (hc : c ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1)
    (α : wordStabilizer g) :
    cl c = 0 ∧ (thirdLift ((α : Aut g) c)).second =
      classMatrix (α : Aut g) * (thirdLift c).second * (classMatrix (α : Aut g))ᵀ := by
  let N : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
    { carrier := {c | cl c = 0 ∧ (thirdLift ((α : Aut g) c)).second =
        classMatrix (α : Aut g) * (thirdLift c).second * (classMatrix (α : Aut g))ᵀ}
      one_mem' := ⟨cl_one, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by
        simp [ha.1, hb.1, ha.2, hb.2, cl_apply, Matrix.mul_add, Matrix.add_mul]⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by
        simp [ha.1, ha.2, cl_apply]⟩ }
  refine (Subgroup.commutator_le.2 fun u _ v _ => ⟨cl_commutator u v, ?_⟩ :
    ⁅(⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))), ⊤⁆ ≤ N) hc
  rw [map_commutatorElement, thirdLift_second_commutator, thirdLift_second_commutator, cl_apply,
    cl_apply, Matrix.mul_sub, Matrix.sub_mul]
  simp [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- **The third term in the lift**: no second order part, and the contracted third order part is
equivariant. -/
theorem thirdLift_of_mem_two {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : y ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    cl y = 0 ∧ (thirdLift y).second = 0 ∧ ∀ α : wordStabilizer g,
      (thirdLift ((α : Aut g) y)).third = classMatrix (α : Aut g) *ᵥ (thirdLift y).third := by
  let N : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
    { carrier := {y | cl y = 0 ∧ (thirdLift y).second = 0 ∧
        ∀ α : wordStabilizer g, (thirdLift ((α : Aut g) y)).second = 0 ∧
          (thirdLift ((α : Aut g) y)).third = classMatrix (α : Aut g) *ᵥ (thirdLift y).third}
      one_mem' := ⟨cl_one, by simp, fun α => by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.1, ha.2.1, hb.2.1],
        fun α => by
          simp [ha.1, hb.1, ha.2.1, hb.2.1, (ha.2.2 α).1, (hb.2.2 α).1, (ha.2.2 α).2, (hb.2.2 α).2,
            cl_apply, Matrix.mulVec_add]⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by simp [ha.1, ha.2.1], fun α => by
        simp [ha.1, ha.2.1, (ha.2.2 α).1, (ha.2.2 α).2, cl_apply, Matrix.mulVec_neg]⟩ }
  suffices hle : ⁅(⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1, ⊤⁆ ≤ N from
    ⟨(hle hy).1, (hle hy).2.1, fun α => ((hle hy).2.2 α).2⟩
  refine Subgroup.commutator_le.2 fun c hc z _ => ?_
  have h0 : ∀ {a : FreeGroup (Fin g ⊕ Fin g)}, cl a = 0 → ∀ b, (thirdLift ⁅a, b⁆).second = 0 :=
    fun ha b => by rw [thirdLift_second_commutator, ha]; simp
  have hcl := (thirdLift_second_apply hc 1).1
  refine ⟨cl_commutator c z, h0 hcl z, fun α => ?_⟩
  obtain ⟨-, hS⟩ := thirdLift_second_apply hc α
  have hαc : cl ((α : Aut g) c) = 0 := by simp [cl_apply, hcl]
  rw [map_commutatorElement]
  refine ⟨h0 hαc _, ?_⟩
  rw [thirdLift_third_commutator hαc, thirdLift_third_commutator hcl, hS, cl_apply,
    rightMul_sub_leftMul_congr α]

/-- The contracted third order part vanishes on the fourth term. -/
theorem thirdLift_of_mem_three {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : y ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3) :
    (thirdLift y).third = 0 := by
  let N : Subgroup (FreeGroup (Fin g ⊕ Fin g)) :=
    { carrier := {y | cl y = 0 ∧ (thirdLift y).second = 0 ∧ (thirdLift y).third = 0}
      one_mem' := ⟨cl_one, by simp, by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.1, ha.2.1, hb.2.1],
        by simp [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2]⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by simp [ha.1, ha.2.1],
        by simp [ha.1, ha.2.1, ha.2.2]⟩ }
  refine ((Subgroup.commutator_le.2 fun c hc z _ => ?_ :
    ⁅(⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2, ⊤⁆ ≤ N) hy).2.2
  obtain ⟨h1, h2, -⟩ := thirdLift_of_mem_two hc
  exact ⟨cl_commutator c z, by rw [thirdLift_second_commutator, h1]; simp,
    by rw [thirdLift_third_commutator h1, h2]; simp⟩

/-- The third order part is additive next to the third term. -/
theorem thirdLift_third_mul {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : y ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2)
    (z : FreeGroup (Fin g ⊕ Fin g)) :
    (thirdLift (y * z)).third = (thirdLift y).third + (thirdLift z).third := by
  obtain ⟨h1, h2, -⟩ := thirdLift_of_mem_two hy
  simp [h1, h2]

variable (g) in
/-- The automorphisms in the stabiliser that are trivial modulo the third term of the lower
central series. -/
def secondTrivial : Subgroup (wordStabilizer g) where
  carrier := {α | ∀ x, (α : Aut g) x * x⁻¹ ∈
    (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2}
  one_mem' := fun x => by simp
  mul_mem' := fun {α β} hα hβ x => by
    have h := mul_mem (hα ((β : Aut g) x)) (hβ x)
    simpa [mul_assoc] using h
  inv_mem' := fun {α} hα x => by
    have h := inv_mem (hα ((α : Aut g)⁻¹ x))
    simpa using h

/-- Membership. -/
theorem mem_secondTrivial {α : wordStabilizer g} : α ∈ secondTrivial g ↔
    ∀ x, (α : Aut g) x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := Iff.rfl

instance : (secondTrivial g).Normal :=
  ⟨fun α hα q x => by
    have h := Group.lowerCentralSeries_le_comap (q : Aut g).toMonoidHom 2
      (hα ((q : Aut g)⁻¹ x))
    simpa using h⟩

/-- The elements act trivially on the classes and are killed by `k`. -/
theorem crossed_of_mem_secondTrivial {α : wordStabilizer g} (hα : α ∈ secondTrivial g) :
    classMatrix (α : Aut g) = 1 ∧ crossed (α : Aut g) = 0 := by
  have h : ∀ x, cl ((α : Aut g) x) = cl x ∧ formFun ((α : Aut g) x) = formFun x := fun x => by
    obtain ⟨h1, h2, -⟩ := thirdLift_of_mem_two (hα x)
    have h3 : formFun ((α : Aut g) x * x⁻¹) = 0 := by rw [← contractForm_second, h2, map_zero]
    have e : (α : Aut g) x = (α : Aut g) x * x⁻¹ * x := by group
    refine ⟨?_, ?_⟩
    · rw [e, cl_mul, h1, zero_add]
    · rw [e, formFun_mul, h1, h3, zero_add, map_zero, LinearMap.zero_apply, add_zero]
  refine ⟨?_, eq_of_omega_eq fun a => ?_⟩
  · ext p a
    simp [classMatrix, (h (FreeGroup.of a)).1, Matrix.one_apply, Pi.single_apply]
  · rw [map_zero, LinearMap.zero_apply, crossed, omega_dualVec, sub_eq_zero]
    have := (h ((α : Aut g)⁻¹ (FreeGroup.of a))).2
    rwa [MulAut.apply_inv_self] at this

/-- The contracted displacement in the generators. -/
def secondMatrix (α : wordStabilizer g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fun p a => (thirdLift ((α : Aut g) (FreeGroup.of a) * (FreeGroup.of a)⁻¹)).third p

/-- The contracted displacement is linear in the class. -/
theorem third_displacement {α : wordStabilizer g} (hα : α ∈ secondTrivial g)
    (x : FreeGroup (Fin g ⊕ Fin g)) :
    (thirdLift ((α : Aut g) x * x⁻¹)).third = secondMatrix α *ᵥ cl x := by
  have hadd : ∀ u v, (thirdLift ((α : Aut g) (u * v) * (u * v)⁻¹)).third =
      (thirdLift ((α : Aut g) u * u⁻¹)).third + (thirdLift ((α : Aut g) v * v⁻¹)).third := by
    intro u v
    have hc : ⁅(α : Aut g) v * v⁻¹, u⁆ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3 :=
      Subgroup.commutator_mem_commutator (hα v) (Subgroup.mem_top u)
    have e : (α : Aut g) (u * v) * (u * v)⁻¹ = ((α : Aut g) u * u⁻¹) *
        (⁅(α : Aut g) v * v⁻¹, u⁆⁻¹ * ((α : Aut g) v * v⁻¹)) := by
      simp only [map_mul, commutatorElement_def]
      group
    rw [e, thirdLift_third_mul (hα u), thirdLift_third_mul
      (Subgroup.lowerCentralSeries_antitone _ (by omega : 2 ≤ 3) (inv_mem hc)),
      thirdLift_of_mem_three (inv_mem hc), zero_add]
  rw [eq_sum_of_additive (fun x => (thirdLift ((α : Aut g) x * x⁻¹)).third) hadd x]
  ext p
  simp only [secondMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The displacement of a product. -/
theorem secondMatrix_mul {α β : wordStabilizer g} (hα : α ∈ secondTrivial g)
    (hβ : β ∈ secondTrivial g) : secondMatrix (α * β) = secondMatrix α + secondMatrix β := by
  refine Matrix.ext_of_mulVec_single fun a => ?_
  rw [Matrix.add_mulVec, ← cl_of, ← third_displacement (mul_mem hα hβ), ← third_displacement hβ]
  have e : ((α * β : wordStabilizer g) : Aut g) (FreeGroup.of a) * (FreeGroup.of a)⁻¹ =
      ((α : Aut g) ((β : Aut g) (FreeGroup.of a)) * ((β : Aut g) (FreeGroup.of a))⁻¹) *
        ((β : Aut g) (FreeGroup.of a) * (FreeGroup.of a)⁻¹) := by
    simp [mul_assoc]
  rw [e, thirdLift_third_mul (hα _), third_displacement hα, cl_apply,
    (crossed_of_mem_secondTrivial hβ).1, Matrix.one_mulVec]

/-- The trace of the contracted displacement. -/
def secondTrace (α : wordStabilizer g) : ℤ := (secondMatrix α).trace

/-- Additivity. -/
theorem secondTrace_mul {α β : wordStabilizer g} (hα : α ∈ secondTrivial g)
    (hβ : β ∈ secondTrivial g) : secondTrace (α * β) = secondTrace α + secondTrace β := by
  rw [secondTrace, secondMatrix_mul hα hβ, Matrix.trace_add, secondTrace, secondTrace]

/-- **Invariance under conjugation.** -/
theorem secondTrace_conj {α : wordStabilizer g} (hα : α ∈ secondTrivial g) (q : wordStabilizer g) :
    secondTrace (q * α * q⁻¹) = secondTrace α := by
  have h : secondMatrix (q * α * q⁻¹) * classMatrix (q : Aut g) =
      classMatrix (q : Aut g) * secondMatrix α := by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← cl_of, ← cl_apply,
      ← third_displacement (Subgroup.Normal.conj_mem inferInstance α hα q),
      ← third_displacement hα, ← (thirdLift_of_mem_two (hα _)).2.2 q]
    simp
  have hi : classMatrix (q : Aut g) * classMatrix (q : Aut g)⁻¹ = 1 := by
    rw [← classMatrix_mul, mul_inv_cancel, classMatrix_one]
  rw [secondTrace, secondTrace, ← Matrix.mul_one (secondMatrix (q * α * q⁻¹)), ← hi,
    ← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hi,
    Matrix.one_mul]

/-- The trace vanishes on what is trivial modulo the fourth term. -/
theorem secondTrace_eq_zero {α : wordStabilizer g} (hα : ∀ x, (α : Aut g) x * x⁻¹ ∈
    (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3) : secondTrace α = 0 :=
  (show ∑ a, secondMatrix α a a = 0 from Finset.sum_eq_zero fun a _ => by
    rw [secondMatrix, thirdLift_of_mem_three (hα _)]
    rfl)

/-- The twist of a block moves every word within the third term. -/
theorem blockTwist_mem_secondTrivial {p h : ℕ} (hph : p + h ≤ g) :
    blockTwist p h hph ∈ secondTrivial g := by
  intro x
  set N := (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2
  suffices (QuotientGroup.mk' N).comp (blockTwistAut g p h).toMonoidHom = QuotientGroup.mk' N by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact mul_inv_eq_one.2 (DFunLike.congr_fun this x)
  refine FreeGroup.ext_hom _ _ fun a => ?_
  show QuotientGroup.mk' N (blockTwistAut g p h (FreeGroup.of a)) = _
  rw [blockTwistAut_of, blockImages]
  split_ifs
  · have hW : blockWord g p h ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := by
      refine list_prod_mem fun w hw => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
      rw [handleWord]
      split
      · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · exact one_mem _
    have hc : QuotientGroup.mk' N ⁅blockWord g p h, FreeGroup.of a⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).2
        (Subgroup.commutator_mem_commutator hW (Subgroup.mem_top _))
    rw [show blockWord g p h * FreeGroup.of a * (blockWord g p h)⁻¹ =
      ⁅blockWord g p h, FreeGroup.of a⁆ * FreeGroup.of a by
        simp [commutatorElement_def, mul_assoc], map_mul, hc, one_mul]
  · rfl

/-- The second order part of the word of the first handles. -/
theorem thirdLift_second_blockWord {h : ℕ} (hh : h ≤ g) :
    cl (blockWord g 0 h) = 0 ∧ (thirdLift (blockWord g 0 h)).second =
      ∑ j : Fin h, (vecMulVec (Pi.single (.inl (Fin.castLE hh j)) 1)
          (Pi.single (.inr (Fin.castLE hh j)) 1) -
        vecMulVec (Pi.single (.inr (Fin.castLE hh j)) 1)
          (Pi.single (.inl (Fin.castLE hh j)) (1 : ℤ))) := by
  induction h with
  | zero => simp [blockWord]
  | succ h ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [blockWord_add, zero_add, blockWord_one, handleWord, dif_pos (by omega : h < g)]
    refine ⟨by simp [ih1], ?_⟩
    rw [map_mul, mul_second, thirdLift_first, ih1, zero_vecMulVec, add_zero, ih2,
      thirdLift_second_commutator, Fin.sum_univ_castSucc, cl_of, cl_of]
    rfl

/-- **The values on the twists.** -/
theorem secondTrace_blockTwist {h : ℕ} (hh : 0 + h ≤ g) :
    secondTrace (blockTwist 0 h hh) = -4 * h * (2 * h + 1) := by
  have hh' : h ≤ g := by omega
  obtain ⟨h1, h2⟩ := thirdLift_second_blockWord hh'
  have hd : ∀ a, secondMatrix (blockTwist 0 h hh) a a = if handle a < h then
      -4 * (h : ℤ) - 2 else 0 := by
    intro a
    rw [secondMatrix, show ((blockTwist 0 h hh : wordStabilizer g) : Aut g) =
      blockTwistAut g 0 h from rfl, blockTwistAut_of, blockImages]
    split_ifs with ha hb hb
    · rw [show blockWord g 0 h * FreeGroup.of a * (blockWord g 0 h)⁻¹ * (FreeGroup.of a)⁻¹ =
        ⁅blockWord g 0 h, FreeGroup.of a⁆ from rfl, thirdLift_third_commutator h1, h2, cl_of]
      have hF : ∀ u v w : Vec g, rightMul (vecMulVec u v - vecMulVec v u) w -
          leftMul w (vecMulVec u v - vecMulVec v u) =
          (2 * omega w u) • v - (2 * omega w v) • u - (4 * omega u v) • w := fun u v w => by
        simp only [rightMul, leftMul, LinearMap.mk₂_apply, Matrix.transpose_vecMulVec, map_sub, LinearMap.sub_apply, contractVec_vecMulVec,
          contractForm_vecMulVec, omega_swap u v]
        module
      rw [map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib, Finset.sum_apply]
      refine (Finset.sum_congr rfl fun c _ => congrFun (hF _ _ _) a).trans ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases a with i | i
      all_goals
        simp only [handle, Sum.elim_inl, Sum.elim_inr] at hb
        have e : ∀ x : Fin h, i = Fin.castLE hh' x ↔ x = ⟨i, hb⟩ := fun x => by
          simp [Fin.ext_iff, eq_comm]
        simp only [omega_single_inl, omega_single_inr, Pi.single_apply, reduceCtorEq, if_false,
          Sum.inl.injEq, Sum.inr.injEq]
        simp [e, Finset.sum_sub_distrib]
        ring
    · omega
    · omega
    · simp
  rw [secondTrace, Matrix.trace]
  simp only [Matrix.diag, hd, Fintype.sum_sum_type]
  have hc : ∑ i : Fin g, (if (i : ℕ) < h then -4 * (h : ℤ) - 2 else 0) =
      (h : ℤ) * (-4 * (h : ℤ) - 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have e : (Finset.univ.filter fun i : Fin g => (i : ℕ) < h) =
        Finset.univ.map (Fin.castLEEmb hh') := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [e, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  show (∑ i : Fin g, if (i : ℕ) < h then -4 * (h : ℤ) - 2 else 0) +
    (∑ i : Fin g, if (i : ℕ) < h then -4 * (h : ℤ) - 2 else 0) = _
  rw [hc]
  ring

end FiniteTypeFoundations.MoritaCore
