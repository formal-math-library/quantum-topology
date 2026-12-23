/-
An element that acts as `-1` on the classes and commutes with the chain of the first two handles.
-/
import Canon.Casson.Morita.Proofs.Core.BorderedCore

/-!
# The centraliser of a half turn

In genus two the fifth power of the product of the chain of four twists is central in the group of
the chain and acts as `-1` on the classes.  With the half turns of the further handles it gives, in
every genus from two on, an element of the stabiliser of the surface word that acts as `-1` and
commutes with the chain of the first two handles.

## Main results

* `FurtherTheorems.CassonCore.exists_neg_commute_chainTwo`: this element.
* `FurtherTheorems.CassonCore.chainTwo_pow_six`: the twist of the first handle in the chain.
-/

open Matrix

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer genA genB)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations.JohnsonKernel (alpha beta alpha_beta_gen ext_gen)

variable {g n : ℕ}

/-- The sixth power of the chain of two is the inverse of the twist of the first handle. -/
theorem chainTwo_pow_six : (((List.replicate 6 [1, 2]).flatten : List (Fin 5)).map
    chainTwo).prod = (blockTwist 0 1 (by omega))⁻¹ := by
  have h : ∀ a, FreeGroup.mk ((((List.replicate 6 [1, 2]).flatten : List (Fin 5)).map
      chainTwoTable).foldl WordTable.comp WordTable.id a) =
        ((blockTwist 0 1 (by omega) : wordStabilizer 2) : Aut 2)⁻¹ (FreeGroup.of a) := by
    decide +kernel
  refine Subtype.ext ((coe_prod_chainTwo _).ext (L' := fun a =>
    (((List.replicate 6 [1, 2]).flatten : List (Fin 5)).map chainTwoTable).foldl
      WordTable.comp WordTable.id a) (fun a => ?_) fun _ => rfl)
  exact (h a).symm

/-- **The half turn of the first two handles**, the fifth power of the chain. -/
def halfTurn : wordStabilizer 2 :=
  (((List.replicate 5 [1, 2, 3, 4]).flatten : List (Fin 5)).map chainTwo).prod

/-- The half turn commutes with the chain. -/
theorem commute_halfTurn : ∀ i ∈ [1, 2, 3, 4], Commute halfTurn (chainTwo i) := by
  have key : ∀ i ∈ [1, 2, 3, 4], ∀ a, FreeGroup.reduce
      (((((List.replicate 5 [1, 2, 3, 4]).flatten ++ [i]).map chainTwoTable).foldl WordTable.comp
        WordTable.id) a) = FreeGroup.reduce
      ((((i :: (List.replicate 5 [1, 2, 3, 4]).flatten).map chainTwoTable).foldl WordTable.comp
        WordTable.id) a) := by
    decide +kernel
  intro i hi
  have h := prod_chainTwo_eq (key i hi)
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h
  exact h.trans List.prod_cons

/-- The half turn acts as `-1` on the classes. -/
theorem classMatrix_halfTurn : classMatrix (halfTurn : Aut 2) = -1 := by
  have key : ∀ a b : Fin 2 ⊕ Fin 2, cl (FreeGroup.mk
      (((((List.replicate 5 [1, 2, 3, 4]).flatten : List (Fin 5)).map chainTwoTable).foldl
        WordTable.comp WordTable.id) a)) b = (-1 : Matrix _ _ ℤ) b a := by
    decide +kernel
  ext b a
  rw [← key a b, ← coe_prod_chainTwo]
  rfl

/-- The twists of a new handle commute with the automorphisms of the old handles. -/
theorem commute_alpha_beta_addHandles (i : Fin n) (x : wordStabilizer g) :
    Commute (alpha (Fin.natAdd g i)) (addHandles g n x) ∧
      Commute (beta (Fin.natAdd g i)) (addHandles g n x) := by
  have hne : ∀ j : Fin g, Fin.castAdd n j ≠ Fin.natAdd g i := fun j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have hold : ∀ w : FreeGroup (Fin g ⊕ Fin g),
      (alpha (Fin.natAdd g i) : Aut (g + n)) (FreeGroup.map (inclusion g n) w) =
          FreeGroup.map (inclusion g n) w ∧
        (beta (Fin.natAdd g i) : Aut (g + n)) (FreeGroup.map (inclusion g n) w) =
          FreeGroup.map (inclusion g n) w := fun w => by
    constructor
    · refine DFunLike.congr_fun (FreeGroup.ext_hom ((alpha (Fin.natAdd g i) :
        Aut (g + n)).toMonoidHom.comp (FreeGroup.map (inclusion g n)))
          (FreeGroup.map (inclusion g n)) fun a => ?_) w
      rcases a with j | j
      · exact (alpha_beta_gen (Fin.natAdd g i) (Fin.castAdd n j)).1
      · exact (alpha_beta_gen (Fin.natAdd g i) (Fin.castAdd n j)).2.1.trans (if_neg (hne j))
    · refine DFunLike.congr_fun (FreeGroup.ext_hom ((beta (Fin.natAdd g i) :
        Aut (g + n)).toMonoidHom.comp (FreeGroup.map (inclusion g n)))
          (FreeGroup.map (inclusion g n)) fun a => ?_) w
      rcases a with j | j
      · exact (alpha_beta_gen (Fin.natAdd g i) (Fin.castAdd n j)).2.2.1.trans (if_neg (hne j))
      · exact (alpha_beta_gen (Fin.natAdd g i) (Fin.castAdd n j)).2.2.2
  have hgen : ∀ j : Fin g, (addHandles g n x : Aut (g + n)) (genA (Fin.castAdd n j)) =
        FreeGroup.map (inclusion g n) ((x : Aut g) (genA j)) ∧
      (addHandles g n x : Aut (g + n)) (genB (Fin.castAdd n j)) =
        FreeGroup.map (inclusion g n) ((x : Aut g) (genB j)) := fun j => by
    simp [coe_addHandles, genA, genB, addHandlesAut_of, addImages]
  have hnew : ∀ j : Fin n, (addHandles g n x : Aut (g + n)) (genA (Fin.natAdd g j)) =
        genA (Fin.natAdd g j) ∧
      (addHandles g n x : Aut (g + n)) (genB (Fin.natAdd g j)) =
        genB (Fin.natAdd g j) := fun j => by
    simp [coe_addHandles, genA, genB, addHandlesAut_of, addImages]
  constructor <;> refine ext_gen (fun j => ?_) fun j => ?_
  all_goals
    rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
    induction j using Fin.addCases with
    | left j => simp [hgen, hold, alpha_beta_gen, hne]
    | right j => by_cases hj : j = i <;> simp [hnew, alpha_beta_gen, hj]

/-- **An element that acts as `-1` on the classes commutes with the chain of the first two
handles.** -/
theorem exists_neg_commute_chainTwo (n : ℕ) : ∃ ι : wordStabilizer (2 + n),
    classMatrix (ι : Aut (2 + n)) = -1 ∧
      ∀ i ∈ [1, 2, 3, 4], Commute ι (addHandles 2 n (chainTwo i)) := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ ι : wordStabilizer (2 + n),
      (∀ v a, (classMatrix (ι : Aut (2 + n)) *ᵥ v) a =
        if a.elim id id ∈ s.map (Fin.natAddEmb 2) then -v a else v a) ∧
      ∀ x, Commute ι (addHandles 2 n x) by
    obtain ⟨ι, hι, hc⟩ := h Finset.univ
    refine ⟨ι * addHandles 2 n halfTurn, Matrix.ext_of_mulVec_single fun c => funext fun a => ?_,
      fun i hi => (hc _).mul_left ((commute_halfTurn i hi).map _)⟩
    rw [Subgroup.coe_mul, classMatrix_mul, ← Matrix.mulVec_mulVec, hι, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply, coe_addHandles]
    have hmem : ∀ j : Fin (2 + n),
        j ∈ (Finset.univ : Finset (Fin n)).map (Fin.natAddEmb 2) ↔ 2 ≤ (j : ℕ) := fun j => by
      induction j using Fin.addCases with
      | left k => simp [Fin.ext_iff]; omega
      | right k => simp
    by_cases hold : ∃ b, inclusion 2 n b = c
    · obtain ⟨b, rfl⟩ := hold
      rw [classMatrix_addHandlesAut_old, classMatrix_halfTurn]
      by_cases hab : a = inclusion 2 n b
      · subst hab
        rcases b with b | b <;> simp [inclusionMatrix, hmem, inclusion] <;> omega
      · simp [inclusionMatrix, hab]
    · rw [classMatrix_addHandlesAut_new _ (fun b hb => hold ⟨b, hb⟩)]
      by_cases hab : a = c
      · subst hab
        rcases a with a | a <;> induction a using Fin.addCases with
        | left k => first | exact absurd ⟨.inl k, rfl⟩ hold | exact absurd ⟨.inr k, rfl⟩ hold
        | right k => simp
      · simp [hab]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun v a => by simp, fun _ => Commute.one_left _⟩
  | insert i s hi ih =>
    obtain ⟨ι, hι, hc⟩ := ih
    set j := Fin.natAdd 2 i
    refine ⟨(beta j * (alpha j)⁻¹ * beta j) ^ 2 * ι, fun v a => ?_, fun x => ?_⟩
    · rw [Subgroup.coe_mul, classMatrix_mul, ← Matrix.mulVec_mulVec, classMatrix_turn_sq, hι]
      rcases a with a | a <;> by_cases ha : a = j <;> simp [ha, hi, j]
    · obtain ⟨h1, h2⟩ := commute_alpha_beta_addHandles i x
      exact (((h2.mul_left h1.inv_left).mul_left h2).pow_left 2).mul_left (hc x)

end FurtherTheorems.CassonCore
