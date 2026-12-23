/-
The class of a commutator of weight three in the free group of rank two.
-/
import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.GroupTheory.LieClass
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Commutators of weight three in the free group of rank two

For `c = ⁅x₀, x₁⁆` the function `x ↦ ⁅c, x⁆` modulo `Γ₄` is additive in the exponent sums of `x`,
and its value at `x₀` is not of order two.

## Main definitions

* `FiniteTypeFoundations.TripleCommutator.tripleValue`: that additive function.
-/

open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.TripleCommutator

/-- The commutator of the two letters. -/
def baseCommutator : FreeGroup (Fin 2) := ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆

/-- The exponent sums of the two letters. -/
def letterSums : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

/-- A commutator of weight three lies in `Γ₃`. -/
theorem commutator_mem (x : FreeGroup (Fin 2)) :
    ⁅baseCommutator, x⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2 :=
  Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    (Subgroup.mem_top _)

/-- The class of such a commutator commutes with every class. -/
theorem mk_commutator_comm (x y : FreeGroup (Fin 2)) :
    Commute (QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 3)
        ⁅baseCommutator, x⁆)
      (QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 3) y) :=
  commutatorElement_eq_one_iff_commute.1 <| (map_commutatorElement _ _ _).symm.trans
    ((QuotientGroup.eq_one_iff _).2
      (Subgroup.commutator_mem_commutator (commutator_mem x) (Subgroup.mem_top y)))

/-- The class of `⁅c, x⁆`, as a homomorphism in `x`. -/
def tripleClass : FreeGroup (Fin 2) →* Group.lowerCentralPiece (FreeGroup (Fin 2)) 2 where
  toFun x := ⟨QuotientGroup.mk ⁅baseCommutator, x⁆, Subgroup.mem_map_of_mem _ (commutator_mem x)⟩
  map_one' := Subtype.ext ((congrArg QuotientGroup.mk (commutatorElement_one_right _)).trans rfl)
  map_mul' x y := Subtype.ext <| by
    change QuotientGroup.mk' _ ⁅baseCommutator, x * y⁆ =
      QuotientGroup.mk' _ ⁅baseCommutator, x⁆ * QuotientGroup.mk' _ ⁅baseCommutator, y⁆
    rw [show ⁅baseCommutator, x * y⁆ = ⁅baseCommutator, x⁆ * (x * ⁅baseCommutator, y⁆ * x⁻¹) by
      simp only [commutatorElement_def]; group, map_mul]
    congr 1
    rw [map_mul, map_mul, map_inv, ← (mk_commutator_comm y x).eq, mul_inv_cancel_right]

/-- The additive function with the values of `tripleClass` at the two letters. -/
def tripleValue (a : Fin 2 → ℤ) : Group.lowerCentralPiece (FreeGroup (Fin 2)) 2 :=
  tripleClass (FreeGroup.of 0) ^ a 0 * tripleClass (FreeGroup.of 1) ^ a 1

/-- It is additive. -/
theorem tripleValue_add (a b : Fin 2 → ℤ) :
    tripleValue (a + b) = tripleValue a * tripleValue b := by
  have h : Commute (tripleClass (FreeGroup.of 0)) (tripleClass (FreeGroup.of 1)) :=
    Subtype.ext (mk_commutator_comm _ _).eq
  simp only [tripleValue, Pi.add_apply, zpow_add, mul_assoc]
  rw [← mul_assoc (tripleClass (FreeGroup.of 0) ^ b 0), (h.zpow_zpow (b 0) (a 1)).eq, mul_assoc]

/-- On the exponent sums of a word it is the class of the commutator with the word. -/
theorem tripleValue_letterSums (x : FreeGroup (Fin 2)) :
    tripleValue (letterSums x).toAdd = tripleClass x := by
  have hsum : ∀ i, (letterSums (FreeGroup.of i)).toAdd = Pi.single i 1 := fun i => by
    rw [letterSums, FreeGroup.lift_apply_of, toAdd_ofAdd]
  refine DFunLike.congr_fun (f := MonoidHom.mk' (fun x => tripleValue (letterSums x).toAdd)
    fun x y => by simp [tripleValue_add]) (g := tripleClass)
    (FreeGroup.ext_hom _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) x <;>
    refine (congrArg tripleValue (hsum _)).trans ?_ <;>
    simp only [tripleValue, Pi.single_eq_same, Pi.single_eq_of_ne zero_ne_one,
      Pi.single_eq_of_ne one_ne_zero, zpow_one, zpow_zero, one_mul, mul_one]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The class of `⁅c, x₀⁆` is not of order two. -/
theorem tripleClass_of_zero_mul_self_ne_one :
    (tripleClass (FreeGroup.of 0)).1 * (tripleClass (FreeGroup.of 0)).1 ≠ 1 := fun e => by
  have h1 := (QuotientGroup.eq_one_iff _).1 e
  have hl : FreeGroup.LeadsIn ℚ (Fin 2) 3 ⁅baseCommutator, (FreeGroup.of 0 : FreeGroup (Fin 2))⁆
      ⁅⁅FreeLieAlgebra.of ℚ (0 : Fin 2), FreeLieAlgebra.of ℚ (1 : Fin 2)⁆,
        FreeLieAlgebra.of ℚ (0 : Fin 2)⁆ := by
    have h2 := ((FreeGroup.leadsIn_of (R := ℚ) (0 : Fin 2)).commutator
      (FreeGroup.leadsIn_of (R := ℚ) (1 : Fin 2))).commutator
      (FreeGroup.leadsIn_of (R := ℚ) (0 : Fin 2))
    simp only [baseCommutator, commutatorElement_def]
    exact h2
  have hz := (FreeGroup.leadsIn_lieClass (K := ℚ) 3 h1).1
  have h0 : FreeGroup.LeadsIn ℚ (Fin 2) 3
      (⁅baseCommutator, (FreeGroup.of 0 : FreeGroup (Fin 2))⁆ *
        ⁅baseCommutator, (FreeGroup.of 0 : FreeGroup (Fin 2))⁆) 0 :=
    ⟨GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) hz, Submodule.zero_mem _, by
      rw [map_zero, GradedCompletion.mem_degreeGE.mp hz 3 (Nat.lt_succ_self _)]⟩
  have e2 := (hl.mul (by norm_num) hl).lieClass_eq.symm.trans h0.lieClass_eq
  have e3 := congrArg (fun u => FreeLieAlgebra.lift ℚ
    (![!![0, 1; 0, 0], !![0, 0; 1, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ) u 0 1) e2
  simp [FreeLieAlgebra.lift_of_apply, Ring.lie_def] at e3

end FiniteTypeFoundations.TripleCommutator

end
