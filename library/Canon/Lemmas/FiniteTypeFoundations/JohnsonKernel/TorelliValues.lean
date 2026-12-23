/-
The values of the pushes in the classes of triples, from computations in genus two and three.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliTensor
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.WordCheck

/-!
# The values of the pushes

The push of the first handle over the second times its twist and the commutator of the pushes
along `a 1` and `a 2` keep the classes.  Their values are found on reduced words in genus two and
three and carried to every genus by a window.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_window_handlePush`: the value
  `-(a 0 ∧ a 1 ∧ b 1)`.
* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_pushA_commutator`: the value
  `a 0 ∧ a 1 ∧ a 2`.
-/

open Matrix
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Aut Vec Tens act cl secondFun classMatrix)

variable {g k p n : ℕ}

/-- A half tensor from computed images under the inverse. -/
theorem halfTensor_eq_of_imageWord (α : wordStabilizer g) (l : List (wordStabilizer g))
    (hl : l.prod = α⁻¹) (T : Tens g)
    (hcl : ∀ a, cl (FreeGroup.mk (imageWord l a)) = Pi.single a 1)
    (hA : ∀ i, secondFun (FreeGroup.mk (imageWord l (.inl i))) = (-2 : ℤ) • T (.inr i))
    (hB : ∀ i, secondFun (FreeGroup.mk (imageWord l (.inr i))) = (2 : ℤ) • T (.inl i)) :
    α ∈ (homologyHom g).ker ∧ halfTensor (α : Aut g) = T := by
  have e : ∀ a, FreeGroup.mk (imageWord l a) = (α : Aut g)⁻¹ (FreeGroup.of a) := fun a => by
    rw [mk_imageWord, hl, Subgroup.coe_inv]
  have h1 : classMatrix (α : Aut g) = 1 := by
    have : classMatrix (α : Aut g)⁻¹ = 1 := Matrix.ext_of_mulVec_single fun a => by
      rw [Matrix.one_mulVec, ← MoritaCore.cl_of, ← MoritaCore.cl_apply, ← e, hcl,
        MoritaCore.cl_of]
    simpa using classMatrix_inv_eq_one this
  refine ⟨mem_ker_of_classMatrix h1, halfTensor_eq h1 ?_⟩
  rw [tensor_of_classMatrix_eq_one h1]
  funext r
  rcases r with i | i
  · simp [genB, ← e, hB]
  · simp [genA, ← e, hA]

/-- A block carries the class of a triple of generators to that of the triple of their places. -/
theorem act_placeMatrix_wedgeTriple (h : p + k ≤ g) (a b c : Fin k ⊕ Fin k) :
    act (placeMatrix h) (wedgeTriple (Pi.single a 1) (Pi.single b 1) (Pi.single c 1)) =
      wedgeTriple (Pi.single (place h a) 1) (Pi.single (place h b) 1)
        (Pi.single (place h c) 1) := by
  simp only [act_wedgeTriple, ← MoritaCore.cl_of, ← cl_map_place, FreeGroup.map.of]

/-- The value in genus two. -/
private theorem halfTensor_handlePush :
    handlePush 1 * alpha 0 ∈ (homologyHom 2).ker ∧
      halfTensor ((handlePush 1 * alpha 0 : wordStabilizer 2) : Aut 2) =
        -wedgeTriple (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) (Pi.single (.inr 1) 1) :=
  halfTensor_eq_of_imageWord _ [(alpha 0)⁻¹, (handlePush 1)⁻¹] (by simp) _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The value in genus three. -/
private theorem halfTensor_pushA :
    ⁅pushA (n := 1) 0, pushA 1⁆ ∈ (homologyHom 3).ker ∧
      halfTensor ((⁅pushA (n := 1) 0, pushA 1⁆ : wordStabilizer 3) : Aut 3) =
        wedgeTriple (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) (Pi.single (.inl 2) 1) :=
  halfTensor_eq_of_imageWord _
    [exchange (1 : Fin 2), gamma (0 : Fin 2), alpha 1, (exchange (1 : Fin 2))⁻¹,
      gamma (0 : Fin 2), alpha 1,
      exchange (1 : Fin 2), (alpha 1)⁻¹, (gamma (0 : Fin 2))⁻¹, (exchange (1 : Fin 2))⁻¹,
      (alpha 1)⁻¹, (gamma (0 : Fin 2))⁻¹]
    (by
      have h : shift 1 1 = exchange (1 : Fin 2) := shift_eq (1 : Fin 2)
      simp [pushA, push, h, handlePushA_eq, commutatorElement_def, mul_assoc])
    _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The push of the first handle over the second times its twist** keeps the classes and has
value `-(a 0 ∧ a 1 ∧ b 1)`. -/
theorem johnsonValue_window_handlePush (h : 0 + 2 ≤ n + 2) :
    ∃ hk : window h (handlePush 1 * alpha 0) ∈ (homologyHom (n + 2)).ker,
      johnsonValue ⟨_, hk⟩ = Multiplicative.ofAdd
        (-tripleClass (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) (Pi.single (.inr 1) 1)) := by
  refine ⟨window_mem_ker h halfTensor_handlePush.1, ?_⟩
  rw [johnsonValue_apply, halfTensor_window h halfTensor_handlePush.1, halfTensor_handlePush.2,
    map_neg, act_placeMatrix_wedgeTriple, Submodule.Quotient.mk_neg]
  simp [tripleClass, place, placeHandle]

/-- **The commutator of two pushes** keeps the classes and has value `a 0 ∧ a 1 ∧ a 2`. -/
theorem johnsonValue_pushA_commutator :
    ∃ hk : ⁅pushA (n := n + 1) 0, pushA 1⁆ ∈ (homologyHom (n + 3)).ker,
      johnsonValue ⟨_, hk⟩ = Multiplicative.ofAdd
        (tripleClass (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) (Pi.single (.inl 2) 1)) := by
  have h3 : 0 + 3 ≤ n + 3 := by omega
  have e : ⁅pushA (n := n + 1) 0, pushA 1⁆ = window h3 ⁅pushA (n := 1) 0, pushA 1⁆ := by
    obtain ⟨hA, -⟩ := window_handlePushAB (k := 1) (n := n + 1) h3
    have he : window h3 (shift 1 1) = shift (n + 1) 1 := by
      rw [show shift 1 1 = exchange (1 : Fin 2) from shift_eq (1 : Fin 2),
        window_exchange_eq_shift]
      rfl
    simp [pushA, push, map_commutatorElement, hA, he]
  have hk : ⁅pushA (n := n + 1) 0, pushA 1⁆ ∈ (homologyHom (n + 3)).ker :=
    e ▸ window_mem_ker h3 halfTensor_pushA.1
  refine ⟨hk, ?_⟩
  have e2 : (⟨2, by omega⟩ : Fin (n + 3)) = 2 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < n + 3)).symm
  simp only [johnsonValue_apply, e]
  rw [halfTensor_window h3 halfTensor_pushA.1, halfTensor_pushA.2, act_placeMatrix_wedgeTriple]
  simp [tripleClass, place, placeHandle, e2]

end FiniteTypeFoundations.JohnsonKernel
