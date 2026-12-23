import Canon.Honeycomb.LinkRotation
import Canon.Lemmas.Honeycomb.ToricRotation
import Canon.Lemmas.Quantum.ProductOperator
import Mathlib.Data.Finset.NoncommProd

/-!
# Tests for products of one-spin rotations on the links of the square lattice

The tests show that `Honeycomb.linkRotation L X Y` is the product of formula (38), the one-spin
operators `X_j` over the horizontal links times the one-spin operators `Y_k` over the vertical
links; that it is unitary, multiplicative in the pair `(X, Y)` and compatible with adjoints; and
that conjugation by it conjugates an operator on one horizontal link by `X` and an operator on one
vertical link by `Y`. For the quarter turn about the `z` axis on the horizontal links and the third
of a turn about the diagonal axis on the vertical links they compute the images of the Pauli
operators, show that the effective Hamiltonian of the honeycomb model becomes the toric code
Hamiltonian (formula (39)), and show that exchanging the two rotations gives another operator, so
that `U` is not invariant under the translation of the original lattice that exchanges horizontal
and vertical links. The operator `σˣ` on one link is not of this form when `L ≥ 2`.
-/

namespace Honeycomb

namespace LinkRotationTest

open Quantum

/-! ### One-spin operators -/

section Register

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operators acting by one matrix `m` on one qubit each commute. -/
theorem pairwise_commute_siteOp {κ : Type*} (f : κ → ι) (m : Matrix (ZMod 2) (ZMod 2) ℂ)
    (s : Set κ) : s.Pairwise (Function.onFun Commute fun p => siteOp (f p) m) :=
  fun p _ q _ _ => siteOp_comm_of_commute (f p) (f q) rfl

/-- The product over a finite set of qubits of the operators acting by one matrix `m` on one of
these qubits each is the product operator with `m` at these qubits and the identity elsewhere. -/
theorem noncommProd_siteOp {κ : Type*} [DecidableEq κ] (f : κ → ι) (hf : Function.Injective f)
    (m : Matrix (ZMod 2) (ZMod 2) ℂ) (s : Finset κ) :
    s.noncommProd (fun p => siteOp (f p) m) (pairwise_commute_siteOp f m _) =
      tensorOp (fun j => if ∃ p ∈ s, f p = j then m else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [tensorOp_one]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, siteOp, tensorOp_mul]
    congr 1
    funext j
    by_cases hj : j = f a
    · subst hj
      have : ¬ ∃ p ∈ s, f p = f a := fun ⟨p, hp, hpa⟩ => ha (hf hpa ▸ hp)
      simp [this]
    · have hj' : ¬ f a = j := fun h => hj h.symm
      simp [Function.update_of_ne hj, hj']

end Register

variable (L : ℕ) [NeZero L]

/-! ### The product formula -/

/-- Formula (38): `U` is the product over the horizontal links `(x, y, 0)` of the operators acting
by `X` on one link, times the product over the vertical links `(x, y, 1)` of the operators acting
by `Y` on one link. The factors of each product commute. -/
theorem linkRotation_eq_noncommProd (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    linkRotation L X Y =
      (Finset.univ : Finset (ZMod L × ZMod L)).noncommProd
          (fun p => siteOp (p.1, p.2, (0 : Fin 2)) (X : Matrix (ZMod 2) (ZMod 2) ℂ))
          (pairwise_commute_siteOp _ _ _) *
        (Finset.univ : Finset (ZMod L × ZMod L)).noncommProd
          (fun p => siteOp (p.1, p.2, (1 : Fin 2)) (Y : Matrix (ZMod 2) (ZMod 2) ℂ))
          (pairwise_commute_siteOp _ _ _) := by
  rw [noncommProd_siteOp (fun p : ZMod L × ZMod L => (p.1, p.2, (0 : Fin 2)))
      (fun p q h => by simpa [Prod.ext_iff] using h),
    noncommProd_siteOp (fun p : ZMod L × ZMod L => (p.1, p.2, (1 : Fin 2)))
      (fun p q h => by simpa [Prod.ext_iff] using h), tensorOp_mul]
  unfold linkRotation
  congr 1
  funext e
  obtain ⟨x, y, t⟩ := e
  fin_cases t <;> simp

/-! ### Algebra -/

/-- The product of rotations is a unitary operator. -/
theorem linkRotation_mem_unitary (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    linkRotation L X Y ∈ unitary (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) := by
  refine tensorOp_mem_unitary fun e => ?_
  split_ifs
  · exact (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
  · exact (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).1

/-- The product of the trivial rotations is the identity. -/
theorem linkRotation_one : linkRotation L 1 1 = 1 := by
  unfold linkRotation
  simp [tensorOp_one]

/-- Products of rotations multiply rotation by rotation. -/
theorem linkRotation_mul (X Y X' Y' : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    linkRotation L X Y * linkRotation L X' Y' = linkRotation L (X * X') (Y * Y') := by
  unfold linkRotation
  rw [tensorOp_mul]
  congr 1
  funext e
  split_ifs <;> rfl

/-- The adjoint of a product of rotations is the product of the inverse rotations. -/
theorem star_linkRotation (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    star (linkRotation L X Y) = linkRotation L X⁻¹ Y⁻¹ := by
  unfold linkRotation
  rw [star_tensorOp]
  congr 1
  funext e
  split_ifs <;> rfl

/-! ### Conjugation of one-spin operators -/

/-- Conjugation by `U` carries the operator acting by the matrix `m` on the horizontal link
`(x, y, 0)` to the operator acting by `X m X†` on this link. -/
theorem linkRotation_mul_siteOp_mul_star_horizontal
    (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) (x y : ZMod L)
    (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    linkRotation L X Y * siteOp (x, y, 0) m * star (linkRotation L X Y) =
      siteOp (x, y, 0)
        ((X : Matrix (ZMod 2) (ZMod 2) ℂ) * m * star (X : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
  unfold linkRotation
  rw [tensorOp_mul_siteOp_mul_star]
  · simp
  · intro e
    split_ifs
    · exact Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
    · exact Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).1

/-- Conjugation by `U` carries the operator acting by the matrix `m` on the vertical link
`(x, y, 1)` to the operator acting by `Y m Y†` on this link. -/
theorem linkRotation_mul_siteOp_mul_star_vertical
    (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) (x y : ZMod L)
    (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    linkRotation L X Y * siteOp (x, y, 1) m * star (linkRotation L X Y) =
      siteOp (x, y, 1)
        ((Y : Matrix (ZMod 2) (ZMod 2) ℂ) * m * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
  unfold linkRotation
  rw [tensorOp_mul_siteOp_mul_star]
  · simp
  · intro e
    split_ifs
    · exact Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
    · exact Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).1

/-! ### The quarter turn and the third of a turn -/

/-- With the quarter turn about the `z` axis on the horizontal links and the third of a turn about
the diagonal axis on the vertical links, `U` carries `σʸ` on a horizontal link to `σˣ`. -/
theorem linkRotation_turns_pauliY_horizontal (x y : ZMod L) :
    linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩ ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ *
        pauliY (x, y, 0) *
        star (linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
          ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩) = pauliX (x, y, 0) := by
  rw [pauliY_eq_siteOp, linkRotation_mul_siteOp_mul_star_horizontal, pauliX_eq_siteOp]
  exact congrArg _ quarterTurnZ_conj_sigmaY

/-- With the same rotations, `U` fixes `σᶻ` on a horizontal link. -/
theorem linkRotation_turns_pauliZ_horizontal (x y : ZMod L) :
    linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩ ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ *
        pauliZ (x, y, 0) *
        star (linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
          ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩) = pauliZ (x, y, 0) := by
  rw [pauliZ_eq_siteOp, linkRotation_mul_siteOp_mul_star_horizontal]
  exact congrArg _ quarterTurnZ_conj_sigmaZ

/-- With the same rotations, `U` carries `σᶻ` on a vertical link to `σˣ`. -/
theorem linkRotation_turns_pauliZ_vertical (x y : ZMod L) :
    linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩ ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ *
        pauliZ (x, y, 1) *
        star (linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
          ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩) = pauliX (x, y, 1) := by
  rw [pauliZ_eq_siteOp, linkRotation_mul_siteOp_mul_star_vertical, pauliX_eq_siteOp]
  exact congrArg _ thirdTurnDiagonal_conj_sigmaZ

/-- With the same rotations, `U` carries `σʸ` on a vertical link to `σᶻ`. -/
theorem linkRotation_turns_pauliY_vertical (x y : ZMod L) :
    linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩ ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ *
        pauliY (x, y, 1) *
        star (linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
          ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩) = pauliZ (x, y, 1) := by
  rw [pauliY_eq_siteOp, linkRotation_mul_siteOp_mul_star_vertical, pauliZ_eq_siteOp]
  exact congrArg _ thirdTurnDiagonal_conj_sigmaY

/-- Formula (39): with the same rotations, `U` conjugates the effective Hamiltonian (37) of the
honeycomb model, carried to the links of the square lattice `Λ′`, into the toric code Hamiltonian
with both couplings equal to `J_x² J_y² / (16 |J_z|³)`. -/
theorem linkRotation_turns_conj_effectiveHamiltonian (Jx Jy Jz : ℝ) :
    linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩ ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ *
        relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz) *
        star (linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
          ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩) =
      ToricCode.hamiltonian L (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))
        (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) :=
  conj_linkRotation_relabel_effectiveHamiltonian L ⟨quarterTurnZ, quarterTurnZ_mem⟩
    ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ quarterTurnZ_conj_sigmaY quarterTurnZ_conj_sigmaZ
    thirdTurnDiagonal_conj_sigmaZ thirdTurnDiagonal_conj_sigmaY Jx Jy Jz

/-- The two rotations cannot be exchanged: the third of a turn on the horizontal links and the
quarter turn on the vertical links give another operator. -/
theorem linkRotation_turns_ne_swap :
    linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩ ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ ≠
      linkRotation L ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩
        ⟨quarterTurnZ, quarterTurnZ_mem⟩ := by
  intro h
  have h1 := linkRotation_turns_pauliY_horizontal L 0 0
  rw [h, pauliY_eq_siteOp, linkRotation_mul_siteOp_mul_star_horizontal] at h1
  have h2 : siteOp ((0 : ZMod L), (0 : ZMod L), (0 : Fin 2))
      (thirdTurnDiagonal * sigmaY * star thirdTurnDiagonal) = pauliX (0, 0, 0) := h1
  rw [thirdTurnDiagonal_conj_sigmaY, ← pauliZ_eq_siteOp] at h2
  have h3 := congrArg (fun A : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) =>
      (A (EuclideanSpace.single 0 1)).ofLp 0) h2
  simp [pauliX_single, pauliZ_single] at h3

/-! ### Translations of the original lattice -/

/-- The translation of the effective spins by the basis vector `n₂` of the original lattice,
`(a, c) ↦ (a, c + 1)`, exchanges the horizontal and the vertical links of `Λ′`: relabelling the
spins along it carries `U` with the rotations `(X, Y)` to `U` with the rotations `(Y, X)`. -/
theorem relabel_translation_linkRotation (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    relabel ((linkEquiv L).symm.trans
        ((Equiv.addRight ((0, 1) : ZMod L × ZMod (2 * L))).trans (linkEquiv L)))
        (linkRotation L X Y) = linkRotation L Y X := by
  have key : ∀ e : ZMod L × ZMod L × Fin 2,
      (((linkEquiv L).symm.trans
        ((Equiv.addRight ((0, 1) : ZMod L × ZMod (2 * L))).trans (linkEquiv L))).symm e).2.2 = 0 ↔
        e.2.2 = 1 := by
    rintro ⟨x, y, t⟩
    have hsymm : ((linkEquiv L).symm.trans
        ((Equiv.addRight ((0, 1) : ZMod L × ZMod (2 * L))).trans (linkEquiv L))).symm (x, y, t) =
        linkEquiv L ((linkEquiv L).symm (x, y, t) - (0, 1)) := by
      simp [sub_eq_add_neg]
    rw [hsymm]
    fin_cases t
    · change (linkEquiv L ((linkEquiv L).symm (x, y, 0) - (0, 1))).2.2 = 0 ↔ (0 : Fin 2) = 1
      rw [linkEquiv_down_of_horizontal]
      simp
    · change (linkEquiv L ((linkEquiv L).symm (x, y, 1) - (0, 1))).2.2 = 0 ↔ (1 : Fin 2) = 1
      rw [linkEquiv_down_of_vertical]
      simp
  unfold linkRotation
  rw [relabel_tensorOp]
  congr 1
  funext e
  simp only [Function.comp_apply, key e]
  obtain ⟨x, y, t⟩ := e
  fin_cases t <;> simp

/-- The caution after formula (39): the transformation breaks the translational symmetry of the
original model. With the quarter turn on the horizontal links and the third of a turn on the
vertical links, `U` is not invariant under the translation by `n₂`. -/
theorem relabel_translation_linkRotation_turns_ne :
    relabel ((linkEquiv L).symm.trans
        ((Equiv.addRight ((0, 1) : ZMod L × ZMod (2 * L))).trans (linkEquiv L)))
        (linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
          ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩) ≠
      linkRotation L ⟨quarterTurnZ, quarterTurnZ_mem⟩
        ⟨thirdTurnDiagonal, thirdTurnDiagonal_mem⟩ := by
  rw [relabel_translation_linkRotation]
  exact (linkRotation_turns_ne_swap L).symm

/-! ### An operator that is not a product of rotations -/

/-- For `L ≥ 2` the operator `σˣ` on one horizontal link is not of the form `U`, for any two
rotations: `U` acts in the same way on all horizontal links. -/
theorem linkRotation_ne_pauliX (hL : 2 ≤ L) (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ)
    (x y : ZMod L) : linkRotation L X Y ≠ pauliX (x, y, 0) := by
  intro h
  have hne : ((x + 1, y, 0) : ZMod L × ZMod L × Fin 2) ≠ (x, y, 0) := by
    intro h'
    have : Fact (1 < L) := ⟨hL⟩
    have h1 : x + 1 = x := congrArg Prod.fst h'
    simp at h1
  have key : ∀ t : ZMod L × ZMod L × Fin 2 → ZMod 2,
      ∏ j : ZMod L × ZMod L × Fin 2,
          (if j.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) (t j) 0 =
        if t = Pi.single (x, y, 0) 1 then 1 else 0 := by
    intro t
    have h' := congrArg (fun A : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) =>
        (A (EuclideanSpace.single 0 1)).ofLp t) h
    simpa [linkRotation, tensorOp_eq_toEuclideanCLM, toEuclideanCLM_single_apply,
      tensorMatrix_apply, pauliX_single] using h'
  have h0 := key 0
  have h1 := key (Pi.single (x, y, 0) 1)
  rw [if_pos rfl] at h1
  rw [if_neg (fun h' => by simpa using congrFun h' (x, y, 0))] at h0
  have hfac := Finset.prod_ne_zero_iff.mp (h1 ▸ one_ne_zero)
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  by_cases hj0 : j.2.2 = 0
  · have := hfac (x + 1, y, 0) (Finset.mem_univ _)
    rw [Pi.single_eq_of_ne hne] at this
    simp only [hj0, if_true, Pi.zero_apply] at hj
    exact this (by simpa using hj)
  · have := hfac (x, y, 1) (Finset.mem_univ _)
    rw [Pi.single_eq_of_ne (by simp)] at this
    simp only [hj0, if_false, Pi.zero_apply] at hj
    exact this (by simpa using hj)

end LinkRotationTest

end Honeycomb
