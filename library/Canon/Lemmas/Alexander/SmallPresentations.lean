/-
Finite presentations of the free cyclic group, of `ℤ²` and of `ℤ × F₂`.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Small presentations

The presentations `⟨t⟩`, `⟨a, b | [a, b]⟩` and `⟨t, a, b | [t, a], [t, b]⟩`, which are those of
the groups of the unknot, of the Hopf link and of the chain of three circles.
-/

open Multiplicative
open scoped commutatorElement

namespace PresentedGroup

/-- One generator and no relator present the infinite cyclic group. -/
theorem exists_mulEquiv_int :
    ∃ r : Fin 0 → FreeGroup (Fin 1),
      Nonempty (PresentedGroup (Set.range r) ≃* Multiplicative ℤ) := by
  refine ⟨Fin.elim0, ?_⟩
  have h : ∀ w ∈ Set.range (Fin.elim0 : Fin 0 → FreeGroup (Fin 1)),
      FreeGroup.lift (fun _ => ofAdd (1 : ℤ)) w = 1 := by
    rintro w ⟨i, -⟩
    exact i.elim0
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup h)
    (zpowersHom _ (PresentedGroup.of (0 : Fin 1))) ?_ ?_⟩
  · refine PresentedGroup.ext fun j => ?_
    rw [Subsingleton.elim j 0]
    simp
  · ext
    simp

/-- Two generators and their commutator present `ℤ²`. -/
theorem exists_mulEquiv_int_prod_int :
    Nonempty (PresentedGroup (Set.range
      ![⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆]) ≃* Multiplicative (Fin 2 → ℤ)) := by
  set R := Set.range ![⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆] with hR
  have h : ∀ w ∈ R, FreeGroup.lift (fun i => ofAdd (Pi.single i (1 : ℤ))) w = 1 := by
    rintro w ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    simp only [Matrix.cons_val_zero, map_commutatorElement]
    exact (commutatorElement_eq_one_iff_mul_comm).2 (mul_comm _ _)
  have hc : Commute (PresentedGroup.of (rels := R) 0) (PresentedGroup.of 1) := by
    have h1 := PresentedGroup.one_of_mem (rels := R) (x := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆)
      ⟨0, rfl⟩
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_commute.1 h1
  let g : Multiplicative (Fin 2 → ℤ) →* PresentedGroup R :=
    { toFun := fun v => PresentedGroup.of 0 ^ v.toAdd 0 * PresentedGroup.of 1 ^ v.toAdd 1
      map_one' := by simp
      map_mul' := fun v w => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add]
        rw [mul_assoc, mul_assoc, ← mul_assoc (PresentedGroup.of (rels := R) 0 ^ w.toAdd 0),
          (hc.zpow_zpow (w.toAdd 0) (v.toAdd 1)).eq, mul_assoc] }
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup h) g ?_ ?_⟩
  · refine PresentedGroup.ext fun j => ?_
    fin_cases j <;> simp [g]
  · refine MonoidHom.ext fun v => ?_
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [g]

/-- Three generators `t`, `a`, `b` with the relators `[t, a]` and `[t, b]` present `ℤ × F₂`. -/
theorem exists_mulEquiv_int_prod_freeGroup :
    Nonempty (PresentedGroup (Set.range
      ![⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆,
        ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (2 : Fin 3)⁆]) ≃*
        Multiplicative ℤ × FreeGroup (Fin 2)) := by
  set R := Set.range
    ![⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆,
        ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (2 : Fin 3)⁆] with hR
  let v : Fin 3 → Multiplicative ℤ × FreeGroup (Fin 2) :=
    ![(ofAdd 1, 1), (1, FreeGroup.of 0), (1, FreeGroup.of 1)]
  have h : ∀ w ∈ R, FreeGroup.lift v w = 1 := by
    rintro w ⟨i, rfl⟩
    fin_cases i <;>
      simp [v, commutatorElement_def]
  have hc : ∀ j : Fin 2, Commute (PresentedGroup.of (rels := R) 0) (PresentedGroup.of j.succ) := by
    intro j
    have h1 := PresentedGroup.one_of_mem (rels := R)
      (x := ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of j.succ⁆)
      ⟨j, by fin_cases j <;> rfl⟩
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_commute.1 h1
  let g : Multiplicative ℤ × FreeGroup (Fin 2) →* PresentedGroup R :=
    MonoidHom.noncommCoprod (zpowersHom _ (PresentedGroup.of 0))
      (FreeGroup.lift fun j : Fin 2 => PresentedGroup.of j.succ) fun m w => by
        rw [zpowersHom_apply]
        refine Commute.zpow_left ?_ _
        induction w using FreeGroup.induction_on with
        | C1 => rw [_root_.map_one]; exact Commute.one_right _
        | of j => rw [FreeGroup.lift_apply_of]; exact hc j
        | inv_of j hj => rw [_root_.map_inv]; exact hj.inv_right
        | mul x y hx hy => rw [_root_.map_mul]; exact hx.mul_right hy
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup h) g ?_ ?_⟩
  · refine PresentedGroup.ext fun j => ?_
    fin_cases j <;> simp [g, v]
  · refine MonoidHom.ext fun p => ?_
    obtain ⟨m, w⟩ := p
    have hw : PresentedGroup.toGroup h (FreeGroup.lift (fun j : Fin 2 => PresentedGroup.of j.succ) w) =
        (1, w) := by
      refine DFunLike.congr_fun (?_ : ((PresentedGroup.toGroup h).comp
        (FreeGroup.lift fun j : Fin 2 => PresentedGroup.of j.succ)) = MonoidHom.inr _ _) w
      refine FreeGroup.ext_hom _ _ fun j => ?_
      fin_cases j <;> simp [v]
    have hm : PresentedGroup.toGroup h (zpowersHom _ (PresentedGroup.of 0) m) = (m, 1) := by
      simp [v, ← ofAdd_zsmul]
    change PresentedGroup.toGroup h (zpowersHom _ (PresentedGroup.of 0) m *
      FreeGroup.lift (fun j : Fin 2 => PresentedGroup.of j.succ) w) = (m, w)
    rw [_root_.map_mul, hm, hw, Prod.mk_mul_mk, mul_one, one_mul]

end PresentedGroup
