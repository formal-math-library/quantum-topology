/-
Retracts of families and their cones.
-/
import Canon.Lemmas.Dowlin.Family.Equivalence

/-!
# Retracts of families

Matrices `Φ`, `π` with `Φ * π = 1` and `π * Φ` homotopic to the identity, compatible with
intertwiners, cut out of a family a smaller one with matrices `Φ * mat c * π`
(`Dowlin.Family.retract`).  The inclusion `Φ` is then an equivalence of families from the retract
to the family (`Dowlin.Family.retractEquivalence`).

## Main declarations

* `Dowlin.Family.IsRetraction`, `Dowlin.Family.retract`, `Dowlin.Family.retractEquivalence`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

/-- `Φ`, `π` exhibit the generators `ι'` with intertwiners `g` as a retract of the family `F` up
to homotopy. -/
structure IsRetraction (F : Family R m ι)
    (Φ : (Fin m → Bool) → Matrix ι' ι (MvPolynomial (Fin m) R))
    (π : (Fin m → Bool) → Matrix ι ι' (MvPolynomial (Fin m) R)) (g : Fin m → ι' → R) : Prop where
  mul_eq_one : ∀ c, Φ c * π c = 1
  exists_homotopy : ∀ c, ∃ h, π c * Φ c - 1 = F.mat c * h + h * F.mat c
  intertwine_incl : ∀ c i, diagonal (fun x => C (g i x)) *
      (Φ (update c i true)).map (substVar i 0) =
    (Φ (update c i false)).map (substVar i 0) * diagonal (fun x => C (F.gauge i x))
  intertwine_proj : ∀ c i, diagonal (fun x => C (F.gauge i x)) *
      (π (update c i true)).map (substVar i 0) =
    (π (update c i false)).map (substVar i 0) * diagonal (fun x => C (g i x))

namespace IsRetraction

variable {F : Family R m ι} {Φ : (Fin m → Bool) → Matrix ι' ι (MvPolynomial (Fin m) R)}
  {π : (Fin m → Bool) → Matrix ι ι' (MvPolynomial (Fin m) R)} {g : Fin m → ι' → R}

/-- The composite `π * Φ` commutes with the family. -/
theorem commute (h : IsRetraction F Φ π g) (c : Fin m → Bool) :
    F.mat c * (π c * Φ c) = π c * Φ c * F.mat c := by
  obtain ⟨k, hk⟩ := h.exists_homotopy c
  rw [sub_eq_iff_eq_add] at hk
  rw [hk]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
    F.sq, smul_mul_assoc, Matrix.one_mul]
  rw [Matrix.mul_assoc k, F.sq, mul_smul_comm, Matrix.mul_one]
  abel

/-- `Φ` is a chain map to the retract. -/
theorem incl_comm (h : IsRetraction F Φ π g) (c : Fin m → Bool) :
    Φ c * F.mat c * π c * Φ c = Φ c * F.mat c := by
  rw [Matrix.mul_assoc (Φ c * F.mat c), Matrix.mul_assoc (Φ c), h.commute, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h.mul_eq_one, Matrix.one_mul]

/-- The retracted matrices square to the same scalar. -/
theorem mul_self (h : IsRetraction F Φ π g) (c : Fin m → Bool) :
    Φ c * F.mat c * π c * (Φ c * F.mat c * π c) =
      (C F.omega + ∑ i, X i * C (F.slope i (c i))) • 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.incl_comm, Matrix.mul_assoc (Φ c), F.sq,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h.mul_eq_one]

/-- The retracted matrices intertwine. -/
theorem intertwines (h : IsRetraction F Φ π g) (c : Fin m → Bool) (i : Fin m) :
    diagonal (fun x => C (g i x)) *
        ((Φ (update c i true)) * F.mat (update c i true) * π (update c i true)).map (substVar i 0) =
      ((Φ (update c i false)) * F.mat (update c i false) *
        π (update c i false)).map (substVar i 0) * diagonal (fun x => C (g i x)) := by
  simp only [Matrix.map_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.intertwine_incl]
  rw [Matrix.mul_assoc _ (diagonal _), F.intertwine, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (diagonal _), h.intertwine_proj, ← Matrix.mul_assoc]

end IsRetraction

variable (F : Family R m ι) {Φ : (Fin m → Bool) → Matrix ι' ι (MvPolynomial (Fin m) R)}
  {π : (Fin m → Bool) → Matrix ι ι' (MvPolynomial (Fin m) R)} {g : Fin m → ι' → R}

/-- **The retract of a family.** -/
noncomputable def retract (h : IsRetraction F Φ π g) : Family R m ι' where
  mat c := Φ c * F.mat c * π c
  omega := F.omega
  slope := F.slope
  gauge := g
  sq := h.mul_self
  intertwine := h.intertwines

/-- **The inclusion of a retract is an equivalence.** -/
noncomputable def retractEquivalence (h : IsRetraction F Φ π g) :
    Equivalence (F.retract h) F where
  map := Φ
  omega_eq := rfl
  slope_eq := rfl
  comm c := by
    show Φ c * F.mat c * π c * Φ c = Φ c * F.mat c
    exact h.incl_comm c
  intertwine := h.intertwine_incl
  contractible c := by
    obtain ⟨k, hk⟩ := h.exists_homotopy c
    refine exists_homotopy_of_sq_zero
      (w := (C F.omega + ∑ i, X i * C (F.slope i (c i))) • 1) ?_
      (fun A => (Commute.one_left A).smul_left _) (H := fromBlocks 0 0 (π c) k)
      (N := fromBlocks 0 (Φ c * k) 0 0) ?_ ?_
    · simp only [retract, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, h.mul_self c, h.incl_comm c, F.sq,
        add_neg_cancel]
      rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
    · simp only [retract, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
        h.mul_eq_one, neg_zero]
      refine congrArg₂ (fun a b => fromBlocks _ _ a b) ?_ ?_
      · rw [neg_add_eq_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.commute c,
          Matrix.mul_assoc, Matrix.mul_assoc, h.mul_eq_one, Matrix.mul_one]
      · linear_combination (norm := abel) hk
    · simp [fromBlocks_multiply, ← fromBlocks_zero]

end Family

end Dowlin
