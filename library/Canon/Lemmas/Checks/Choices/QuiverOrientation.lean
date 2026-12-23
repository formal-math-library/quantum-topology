/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KLR.OrientedDatum
import Canon.Lemmas.KLR.Rescale

/-!
# Turning the arrows of a quiver

The matrix `KLRAlgebra.orientedDatum Γ` is written with the directions of the arrows of the quiver
`Γ`.  Its algebra does not depend on them: if two quivers have the same number of arrows between
any two different vertices, in both directions together, then a change of signs of the crossings is
an isomorphism of their algebras, which keeps the idempotents, the dots and the degrees.

## Main results

* `Checks.QuiverOrientation.exists_isRescaling`: the signs.
* `Checks.QuiverOrientation.exists_algEquiv`: the isomorphism.
-/

universe u v w w'

namespace Checks.QuiverOrientation

open KLRAlgebra MvPolynomial

variable {I : Type u} {k : Type v} [CommRing k] {Γ : Quiver.{w} I} {Γ' : Quiver.{w'} I}

/-- Quivers with the same number of arrows between any two different vertices, in both directions
together, have matrices that differ by signs of the crossings. -/
theorem exists_isRescaling
    (h : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) =
      Nat.card (Γ'.Hom i j) + Nat.card (Γ'.Hom j i)) :
    ∃ η : I → I → kˣ, (∀ i j, η i j = 1 ∨ η i j = -1) ∧
      IsRescaling (orientedDatum (k := k) Γ) (orientedDatum Γ') (fun _ => 1) η := by
  classical
  let s : I → I → kˣ := fun i j => (-1) ^ (Nat.card (Γ.Hom i j) + Nat.card (Γ'.Hom i j))
  have hs : ∀ i j, i ≠ j → s i j = s j i := fun i j hij => by
    have h1 := h i j hij
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  refine ⟨fun i j => if WellOrderingRel i j then s i j else 1, fun i j => ?_, ⟨fun i => ?_,
    fun i j hij m => ?_⟩⟩
  · dsimp only
    split_ifs
    exacts [neg_one_pow_eq_or _ _, Or.inl rfl]
  · rw [if_neg (irrefl i), mul_one]
  · have hη : (if WellOrderingRel i j then s i j else 1) *
        (if WellOrderingRel j i then s j i else 1) = s i j := by
      rcases trichotomous_of WellOrderingRel i j with hlt | rfl | hlt
      · rw [if_pos hlt, if_neg (asymm hlt), mul_one]
      · exact absurd rfl hij
      · rw [if_neg (asymm hlt), if_pos hlt, one_mul, hs i j hij]
    have hQ : orientedDatum (k := k) Γ i j =
        C ((s i j : kˣ) : k) * orientedDatum (k := k) Γ' i j := by
      simp only [orientedDatum, if_neg hij, h i j hij, s, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, map_pow, map_neg, map_one]
      rw [← mul_assoc, ← pow_add, add_assoc, pow_add (-1 : MvPolynomial (Fin 2) k),
        ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hQ, coeff_C_mul, ← Units.val_mul, hη]
    simp

/-- **The algebra of a quiver does not depend on the directions of its arrows**: quivers with the
same number of arrows between any two different vertices, in both directions together, have
isomorphic algebras, by an isomorphism that keeps the idempotents, the dots and the degrees and
changes the signs of some crossings. -/
theorem exists_algEquiv
    (h : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) =
      Nat.card (Γ'.Hom i j) + Nat.card (Γ'.Hom j i)) (ν : Multiset I) :
    ∃ φ : KLRAlgebra (orientedDatum (k := k) Γ) ν ≃ₐ[k] KLRAlgebra (orientedDatum (k := k) Γ') ν,
      (∀ i : Seq ν, φ (idem (orientedDatum Γ) i) = idem (orientedDatum Γ') i) ∧
      (∀ (a : Fin (Multiset.card ν)) (i : Seq ν),
        φ (dot (orientedDatum Γ) a i) = dot (orientedDatum Γ') a i) ∧
      (∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
        φ (cross (orientedDatum Γ) a i) = cross (orientedDatum Γ') a i ∨
          φ (cross (orientedDatum Γ) a i) = -cross (orientedDatum Γ') a i) ∧
      ∀ (c : I → I → ℤ) (d : ℤ) (x : KLRAlgebra (orientedDatum (k := k) Γ) ν),
        φ x ∈ grading c (orientedDatum Γ') ν d ↔ x ∈ grading c (orientedDatum Γ) ν d := by
  obtain ⟨η, hη, hr⟩ := exists_isRescaling (k := k) h
  refine ⟨hr.algEquiv ν, fun i => hr.hom_idem i, fun a i => ?_, fun a i => ?_, fun c d x =>
    ⟨fun hx => ?_, hr.hom_mem_grading c⟩⟩
  · rw [hr.algEquiv_apply, hr.hom_dot, Units.val_one, one_smul]
  · rw [hr.algEquiv_apply, hr.hom_cross]
    rcases hη (i (lo a)) (i (hi a)) with e | e <;> rw [e] <;> simp
  · rw [← hr.symm_hom_hom x]
    exact hr.symm.hom_mem_grading c hx

end Checks.QuiverOrientation
