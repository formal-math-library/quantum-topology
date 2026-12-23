import Canon.Lemmas.QuantumAffine.AlgebraRelations

/-!
# The central element of a quantum affine algebra

The element `c^{1/2}` of the quantum affine algebra is a central unit, and the relations of its
generators hold with the powers of this unit.

## Main definitions

* `ComparisonTheorems.QuantumAffine.cUnit`: the element `c^{1/2}` as a unit.

## Main statements

* `ComparisonTheorems.QuantumAffine.commute_cUnit_zpow`: its powers are central.
* `ComparisonTheorems.QuantumAffine.h_commutator_x`, `x_commutator`: the commutators of the generators.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace ComparisonTheorems.QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The element `c^{1/2}` as a unit. -/
noncomputable def cUnit : (QuantumAffine C q)ˣ where
  val := cHalf C q 1
  inv := cHalf C q (-1)
  val_inv := by
    have h := mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * freeC (-1)) (v := 1)
      (.inl ⟨1, rfl, rfl⟩)
    rwa [map_mul, map_one] at h
  inv_val := by
    have h := mk_eq_of_rel (C := C) (q := q) (u := freeC (-1) * freeC (- -1)) (v := 1)
      (.inl ⟨-1, rfl, rfl⟩)
    rwa [map_mul, map_one, neg_neg] at h

variable {C q}

/-- The power `c^{n/2}` as a power of the unit. -/
theorem cHalfPow_eq (n : ℤ) : cHalfPow C q n = ((cUnit C q ^ n : (QuantumAffine C q)ˣ) : _) := by
  unfold cHalfPow freeCPow
  split_ifs with hn
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [map_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (not_le.1 hn).le
    rw [map_pow, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, neg_neg]
    rfl

/-- The powers of `c^{1/2}` are central. -/
theorem commute_cUnit_zpow (n : ℤ) (y : QuantumAffine C q) :
    Commute ((cUnit C q ^ n : (QuantumAffine C q)ˣ) : QuantumAffine C q) y := by
  refine Commute.units_zpow_left ?_ n
  obtain ⟨w, rfl⟩ := mk_surjective y
  induction w using FreeAlgebra.induction with
  | grade0 a =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes a _).symm
  | grade1 g =>
    have h := mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * FreeAlgebra.ι ℂ g)
      (v := FreeAlgebra.ι ℂ g * freeC 1) (.inr <| .inl ⟨g, rfl, rfl⟩)
    rwa [map_mul, map_mul] at h
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- `[h_{i,r}, x^s_{j,l}]`. -/
theorem h_commutator_x (s : ℤˣ) (i j : I) (r : {r : ℤ // r ≠ 0}) (l : ℤ) :
    h C q i r * x C q s j l - x C q s j l * h C q i r =
      (((s : ℤ) : ℂ) * ((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j)) •
        (((cUnit C q ^ (-((s : ℤ) * |(r : ℤ)|)) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
          x C q s j (r + l)) := by
  have hrel := mk_eq_of_rel (C := C) (q := q)
    (u := freeH i r * freeX s j l - freeX s j l * freeH i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, r, l, rfl, rfl⟩)
  rw [map_smul, map_mul, show mk C q (freeCPow _) = _ from cHalfPow_eq _, map_sub, map_mul,
    map_mul] at hrel
  exact hrel

/-- `[x^+_{i,r}, x^-_{i,l}]`. -/
theorem x_commutator (i : I) (r l : ℤ) :
    x C q 1 i r * x C q (-1) i l - x C q (-1) i l * x C q 1 i r =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (((cUnit C q ^ (r - l) : (QuantumAffine C q)ˣ) : QuantumAffine C q) * phi C q 1 i (r + l) -
          ((cUnit C q ^ (l - r) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
            phi C q (-1) i (r + l)) := by
  have hrel := mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, r, l, rfl, rfl⟩)
  rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
    show mk C q (freeCPow _) = _ from cHalfPow_eq _,
    show mk C q (freeCPow _) = _ from cHalfPow_eq _] at hrel
  exact hrel

/-- The exchange of the modes of one current. -/
theorem x_exchange (s : ℤˣ) (i j : I) (r l : ℤ) :
    x C q s i (r + 1) * x C q s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x C q s j l * x C q s i (r + 1)) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x C q s i r * x C q s j (l + 1)) -
        x C q s j (l + 1) * x C q s i r := by
  have hrel := mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (r + 1) * freeX s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, j, r, l, rfl, rfl⟩)
  simp only [map_sub, map_mul, map_smul] at hrel
  exact hrel

end ComparisonTheorems.QuantumAffine
