import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DualToriLevi
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoDualTori

/-!
# The Levi subgroups of `GL₂`

The centraliser in `GL₂` of a cocharacter of a maximal torus is the whole group or the torus.
-/

noncomputable section

open HopfAlgebra HopfPoint Matrix

namespace ComplementaryLemmas.GLTwoFrobenius

variable {k : Type} [Field k] {p f : ℕ} [Fact p.Prime] [CharP k p]

/-- The matrices that commute with a diagonal matrix with two eigenvalues. -/
theorem commute_iff_mem_diagonalTorus {d g : Points k (GLTwo k) k} {a b : k}
    (hd : ((pointsEquiv k k).symm d).val = !![a, 0; 0, b]) (hab : a ≠ b) :
    Commute d g ↔ g ∈ (diagonalTorus k).map (pointsEquiv k k).toMonoidHom := by
  obtain ⟨g, rfl⟩ := (pointsEquiv k k).surjective g
  obtain ⟨d, rfl⟩ := (pointsEquiv k k).surjective d
  rw [MulEquiv.symm_apply_apply] at hd
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, mem_diagonalTorus, Commute, SemiconjBy,
    ← map_mul, ← map_mul, (pointsEquiv k k).injective.eq_iff, Units.ext_iff, Units.val_mul,
    Units.val_mul, hd]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    have h3 : (a - b) * g 0 1 = 0 := by linear_combination h1
    have h4 : (a - b) * g 1 0 = 0 := by linear_combination -h2
    exact ⟨(mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hab),
      (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hab)⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, mul_comm]

/-- A scalar matrix commutes with all matrices. -/
theorem commute_of_scalar {d : Points k (GLTwo k) k} {a : k}
    (hd : ((pointsEquiv k k).symm d).val = !![a, 0; 0, a]) (g : Points k (GLTwo k) k) :
    Commute d g := by
  refine (pointsEquiv k k).symm.injective (Units.ext ?_)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

section Conjugate

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {φ φ' : GLTwo k →ₐc[k] GLTwo k} {P : DualTori φ φ' Bool X Y} {h : Points k (GLTwo k) k}
  {d : (Multiplicative X →* k) → Points k (GLTwo k) k} (hP : ∀ t, P.point t = h * d t * h⁻¹)
  {x x' : X} (hd : ∀ t, ((pointsEquiv k k).symm (d t)).val = !![t (.ofAdd x), 0; 0, t (.ofAdd x')])
  {y : Y} [Infinite k]

include hP hd

/-- The centraliser of a cocharacter with scalar values is the whole group. -/
theorem levi_eq_top
    (hy : P.splitting.rootDatum.toLinearMap x y = P.splitting.rootDatum.toLinearMap x' y) :
    P.levi y = ⊤ := by
  refine top_unique fun g _ => P.mem_levi_iff.2 fun a => ?_
  have h1 := hd (P.value y a)
  rw [P.value_apply, P.value_apply, ← hy] at h1
  rw [hP, ← (commute_of_scalar h1 h).eq, mul_inv_cancel_right]
  exact commute_of_scalar h1 g

/-- The centraliser of another cocharacter is the torus. -/
theorem coe_levi_eq_range
    (hr : Set.range d = (diagonalTorus k).map (pointsEquiv k k).toMonoidHom)
    (hy : P.splitting.rootDatum.toLinearMap x y ≠ P.splitting.rootDatum.toLinearMap x' y) :
    (P.levi y : Set (Points k (GLTwo k) k)) = Set.range P.point := by
  ext g
  refine P.mem_levi_iff.trans ⟨fun hg => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := DualTori.exists_pow_ne_one (k := k) (sub_ne_zero.2 hy)
    have h1 := hd (P.value y a)
    rw [P.value_apply, P.value_apply] at h1
    have h2 := (commute_iff_mem_diagonalTorus (g := h⁻¹ * g * h) h1 fun h =>
      ha (by rw [_root_.zpow_sub, Units.ext h, mul_inv_cancel])).1 ((Commute.conj_iff h).1 (by
        rw [← hP]
        simpa [mul_assoc] using hg a))
    obtain ⟨t, ht⟩ := hr.superset h2
    exact ⟨t, by rw [hP, ht]; group⟩
  · rintro ⟨t, rfl⟩ a
    exact (torusPoint_mul P.splitting.torus _ _).symm.trans
      ((congrArg P.point (mul_comm _ _)).trans (torusPoint_mul P.splitting.torus _ _))

end Conjugate

section IsConj

open ReductivePinningSanity.GL2

variable {P : DualTori (frobenius k p f) (frobenius k p f) Bool XG (ℤ × ℤ)}
  (hP : (dualTori k p f).IsConj P ⊤ ⊤)

include hP

theorem toLinearMap_eq (x : XG) (y : ℤ × ℤ) : P.splitting.rootDatum.toLinearMap x y = x y := by
  rw [hP.1]
  rfl

theorem toLinearMap_eq' (y : ℤ × ℤ) (x : XG) : P.splitting'.rootDatum.toLinearMap y x = x y := by
  rw [P.rootDatum_eq]
  exact toLinearMap_eq hP x y

theorem apply_root_eq_zero_iff (i : Bool) (y : ℤ × ℤ) :
    P.splitting.rootDatum.toLinearMap (P.splitting.rootDatum.root i) y = 0 ↔ y.1 = y.2 := by
  rw [hP.1]
  cases i
  · exact neg_eq_zero.trans sub_eq_zero
  · exact sub_eq_zero

theorem apply_coroot_eq_zero_iff (i : Bool) (x : XG) :
    P.splitting.rootDatum.toLinearMap x (P.splitting.rootDatum.coroot i) = 0 ↔
      x (1, 0) = x (0, 1) := by
  rw [hP.1]
  have h (v : ℤ × ℤ) : x v = v.1 * x (1, 0) + v.2 * x (0, 1) := apply_eq x v
  cases i
  · exact (iff_of_eq (congrArg (· = 0) (h (-1, 1)))).trans (by constructor <;> intro h <;> linarith)
  · exact (iff_of_eq (congrArg (· = 0) (h (1, -1)))).trans (by constructor <;> intro h <;> linarith)

variable [Infinite k]

/-- The Levi subgroup of a central cocharacter. -/
theorem levi_of_eq {y : ℤ × ℤ} (hy : y.1 = y.2) : P.levi y = ⊤ := by
  obtain ⟨g, -, hg⟩ := hP.2.1
  exact levi_eq_top hg symm_point (by rwa [toLinearMap_eq hP, toLinearMap_eq hP])

/-- The Levi subgroup of a cocharacter that is not central. -/
theorem levi_of_ne {y : ℤ × ℤ} (hy : y.1 ≠ y.2) :
    (P.levi y : Set (Points k (GLTwo k) k)) = Set.range P.point := by
  obtain ⟨g, -, hg⟩ := hP.2.1
  exact coe_levi_eq_range hg symm_point range_point (by rwa [toLinearMap_eq hP, toLinearMap_eq hP])

/-- The Levi subgroup of a central cocharacter of the dual torus. -/
theorem levi'_of_eq {x : XG} (hx : x (1, 0) = x (0, 1)) : P.levi' x = ⊤ := by
  obtain ⟨g, -, hg⟩ := hP.2.2
  exact levi_eq_top (P := P.symm) hg symm_point' ((toLinearMap_eq' hP _ _).trans
    (hx.trans (toLinearMap_eq' hP _ _).symm))

/-- The Levi subgroup of a cocharacter of the dual torus that is not central. -/
theorem levi'_of_ne {x : XG} (hx : x (1, 0) ≠ x (0, 1)) :
    (P.levi' x : Set (Points k (GLTwo k) k)) = Set.range P.point' := by
  obtain ⟨g, -, hg⟩ := hP.2.2
  exact coe_levi_eq_range (P := P.symm) hg symm_point' range_point' fun h =>
    hx ((toLinearMap_eq' hP _ _).symm.trans (h.trans (toLinearMap_eq' hP _ _)))

end IsConj

end ComplementaryLemmas.GLTwoFrobenius
