import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.DrinfeldCount
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoProjectiveLine
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Transport

/-!
# Deligne–Lusztig induction from the nonsplit tori of `SL₂`

The Deligne–Lusztig variety of a nonsplit torus of `SL₂` is the Drinfeld curve
`x y ^ q - y x ^ q = 1`. The number of its twisted points gives the traces, and the function induced
from the trivial character of the torus is `2` less the number of fixed points on the projective
line over the field with `q` elements.

## Main results

* `ComplementaryLemmas.SLTwoFrobenius.deligneLusztigTrace_eq`: the traces.
* `ComplementaryLemmas.SLTwoFrobenius.induction_one_of_map_eq_mul_weyl`: the induced function.
-/

noncomputable section

open scoped MatrixGroups
open HopfAlgebra HopfAlgebra.SLTwo Matrix MulAction

namespace ComplementaryLemmas.SLTwoFrobenius

section Matrices

variable {k : Type} [Field k] {φ : k →+* k} {h : SL(2, k)}
  (hh : SpecialLinearGroup.map φ h = h * weyl)

include hh

/-- The Deligne–Lusztig variety of a nonsplit torus: the first column of `x h` is determined by the
second. -/
theorem mem_deligneLusztigVariety_iff {x : SL(2, k)} :
    x ∈ (SpecialLinearGroup.map φ).deligneLusztigVariety
      (upperHom.range.map (MulAut.conj h).toMonoidHom) ↔
        ∀ i, (x * h).1 i 0 = -φ ((x * h).1 i 1) := by
  have h1 : x ∈ (SpecialLinearGroup.map φ).deligneLusztigVariety
      (upperHom.range.map (MulAut.conj h).toMonoidHom) ↔
        ∃ c, upperHom c = (x * h)⁻¹ * SpecialLinearGroup.map φ (x * h) * weyl⁻¹ := by
    rw [MonoidHom.deligneLusztigVariety, Set.mem_ofPred_eq, MonoidHom.langMap]
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_range]
    refine exists_congr fun c ↦ Eq.congr rfl ?_
    have h2 : SpecialLinearGroup.map φ (x * h) = SpecialLinearGroup.map φ x * (h * weyl) := by
      rw [map_mul, hh]
    rw [h2]
    show h⁻¹ * (x⁻¹ * SpecialLinearGroup.map φ x) * h = _
    group
  rw [h1, exists_upperHom_eq_iff]
  generalize x * h = y
  have hy := y.2
  rw [det_fin_two] at hy
  have h2 : (y⁻¹ * SpecialLinearGroup.map φ y * weyl⁻¹).1 =
      !![y.1 0 1 * φ (y.1 1 1) - y.1 1 1 * φ (y.1 0 1),
          y.1 1 1 * φ (y.1 0 0) - y.1 0 1 * φ (y.1 1 0);
        y.1 1 0 * φ (y.1 0 1) - y.1 0 0 * φ (y.1 1 1),
          y.1 0 0 * φ (y.1 1 0) - y.1 1 0 * φ (y.1 0 0)] := by
    have hinv : (y⁻¹).1 = !![y.1 1 1, -y.1 0 1; -y.1 1 0, y.1 0 0] := adjugate_fin_two _
    have hF : (SpecialLinearGroup.map φ y).1 =
        !![φ (y.1 0 0), φ (y.1 0 1); φ (y.1 1 0), φ (y.1 1 1)] := eta_fin_two _
    have hw : (weyl⁻¹ : SL(2, k)).1 = !![0, 1; -1, 0] := by
      refine (adjugate_fin_two _).trans ?_
      simp [weyl]
    have hmul : ∀ a b : SL(2, k), (a * b).1 = a.1 * b.1 := fun a b ↦ rfl
    rw [hmul, hmul, hinv, hF, hw, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [h2, Fin.forall_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · rintro ⟨h00, h10, -⟩
    constructor
    · linear_combination -y.1 0 0 * h00 - y.1 0 1 * h10 - φ (y.1 0 1) * hy
    · linear_combination -y.1 1 0 * h00 - y.1 1 1 * h10 - φ (y.1 1 1) * hy
  · rintro ⟨h0, h1⟩
    have h00 : y.1 0 1 * φ (y.1 1 1) - y.1 1 1 * φ (y.1 0 1) = 1 := by
      linear_combination hy - y.1 1 1 * h0 + y.1 0 1 * h1
    refine ⟨h00, by linear_combination φ (y.1 0 1) * h1 - φ (y.1 1 1) * h0, ?_⟩
    have h11 := congrArg φ h00
    rw [map_sub, map_mul, map_mul, map_one] at h11
    rw [h0, h1, map_neg, map_neg]
    linear_combination h11

omit hh in
/-- The powers of Frobenius act on the entries. -/
theorem iterate_map_apply (y : SL(2, k)) (m : ℕ) (i j : Fin 2) :
    ((SpecialLinearGroup.map φ)^[m] y).1 i j = φ^[m] (y.1 i j) := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => exact ih _

/-- The even powers of Frobenius change the matrix `h` by a sign. -/
theorem iterate_map_eq (n : ℕ) (i j : Fin 2) : φ^[2 * n] (h.1 i j) = (-1) ^ n * h.1 i j := by
  have h1 : ∀ i, φ (h.1 i 0) = h.1 i 1 ∧ φ (h.1 i 1) = -h.1 i 0 := fun i ↦ by
    have h2 : h.1.map φ = h.1 * !![0, -1; 1, 0] := congrArg Subtype.val hh
    have h3 := fun j ↦ congrFun (congrFun h2 i) j
    exact ⟨by simpa [Matrix.mul_apply] using h3 0, by simpa [Matrix.mul_apply] using h3 1⟩
  have h2 : φ (φ (h.1 i j)) = -h.1 i j := by
    fin_cases j
    · exact (congrArg φ (h1 i).1).trans (h1 i).2
    · exact (congrArg φ (h1 i).2).trans ((map_neg φ _).trans (congrArg _ (h1 i).1))
  exact DrinfeldCurve.iterate_eq_neg_one_pow_mul h2 n

theorem iterate_map_mul_apply (x : SL(2, k)) (n : ℕ) (i j : Fin 2) :
    ((SpecialLinearGroup.map φ)^[2 * n] x * h).1 i j = (-1) ^ n * φ^[2 * n] ((x * h).1 i j) := by
  have hmul : ∀ a b : SL(2, k), (a * b).1 i j = a.1 i 0 * b.1 0 j + a.1 i 1 * b.1 1 j := fun a b ↦
    (Matrix.mul_apply ..).trans (Fin.sum_univ_two _)
  have h1 : ((-1 : k) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hmul, hmul, iterate_map_add, iterate_map_mul, iterate_map_mul, iterate_map_eq hh,
    iterate_map_eq hh, iterate_map_apply, iterate_map_apply]
  linear_combination -(φ^[2 * n] (x.1 i 0) * h.1 0 j + φ^[2 * n] (x.1 i 1) * h.1 1 j) * h1

variable {g : SL(2, k)} (hg : ∀ i j, φ (g.1 i j) = g.1 i j) {t : kˣ} (ht : φ t = (t⁻¹ : kˣ))

include hg ht in
/-- The fixed points of `x ↦ g F^(2n)(x) l` on the variety, in terms of the second column of
`x h`. -/
theorem mul_iterate_mul_eq_iff {x : SL(2, k)} (hx : ∀ i, (x * h).1 i 0 = -φ ((x * h).1 i 1))
    (n : ℕ) : g * (SpecialLinearGroup.map φ)^[2 * n] x * (h * diagHom t * h⁻¹) = x ↔
      ((x * h).1 0 1, (x * h).1 1 1, 0) ∈
        DrinfeldCurve.twistedSpace φ g n ((-1) ^ n * (t⁻¹ : kˣ)) 1 := by
  have h1 : g * (SpecialLinearGroup.map φ)^[2 * n] x * (h * diagHom t * h⁻¹) = x ↔
      g * ((SpecialLinearGroup.map φ)^[2 * n] x * h) * diagHom t = x * h := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc]
  have h2 : ∀ i j, (g * ((SpecialLinearGroup.map φ)^[2 * n] x * h) * diagHom t).1 i j =
      (-1) ^ n * (g.1 i 0 * φ^[2 * n] ((x * h).1 0 j) + g.1 i 1 * φ^[2 * n] ((x * h).1 1 j)) *
        (diagHom t).1 j j := fun i j ↦ by
    have hmul : ∀ (a b : SL(2, k)) (i j), (a * b).1 i j = a.1 i 0 * b.1 0 j + a.1 i 1 * b.1 1 j :=
      fun a b i j ↦ (Matrix.mul_apply ..).trans (Fin.sum_univ_two _)
    have h3 : (g * ((SpecialLinearGroup.map φ)^[2 * n] x * h) * diagHom t).1 i j =
        (g * ((SpecialLinearGroup.map φ)^[2 * n] x * h)).1 i j * (diagHom t).1 j j := by
      rw [hmul]
      fin_cases j <;> simp [coe_diagHom]
    rw [h3, hmul, iterate_map_mul_apply hh, iterate_map_mul_apply hh]
    ring
  have h0 : (diagHom t).1 0 0 = t := rfl
  have h1' : (diagHom t).1 1 1 = ((t⁻¹ : kˣ) : k) := rfl
  have ht' : φ ((t⁻¹ : kˣ) : k) = t := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, ht, Units.val_inv_eq_inv_val, inv_inv]
  rw [h1]
  generalize x * h = y at hx h2 ⊢
  constructor
  · intro h3
    have h4 : ∀ i, (-1) ^ n * (g.1 i 0 * φ^[2 * n] (y.1 0 1) + g.1 i 1 * φ^[2 * n] (y.1 1 1)) *
        ((t⁻¹ : kˣ) : k) = y.1 i 1 := fun i ↦ by
      rw [← h1', ← h2, h3]
    exact ⟨by linear_combination h4 0, by linear_combination h4 1, by simp⟩
  · intro h3
    have h4 : ∀ i, (-1) ^ n * ((t⁻¹ : kˣ) : k) *
        (g.1 i 0 * φ^[2 * n] (y.1 0 1) + g.1 i 1 * φ^[2 * n] (y.1 1 1)) = y.1 i 1 := fun i ↦ by
      fin_cases i
      · exact h3.1
      · exact h3.2.1
    refine Subtype.ext (Matrix.ext fun i j ↦ (h2 i j).trans ?_)
    fin_cases j
    · have h5 := congrArg φ (h4 i)
      have h6 : ∀ z, φ (φ^[2 * n] z) = φ^[2 * n] (φ z) := Function.Commute.self_iterate φ (2 * n)
      simp only [map_mul, map_pow, map_neg, map_one, map_add, hg, ht', h6] at h5
      show (-1) ^ n * (g.1 i 0 * φ^[2 * n] (y.1 0 0) + g.1 i 1 * φ^[2 * n] (y.1 1 0)) * t = y.1 i 0
      rw [hx, hx, hx, ← h5, iterate_map_neg, iterate_map_neg]
      ring
    · show (-1) ^ n * (g.1 i 0 * φ^[2 * n] (y.1 0 1) + g.1 i 1 * φ^[2 * n] (y.1 1 1)) *
        ((t⁻¹ : kˣ) : k) = y.1 i 1
      refine Eq.trans ?_ (h4 i)
      ring

include hg ht in
/-- The number of fixed points on the Deligne–Lusztig variety of a nonsplit torus. -/
theorem deligneLusztigFixedPoints_eq (n : ℕ) :
    deligneLusztigFixedPoints (SpecialLinearGroup.map φ)
      (upperHom.range.map (MulAut.conj h).toMonoidHom) g (h * diagHom t * h⁻¹) (2 * n) =
    Nat.card {v : k × k //
      (v.1, v.2, 0) ∈ DrinfeldCurve.twistedSpace φ g n ((-1) ^ n * (t⁻¹ : kˣ)) 1 ∧
        v.1 * φ v.2 - v.2 * φ v.1 = 1} := by
  let y (v : k × k) (hv : v.1 * φ v.2 - v.2 * φ v.1 = 1) : SL(2, k) :=
    ⟨!![-φ v.1, v.1; -φ v.2, v.2], by
      rw [det_fin_two_of]
      linear_combination hv⟩
  have hy : ∀ x : SL(2, k), (∀ i, (x * h).1 i 0 = -φ ((x * h).1 i 1)) →
      (x * h).1 0 1 * φ ((x * h).1 1 1) - (x * h).1 1 1 * φ ((x * h).1 0 1) = 1 := fun x hx ↦ by
    have h1 := (x * h).2
    rw [det_fin_two, hx, hx] at h1
    linear_combination h1
  have hyh : ∀ v hv, y v hv * h⁻¹ * h = y v hv := fun v hv ↦ inv_mul_cancel_right _ _
  exact Nat.card_congr
    { toFun x := ⟨((x.1 * h).1 0 1, (x.1 * h).1 1 1),
        (mul_iterate_mul_eq_iff hh hg ht ((mem_deligneLusztigVariety_iff hh).1 x.2.1) n).1 x.2.2,
          hy x.1 ((mem_deligneLusztigVariety_iff hh).1 x.2.1)⟩
      invFun v := ⟨y v.1 v.2.2 * h⁻¹, by
        have h1 : ∀ i, (y v.1 v.2.2 * h⁻¹ * h).1 i 0 = -φ ((y v.1 v.2.2 * h⁻¹ * h).1 i 1) :=
          fun i ↦ by
            rw [hyh v.1 v.2.2]
            fin_cases i <;> rfl
        refine ⟨(mem_deligneLusztigVariety_iff hh).2 h1,
          (mul_iterate_mul_eq_iff hh hg ht h1 n).2 ?_⟩
        rw [hyh v.1 v.2.2]
        exact v.2.1⟩
      left_inv x := by
        have h1 := (mem_deligneLusztigVariety_iff hh).1 x.2.1
        refine Subtype.ext (mul_inv_eq_of_eq_mul (Subtype.ext (Matrix.ext fun i j ↦ ?_)))
        fin_cases i <;> fin_cases j
        · exact (h1 0).symm
        · rfl
        · exact (h1 1).symm
        · rfl
      right_inv v := by
        refine Subtype.ext ?_
        show ((y v.1 v.2.2 * h⁻¹ * h).1 0 1, (y v.1 v.2.2 * h⁻¹ * h).1 1 1) = v.1
        rw [hyh v.1 v.2.2]
        rfl }

omit hh in
theorem map_weyl : SpecialLinearGroup.map φ weyl = weyl := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  show φ (!![0, -1; 1, 0] i j) = !![0, -1; 1, 0] i j
  fin_cases i <;> fin_cases j <;> simp

omit hh in
theorem weyl_mul_weyl : (weyl * weyl : SL(2, k)) = -1 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  show (!![0, -1; 1, 0] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k) i j =
    (-1 : Matrix (Fin 2) (Fin 2) k) i j
  fin_cases i <;> fin_cases j <;> simp

variable [IsAlgClosed k] {q : ℕ} (hφ : ∀ x, φ x = x ^ q) (hq : 1 < q)

include hφ hq in
/-- The unipotent radical is stable under the square of Frobenius only. -/
theorem minimalPeriod_eq_two : Function.minimalPeriod (Subgroup.map (SpecialLinearGroup.map φ))
    (upperHom.range.map (MulAut.conj h).toMonoidHom) = 2 := by
  have h2 : SpecialLinearGroup.map φ (SpecialLinearGroup.map φ h) = -h := by
    rw [hh, map_mul, hh, map_weyl, mul_assoc, weyl_mul_weyl, mul_neg, mul_one]
  have h3 : ∀ b : k, SpecialLinearGroup.map φ (SpecialLinearGroup.map φ
      (h * upperHom (.ofAdd b) * h⁻¹)) = h * upperHom (.ofAdd ((b ^ q) ^ q)) * h⁻¹ := fun b ↦ by
    rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, h2, map_upperHom hφ, map_upperHom hφ]
    simp
  refine Function.minimalPeriod_eq_prime ?_ fun hfix ↦ ?_
  · show ((upperHom.range.map (MulAut.conj h).toMonoidHom).map (SpecialLinearGroup.map φ)).map
      (SpecialLinearGroup.map φ) = _
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, (h3 b.toAdd).symm⟩
    · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ := DrinfeldCurve.exists_map_eq hφ hq b.toAdd
      obtain ⟨a', ha'⟩ := DrinfeldCurve.exists_map_eq hφ hq a
      refine ⟨_, ⟨_, ⟨_, ⟨.ofAdd a', rfl⟩, rfl⟩, rfl⟩, (h3 a').trans ?_⟩
      rw [← hφ, ← hφ, ha', ha]
      rfl
  · have h4 : SpecialLinearGroup.map φ (h * upperHom (.ofAdd 1) * h⁻¹) ∈
        upperHom.range.map (MulAut.conj h).toMonoidHom :=
      (SetLike.ext_iff.1 hfix _).1 (Subgroup.mem_map_of_mem _ ⟨_, ⟨_, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h4
    have h5 : h * upperHom c * h⁻¹ = SpecialLinearGroup.map φ (h * upperHom (.ofAdd 1) * h⁻¹) := hc
    rw [map_mul, map_mul, map_inv, hh, map_upperHom hφ, one_pow, _root_.mul_inv_rev, ← mul_assoc,
      mul_left_inj, mul_assoc h, mul_assoc h, mul_right_inj, eq_mul_inv_iff_mul_eq] at h5
    have h6 : (!![1, c.toAdd; 0, 1] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k) 1 1 =
        (!![0, -1; 1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k) 1 1 :=
      congrFun (congrFun (congrArg Subtype.val h5) 1) 1
    simp at h6

/-- The contribution of the first cohomology to the trace, times `q + 1`. -/
def twistSum (φ : k →+* k) (q : ℕ) (g : SL(2, k)) [Fintype {κ : k // κ * φ κ = 1}] (t : k) : ℤ :=
  open scoped Classical in ∑ κ : {κ : k // κ * φ κ = 1}, (-q : ℤ) ^
    (Module.finrank (DrinfeldCurve.fixedTwo φ) (DrinfeldCurve.eigenvectors φ g (t * κ)) +
      if (κ : k) = 1 then 1 else 0)

open scoped Classical in
include hφ hq hg ht in
/-- The trace for a nonsplit torus. -/
theorem deligneLusztigTrace_eq (hk : (q : k) = 0) [Fintype {κ : k // κ * φ κ = 1}] :
    (q + 1) * deligneLusztigTrace (SpecialLinearGroup.map φ)
      (upperHom.range.map (MulAut.conj h).toMonoidHom) g (h * diagHom t * h⁻¹) =
    (q + 1) * (2 - Nat.card {ℓ : OnePoint k // ℓ.map φ = ℓ ∧ SpecialLinearGroup.toGL g • ℓ = ℓ}) +
      twistSum φ q g (t⁻¹ : kˣ) := by
  have ht' : φ ((t⁻¹ : kˣ) : k) = t := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, ht, Units.val_inv_eq_inv_val, inv_inv]
  have h1 : ∀ n : ℕ, ((-1 : k) ^ n) * (-1) ^ n = 1 := fun n ↦ by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have key : ∀ n : ℕ, n ≠ 0 → (q + 1 : ℤ) * (deligneLusztigFixedPoints (SpecialLinearGroup.map φ)
      (upperHom.range.map (MulAut.conj h).toMonoidHom) g (h * diagHom t * h⁻¹) (2 * n) +
        Nat.card {ℓ : OnePoint k // ℓ.map φ = ℓ ∧ SpecialLinearGroup.toGL g • ℓ = ℓ} -
          q ^ (2 * n) - 1) = (-q) ^ n * twistSum φ q g (t⁻¹ : kˣ) := fun n hn ↦ by
    have hc : (-1) ^ n * ((t⁻¹ : kˣ) : k) * φ ((-1) ^ n * ((t⁻¹ : kˣ) : k)) = 1 := by
      rw [map_mul, map_pow, map_neg, map_one, ht']
      linear_combination ((t⁻¹ : kˣ) : k) * t * h1 n + t.inv_mul
    rw [deligneLusztigFixedPoints_eq hh hg ht,
      DrinfeldCurve.card_twistedPoints hφ hq hk hn hg hc, twistSum]
    congr 1
    let e : {κ : k // κ * φ κ = 1} → {κ : k // κ * φ κ = 1} := fun κ ↦ ⟨(-1) ^ n * κ, by
      rw [map_mul, map_pow, map_neg, map_one]
      linear_combination (κ : k) * φ κ * h1 n + κ.2⟩
    have he : Function.Involutive e := fun κ ↦ Subtype.ext (by
      show (-1) ^ n * ((-1) ^ n * (κ : k)) = κ
      rw [← mul_assoc, h1, one_mul])
    refine Fintype.sum_equiv (Function.Involutive.toPerm e he) _ _ fun κ ↦ ?_
    have h2 : (κ : k) = (-1) ^ n ↔ (Function.Involutive.toPerm e he κ : k) = 1 := by
      show _ ↔ (-1) ^ n * (κ : k) = 1
      constructor
      · intro h3
        rw [h3, h1]
      · intro h3
        linear_combination (-1) ^ n * h3 - κ * h1 n
    have h3 : (-1) ^ n * ((t⁻¹ : kˣ) : k) * κ =
        ((t⁻¹ : kˣ) : k) * (Function.Involutive.toPerm e he κ : k) := by
      show _ = ((t⁻¹ : kˣ) : k) * ((-1) ^ n * (κ : k))
      ring
    simp only [h2]
    rw [h3]
  -- the contribution is divisible by `q + 1`
  obtain ⟨s, hs⟩ : (q + 1 : ℤ) ∣ twistSum φ q g (t⁻¹ : kˣ) := by
    have h2 := Dvd.intro _ (key 1 one_ne_zero)
    rw [pow_one] at h2
    exact IsCoprime.dvd_of_dvd_mul_left ⟨1, 1, by ring⟩ h2
  have hq0 : (q + 1 : ℤ) ≠ 0 := by omega
  have h2 : deligneLusztigTrace (SpecialLinearGroup.map φ)
      (upperHom.range.map (MulAut.conj h).toMonoidHom) g (h * diagHom t * h⁻¹) =
        2 - Nat.card {ℓ : OnePoint k // ℓ.map φ = ℓ ∧ SpecialLinearGroup.toGL g • ℓ = ℓ} + s := by
    refine IsLefschetzNumber.lefschetzNumber_eq (isLefschetzNumber_of_sum Finset.univ
      ![(q : ℂ) ^ 2, 1, -q] ![1, 1 - (Nat.card {ℓ : OnePoint k // ℓ.map φ = ℓ ∧
        SpecialLinearGroup.toGL g • ℓ = ℓ} : ℂ), s] ?_ (fun n hn ↦ ?_) ?_)
    · have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      intro i _
      fin_cases i
      · exact pow_ne_zero 2 hqC
      · exact one_ne_zero
      · exact neg_ne_zero.2 hqC
    · have h3 := key n (by omega)
      rw [hs, mul_left_comm, mul_right_inj' hq0] at h3
      have h4 := congrArg (Int.cast : ℤ → ℂ) h3
      push_cast at h4
      rw [minimalPeriod_eq_two hh hφ hq, Fin.sum_univ_three]
      show _ = 1 * ((q : ℂ) ^ 2) ^ n + (1 - _) * 1 ^ n + (s : ℂ) * (-q) ^ n
      rw [← pow_mul, one_pow]
      linear_combination h4
    · rw [Fin.sum_univ_three]
      push_cast
      show _ = 1 + (1 - _) + (s : ℂ)
      ring
  rw [h2, hs]
  ring

omit [IsAlgClosed k] hh in
/-- The contributions of the first cohomology cancel in the sum over the torus. -/
theorem sum_twistSum {q : ℕ} [Fintype {κ : k // κ * φ κ = 1}]
    (hcard : Fintype.card {κ : k // κ * φ κ = 1} = q + 1) (g : SL(2, k)) :
    ∑ η : {κ : k // κ * φ κ = 1}, twistSum φ q g η = 0 := by
  classical
  have hφ2 : ∀ κ : {κ : k // κ * φ κ = 1}, φ κ * φ (φ κ) = 1 := fun κ ↦ by
    rw [← map_mul, κ.2, map_one]
  let e (κ : {κ : k // κ * φ κ = 1}) : {κ : k // κ * φ κ = 1} ≃ {κ : k // κ * φ κ = 1} :=
    { toFun η := ⟨η * κ, by rw [map_mul, mul_mul_mul_comm, η.2, κ.2, one_mul]⟩
      invFun η := ⟨η * φ κ, by rw [map_mul, mul_mul_mul_comm, η.2, hφ2, one_mul]⟩
      left_inv η := Subtype.ext (by
        show (η : k) * κ * φ κ = η
        rw [mul_assoc, κ.2, mul_one])
      right_inv η := Subtype.ext (by
        show (η : k) * φ κ * κ = η
        rw [mul_assoc, mul_comm (φ κ), κ.2, mul_one]) }
  have h1 : ∀ κ : {κ : k // κ * φ κ = 1}, (-q : ℤ) ^ (if (κ : k) = 1 then 1 else 0) =
      1 + if κ = ⟨1, by rw [map_one, one_mul]⟩ then (-q - 1 : ℤ) else 0 := fun κ ↦ by
    simp only [Subtype.ext_iff]
    split_ifs <;> simp
  have h2 : ∑ κ : {κ : k // κ * φ κ = 1}, (-q : ℤ) ^ (if (κ : k) = 1 then 1 else 0) = 0 := by
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  simp only [twistSum, pow_add]
  rw [Finset.sum_comm, ← mul_zero (∑ η : {κ : k // κ * φ κ = 1}, (-q : ℤ) ^
    Module.finrank (DrinfeldCurve.fixedTwo φ) (DrinfeldCurve.eigenvectors φ g η)), ← h2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * _) (Fintype.sum_equiv (e κ) _ _ fun η ↦ rfl)

end Matrices

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] [CharP k p]

/-- The function induced from the trivial character of a nonsplit torus. -/
theorem induction_one_of_map_eq_mul_weyl (hf : 1 ≤ f) (K : Type*) [Field K] [CharZero K]
    [Finite (finiteGroup k p f)] (T : FrobeniusTorus (frobenius k p f)) {h : SL(2, k)}
    (hh : SpecialLinearGroup.map (iterateFrobenius k p f) h = h * weyl)
    (hT : T.torus =
      (diagHom.range.map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom)
    (hU : T.radical =
      (upperHom.range.map (MulAut.conj h).toMonoidHom).map (pointsEquiv k k).toMonoidHom)
    (g : finiteGroup k p f) :
    T.induction K (fun _ ↦ 1) g = 2 - Nat.card (fixedBy (FiniteLine k p f) g) := by
  classical
  let φ := iterateFrobenius k p f
  have hφ : ∀ x, φ x = x ^ p ^ f := fun x ↦ iterateFrobenius_def p f x
  have hq : 1 < p ^ f := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hk : ((p ^ f : ℕ) : k) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
  have hcard := DrinfeldCurve.card_norm_eq hφ hk one_ne_zero
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne (Nat.succ_ne_zero _))
  let _ := Fintype.ofFinite {κ : k // κ * φ κ = 1}
  rw [Nat.card_eq_fintype_card] at hcard
  -- the points of the torus
  let c (κ : {κ : k // κ * φ κ = 1}) : kˣ := ⟨κ, φ κ, κ.2, (mul_comm _ _).trans κ.2⟩
  have hmap : ∀ a : kˣ, SpecialLinearGroup.map φ (h * diagHom a * h⁻¹) =
      h * diagHom (a ^ p ^ f)⁻¹ * h⁻¹ := fun a ↦ by
    rw [map_mul, map_mul, map_inv, hh, map_diagHom hφ, _root_.mul_inv_rev, mul_assoc h,
      ← inv_inv (a ^ p ^ f), ← diagHom_mul_weyl, inv_inv]
    group
  have hinj : ∀ a b : kˣ, h * diagHom a * h⁻¹ = h * diagHom b * h⁻¹ → a = b := fun a b hab ↦ by
    rw [mul_left_inj, mul_right_inj] at hab
    exact Units.ext (congrFun (congrFun (congrArg Subtype.val hab) 0) 0)
  have hc : ∀ a : kˣ, SpecialLinearGroup.map φ (h * diagHom a * h⁻¹) = h * diagHom a * h⁻¹ ↔
      (a : k) * φ a = 1 := fun a ↦ by
    have h1 : (a : k) * φ a = (a * a ^ p ^ f : kˣ) := by
      rw [hφ, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hmap, h1, Units.val_eq_one, mul_eq_one_iff_inv_eq', eq_comm]
    exact ⟨fun h2 ↦ hinj _ _ h2.symm, fun h2 ↦ by rw [h2]⟩
  let e (κ : {κ : k // κ * φ κ = 1}) : T.fixed :=
    ⟨ofMatrix (h * diagHom (c κ) * h⁻¹) ((hc _).2 κ.2), by
      show pointsEquiv k k (h * diagHom (c κ) * h⁻¹) ∈ T.torus
      rw [hT]
      exact ⟨_, ⟨_, ⟨c κ, rfl⟩, rfl⟩, rfl⟩⟩
  have he : e.Bijective := by
    constructor
    · intro κ η hκη
      have h1 : pointsEquiv k k (h * diagHom (c κ) * h⁻¹) =
          pointsEquiv k k (h * diagHom (c η) * h⁻¹) :=
        congrArg (fun l : T.fixed ↦ ((l : finiteGroup k p f) : Points k (Coord k) k)) hκη
      exact Subtype.ext (congrArg Units.val (hinj _ _ ((pointsEquiv k k).injective h1)))
    · intro l
      have h1 : ((l : finiteGroup k p f) : Points k (Coord k) k) ∈ T.torus := l.2
      rw [hT] at h1
      obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha⟩ := h1
      have ha' : pointsEquiv k k (h * diagHom a * h⁻¹) = (l : finiteGroup k p f) := ha
      have h2 := map_symm_coe (l : finiteGroup k p f)
      rw [← ha', MulEquiv.symm_apply_apply] at h2
      refine ⟨⟨a, (hc a).1 h2⟩, Subtype.ext (Subtype.ext (Eq.trans ?_ ha'))⟩
      show pointsEquiv k k (h * diagHom (c ⟨a, (hc a).1 h2⟩) * h⁻¹) = _
      rw [show c ⟨a, (hc a).1 h2⟩ = a from Units.ext rfl]
  have hN : Nat.card (fixedBy (FiniteLine k p f) g) = Nat.card {ℓ : OnePoint k // ℓ.map φ = ℓ ∧
      SpecialLinearGroup.toGL ((pointsEquiv k k).symm g) • ℓ = ℓ} :=
    Nat.card_congr
      { toFun c := ⟨c.1.1, c.1.2, congrArg Subtype.val c.2⟩
        invFun c := ⟨⟨c.1, c.2.1⟩, Subtype.ext c.2.2⟩
        left_inv c := rfl
        right_inv c := rfl }
  have hg : ∀ i j, φ (((pointsEquiv k k).symm g).1 i j) = ((pointsEquiv k k).symm g).1 i j :=
    fun i j ↦ congrFun (congrFun (congrArg Subtype.val (map_symm_coe g)) i) j
  have key : ∀ κ, ((p ^ f : ℕ) + 1 : ℤ) *
      deligneLusztigTrace (pointsEnd (frobenius k p f) k) T.radical g ((e κ)⁻¹ : T.fixed) =
        ((p ^ f : ℕ) + 1) * (2 - Nat.card (fixedBy (FiniteLine k p f) g)) +
          twistSum φ (p ^ f) ((pointsEquiv k k).symm g) κ := fun κ ↦ by
    have h0 : φ ((c κ)⁻¹ : kˣ) = ((c κ)⁻¹⁻¹ : kˣ) := by
      have h1 := congrArg φ κ.2
      rw [map_mul, map_one] at h1
      show φ (φ κ) = κ
      linear_combination (κ : k) * h1 - φ (φ κ) * κ.2
    have h1 := deligneLusztigTrace_eq hh hg h0 hφ hq hk
    have h2 := (IsLangInclusion.of_equiv (pointsEquiv k k)
      fun x ↦ (pointsEnd_pointsEquiv k p f x).symm).deligneLusztigTrace_eq
        (upperHom.range.map (MulAut.conj h).toMonoidHom)
      ((pointsEquiv k k).symm g) (h * diagHom (c κ)⁻¹ * h⁻¹)
    rw [← h2, inv_inv, ← hN, MonoidHom.coe_coe, MulEquiv.apply_symm_apply] at h1
    have h3 : (((e κ)⁻¹ : T.fixed) : finiteGroup k p f) =
        (pointsEquiv k k (h * diagHom (c κ)⁻¹ * h⁻¹) : Points k (Coord k) k) := by
      show (pointsEquiv k k (h * diagHom (c κ) * h⁻¹))⁻¹ = _
      rw [← map_inv, map_inv diagHom]
      congr 1
      group
    rw [h3, hU]
    exact h1
  let _ := Fintype.ofFinite T.fixed
  have hcard' : Fintype.card T.fixed = p ^ f + 1 := (Fintype.card_of_bijective he).symm.trans hcard
  have hsum : ((p ^ f : ℕ) + 1 : ℤ) * ∑ l : T.fixed, deligneLusztigTrace
      (pointsEnd (frobenius k p f) k) T.radical g (l⁻¹ : T.fixed) = ((p ^ f : ℕ) + 1) *
        (((p ^ f : ℕ) + 1) * (2 - Nat.card (fixedBy (FiniteLine k p f) g))) := by
    rw [← Function.Bijective.sum_comp he, Finset.mul_sum]
    simp only [key]
    rw [Finset.sum_add_distrib, sum_twistSum hcard, Finset.sum_const, Finset.card_univ, hcard]
    push_cast
    ring
  have hq0 : ((p ^ f : ℕ) + 1 : ℤ) ≠ 0 := by omega
  have h1 := congrArg (Int.cast : ℤ → K) (mul_left_cancel₀ hq0 hsum)
  have hqK : (p : K) ^ f + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p ^ f)
  show (Fintype.card T.fixed : K)⁻¹ * ∑ l : T.fixed, ((deligneLusztigTrace
    (pointsEnd (frobenius k p f) k) T.radical g (l⁻¹ : T.fixed) : ℤ) : K) * 1 = _
  rw [hcard', ← Finset.sum_mul, mul_one, ← Int.cast_sum, h1]
  push_cast
  exact inv_mul_cancel_left₀ hqK _

end ComplementaryLemmas.SLTwoFrobenius
