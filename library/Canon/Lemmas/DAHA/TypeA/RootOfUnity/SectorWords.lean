/-
Words in two operators that act on a space with sectors.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Words and sectors

Let `z²` be a primitive root of unity of order `L`.  A family of maps `Φ_c` from `U` to `V`, for `c`
modulo `L`, relates an endomorphism of `U` to one of `V` when the first moves `c` by `a` and the
second has the factor `z^(2bc + ab)`.  If two operators of `U` are related to two of `V` by the
Fourier transform in `c` and by the factor `z^(-c²)`, conjugation by their words acts on the pairs
`(a, b)` through `SL(2, ℤ)`.

## Main definitions

* `DAHA.TypeA.ShiftsSectors`: the relation of two endomorphisms.

## Main results

* `DAHA.TypeA.ShiftsSectors.word`: conjugation by a word.
-/

noncomputable section

namespace DAHA.TypeA

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] {L : ℕ}

/-- The endomorphism `H` of `U` moves the sectors by `a` and induces `A` with the factor
`z^(2bc + ab)` on the sector `c`. -/
def ShiftsSectors (Φ : ZMod L → U →ₗ[ℂ] V) (z : ℂˣ) (a b : ℤ) (H : Module.End ℂ U)
    (A : Module.End ℂ V) : Prop :=
  ∀ (u : U) (c : ℤ), Φ (c + a : ℤ) (H u) = ((z ^ (2 * b * c + a * b) : ℂˣ) : ℂ) • A (Φ c u)

variable [NeZero L] {Φ : ZMod L → U →ₗ[ℂ] V} {z : ℂˣ}

omit [NeZero L] in
/-- Conjugation by the factors `z^(ε c²)` on the sectors turns `(a, b)` into `(a, ε a + b)`. -/
theorem ShiftsSectors.of_factor {S : (Module.End ℂ U)ˣ} {F : (Module.End ℂ V)ˣ} {κ : ℂ} {ε : ℤ}
    (hS : ∀ (u : U) (c : ℤ), Φ c (S.val u) = (κ * (z ^ (ε * c ^ 2) : ℂˣ)) • F.val (Φ c u))
    {a b : ℤ} {H : Module.End ℂ U} {A : Module.End ℂ V} (hH : ShiftsSectors Φ z a b H A) :
    ShiftsSectors Φ z a (ε * a + b) (S.val * H * S⁻¹.val) (F.val * A * F⁻¹.val) := by
  intro u c
  obtain ⟨v, rfl⟩ : ∃ v, S.val v = u := ⟨S⁻¹.val u, by simp [← Module.End.mul_apply]⟩
  have h1 : S⁻¹.val (S.val v) = v := by simp [← Module.End.mul_apply]
  have h2 (w : V) : F⁻¹.val (F.val w) = w := by simp [← Module.End.mul_apply]
  simp only [Module.End.mul_apply, h1, h2, hS, hH v c, map_smul, smul_smul]
  congr 1
  have h3 : z ^ (ε * (c + a) ^ 2) * z ^ (2 * b * c + a * b) =
      z ^ (2 * (ε * a + b) * c + a * (ε * a + b)) * z ^ (ε * c ^ 2) := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    ring
  have h4 := congrArg Units.val h3
  rw [Units.val_mul, Units.val_mul] at h4
  rw [mul_assoc, h4]
  ring

/-- Conjugation by a Fourier transform in the sectors turns `(a, b)` into `(ε b, -ε a)`. -/
theorem ShiftsSectors.of_fourier (hz : IsPrimitiveRoot (z ^ 2) L) {S : (Module.End ℂ U)ˣ}
    {F : (Module.End ℂ V)ˣ} {κ : ℂ} {ε : ℤ} (hε : ε * ε = 1)
    (hS : ∀ (u : U) (c : ℤ), Φ c (S.val u) =
      κ • ∑ x : ZMod L, ((z ^ (-(2 * ε * c * x.val)) : ℂˣ) : ℂ) • F.val (Φ x u))
    {a b : ℤ} {H : Module.End ℂ U} {A : Module.End ℂ V} (hH : ShiftsSectors Φ z a b H A) :
    ShiftsSectors Φ z (ε * b) (-(ε * a)) (S.val * H * S⁻¹.val) (F.val * A * F⁻¹.val) := by
  have hmod {m n : ℤ} (h : (m : ZMod L) = n) (k : ℤ) : z ^ (2 * k * m) = z ^ (2 * k * n) := by
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m n L).1 h
    rw [show 2 * k * n = 2 * k * m + 2 * (L * (k * t)) by linear_combination 2 * k * ht, zpow_add,
      zpow_mul z 2, zpow_mul (z ^ (2 : ℤ)), zpow_natCast]
    have := hz.pow_eq_one
    rw [show (z ^ (2 : ℤ)) ^ L = 1 from this, one_zpow, mul_one]
  intro u c
  obtain ⟨v, rfl⟩ : ∃ v, S.val v = u := ⟨S⁻¹.val u, by simp [← Module.End.mul_apply]⟩
  have h1 : S⁻¹.val (S.val v) = v := by simp [← Module.End.mul_apply]
  have h2 (w : V) : F⁻¹.val (F.val w) = w := by simp [← Module.End.mul_apply]
  have h3 (y : ZMod L) :
      Φ (y + a) (H v) = ((z ^ (2 * b * y.val + a * b) : ℂˣ) : ℂ) • A (Φ y v) := by
    have := hH v y.val
    simpa using this
  have h4 (y : ZMod L) : z ^ (-(2 * ε * (c + ε * b) * (y + a).val)) * z ^ (2 * b * y.val + a * b) =
      z ^ (2 * -(ε * a) * c + ε * b * -(ε * a)) * z ^ (-(2 * ε * c * y.val)) := by
    rw [show -(2 * ε * (c + ε * b) * (y + a).val) = 2 * -(ε * (c + ε * b)) * (y + a).val by ring,
      hmod (show (((y + a).val : ℤ) : ZMod L) = ((y.val + a : ℤ) : ZMod L) by simp), ← zpow_add,
      ← zpow_add]
    congr 1
    linear_combination (-2 * b * y.val - a * b) * hε
  simp only [Module.End.mul_apply, h1]
  rw [hS, hS, ← Equiv.sum_comp (Equiv.addRight (a : ZMod L))]
  simp only [Equiv.coe_addRight, h3, map_smul, map_sum, h2, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  have h6 := congrArg Units.val (h4 y)
  rw [Units.val_mul, Units.val_mul] at h6
  linear_combination κ * h6

/-- The inverse of a Fourier transform in the sectors. -/
theorem fourier_inv (hz : IsPrimitiveRoot (z ^ 2) L) {S : (Module.End ℂ U)ˣ}
    {F : (Module.End ℂ V)ˣ} {κ : ℂ} (hκ : κ ≠ 0)
    (hS : ∀ (u : U) (c : ℤ), Φ c (S.val u) =
      κ • ∑ x : ZMod L, ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) • F.val (Φ x u)) (u : U) (c : ℤ) :
    Φ c (S⁻¹.val u) =
      (κ * L)⁻¹ • ∑ x : ZMod L, ((z ^ (2 * c * x.val) : ℂˣ) : ℂ) • F⁻¹.val (Φ x u) := by
  have hζ : IsPrimitiveRoot ((z ^ 2 : ℂˣ) : ℂ) L := hz.map_of_injective (f := Units.coeHom ℂ)
    Units.val_injective
  let ψ := AddChar.zmodChar L hζ.pow_eq_one
  have hψ (k : ℤ) : ((z ^ (2 * k) : ℂˣ) : ℂ) = ψ k := by
    have h1 : ψ 1 = ((z ^ 2 : ℂˣ) : ℂ) := by
      simpa using AddChar.zmodChar_apply' hζ.pow_eq_one 1
    rw [← zsmul_one k, AddChar.map_zsmul_eq_zpow, h1, zpow_mul, Units.val_zpow_eq_zpow_val]
    rfl
  obtain ⟨v, rfl⟩ : ∃ v, S.val v = u := ⟨S⁻¹.val u, by simp [← Module.End.mul_apply]⟩
  have h1 : S⁻¹.val (S.val v) = v := by simp [← Module.End.mul_apply]
  have h2 (w : V) : F⁻¹.val (F.val w) = w := by simp [← Module.End.mul_apply]
  have h3 (x : ZMod L) : Φ x (S.val v) = κ • ∑ y, ψ (-(x * y)) • F.val (Φ y v) := by
    have h3 := hS v x.val
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h3
    rw [h3]
    refine congrArg (κ • ·) (Finset.sum_congr rfl fun y _ => ?_)
    rw [show -(2 * (x.val : ℤ) * y.val) = 2 * -(x.val * y.val) by ring, hψ]
    simp
  have h4 (x : ZMod L) : ((z ^ (2 * c * x.val) : ℂˣ) : ℂ) = ψ (c * x) := by
    rw [mul_assoc, hψ]
    simp
  have h5 (y : ZMod L) :
      ∑ x, ψ (c * x) * ψ (-(x * y)) = if (c : ZMod L) = y then (L : ℂ) else 0 := by
    have h5 := AddChar.sum_mulShift (c - y : ZMod L)
      (AddChar.zmodChar_primitive_of_primitive_root L hζ)
    rw [ZMod.card] at h5
    simp only [sub_eq_zero] at h5
    rw [← Nat.cast_zero, ← Nat.cast_ite, ← h5]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h1, h3, h4, map_smul, map_sum, h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h6 (y : ZMod L) : ∑ x, (κ * L)⁻¹ * (ψ (c * x) * (κ * ψ (-(x * y)))) =
      if (c : ZMod L) = y then 1 else 0 := by
    rw [← mul_inv_cancel₀ (NeZero.ne (L : ℂ)), ← mul_zero (L : ℂ)⁻¹, mul_comm (L : ℂ), ← mul_ite,
      ← h5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  simp only [← Finset.sum_smul, h6, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- **Conjugation by a word.**  The operator `S` is the Fourier transform in the sectors with `F` on
`V`, and `T` has the factor `z^(-c²)` on the sector `c` with `G` on `V`. -/
theorem ShiftsSectors.word (hz : IsPrimitiveRoot (z ^ 2) L) {S T : (Module.End ℂ U)ˣ}
    {F G : (Module.End ℂ V)ˣ} {κ κ' : ℂ} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (hS : ∀ (u : U) (c : ℤ), Φ c (S.val u) =
      κ • ∑ x : ZMod L, ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) • F.val (Φ x u))
    (hT : ∀ (u : U) (c : ℤ), Φ c (T.val u) = (κ' * (z ^ (-c ^ 2) : ℂˣ)) • G.val (Φ c u))
    (h : FreeGroup (Fin 2)) {a b : ℤ} {H : Module.End ℂ U} {A : Module.End ℂ V}
    (hH : ShiftsSectors Φ z a b H A) :
    let g := (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h)).1
    ShiftsSectors Φ z (g 0 0 * a + g 0 1 * b) (g 1 0 * a + g 1 1 * b)
      ((FreeGroup.lift ![S, T⁻¹] h).val * H * ((FreeGroup.lift ![S, T⁻¹] h)⁻¹).val)
      ((FreeGroup.lift ![F, G⁻¹] h).val * A * ((FreeGroup.lift ![F, G⁻¹] h)⁻¹).val) := by
  have hS' := fourier_inv hz hκ hS
  have hT' (u : U) (c : ℤ) :
      Φ c (T⁻¹.val u) = (κ'⁻¹ * (z ^ ((1 : ℤ) * c ^ 2) : ℂˣ)) • G⁻¹.val (Φ c u) := by
    have h1 := hT (T⁻¹.val u) c
    rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply] at h1
    have h2 : κ'⁻¹ * (z ^ ((1 : ℤ) * c ^ 2) : ℂˣ) * (κ' * (z ^ (-c ^ 2) : ℂˣ)) = 1 := by
      have h2 : z ^ ((1 : ℤ) * c ^ 2) * z ^ (-c ^ 2) = 1 := by
        rw [← zpow_add, one_mul, add_neg_cancel, zpow_zero]
      have h3 := congrArg Units.val h2
      rw [Units.val_mul, Units.val_one] at h3
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hκ', one_mul, h3]
    rw [h1, map_smul, ← Module.End.mul_apply G⁻¹.val, Units.inv_mul, Module.End.one_apply,
      smul_smul, h2, one_smul]
  have hσ : (modularImage sigmaWord).1 = !![0, 1; -1, 0] := by
    rw [sigmaWord, map_mul, map_mul, map_inv, modularImage, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    decide
  have hσ' : ((modularImage sigmaWord)⁻¹).1 = !![0, -1; 1, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hσ]
    simp [Matrix.adjugate_fin_two]
  have hτ : (modularImage (.of 1)).1 = !![1, 0; 1, 1] := by
    rw [modularImage, FreeGroup.lift_apply_of]
    rfl
  have hτ' : ((modularImage (.of 1))⁻¹).1 = !![1, 0; -1, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hτ]
    simp [Matrix.adjugate_fin_two]
  induction h using FreeGroup.induction_on generalizing a b H A with
  | C1 => simpa using hH
  | of i =>
    simp only [FreeGroup.lift_apply_of]
    fin_cases i
    · simpa [hσ] using hH.of_fourier hz (ε := 1) rfl (by simpa using hS)
    · simpa [hτ] using hH.of_factor hT'
  | inv_of i _ =>
    simp only [map_inv, FreeGroup.lift_apply_of]
    fin_cases i
    · simpa [hσ'] using
        hH.of_fourier hz (S := S⁻¹) (F := F⁻¹) (ε := -1) rfl (by simpa using hS')
    · simpa [hτ'] using hH.of_factor (ε := -1) (by simpa using hT)
  | mul x y hx hy =>
    have := hx (hy hH)
    simp only [map_mul, mul_inv_rev, Units.val_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    convert this using 1
    all_goals first | ring | noncomm_ring

end DAHA.TypeA

end
