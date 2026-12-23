import Canon.Lemmas.ComplementaryLemmas.SpinField.Ground
import Canon.Lemmas.ComplementaryLemmas.SpinField.Sector

/-!
# The chiral spin field of the Ising model

For a free fermion with integral modes and a ground state `Ω` there are linear maps `S_n` from the
Neveu-Schwarz sector with `S_n |0⟩ = L_{-1} ^ n Ω / n!` and
`L_m S_n - S_n L_m = (n - m + (m + 1) / 16) S_{n-m}`: the coefficients of a primary field of weight
`1 / 16` that creates `Ω`. The source is the universal module of the Neveu-Schwarz modes, and these
act on series in `z` by the expansions of the other fermion around the origin, as long as `z` is a
branch point.

## Main results

* `ComplementaryLemmas.SpinField.intertwines`: the map to series commutes with the Virasoro algebra.
* `ComplementaryLemmas.SpinField.virasoro_coefficient`, `ComplementaryLemmas.SpinField.coefficient_vacuum`.
-/

open Finset HahnSeries MajoranaFermion

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana FermionSector

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ L : ℤ → Module.End ℂ V} {Ω : V}
  (H : IsFock 0 ψ Ω) (hL : IsVirasoro 0 ψ L)

/-- The map from the Neveu-Schwarz sector to the pairs of series that sends the vacuum to
`exp (z L_{-1}) Ω`. -/
def toPair : SectorSpace neveuSchwarz →ₗ[ℂ] Inner ψ × Inner ψ :=
  liftSector (s := neveuSchwarz) (b := pairMode (anticomm_of_isFock H)) (m := (ground H hL, 0))
    (pairMode_mul_add_swap _) (fun k hk => by
      rw [show neveuSchwarz.shift = 1 from rfl] at hk
      rw [pairMode_apply, map_zero, map_zero, inner_ground H hL (by omega), map_zero, neg_zero]
      rfl)

/-- The vacuum goes to `exp (z L_{-1}) Ω`. -/
theorem toPair_vacuum : toPair H hL (vacuum neveuSchwarz) = (ground H hL, 0) :=
  liftSector_vacuum _ _

/-- The Neveu-Schwarz modes go to the modes on pairs. -/
theorem toPair_mode_smul (k : ℤ) (v : SectorSpace neveuSchwarz) :
    toPair H hL (mode neveuSchwarz k • v) =
      pairMode (anticomm_of_isFock H) k (toPair H hL v) :=
  liftSector_mode_smul _ _ k v

/-- The map `toPair` commutes with the Virasoro mode `L_m`. -/
def Intertwines (m : ℤ) : Prop := ∀ v : SectorSpace neveuSchwarz,
  pairVir L (16⁻¹ : ℂ) m (pairCoe (toPair H hL v)) =
    pairCoe (toPair H hL (virasoroMode neveuSchwarz m v))

/-- It is enough to compare on the vacuum. -/
theorem intertwines_of_vacuum {m : ℤ} (hm : m = -1 ∨ m = 2 ∨ m = -2)
    (h : pairVir L (16⁻¹ : ℂ) m (pairCoe (ground H hL, 0)) =
      pairCoe (toPair H hL (virasoroMode neveuSchwarz m (vacuum neveuSchwarz)))) :
    Intertwines H hL m := by
  have h1 := (isFock neveuSchwarz).eq_top
    (LinearMap.ker (pairVir L (16⁻¹ : ℂ) m ∘ₗ pairCoe ∘ₗ toPair H hL -
      pairCoe ∘ₗ toPair H hL ∘ₗ virasoroMode neveuSchwarz m))
    (by rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        simpa [toPair_vacuum] using h)
    (fun k v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv ⊢
      have h2 := virasoroMode_mode_smul (s := neveuSchwarz) m k v
      have h3 := pairVir_pairMode (h := (16⁻¹ : ℂ)) (anticomm_of_isFock H)
        (virasoro_mul_sub_of_isFock H hL) hm k _ _ hv
      change pairVir L (16⁻¹ : ℂ) m (pairCoe (toPair H hL (mode neveuSchwarz k • v))) =
        pairCoe (toPair H hL (virasoroMode neveuSchwarz m (mode neveuSchwarz k • v)))
      rw [sub_eq_iff_eq_add.1 h2, toPair_mode_smul, h3, map_add, toPair_mode_smul, map_neg,
        map_smul, toPair_mode_smul, show neveuSchwarz.shift = 1 from rfl, Int.cast_one,
        neg_add_eq_sub]
      rfl)
  intro v
  have h2 : v ∈ (⊤ : Submodule ℂ (SectorSpace neveuSchwarz)) := Submodule.mem_top
  rw [← h1, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
  exact h2

include H hL in
/-- The Virasoro modes minus vector fields on the punctured plane satisfy the Virasoro relations. -/
theorem commutator_of_coeff {D : ℤ → Module.End ℂ (HahnSeries ℤ V)} {h c : ℂ}
    (hD : ∀ m u k, (D m u).coeff k =
      L m (u.coeff k) - ((k : ℂ) - m + c + h * (m + 1)) • u.coeff (k - m)) (m n : ℤ)
    (u : HahnSeries ℤ V) :
    D m (D n u) - D n (D m u) = ((m : ℂ) - n) • D (m + n) u +
      (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 24 else 0) • u := by
  ext k
  have h1 := congrArg (fun T => T (u.coeff k)) (H.virasoro_mul_virasoro_sub hL (Or.inl rfl) m n)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at h1
  rw [coeff_sub, coeff_add, coeff_smul, coeff_smul]
  simp only [hD, map_sub, map_smul]
  rw [show k - n - m = k - m - n by ring, show k - (m + n) = k - m - n by ring]
  push_cast
  linear_combination (norm := module) h1

include H hL in
/-- The commutators of the operators `pairVir`. -/
theorem pairVir_pairVir_sub (m n : ℤ) (u : HahnSeries ℤ V × HahnSeries ℤ V) :
    pairVir L (16⁻¹ : ℂ) m (pairVir L 16⁻¹ n u) - pairVir L 16⁻¹ n (pairVir L 16⁻¹ m u) =
      ((m : ℂ) - n) • pairVir L 16⁻¹ (m + n) u +
        (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 24 else 0) • u := by
  refine Prod.ext ?_ ?_
  · refine commutator_of_coeff H hL (D := fun m => shift ℂ V m ∘ₗ vir L 16⁻¹ m) (h := 16⁻¹) (c := 0)
      (fun m u k => ?_) m n u.1
    change (shift ℂ V m (vir L 16⁻¹ m u)).coeff k = _
    rw [coeff_shift, coeff_vir, sub_add_cancel]
    push_cast
    module
  · refine commutator_of_coeff H hL
      (D := fun m => shift ℂ V m ∘ₗ (vir L 16⁻¹ m - (1 / 2 : ℂ) • LinearMap.id)) (h := 16⁻¹)
      (c := 1 / 2) (fun m u k => ?_) m n u.2
    change (shift ℂ V m (vir L 16⁻¹ m u - (1 / 2 : ℂ) • u)).coeff k = _
    rw [coeff_shift, coeff_sub, coeff_vir, sub_add_cancel, coeff_smul]
    push_cast
    module

/-- The numbers of the Virasoro modes with which `toPair` commutes are closed under addition. -/
theorem Intertwines.add {m n : ℤ} (hm : Intertwines H hL m) (hn : Intertwines H hL n)
    (hmn : m ≠ n) : Intertwines H hL (m + n) := by
  intro v
  have h0 : ((m : ℂ) - n) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn)
  have h1 := congrArg (fun T => T v) (virasoroMode_mul_sub neveuSchwarz m n)
  have h2 := pairVir_pairVir_sub H hL m n (pairCoe (toPair H hL v))
  simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at h1
  rw [hm, hn, hm, hn, ← map_sub, ← map_sub, h1] at h2
  simp only [map_add, map_smul] at h2
  exact smul_right_injective _ h0 (add_right_cancel h2).symm

/-- The operators `pairVir` on a pair with one component. -/
theorem pairVir_pairCoe_zero {h : ℂ} (m : ℤ) (x : Inner ψ) :
    pairVir L h m (pairCoe (x, 0)) = (shift ℂ V m (vir L h m x), 0) := by
  refine Prod.ext rfl ?_
  change shift ℂ V m (vir L h m 0 - (1 / 2 : ℂ) • 0) = 0
  rw [map_zero, smul_zero, sub_zero, map_zero]

/-- `toPair` commutes with translations. -/
theorem intertwines_neg_one : Intertwines H hL (-1) := by
  refine intertwines_of_vacuum H hL (Or.inl rfl) ?_
  rw [virasoro_neg_one_vacuum (isFock neveuSchwarz) (isVirasoro neveuSchwarz) rfl, map_zero,
    map_zero, pairVir_pairCoe_zero, coe_ground, vir_translate H hL le_rfl, map_zero]
  rfl

/-- `toPair` commutes with `L_2`. -/
theorem intertwines_two : Intertwines H hL 2 := by
  refine intertwines_of_vacuum H hL (Or.inr (Or.inl rfl)) ?_
  rw [(isFock neveuSchwarz).virasoro_vacuum (isVirasoro neveuSchwarz) two_pos, map_zero, map_zero,
    pairVir_pairCoe_zero, coe_ground, vir_translate H hL (by norm_num), map_zero]
  rfl

/-- `toPair` commutes with `L_{-2}`. -/
theorem intertwines_neg_two : Intertwines H hL (-2) := by
  refine intertwines_of_vacuum H hL (Or.inr (Or.inr rfl)) ?_
  have h1 : toPair H hL (op neveuSchwarz (-2) (op neveuSchwarz (-1) (vacuum neveuSchwarz))) =
      pairMode (anticomm_of_isFock H) (-2)
        (pairMode (anticomm_of_isFock H) (-1) (ground H hL, 0)) :=
    (toPair_mode_smul H hL _ _).trans (congrArg _ ((toPair_mode_smul H hL _ _).trans
      (congrArg _ (toPair_vacuum H hL))))
  rw [virasoro_neg_two_vacuum (isFock neveuSchwarz) (isVirasoro neveuSchwarz) rfl, map_smul, h1,
    pairVir_pairCoe_zero, coe_ground, vir_neg_two_translate H hL]
  refine Prod.ext ?_ ?_
  · change shift ℂ V (-2) (-((2⁻¹ : ℂ) •
        (inner (anticomm_of_isFock H) (-1) (inner (anticomm_of_isFock H) 0 (ground H hL)) :
          HahnSeries ℤ V))) =
      (2⁻¹ : ℂ) • shift ℂ V (-1) (inner (anticomm_of_isFock H) (-1)
        (-innerShift ψ (-1) (inner (anticomm_of_isFock H) 0 (ground H hL))))
    rw [map_neg, map_neg, inner_innerShift, Submodule.coe_neg, coe_innerShift, map_neg, map_smul,
      shift_shift, smul_neg]
    rfl
  · change 0 = (2⁻¹ : ℂ) • -shift ℂ V (-2) (inner (anticomm_of_isFock H) (-1)
      (innerShift ψ 0 (inner (anticomm_of_isFock H) 0 0)))
    simp

/-- **`toPair` commutes with the Virasoro algebra.** -/
theorem intertwines (m : ℤ) : Intertwines H hL m := by
  have h1 : Intertwines H hL 1 := by
    have := (intertwines_two H hL).add H hL (intertwines_neg_one H hL) (by norm_num)
    rwa [show (2 : ℤ) + -1 = 1 by norm_num] at this
  have h2 : ∀ n : ℕ, Intertwines H hL (n + 2) := fun n => by
    induction n with
    | zero => simpa using intertwines_two H hL
    | succ n ih =>
      have := ih.add H hL h1 (by omega)
      rwa [show (n : ℤ) + 2 + 1 = (n + 1 : ℕ) + 2 by push_cast; ring] at this
  have h3 : ∀ n : ℕ, Intertwines H hL (-n - 2) := fun n => by
    induction n with
    | zero => simpa using intertwines_neg_two H hL
    | succ n ih =>
      have := ih.add H hL (intertwines_neg_one H hL) (by omega)
      rwa [show -(n : ℤ) - 2 + -1 = -(n + 1 : ℕ) - 2 by push_cast; ring] at this
  rcases lt_trichotomy m 0 with h | rfl | h
  · rcases eq_or_lt_of_le (show m ≤ -1 by omega) with rfl | h
    · exact intertwines_neg_one H hL
    · rw [show m = -((-m - 2).toNat : ℤ) - 2 by omega]
      exact h3 _
  · have := h1.add H hL (intertwines_neg_one H hL) (by norm_num)
    rwa [show (1 : ℤ) + -1 = 0 by norm_num] at this
  · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | h
    · exact h1
    · rw [show m = ((m - 2).toNat : ℤ) + 2 by omega]
      exact h2 _

/-- The coefficient of `z ^ n` in the first component of `toPair`. -/
def coefficient (n : ℤ) : SectorSpace neveuSchwarz →ₗ[ℂ] V where
  toFun v := ((toPair H hL v).1 : HahnSeries ℤ V).coeff n
  map_add' v w := by simp
  map_smul' c v := by simp

/-- The commutators of the coefficients with the Virasoro modes. -/
theorem virasoro_coefficient (m n : ℤ) (v : SectorSpace neveuSchwarz) :
    L m (coefficient H hL n v) - coefficient H hL n (virasoroMode neveuSchwarz m v) =
      ((n : ℂ) - m + (m + 1) / 16) • coefficient H hL (n - m) v := by
  have h := congrArg (fun x : HahnSeries ℤ V × HahnSeries ℤ V => x.1.coeff n)
    (intertwines H hL m v)
  have h1 : (shift ℂ V m (vir L 16⁻¹ m (toPair H hL v).1)).coeff n =
    coefficient H hL n (virasoroMode neveuSchwarz m v) := h
  rw [coeff_shift, coeff_vir, sub_add_cancel] at h1
  rw [← h1]
  change _ = ((n : ℂ) - m + (m + 1) / 16) • ((toPair H hL v).1 : HahnSeries ℤ V).coeff (n - m)
  change L m (((toPair H hL v).1 : HahnSeries ℤ V).coeff n) - _ = _
  push_cast
  module

/-- The coefficient of `(-z) ^ (1 / 2) z ^ n`, in the second component of `toPair`. -/
def halfCoefficient (n : ℤ) : SectorSpace neveuSchwarz →ₗ[ℂ] V where
  toFun v := ((toPair H hL v).2 : HahnSeries ℤ V).coeff n
  map_add' v w := by simp
  map_smul' c v := by simp

/-- The commutators of the coefficients of the half-integral powers with the Virasoro modes. -/
theorem virasoro_halfCoefficient (m n : ℤ) (v : SectorSpace neveuSchwarz) :
    L m (halfCoefficient H hL n v) - halfCoefficient H hL n (virasoroMode neveuSchwarz m v) =
      ((n : ℂ) + 1 / 2 - m + (m + 1) / 16) • halfCoefficient H hL (n - m) v := by
  have h := congrArg (fun x : HahnSeries ℤ V × HahnSeries ℤ V => x.2.coeff n)
    (intertwines H hL m v)
  have h1 : (shift ℂ V m (vir L 16⁻¹ m (toPair H hL v).2 -
      (1 / 2 : ℂ) • ((toPair H hL v).2 : HahnSeries ℤ V))).coeff n =
    halfCoefficient H hL n (virasoroMode neveuSchwarz m v) := h
  rw [coeff_shift, coeff_sub, coeff_smul, coeff_vir, sub_add_cancel] at h1
  rw [← h1]
  change _ = ((n : ℂ) + 1 / 2 - m + (m + 1) / 16) •
    ((toPair H hL v).2 : HahnSeries ℤ V).coeff (n - m)
  change L m (((toPair H hL v).2 : HahnSeries ℤ V).coeff n) - _ = _
  push_cast
  module

/-- The coefficients on the vacuum. -/
theorem coefficient_vacuum (n : ℤ) :
    coefficient H hL n (vacuum neveuSchwarz) = (translate L Ω).coeff n := by
  change ((toPair H hL (vacuum neveuSchwarz)).1 : HahnSeries ℤ V).coeff n = _
  rw [toPair_vacuum]
  rfl

/-- The leading coefficient on the state of one fermion. -/
theorem halfCoefficient_mode_smul_vacuum :
    halfCoefficient H hL (-1) (mode neveuSchwarz (-1) • vacuum neveuSchwarz) = -ψ 0 Ω := by
  change ((toPair H hL (mode neveuSchwarz (-1) • vacuum neveuSchwarz)).2 :
    HahnSeries ℤ V).coeff (-1) = _
  rw [toPair_mode_smul, toPair_vacuum, pairMode_apply, Submodule.coe_neg, coe_innerShift, coeff_neg,
    coeff_shift, sub_self, neg_add_cancel, inner_zero_ground,
    coeff_twisted_of_le (l := 0) (fun i hi => coeff_translate_of_neg hi) (by simp),
    coeff_translate_zero, if_pos (by simp)]

/-- The parity of the source changes the sign of the second component. -/
theorem toPair_parity (v : SectorSpace neveuSchwarz) :
    toPair H hL (parity neveuSchwarz v) = ((toPair H hL v).1, -(toPair H hL v).2) := by
  let D : Module.End ℂ (Inner ψ × Inner ψ) := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have key := (isFock neveuSchwarz).eq_top
    (LinearMap.ker (toPair H hL ∘ₗ parity neveuSchwarz - D ∘ₗ toPair H hL)) ?_ fun k v hv => ?_
  · have hv : v ∈ (⊤ : Submodule ℂ (SectorSpace neveuSchwarz)) := Submodule.mem_top
    rw [← key, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
    exact hv
  · have h : parity neveuSchwarz (vacuum neveuSchwarz) = vacuum neveuSchwarz :=
      congrArg Submodule.Quotient.mk (map_one CliffordAlgebra.involute)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply, h, toPair_vacuum]
    exact Prod.ext rfl neg_zero.symm
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv ⊢
    have h1 : toPair H hL (parity neveuSchwarz v) = D (toPair H hL v) := hv
    change toPair H hL (parity neveuSchwarz (mode neveuSchwarz k • v)) =
      D (toPair H hL (mode neveuSchwarz k • v))
    rw [parity_mode_smul, map_neg, toPair_mode_smul, toPair_mode_smul, h1, pairMode_apply,
      pairMode_apply]
    refine Prod.ext ?_ ?_
    · change -innerShift ψ (k + 1) (inner _ (k + 1) (-(toPair H hL v).2)) = innerShift ψ (k + 1) _
      rw [map_neg, map_neg, neg_neg]
    · rfl

/-- The integral powers occur on even states. -/
theorem coefficient_parity (n : ℤ) (v : SectorSpace neveuSchwarz) :
    coefficient H hL n (parity neveuSchwarz v) = coefficient H hL n v := by
  change ((toPair H hL (parity neveuSchwarz v)).1 : HahnSeries ℤ V).coeff n = _
  rw [toPair_parity]
  rfl

/-- The half-integral powers occur on odd states. -/
theorem halfCoefficient_parity (n : ℤ) (v : SectorSpace neveuSchwarz) :
    halfCoefficient H hL n (parity neveuSchwarz v) = -halfCoefficient H hL n v := by
  change ((toPair H hL (parity neveuSchwarz v)).2 : HahnSeries ℤ V).coeff n = _
  rw [toPair_parity]
  rfl

section Parity

variable {P : Module.End ℂ V} (hP : ∀ k, P * ψ k = -(ψ k * P))

include hP in
/-- An operator that anticommutes with the modes, on the twisted modes. -/
theorem act_single_twisted (j : ℤ) (u : HahnSeries ℤ V) :
    act (single 0 P) (twisted ψ j u) = -twisted ψ j (act (single 0 P) u) := by
  have h : single 0 P * modes ψ (single (-j) 1 * oneSub ℂ (1 / 2)) =
      -(modes ψ (single (-j) 1 * oneSub ℂ (1 / 2)) * single 0 P) := by
    ext1; funext k
    rw [coeff_single_mul, coeff_neg, coeff_mul_single, sub_zero, coeff_modes, mul_smul_comm, hP,
      smul_mul_assoc, smul_neg]
  rw [twisted, ← Module.End.mul_apply, ← map_mul act, h, map_neg, map_mul act]
  rfl

include hP in
/-- An operator that anticommutes with the modes, on the inner modes. -/
theorem act_single_inner (hψ : ∀ j k, ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0) (k : ℤ)
    {c : ℂ} {u : Inner ψ} (hu : act (single 0 P) (u : HahnSeries ℤ V) = c • (u : HahnSeries ℤ V)) :
    act (single 0 P) (inner hψ k u : HahnSeries ℤ V) =
      -c • (inner hψ k u : HahnSeries ℤ V) := by
  rw [coe_inner, map_comb, comb_apply, smul_finsum]
  refine finsum_congr fun j => ?_
  rw [act_single_twisted hP, hu, map_smul]
  module

include hP in
/-- On the image of `toPair` the operator keeps the first component and changes the sign of the
second. -/
theorem act_single_toPair (hPL : P * L (-1) = L (-1) * P) (hΩ : P Ω = Ω)
    (v : SectorSpace neveuSchwarz) :
    act (single 0 P) ((toPair H hL v).1 : HahnSeries ℤ V) =
        (1 : ℂ) • ((toPair H hL v).1 : HahnSeries ℤ V) ∧
      act (single 0 P) ((toPair H hL v).2 : HahnSeries ℤ V) =
        (-1 : ℂ) • ((toPair H hL v).2 : HahnSeries ℤ V) := by
  let f₁ : SectorSpace neveuSchwarz →ₗ[ℂ] HahnSeries ℤ V :=
    (Inner ψ).subtype ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ toPair H hL
  let f₂ : SectorSpace neveuSchwarz →ₗ[ℂ] HahnSeries ℤ V :=
    (Inner ψ).subtype ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ toPair H hL
  have key := (isFock neveuSchwarz).eq_top
    (LinearMap.ker (act (single 0 P) ∘ₗ f₁ - (1 : ℂ) • f₁) ⊓
      LinearMap.ker (act (single 0 P) ∘ₗ f₂ - (-1 : ℂ) • f₂)) ?_ ?_
  · have hv : v ∈ (⊤ : Submodule ℂ (SectorSpace neveuSchwarz)) := Submodule.mem_top
    rw [← key, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.sub_apply, sub_eq_zero, sub_eq_zero] at hv
    exact hv
  · have h : act (single 0 P) (translate L Ω) = (1 : ℂ) • translate L Ω := by
      ext k
      rw [coeff_act_single, sub_zero, one_smul]
      rcases lt_or_ge k 0 with hk | hk
      · rw [coeff_translate_of_neg hk, map_zero]
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        have h1 : P * L (-1) ^ n = L (-1) ^ n * P := (show Commute P (L (-1)) from hPL).pow_right n
        rw [coeff_translate_natCast, map_smul, ← Module.End.mul_apply, h1, Module.End.mul_apply, hΩ]
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.sub_apply, sub_eq_zero, sub_eq_zero]
    constructor
    · change act (single 0 P) ((toPair H hL (vacuum neveuSchwarz)).1 : HahnSeries ℤ V) =
        (1 : ℂ) • ((toPair H hL (vacuum neveuSchwarz)).1 : HahnSeries ℤ V)
      rw [toPair_vacuum]
      exact h
    · change act (single 0 P) ((toPair H hL (vacuum neveuSchwarz)).2 : HahnSeries ℤ V) =
        (-1 : ℂ) • ((toPair H hL (vacuum neveuSchwarz)).2 : HahnSeries ℤ V)
      rw [toPair_vacuum]
      simp
  · intro k v hv
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.sub_apply, sub_eq_zero, sub_eq_zero] at hv ⊢
    have h₁ : act (single 0 P) ((toPair H hL v).1 : HahnSeries ℤ V) =
      (1 : ℂ) • ((toPair H hL v).1 : HahnSeries ℤ V) := hv.1
    have h₂ : act (single 0 P) ((toPair H hL v).2 : HahnSeries ℤ V) =
      (-1 : ℂ) • ((toPair H hL v).2 : HahnSeries ℤ V) := hv.2
    have e := toPair_mode_smul H hL k v
    constructor
    · change act (single 0 P) ((toPair H hL (mode neveuSchwarz k • v)).1 : HahnSeries ℤ V) =
        (1 : ℂ) • ((toPair H hL (mode neveuSchwarz k • v)).1 : HahnSeries ℤ V)
      rw [e, pairMode_apply]
      simp only [coe_innerShift]
      rw [act_shift, act_single_inner hP _ _ h₂, map_smul, neg_neg]
    · change act (single 0 P) ((toPair H hL (mode neveuSchwarz k • v)).2 : HahnSeries ℤ V) =
        (-1 : ℂ) • ((toPair H hL (mode neveuSchwarz k • v)).2 : HahnSeries ℤ V)
      rw [e, pairMode_apply]
      simp only [Submodule.coe_neg, coe_innerShift]
      rw [map_neg, act_shift, act_single_inner hP _ _ h₁, map_smul, smul_neg]

include hP in
/-- The coefficients of the integral powers are even, if the ground state is. -/
theorem apply_coefficient (hPL : P * L (-1) = L (-1) * P) (hΩ : P Ω = Ω) (n : ℤ)
    (v : SectorSpace neveuSchwarz) : P (coefficient H hL n v) = coefficient H hL n v := by
  have h := congrArg (fun u : HahnSeries ℤ V => u.coeff n) (act_single_toPair H hL hP hPL hΩ v).1
  rw [one_smul] at h
  exact (congrArg P (congrArg _ (sub_zero n).symm)).trans ((coeff_act_single 0 P _ n).symm.trans h)

include hP in
/-- The coefficients of the half-integral powers are odd, if the ground state is even. -/
theorem apply_halfCoefficient (hPL : P * L (-1) = L (-1) * P) (hΩ : P Ω = Ω) (n : ℤ)
    (v : SectorSpace neveuSchwarz) :
    P (halfCoefficient H hL n v) = -halfCoefficient H hL n v := by
  have h := congrArg (fun u : HahnSeries ℤ V => u.coeff n) (act_single_toPair H hL hP hPL hΩ v).2
  rw [neg_smul, one_smul] at h
  exact (congrArg P (congrArg _ (sub_zero n).symm)).trans ((coeff_act_single 0 P _ n).symm.trans h)

end Parity

end ComplementaryLemmas.SpinField
