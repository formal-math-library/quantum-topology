/-
The extended Rogers dilogarithm of a decorated tetrahedron is alternating modulo `π² / 6`.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.RogersHom
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.RefinedValue
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Permutation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Rogers

/-!
# The Rogers dilogarithm of a decorated tetrahedron

Modulo `π² / 6` the extended Rogers dilogarithm of the flattened shape of a decorated tetrahedron
changes by the sign of the permutation when the vertices are permuted. Two transpositions give
all: one is the reflection `z ↦ 1 - z`, the other Landen's identity.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.rogersSixth`: the dilogarithm modulo `π² / 6`, as a function of
  flattenings.
* `FurtherNotions.UnorderedGluing.isAlternatingCocycle_rogersSixth`: it kills the lifted five-term
  relations and is alternating on decorated tetrahedra.
-/

noncomputable section

open Complex DecoratedSimplex RogersSheets FiniteTypeFoundations FlattenedBloch
open scoped Real MatrixGroups

namespace FurtherNotions.UnorderedGluing

/-- The subgroup `(π² / 6) ℤ`. -/
abbrev sixths : AddSubgroup ℂ :=
  AddSubgroup.zmultiples ((π : ℂ) ^ 2 / 6)

/-- The projection from the complex numbers modulo `π²` to those modulo `π² / 6`. -/
def toSixths : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) →+ ℂ ⧸ sixths :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℂ) <| AddSubgroup.zmultiples_le.2 <|
    AddSubgroup.mem_zmultiples_iff.2 ⟨6, by simp; ring⟩

/-- Classes with one projection differ by a multiple of `π² / 6`. -/
theorem exists_eq_of_toSixths_eq {x : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)} {u : ℂ}
    (h : toSixths x = toSixths (QuotientAddGroup.mk u)) :
    ∃ k : ℤ, x = QuotientAddGroup.mk (u + k * ((π : ℂ) ^ 2 / 6)) := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h.symm)
  refine ⟨k, congrArg _ ?_⟩
  rw [← zsmul_eq_mul, hk]
  exact (add_neg_cancel_left u w).symm

/-- The projection of a class modulo `4π²`. -/
theorem toSixths_modPiSq_mk (u : ℂ) :
    toSixths (ExtendedBloch.modPiSq (QuotientAddGroup.mk u)) = QuotientAddGroup.mk u :=
  rfl

/-- Multiples of `π² / 6` are zero. -/
theorem mk_eq_zero_of_eq {u : ℂ} (k : ℤ) (h : u = k * ((π : ℂ) ^ 2 / 6)) :
    (QuotientAddGroup.mk u : ℂ ⧸ sixths) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2
    ⟨k, by rw [zsmul_eq_mul, h]⟩)

/-- The extended Rogers dilogarithm modulo `π² / 6`, zero at the numbers `0` and `1`. -/
def rogersSixth (z : ℂ) (p q : ℤ) : ℂ ⧸ sixths :=
  toSixths (rogersHom (FlattenedBloch.symbolOrZero z p q))

/-- It is the dilogarithm at a flattening. -/
theorem rogersSixth_flattening (F : Flattening) :
    rogersSixth F.z.1 F.p F.q = toSixths (extendedRogers F) := by
  rw [rogersSixth, symbolOrZero_flattening, rogersHom_symbol]

/-- It kills the lifted five-term relations. -/
theorem rogersSixth_fiveTerm (x : Fin 5 → ℂ) (p q : Fin 5 → ℤ) (h : IsFiveTerm x p q) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • rogersSixth (x i) (p i) (q i) = 0 := by
  simp only [rogersSixth, ← map_zsmul, ← map_sum, FlattenedBloch.symbolOrZero_fiveTerm x p q h,
    map_zero]

/-- The dilogarithm of a decorated tetrahedron. -/
abbrev rogersValue (σ : Simplex 4) : ℂ ⧸ sixths :=
  tetValue rogersSixth σ

/-- It is the dilogarithm of its flattening. -/
theorem rogersValue_eq (σ : Simplex 4) : rogersValue σ = toSixths (extendedRogers (flattening σ)) :=
  rogersSixth_flattening (flattening σ)

/-- A power of minus one is determined by the parity. -/
theorem even_sub_of_zpow_mul_eq {m n : ℤ} {z : ℂ} (hz : z ≠ 0)
    (h : (-1 : ℂ) ^ m * z = (-1) ^ n * z) : Even (m - n) := by
  have h' := mul_right_cancel₀ hz h
  by_contra hodd
  have : (-1 : ℂ) ^ (m - n) = 1 := by
    rw [zpow_sub₀ (by norm_num), h', div_self (zpow_ne_zero _ (by norm_num))]
  rw [(Int.not_even_iff_odd.1 hodd).neg_one_zpow] at this
  norm_num at this

/-- The dilogarithm as a value on the curve, from integers of the parities of the log
parameters. -/
theorem rogersValue_eq_value (σ : Simplex 4) (s t : ℤ)
    (hs : exp σ.w0 = (-1) ^ s * σ.shape) (ht : exp σ.w1 = (-1) ^ t * (1 - σ.shape)⁻¹) :
    (σ.w0 - s * π * I, -σ.w1 + t * π * I) ∈ curve ∧
      rogersValue σ =
        toSixths (ExtendedBloch.modPiSq (value (σ.w0 - s * π * I, -σ.w1 + t * π * I))) +
          QuotientAddGroup.mk (π * I / 2 * (t * (σ.w0 - s * π * I) + s * (-σ.w1 + t * π * I))) := by
  have h := StrongFlattening.exp_flat σ.shape_ne_zero σ.shape_ne_one σ.flatP σ.flatQ
  rw [σ.flatFst_flatP, σ.flatSnd_flatQ] at h
  obtain ⟨hc, hv⟩ := eq_shiftedValue (flattening σ) s t
    (even_sub_of_zpow_mul_eq σ.shape_ne_zero (h.1.symm.trans hs))
    (even_sub_of_zpow_mul_eq (inv_ne_zero (sub_ne_zero.2 σ.shape_ne_one.symm))
      (h.2.symm.trans ht))
  rw [(logParam_flattening σ).1, (logParam_flattening σ).2] at hc hv
  exact ⟨hc, by rw [rogersValue_eq, hv, shiftedValue, map_add]; rfl⟩

/-- The value on the curve changes its sign, up to `-π² / 6`, when the logarithms are exchanged. -/
theorem value_add_value_swap {w : ℂ × ℂ} (hw : w ∈ curve) :
    value w + value w.swap = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) := by
  have hw' : w.swap ∈ curve := (add_comm _ _).trans hw
  have key : ∀ {w : ℂ × ℂ}, w ∈ curve → exp w.1 ∈ slitPlane →
      value w + value w.swap = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 6)) := fun {w} hw h => by
    have h' : 1 - exp w.swap.1 ∈ slitPlane := by
      rwa [Prod.fst_swap, exp_snd_eq hw, sub_sub_cancel]
    rw [value_eq_sheet_swap hw h, value_eq_sheet h', ← QuotientAddGroup.mk_add, sub_add_cancel]
  rcases mem_slitPlane_or (exp w.1) with h | h
  · have h' : exp w.swap.1 ∈ slitPlane := by rwa [Prod.fst_swap, exp_snd_eq hw]
    rw [add_comm]
    exact key hw' h'
  · exact key hw h

/-- **Reflection.** Exchanging the vertices `1` and `3` changes the sign. -/
theorem rogersValue_swap_one_three (σ : Simplex 4) :
    rogersValue (permute (Equiv.swap 1 3) σ) = -rogersValue σ := by
  set τ := permute (Equiv.swap 1 3) σ with hτ
  have hz : τ.shape = 1 - σ.shape := shape_swap_one_three σ
  have h0 : τ.w0 = -σ.w1 := by
    show σ.len 0 1 + σ.len 3 2 - σ.len 0 2 - σ.len 3 1 = _
    rw [Simplex.w1, σ.len_comm 3 2, σ.len_comm 3 1]
    ring
  have h1 : τ.w1 = -σ.w0 := by
    show σ.len 0 2 + σ.len 3 1 - σ.len 0 3 - σ.len 2 1 = _
    rw [Simplex.w0, σ.len_comm 2 1, σ.len_comm 3 1]
    ring
  have e := StrongFlattening.exp_flat σ.shape_ne_zero σ.shape_ne_one σ.flatP σ.flatQ
  rw [σ.flatFst_flatP, σ.flatSnd_flatQ] at e
  obtain ⟨hc, hσ⟩ := rogersValue_eq_value σ σ.flatP σ.flatQ e.1 e.2
  obtain ⟨-, hτ⟩ := rogersValue_eq_value τ (-σ.flatQ) (-σ.flatP)
    (by rw [h0, exp_neg, e.2, hz, mul_inv, inv_inv, zpow_neg])
    (by rw [h1, exp_neg, e.1, hz, sub_sub_cancel, mul_inv, zpow_neg])
  have ea : τ.w0 - ((-σ.flatQ : ℤ) : ℂ) * π * I = -σ.w1 + σ.flatQ * π * I := by
    rw [h0]; push_cast; ring
  have eb : -τ.w1 + ((-σ.flatP : ℤ) : ℂ) * π * I = σ.w0 - σ.flatP * π * I := by
    rw [h1]; push_cast; ring
  rw [ea, eb] at hτ
  rw [eq_neg_iff_add_eq_zero, hτ, hσ]
  set a := σ.w0 - σ.flatP * π * I
  set b := -σ.w1 + σ.flatQ * π * I
  have hs := congrArg (fun u => toSixths (ExtendedBloch.modPiSq u)) (value_add_value_swap hc)
  simp only [Prod.swap_prod_mk, map_add] at hs
  have hlin : (QuotientAddGroup.mk (π * I / 2 * (((-σ.flatP : ℤ) : ℂ) * b +
      ((-σ.flatQ : ℤ) : ℂ) * a)) : ℂ ⧸ sixths) =
        -QuotientAddGroup.mk (π * I / 2 * (σ.flatQ * a + σ.flatP * b)) := by
    rw [← QuotientAddGroup.mk_neg]
    congr 1
    push_cast
    ring
  rw [hlin]
  rw [toSixths_modPiSq_mk, mk_eq_zero_of_eq (-1) (by push_cast; ring)] at hs
  rw [← hs]
  abel

/-- **Landen's identity.** Exchanging the vertices `1` and `2` changes the sign, if the shape is
not a real number from `1` on. -/
theorem rogersValue_swap_one_two_of_mem (σ : Simplex 4) (h : 1 - σ.shape ∈ slitPlane) :
    rogersValue (permute (Equiv.swap 1 2) σ) = -rogersValue σ := by
  set τ := permute (Equiv.swap 1 2) σ with hτ
  have hz1 : 1 - σ.shape ≠ 0 := slitPlane_ne_zero h
  have hz : τ.shape = 1 - (1 - σ.shape)⁻¹ := shape_swap_one_two σ
  have h0 : τ.w0 = σ.w0 + σ.w1 := by
    show σ.len 0 3 + σ.len 2 1 - σ.len 0 1 - σ.len 2 3 = _
    rw [Simplex.w0, Simplex.w1, σ.len_comm 2 1]
    ring
  have h1 : τ.w1 = -σ.w1 := by
    show σ.len 0 1 + σ.len 2 3 - σ.len 0 2 - σ.len 1 3 = _
    rw [Simplex.w1]
    ring
  have e := StrongFlattening.exp_flat σ.shape_ne_zero σ.shape_ne_one σ.flatP σ.flatQ
  rw [σ.flatFst_flatP, σ.flatSnd_flatQ] at e
  obtain ⟨hc, hσ⟩ := rogersValue_eq_value σ σ.flatP σ.flatQ e.1 e.2
  obtain ⟨-, hτ⟩ := rogersValue_eq_value τ (σ.flatP + σ.flatQ + 1) (-σ.flatQ)
    (by
      rw [h0, exp_add, e.1, e.2, hz, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      field_simp
      ring)
    (by rw [h1, exp_neg, e.2, hz, sub_sub_cancel, mul_inv, zpow_neg])
  set a := σ.w0 - σ.flatP * π * I with ha
  set b := -σ.w1 + σ.flatQ * π * I with hb
  have ea : τ.w0 - ((σ.flatP + σ.flatQ + 1 : ℤ) : ℂ) * π * I = a - b - π * I := by
    rw [h0, ha, hb]; push_cast; ring
  have eb : -τ.w1 + ((-σ.flatQ : ℤ) : ℂ) * π * I = -b := by
    rw [h1, hb]; push_cast; ring
  rw [ea, eb] at hτ
  have hexpa : exp a = σ.shape := by
    rw [ha, exp_sub, e.1, mul_assoc, exp_int_mul, exp_pi_mul_I,
      mul_div_cancel_left₀ _ (zpow_ne_zero _ (by norm_num))]
  have hexpb : exp b = 1 - σ.shape := by rw [← hexpa]; exact exp_snd_eq hc
  have hexpa' : exp (a - b - π * I) = 1 - (1 - σ.shape)⁻¹ := by
    rw [exp_sub, exp_sub, hexpa, hexpb, exp_pi_mul_I]
    field_simp
    ring
  have hlog : log (1 - σ.shape)⁻¹ = -log (1 - σ.shape) := log_inv _ (slitPlane_arg_ne_pi h)
  have hinv : (1 - σ.shape)⁻¹ ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg, arg_inv, if_neg (slitPlane_arg_ne_pi h)]
    exact ⟨fun hp => (neg_pi_lt_arg (1 - σ.shape)).ne' (by linarith), inv_ne_zero hz1⟩
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hexpb.trans (exp_log hz1).symm)
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self n
  have hm' : (n : ℂ) * (n + 1) = m + m := by exact_mod_cast hm
  rw [value_eq_sheet (by rwa [hexpa', sub_sub_cancel]), toSixths_modPiSq_mk] at hτ
  rw [value_eq_sheet (by rwa [hexpa]), toSixths_modPiSq_mk] at hσ
  rw [eq_neg_iff_add_eq_zero, hτ, hσ, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_add]
  refine mk_eq_zero_of_eq (24 * m - 2 - 3 * σ.flatQ) ?_
  simp only [sheet, hexpa, hexpa', sub_sub_cancel, hlog,
    VolumeConjecture.Expansion.dilog_one_sub_inv h]
  push_cast
  rw [hn]
  linear_combination (2 * (π : ℂ) ^ 2) * hm' +
    ((π : ℂ) ^ 2 * σ.flatQ / 2 - 2 * (π : ℂ) ^ 2 * (n + n ^ 2)) * I_sq

/-- Exchanging the vertices `1` and `2` changes the sign. -/
theorem rogersValue_swap_one_two (σ : Simplex 4) :
    rogersValue (permute (Equiv.swap 1 2) σ) = -rogersValue σ := by
  by_cases h : 1 - σ.shape ∈ slitPlane
  · exact rogersValue_swap_one_two_of_mem σ h
  have hp : Equiv.swap (1 : Fin 4) 2 = Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 1 3 *
      Equiv.swap 1 2 * Equiv.swap 1 3 := by decide
  rw [hp, ← permute_permute, ← permute_permute, ← permute_permute, ← permute_permute,
    rogersValue_swap_one_three, rogersValue_swap_one_two_of_mem, rogersValue_swap_one_three,
    rogersValue_swap_one_two_of_mem, rogersValue_swap_one_three, neg_neg, neg_neg]
  · rw [shape_swap_one_three, sub_sub_cancel]
    exact (mem_slitPlane_or σ.shape).resolve_left h
  · rw [shape_swap_one_three, shape_swap_one_two, shape_swap_one_three, sub_sub_cancel,
      sub_sub_cancel]
    rw [mem_slitPlane_iff, not_or, not_lt, not_not, sub_re, sub_im, one_re, one_im, zero_sub,
      neg_eq_zero, sub_nonpos] at h
    have hz : σ.shape = ((σ.shape.re : ℝ) : ℂ) := Complex.ext rfl h.2
    have h1 : σ.shape.re ≠ 1 := fun e => σ.shape_ne_one (by rw [hz, e, ofReal_one])
    rw [hz, ← ofReal_inv, ← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane, sub_pos]
    exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne h.1 h1.symm)

/-- **The dilogarithm of a decorated tetrahedron is alternating** modulo `π² / 6`. -/
theorem isAlternatingCocycle_rogersSixth : IsAlternatingCocycle rogersSixth where
  fiveTerm := rogersSixth_fiveTerm
  permute f σ := apply_permute rogersValue rogersValue_swap_one_three rogersValue_swap_one_two
    (fun σ => by rw [rogersValue_eq, rogersValue_eq, flattening_swap_mul_swap]) f σ

end FurtherNotions.UnorderedGluing

end
