/-
Bijections of the cusps of the upper half plane: the modular group, the translation by one and
the doubling, against the fundamental groups of the modular curves.
-/
import Canon.Lemmas.FareySet.FareyTriangulation
import Mathlib.Order.Hom.WithTopBot
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-!
# Bijections of the cusps

The mapping classes of a surface uniformised by a subgroup `Γ` of the modular group lift to
bijections of the cusps that preserve the cyclic order and normalise the action of `Γ`.  This
file collects what is needed to exhibit such bijections, and one that fails: every matrix of the
modular group preserves the cyclic order; conjugation by it preserves the action of the
fundamental group of the sphere with three punctures, up to the sign of the matrices; the
translation by `1` and the rotation of order four exchange two of the three punctures of the
sphere; and the doubling `x ↦ 2 * x` preserves the order but does not normalise the principal
congruence subgroups.

## Main definitions

* `FareySet.Modular.shift`: the translation by `1`.
* `FareySet.Modular.double`: the doubling of the cusps.
* `FareySet.Modular.lower`: the matrix with rows `(1, 0)` and `(N, 1)`.

## Main results

* `FareySet.Modular.btw_smul_iff_of_modular`: the modular group preserves the cyclic order.
* `FareySet.Modular.exists_mem_sanov_smul_eq_conj`: a conjugate of an element of the fundamental
  group of the sphere with three punctures acts as an element of this group.
* `FareySet.Modular.kind_vec_shift_smul`, `FareySet.Modular.kind_vec_rotation_smul`: the
  translation by `1` and the rotation of order four exchange two punctures of the sphere.
* `FareySet.Modular.sphereLabel_inv_smul_of_kind`: a matrix that permutes the three punctures
  of the sphere permutes the indices of the edges of its Farey triangulation.
* `FareySet.Modular.btw_double_iff`, `FareySet.Modular.not_exists_double_lower_smul`: the
  doubling preserves the cyclic order and does not normalise the principal congruence subgroups
  of level at least `3`.
-/

namespace FareySet

namespace Modular

open scoped MatrixGroups

/-! ### Values of the action -/

/-- The image of the cusp at infinity under a matrix: the cusp of its first column. -/
theorem smul_infty (g : SL(2, ℤ)) : g • infty = ofVec (g 0 0, g 1 0) := by
  rw [smul_def, vec_infty]
  simp [act]

/-- The image of the cusp `0` under a matrix: the cusp of its second column. -/
theorem smul_ofRat_zero (g : SL(2, ℤ)) : g • ofRat 0 = ofVec (g 0 1, g 1 1) := by
  rw [smul_def, vec_ofRat]
  simp [act]

/-- The modular group preserves the cyclic order of the cusps. -/
theorem btw_smul_iff_of_modular (g : SL(2, ℤ)) (a b c : Cusp) :
    btw (g • a) (g • b) (g • c) ↔ btw a b c := by
  rw [btw_iff_not_sbtw, btw_iff_not_sbtw, sbtw_smul_iff]

/-- A matrix and its opposite act in the same way on the cusps. -/
theorem neg_smul_cusp (g : SL(2, ℤ)) (x : Cusp) : (-g) • x = g • x := by
  rw [smul_def, smul_def]
  have h : act (-g) (vec x) = -act g (vec x) := by
    simp only [act, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    ext <;> simp <;> ring
  rw [h, ofVec_neg]

/-! ### The congruence subgroup of level two -/

/-- The fundamental group of the sphere with three punctures lies in the principal congruence
subgroup of level `2`. -/
theorem sanov_le_Gamma_two : sanov ≤ CongruenceSubgroup.Gamma 2 := by
  rintro g ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  rw [CongruenceSubgroup.Gamma_mem]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have e00 : g 0 0 = 1 + 4 * a := by linarith
  have e11 : g 1 1 = 1 + 4 * d := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e00]; push_cast; rw [h4]; simp
  · rw [hb]; push_cast; rw [h2]; simp
  · rw [hc]; push_cast; rw [h2]; simp
  · rw [e11]; push_cast; rw [h4]; simp

/-- A matrix of the principal congruence subgroup of level `2` or its opposite belongs to the
fundamental group of the sphere with three punctures. -/
theorem mem_sanov_or_neg_mem_sanov {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 2) :
    g ∈ sanov ∨ -g ∈ sanov := by
  rw [CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨h00, h01, h10, h11⟩ := hg
  obtain ⟨a, ha⟩ : (2 : ℤ) ∣ g 0 0 - 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 0 - 1) 2).mp (by push_cast; rw [h00, sub_self])
    exact_mod_cast this
  obtain ⟨d, hd⟩ : (2 : ℤ) ∣ g 1 1 - 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 1 - 1) 2).mp (by push_cast; rw [h11, sub_self])
    exact_mod_cast this
  obtain ⟨b, hb⟩ : (2 : ℤ) ∣ g 0 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 1) 2).mp h01
    exact_mod_cast this
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ g 1 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) 2).mp h10
    exact_mod_cast this
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have key : a + d = 2 * (b * c - a * d) := by
    have e00 : g 0 0 = 1 + 2 * a := by linarith
    have e11 : g 1 1 = 1 + 2 * d := by linarith
    rw [e00, e11, hb, hc] at hdet
    linarith
  rcases Int.even_or_odd' a with ⟨k, hk | hk⟩
  · left
    rw [mem_sanov]
    refine ⟨⟨k, by omega⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨b * c - a * d - k, by omega⟩⟩
  · right
    rw [mem_sanov]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, dvd_neg]
    refine ⟨⟨-k - 1, by omega⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨-(b * c - a * d - k), by omega⟩⟩

/-- The conjugate of an element of the fundamental group of the sphere with three punctures by
a matrix of the modular group acts on the cusps as an element of this group. -/
theorem exists_mem_sanov_smul_eq_conj (g : SL(2, ℤ)) {h : SL(2, ℤ)} (hh : h ∈ sanov) :
    ∃ h' ∈ sanov, ∀ x : Cusp, h' • x = (g * h * g⁻¹) • x := by
  have h2 : g * h * g⁻¹ ∈ CongruenceSubgroup.Gamma 2 :=
    (CongruenceSubgroup.Gamma_normal 2).conj_mem h (sanov_le_Gamma_two hh) g
  rcases mem_sanov_or_neg_mem_sanov h2 with h3 | h3
  · exact ⟨_, h3, fun x => rfl⟩
  · exact ⟨_, h3, fun x => neg_smul_cusp _ x⟩

/-! ### The translation by one -/

/-- The translation by `1`, the matrix with rows `(1, 1)` and `(0, 1)`. -/
def shift : SL(2, ℤ) :=
  mk 1 1 0 1 (by norm_num)

/-- The translation by `1` adds `1` to the rational cusps. -/
theorem shift_smul_ofRat (r : ℚ) : shift • ofRat r = ofRat (r + 1) := by
  have hden : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hden' : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have h : act shift (r.num, (r.den : ℤ)) = (r.num + r.den, (r.den : ℤ)) := by
    simp [act, shift, mk]
  rw [smul_def, vec_ofRat, h, ofVec_of_ne_zero hden']
  congr 1
  push_cast
  rw [add_div, div_self (by exact_mod_cast hden)]
  congr 1
  exact Rat.num_div_den r

/-- The translation by `1` exchanges the kinds `1` and `2` of the vectors. -/
theorem kind_act_shift (u : ℤ × ℤ) : kind (act shift u) = Equiv.swap 1 2 (kind u) := by
  have h : act shift u = (u.1 + u.2, u.2) := by
    simp [act, shift, mk]
  rw [h]
  by_cases h1 : Even u.1 <;> by_cases h2 : Even u.2 <;>
    simp [kind, Int.even_add, h1, h2] <;> decide

/-- The translation by `1` exchanges the kinds `1` and `2` of the cusps: it exchanges two of the
three punctures of the sphere. -/
theorem kind_vec_shift_smul (x : Cusp) :
    kind (vec (shift • x)) = Equiv.swap 1 2 (kind (vec x)) := by
  rcases vec_smul shift x with h | h
  · rw [h, kind_act_shift]
  · rw [h, kind_neg, kind_act_shift]

/-- The rotation of order four exchanges the kinds `0` and `1` of the vectors with coprime
coordinates. -/
theorem kind_act_rotation {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    kind (act rotation u) = Equiv.swap 0 1 (kind u) := by
  have h : act rotation u = (-u.2, u.1) := by
    simp [act, rotation]
  have hne := not_even_of_isCoprime hu
  rw [h]
  by_cases h1 : Even u.1 <;> by_cases h2 : Even u.2
  · exact absurd ⟨h1, h2⟩ hne
  · simp only [kind, h1, h2, even_neg, reduceIte]
    decide
  · simp only [kind, h1, h2, even_neg, reduceIte]
    decide
  · simp only [kind, h1, h2, even_neg, reduceIte]
    decide

/-- The rotation of order four exchanges the kinds `0` and `1` of the cusps: it exchanges two of
the three punctures of the sphere. -/
theorem kind_vec_rotation_smul (x : Cusp) :
    kind (vec (rotation • x)) = Equiv.swap 0 1 (kind (vec x)) := by
  rcases vec_smul rotation x with h | h
  · rw [h, kind_act_rotation (isCoprime_vec x)]
  · rw [h, kind_neg, kind_act_rotation (isCoprime_vec x)]

/-- A matrix of the modular group that permutes the kinds of the cusps by a permutation `π`
compatible with the rule for the third kind permutes by `π` the indices of the edges of the
Farey triangulation of the sphere with three punctures. -/
theorem sphereLabel_smul_of_kind {g : SL(2, ℤ)} {π : Equiv.Perm (Fin 3)}
    (hg : ∀ x : Cusp, kind (vec (g • x)) = π (kind (vec x)))
    (hπ : ∀ k l : Fin 3, -(π k + π l) = π (-(k + l))) (x y : Cusp) :
    sphereLabel (g • x) (g • y) = (sphereLabel x y).map π := by
  simp only [sphereLabel, abs_det_vec_smul, hg, hπ]
  split_ifs <;> rfl

/-- The inverse of a matrix of the modular group that permutes the kinds of the cusps by a
permutation `π` compatible with the rule for the third kind permutes by the inverse of `π` the
indices of the edges of the Farey triangulation of the sphere with three punctures. -/
theorem sphereLabel_inv_smul_of_kind {g : SL(2, ℤ)} {π : Equiv.Perm (Fin 3)}
    (hg : ∀ x : Cusp, kind (vec (g • x)) = π (kind (vec x)))
    (hπ : ∀ k l : Fin 3, -(π k + π l) = π (-(k + l))) (x y : Cusp) :
    sphereLabel (g⁻¹ • x) (g⁻¹ • y) = (sphereLabel x y).map π.symm := by
  have h := sphereLabel_smul_of_kind hg hπ (g⁻¹ • x) (g⁻¹ • y)
  rw [smul_inv_smul, smul_inv_smul] at h
  rw [h, Option.map_map]
  have h2 : (π.symm : Fin 3 → Fin 3) ∘ π = id := by
    funext k
    simp
  rw [h2, Option.map_id, id]

/-! ### The doubling of the cusps -/

/-- The doubling of the cusps: `x ↦ 2 * x` on the rational cusps, fixing the cusp at
infinity. -/
def double : Equiv.Perm Cusp :=
  ((OrderIso.mulLeft₀ (2 : ℚ) two_pos).withTopCongr).toEquiv

/-- The doubling fixes the cusp at infinity. -/
theorem double_infty : double infty = infty :=
  rfl

/-- The doubling multiplies the rational cusps by `2`. -/
theorem double_ofRat (r : ℚ) : double (ofRat r) = ofRat (2 * r) :=
  rfl

/-- The doubling preserves the order of the cusps. -/
theorem double_le_double {a b : Cusp} : double a ≤ double b ↔ a ≤ b :=
  ((OrderIso.mulLeft₀ (2 : ℚ) two_pos).withTopCongr).le_iff_le

/-- The doubling preserves the cyclic order of the cusps. -/
theorem btw_double_iff (a b c : Cusp) : btw (double a) (double b) (double c) ↔ btw a b c := by
  change (double a ≤ double b ∧ double b ≤ double c ∨ double b ≤ double c ∧ double c ≤ double a ∨
    double c ≤ double a ∧ double a ≤ double b) ↔ (a ≤ b ∧ b ≤ c ∨ b ≤ c ∧ c ≤ a ∨ c ≤ a ∧ a ≤ b)
  simp only [double_le_double]

/-- The matrix with rows `(1, 0)` and `(N, 1)`. -/
def lower (N : ℤ) : SL(2, ℤ) :=
  mk 1 0 N 1 (by ring)

/-- The matrix with rows `(1, 0)` and `(N, 1)` belongs to the principal congruence subgroup of
level `N`. -/
theorem lower_mem_Gamma (N : ℕ) : lower N ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [lower, mk]

/-- The translation by `1` does not commute with the matrix with rows `(1, 0)` and `(N + 3, 1)`
in their action on the cusps: the first after the second maps `0` to `1`, the second after the
first maps `0` to `1 / (N + 4)`. -/
theorem shift_smul_lower_smul_ne (N : ℕ) :
    shift • lower ((N + 3 : ℕ) : ℤ) • ofRat 0 ≠ lower ((N + 3 : ℕ) : ℤ) • shift • ofRat 0 := by
  have e0 : lower ((N + 3 : ℕ) : ℤ) • ofRat 0 = ofRat 0 := by
    rw [smul_ofRat_zero, ofVec_of_ne_zero (by simp [lower, mk])]
    simp [lower, mk]
  have e1 : lower ((N + 3 : ℕ) : ℤ) • ofRat 1 = ofRat (1 / ((N + 4 : ℕ) : ℚ)) := by
    have h : act (lower ((N + 3 : ℕ) : ℤ)) ((1 : ℚ).num, ((1 : ℚ).den : ℤ)) =
        ((1 : ℤ), ((N + 4 : ℕ) : ℤ)) := by
      simp [act, lower, mk]
      ring
    rw [smul_def, vec_ofRat, h, ofVec_of_ne_zero (by simp; omega)]
    simp
  rw [e0, shift_smul_ofRat, zero_add, e1]
  intro h
  have h2 := ofRat_injective h
  have h3 : (1 : ℚ) < ((N + 4 : ℕ) : ℚ) := by
    have : (1 : ℕ) < N + 4 := by omega
    exact_mod_cast this
  rw [eq_div_iff (by positivity)] at h2
  linarith

/-- The doubling of the cusps does not normalise the principal congruence subgroups of level at
least `3`: no element of the subgroup acts as the conjugate by the doubling of the matrix with
rows `(1, 0)` and `(N + 3, 1)`, which would fix `0` and map the cusp at infinity to
`2 / (N + 3)`. -/
theorem not_exists_double_lower_smul (N : ℕ) :
    ¬ ∃ g ∈ CongruenceSubgroup.Gamma (N + 3),
      ∀ x : Cusp, double (lower ((N + 3 : ℕ) : ℤ) • x) = g • double x := by
  rintro ⟨g, hg, h⟩
  have hN : (((N + 3 : ℕ) : ℤ)) ≠ 0 := by omega
  -- the cusp `0`
  have h0 := h (ofRat 0)
  rw [smul_ofRat_zero, double_ofRat, mul_zero, smul_ofRat_zero] at h0
  have e0 : ofVec ((lower ((N + 3 : ℕ) : ℤ)) 0 1, (lower ((N + 3 : ℕ) : ℤ)) 1 1) = ofRat 0 := by
    rw [ofVec_of_ne_zero (by simp [lower, mk])]
    simp [lower, mk]
  rw [e0, double_ofRat, mul_zero] at h0
  have e0' : ofRat 0 = ofVec ((0 : ℤ), (1 : ℤ)) := by
    rw [ofVec_of_ne_zero (by simp)]
    simp
  have hne : ((g 0 1, g 1 1) : ℤ × ℤ) ≠ 0 := by
    have := act_ne_zero g (u := ((0 : ℤ), (1 : ℤ))) (by simp)
    simpa [act] using this
  rw [e0', ofVec_eq_ofVec_iff (by simp) hne] at h0
  have h01 : g 0 1 = 0 := by
    simp only [det] at h0
    linarith
  -- the cusp at infinity
  have h1 := h infty
  rw [smul_infty, double_infty, smul_infty] at h1
  have e1 : ofVec ((lower ((N + 3 : ℕ) : ℤ)) 0 0, (lower ((N + 3 : ℕ) : ℤ)) 1 0) =
      ofRat (1 / ((N + 3 : ℕ) : ℚ)) := by
    rw [ofVec_of_ne_zero (by simpa [lower, mk] using hN)]
    simp [lower, mk]
  rw [e1, double_ofRat] at h1
  have e1' : ofRat (2 * (1 / ((N + 3 : ℕ) : ℚ))) = ofVec ((2 : ℤ), ((N + 3 : ℕ) : ℤ)) := by
    rw [ofVec_of_ne_zero hN]
    congr 1
    push_cast
    ring
  have hne' : ((g 0 0, g 1 0) : ℤ × ℤ) ≠ 0 := by
    have := act_ne_zero g (u := ((1 : ℤ), (0 : ℤ))) (by simp)
    simpa [act] using this
  rw [e1', ofVec_eq_ofVec_iff (by simp) hne'] at h1
  simp only [det] at h1
  -- the determinant and the congruences
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  rw [CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨k, hk⟩ : (((N + 3 : ℕ) : ℤ)) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg.2.2.1
  rw [hk] at h1
  have h2 : (((N + 3 : ℕ) : ℤ)) * (2 * k - g 0 0) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hN h3
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h00, -⟩ | ⟨h00, -⟩ <;> omega

end Modular

end FareySet
