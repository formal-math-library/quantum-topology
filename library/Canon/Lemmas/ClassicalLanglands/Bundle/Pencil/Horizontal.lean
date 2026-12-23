/-
Connections on bundles on the projective line.
-/
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil
import Mathlib.Algebra.Algebra.Rat

/-!
# A bundle with connection on the projective line is trivial

In the setting of `Canon.Lemmas.ClassicalLanglands.Bundle.Pencil` a connection is an `R`-linear
`δ` on the sections over the overlap, the derivative in `t`, with `δ (t x) = x + t (δ x)`, which
keeps the chart `P` and such that `-t² δ`, the derivative in `t⁻¹`, keeps the chart `Q`.

If `R` is a `ℚ`-algebra and the sheaf is bounded (its twists have no sections for one negative
degree, and no first cohomology for one positive degree), then by downward and upward induction
on the twist it has `H⁰(E(-1)) = 0` and `H¹(E(-1)) = 0`
(`Pencil.twistSections_eq_bot`, `Pencil.sup_comap_eq_top`). Hence it is the trivial bundle on its
sections, which are horizontal: `Pencil.delta_eq_zero_of_mem_sections` and
`Pencil.bijective_codRestrict_evaluation`. Neither a base field nor a finiteness hypothesis
enters, so this is the classical truncation of the equivalence of the stack of local systems on
the projective line with the classifying stack.
-/

noncomputable section

namespace ClassicalLanglands.Pencil

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {t : L ≃ₗ[R] L}
  {P Q : Submodule R L} {δ : L →ₗ[R] L}

variable (t Q) in
/-- The chart at infinity of the twist by `-n`: the `x` with `tⁿ x` in `Q`. -/
abbrev twistChart (n : ℤ) : Submodule R L :=
  Q.comap (t ^ n).toLinearMap

/-- Powers of `t` compose. -/
theorem zpow_apply_zpow (m n : ℤ) (x : L) : (t ^ m) ((t ^ n) x) = (t ^ (m + n)) x := by
  rw [zpow_add]; rfl

/-- One more power of `t`. -/
theorem apply_zpow (n : ℤ) (x : L) : t ((t ^ n) x) = (t ^ (n + 1)) x := by
  rw [add_comm n 1, ← zpow_apply_zpow 1 n x, zpow_one]

/-- One more power of `t`, inside. -/
theorem zpow_apply (n : ℤ) (x : L) : (t ^ n) (t x) = (t ^ (n + 1)) x := by
  rw [← zpow_apply_zpow n 1 x, zpow_one]

/-- The twists form a decreasing filtration. -/
theorem twistChart_antitone (hQ : ∀ x ∈ Q, t.symm x ∈ Q) {m n : ℤ} (h : m ≤ n) :
    twistChart t Q n ≤ twistChart t Q m := by
  obtain ⟨d, rfl⟩ := Int.le.dest h
  induction d with
  | zero => simp
  | succ d ih =>
    intro x hx
    refine ih (by omega) ?_
    have := hQ _ hx
    rw [show m + (d + 1 : ℕ) = (m + d : ℤ) + 1 by omega] at this
    simpa [← apply_zpow] using this

/-- The derivative of a power of `t`. -/
theorem delta_zpow (hδ : ∀ x, δ (t x) = x + t (δ x)) (n : ℤ) (x : L) :
    δ ((t ^ n) x) = n • (t ^ (n - 1)) x + (t ^ n) (δ x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← apply_zpow, hδ, ih, map_add, map_zsmul, apply_zpow, apply_zpow, ← apply_zpow (n : ℤ),
      ← add_assoc, add_smul, one_smul, sub_add_cancel, add_sub_cancel_right]
    simp only [apply_zpow]
    abel
  | pred n ih =>
    refine t.injective ?_
    have h := hδ ((t ^ (-(n : ℤ) - 1)) x)
    rw [apply_zpow, sub_add_cancel, ih] at h
    rw [map_add, map_zsmul, apply_zpow, apply_zpow, sub_add_cancel, sub_add_cancel, sub_smul,
      one_smul, eq_sub_iff_add_eq'.2 h.symm]
    abel

/-- The derivative in `t⁻¹` of a twisted section. -/
theorem apply_apply_delta_zpow (hδ : ∀ x, δ (t x) = x + t (δ x)) (n : ℤ) (x : L) :
    t (t (δ ((t ^ n) x))) = (t ^ (n + 1)) (n • x + t (δ x)) := by
  rw [delta_zpow hδ, map_add, map_zsmul, map_add, map_zsmul, apply_zpow, apply_zpow, sub_add_cancel,
    map_add, map_zsmul, apply_zpow n, apply_zpow (n + 1), zpow_apply (n + 1) (δ x)]

/-- The derivative lowers the twist by one. -/
theorem delta_mem_twistChart (hQ : ∀ x ∈ Q, t.symm x ∈ Q) (hδ : ∀ x, δ (t x) = x + t (δ x))
    (hδQ : ∀ x ∈ Q, t (t (δ x)) ∈ Q) {n : ℤ} {x : L} (hx : x ∈ twistChart t Q n) :
    δ x ∈ twistChart t Q (n + 1) := by
  have hx' : (t ^ n) x ∈ Q := hx
  have h := hQ _ (hδQ _ hx)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe, delta_zpow hδ, map_add, map_zsmul,
    apply_zpow, apply_zpow, sub_add_cancel] at h
  simpa using sub_mem h (zsmul_mem hx' n)

/-- A submodule over a `ℚ`-algebra is closed under division by nonzero integers. -/
theorem mem_of_zsmul_mem [Algebra ℚ R] (S : Submodule R L) {n : ℤ} (hn : n ≠ 0) {y : L}
    (hy : n • y ∈ S) : y ∈ S := by
  have : algebraMap ℚ R (n : ℚ)⁻¹ • (n • y) = y := by
    rw [← Int.cast_smul_eq_zsmul R n y, smul_smul, ← map_intCast (algebraMap ℚ R) n, ← map_mul,
      inv_mul_cancel₀ (Int.cast_ne_zero.2 hn), map_one, one_smul]
  exact this ▸ S.smul_mem _ hy

variable (hQ : ∀ x ∈ Q, t.symm x ∈ Q) (hδ : ∀ x, δ (t x) = x + t (δ x))
  (hδP : ∀ x ∈ P, δ x ∈ P) (hδQ : ∀ x ∈ Q, t (t (δ x)) ∈ Q)

include hQ hδ hδP hδQ

/-- **Downward induction.** For `n ≠ 0`, if no section vanishes to order `n + 1` at infinity then
none vanishes to order `n`: its derivative is zero, and a horizontal section vanishing to order
`n` vanishes to order `n + 1`. -/
theorem inf_twistChart_eq_bot_of_succ [Algebra ℚ R] {n : ℤ} (hn : n ≠ 0)
    (h : P ⊓ twistChart t Q (n + 1) = ⊥) : P ⊓ twistChart t Q n = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hxP, hxQ⟩ ↦ ?_
  have hd : δ x = 0 := by
    rw [← Submodule.mem_bot R, ← h]
    exact ⟨hδP _ hxP, delta_mem_twistChart hQ hδ hδQ hxQ⟩
  have hq := hδQ _ hxQ
  rw [LinearEquiv.coe_coe, apply_apply_delta_zpow hδ, hd, map_zero, add_zero, map_zsmul] at hq
  rw [← h]
  exact ⟨hxP, mem_of_zsmul_mem Q hn hq⟩

/-- **No sections after a negative twist**, if one negative twist has none. -/
theorem twistSections_eq_bot [Algebra ℚ R] (N : ℕ) (hN : P ⊓ twistChart t Q (N + 1) = ⊥) :
    twistSections t P Q = ⊥ := by
  induction N with
  | zero => simpa [twistChart] using hN
  | succ N ih =>
    exact ih (inf_twistChart_eq_bot_of_succ hQ hδ hδP hδQ (by omega) (by simpa using hN))

/-- **Upward induction.** Let `S` be stable under `t`. For `n ≠ 2`, if `S` has no first cohomology
in the twist by `1 - n` then it has none in the twist by `-n`. -/
theorem le_sup_twistChart_of_pred [Algebra ℚ R] (hP : ∀ x ∈ P, t x ∈ P) {S : Submodule R L}
    (hS : ∀ x ∈ S, t x ∈ S) {n : ℤ} (hn : n ≠ 2) (h : S ≤ P ⊔ twistChart t Q (n - 1)) :
    S ≤ P ⊔ twistChart t Q n := by
  intro l hl
  obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.1 (h hl)
  refine add_mem (le_sup_left (a := P) hp) ?_
  have hty : t y ∈ P ⊔ twistChart t Q (n - 1) := by
    have h' := sub_mem (h (hS _ hl)) (le_sup_left (a := P) (hP p hp))
    rwa [map_add, add_sub_cancel_left] at h'
  obtain ⟨p', hp', y', hy', hsum⟩ := Submodule.mem_sup.1 hty
  have h1 : δ (t y) ∈ P ⊔ twistChart t Q n := by
    rw [← hsum, map_add]
    refine Submodule.mem_sup.2 ⟨_, hδP _ hp', _, ?_, rfl⟩
    simpa using delta_mem_twistChart hQ hδ hδQ hy'
  have h2 : (n - 1) • y + t (δ y) ∈ twistChart t Q n := by
    have := hδQ _ hy
    rw [LinearEquiv.coe_coe, apply_apply_delta_zpow hδ, sub_add_cancel] at this
    exact this
  refine mem_of_zsmul_mem _ (show (2 - n : ℤ) ≠ 0 by omega) ?_
  convert sub_mem h1 (le_sup_right (a := P) h2) using 1
  rw [hδ]
  module

/-- A part with no first cohomology in one positive twist has none after one negative twist. -/
theorem le_sup_comap [Algebra ℚ R] (hP : ∀ x ∈ P, t x ∈ P) {S : Submodule R L}
    (hS : ∀ x ∈ S, t x ∈ S) (N : ℕ) (hN : S ≤ P ⊔ twistChart t Q (1 - N)) :
    S ≤ P ⊔ Q.comap t.toLinearMap := by
  induction N with
  | zero => simpa [twistChart] using hN
  | succ N ih =>
    refine ih (le_sup_twistChart_of_pred hQ hδ hδP hδQ hP hS (by omega) ?_)
    rwa [show (1 : ℤ) - N - 1 = 1 - (N + 1 : ℕ) by omega]

/-- **No first cohomology after one negative twist**, if one positive twist has none. -/
theorem sup_comap_eq_top [Algebra ℚ R] (hP : ∀ x ∈ P, t x ∈ P) (N : ℕ)
    (hN : P ⊔ twistChart t Q (1 - N) = ⊤) : P ⊔ Q.comap t.toLinearMap = ⊤ :=
  top_le_iff.1 (le_sup_comap hQ hδ hδP hδQ hP (fun _ _ ↦ trivial) N hN.ge)

omit hδ hδP in
/-- **The sections are horizontal**, when no section vanishes at infinity. -/
theorem delta_eq_zero_of_mem_sections (hδ : ∀ x, δ (t x) = x + t (δ x))
    (hδP : ∀ x ∈ P, δ x ∈ P) (htw : twistSections t P Q = ⊥) {x : L} (hx : x ∈ sections P Q) :
    δ x = 0 := by
  rw [← Submodule.mem_bot R, ← htw]
  have h := delta_mem_twistChart hQ hδ hδQ (n := 0) (x := x) (by simpa using hx.2)
  exact ⟨hδP _ hx.1, by simpa using h⟩

omit hδ hδP hδQ in
/-- **The bundle is the trivial one on its sections.** If `H⁰(E(-1)) = 0` and `H¹(E(-1)) = 0`, the
evaluation is a bijection from the polynomials with coefficients in the sections onto the chart
of `P`. -/
theorem bijective_codRestrict_evaluation (hP : ∀ x ∈ P, t x ∈ P)
    (htw : twistSections t P Q = ⊥) (hsup : P ⊔ Q.comap t.toLinearMap = ⊤)
    (hexh : ∀ x ∈ P, ∃ n : ℕ, (t.symm ^ n) x ∈ Q) :
    Function.Bijective
      ((evaluation (t := t) (P := P) (Q := Q)).codRestrict P fun v ↦ evaluation_mem v hP) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (exact_boundary_evaluation hP hQ v).1 (congrArg Subtype.val hv)
    suffices w = 0 by rw [this, map_zero]
    exact Finsupp.ext fun i ↦ Subtype.ext ((Submodule.mem_bot R).1 (htw ▸ (w i).2))
  · obtain ⟨v, hv⟩ := surjective_evaluation hP hQ hsup hexh x.2
    exact ⟨v, Subtype.ext hv⟩

/-- The connection in the trivialisation is the derivative of the polynomial. -/
theorem delta_evaluation_single (htw : twistSections t P Q = ⊥) (i : ℕ) (v : sections P Q) :
    δ (evaluation (t := t) (Finsupp.single (i + 1) v)) =
      (i + 1 : ℕ) • evaluation (t := t) (Finsupp.single i v) := by
  simp only [evaluation_single, ← zpow_natCast t, delta_zpow hδ,
    delta_eq_zero_of_mem_sections hQ hδQ hδ hδP htw v.2, map_zero, add_zero, natCast_zsmul]
  norm_num

end ClassicalLanglands.Pencil
