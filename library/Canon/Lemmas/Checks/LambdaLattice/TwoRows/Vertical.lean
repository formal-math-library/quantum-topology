import Canon.Lemmas.Checks.LambdaLattice.TwoRows.Dimension
import Canon.Lemmas.VonNeumann.FiniteDimSqrt

/-!
# The vertical expectations of the further rows

From the second row on, the vertical expectation of the row `i` is the map that `e i` implements:
`e i x e i = E x e i`. It is a faithful conditional expectation and forms commuting squares with the
horizontal expectations. For the positivity we use a faithful positive functional on the first row.

## Main definitions and results

* `Checks.TwoRows.vert S i j`: the vertical expectation of `A i j` onto `A (i + 1) j`.
* `Checks.TwoRows.exists_vert_star_mul_self`, `eq_zero_of_vert_star_mul_self`: it is positive and
  faithful.
* `Checks.TwoRows.vert_er`: the commuting squares.
-/

open Module

namespace Checks.TwoRows

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (S : TwoRows 𝔄)

/-- In the extension `A i j` is the scalars for `j ≤ i`. -/
theorem row_eq_bot {i j : ℕ} (hji : j ≤ i) : S.row i j = ⊥ := by
  have := S.nontrivial
  have h : ∀ i, S.dim i i = 1 := fun i => by
    induction i with
    | zero =>
      rw [dim, row, S.alg_eq_bot 0 0 le_rfl]
      exact Subalgebra.finrank_bot
    | succ i ih => rw [← S.dim_eq le_rfl, ih]
  have h1 : (S.row i i).toSubalgebra = ⊥ := Subalgebra.eq_bot_of_finrank_one (h i)
  refine eq_bot_iff.2 fun x hx => ?_
  have h2 : x ∈ (S.row i i).toSubalgebra := S.row_mono le_rfl hji hx
  rw [h1] at h2
  exact h2

include S in
/-- The involution is proper. -/
theorem eq_zero_of_star_mul_self {x : 𝔄} (h : star x * x = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := S.exists_mem_alg x
  have hn' := S.alg_le_succ 0 n hn
  refine congrArg Subtype.val (S.condR_faithful 0 n ⟨x, hn'⟩ ?_)
  have h1 : star (⟨x, hn'⟩ : S.alg 0 (n + 1)) * ⟨x, hn'⟩ = 0 := Subtype.ext h
  rw [h1, map_zero]

open scoped ComplexOrder in
/-- Each `A 0 j` has a faithful positive functional. -/
theorem exists_state (j : ℕ) : ∃ φ : S.alg 0 j →ₗ[ℂ] ℂ, (∀ a, 0 ≤ φ (star a * a)) ∧
    ∀ a, φ (star a * a) = 0 → a = 0 := by
  have := S.nontrivial
  induction j with
  | zero =>
    obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ 𝔄, g 1 ≠ 0 := by
      by_contra! hg
      exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ (1 : 𝔄)).1 hg)
    have key (a : S.alg 0 0) : ∃ c : ℂ, (a : 𝔄) = c • 1 ∧
        (g 1)⁻¹ * g (star (a : 𝔄) * a) = starRingEnd ℂ c * c := by
      obtain ⟨a, ha⟩ := a
      rw [S.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at ha
      obtain ⟨c, rfl⟩ := ha
      refine ⟨c, Algebra.algebraMap_eq_smul_one c, ?_⟩
      simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_smul_comm, mul_one,
        map_smul, smul_eq_mul]
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hg, mul_one]
      rfl
    refine ⟨(g 1)⁻¹ • g.comp (S.alg 0 0).toSubalgebra.toSubmodule.subtype, fun a => ?_,
      fun a h => ?_⟩
    · obtain ⟨c, -, hc⟩ := key a
      change 0 ≤ (g 1)⁻¹ * g (star (a : 𝔄) * a)
      rw [hc, ← Complex.normSq_eq_conj_mul_self]
      exact_mod_cast Complex.normSq_nonneg c
    · obtain ⟨c, hac, hc⟩ := key a
      have h1 : starRingEnd ℂ c * c = 0 := hc.symm.trans h
      rw [← Complex.normSq_eq_conj_mul_self] at h1
      have h2 : c = 0 := Complex.normSq_eq_zero.1 (by exact_mod_cast h1)
      exact Subtype.ext (by rw [hac, h2, zero_smul]; rfl)
  | succ j ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    refine ⟨φ.comp (S.condR 0 j), fun a => ?_, fun a h => ?_⟩
    · obtain ⟨y, hy⟩ := S.condR_nonneg 0 j a
      rw [LinearMap.comp_apply, hy]
      exact h1 y
    · obtain ⟨y, hy⟩ := S.condR_nonneg 0 j a
      rw [LinearMap.comp_apply, hy] at h
      refine S.condR_faithful 0 j a ?_
      rw [hy, h2 y h, mul_zero]

open scoped ComplexOrder in
/-- An element of `A i j` that is positive in the first row is positive in `A i j`. -/
theorem exists_star_mul_self_row {i j l : ℕ} {a y : 𝔄} (ha : a ∈ S.row i j) (hy : y ∈ S.alg 0 l)
    (hay : a = star y * y) : ∃ c ∈ S.row i j, a = star c * c := by
  have hsa : star a = a := by rw [hay, star_mul, star_star]
  have hy' := S.alg_mono 0 l _ (le_max_right j l) hy
  obtain ⟨φ, h1, h2⟩ := S.exists_state (max j l)
  have hle : S.row i j ≤ S.alg 0 (max j l) :=
    (S.row_le _ _).trans (S.alg_mono 0 j _ (le_max_left j l))
  have : Module.Finite ℂ (S.row i j) :=
    inferInstanceAs (FiniteDimensional ℂ (S.row i j).toSubalgebra.toSubmodule)
  obtain ⟨c, hc, hcc⟩ := exists_star_eq_self_mul_self_eq (A := S.row i j)
    (φ.comp (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap) (fun b => h1 ⟨b, hle b.2⟩)
    (fun b hb => Subtype.ext (show (b : 𝔄) = 0 from congrArg Subtype.val (h2 ⟨b, hle b.2⟩ hb)))
    (p := ⟨a, ha⟩) (Subtype.ext hsa) fun z => by
      have h3 := h1 (⟨y, hy'⟩ * ⟨z, hle z.2⟩)
      have h4 : star ((⟨y, hy'⟩ : S.alg 0 (max j l)) * ⟨z, hle z.2⟩) * (⟨y, hy'⟩ * ⟨z, hle z.2⟩) =
          StarSubalgebra.inclusion hle (star z * (⟨a, ha⟩ * z)) := Subtype.ext (by
        change star (y * (z : 𝔄)) * (y * z) = star (z : 𝔄) * (a * z)
        rw [hay, star_mul]
        simp only [mul_assoc])
      rw [h4] at h3
      exact (Complex.nonneg_iff.1 h3).1
  have hc1 : star (c : 𝔄) = c := congrArg Subtype.val hc
  have hc2 : (c : 𝔄) * c = a := congrArg Subtype.val hcc
  exact ⟨c, c.2, by rw [hc1, hc2]⟩

/-- An element of the row `i + 1` is positive as soon as its product with `e (i + 1)` is. -/
theorem exists_star_mul_self {i : ℕ} : ∀ {j : ℕ} {a w : 𝔄}, i + 2 ≤ j → a ∈ S.row (i + 1) j →
    w ∈ S.alg 0 j → a * S.e (i + 1) = star w * w → ∃ y ∈ S.alg 0 j, a = star y * y := by
  have hd : (S.modulus : ℂ) ^ 2 * (S.modulus : ℂ)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 S.modulus_pos.ne'), one_pow]
  have hs (y : 𝔄) : star ((S.modulus : ℂ) • y) * ((S.modulus : ℂ) • y) =
      (S.modulus : ℂ) ^ 2 • (star y * y) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, sq]
  induction i with
  | zero =>
    intro j a w hj ha hw h
    have ha1 := (S.mem_row_succ.1 ha).1
    obtain ⟨y, hy⟩ := S.condL_nonneg j ⟨w, hw⟩
    have he : S.e 1 ∈ S.alg 0 j := S.e_mem_alg (i := 0) le_rfl hj
    have h1 := congrArg (S.el j) h
    rw [zero_add, S.el_mul_left ha1 he, S.el_e hj, mul_smul_comm,
      mul_one, S.el_eq (mul_mem (star_mem hw) hw)] at h1
    refine ⟨(S.modulus : ℂ) • y, (S.alg 0 j).smul_mem (S.alg_one_le j y.2) _, ?_⟩
    rw [hs]
    have h2 : star (y : 𝔄) * y = (S.modulus : ℂ)⁻¹ ^ 2 • a :=
      (congrArg Subtype.val hy).symm.trans h1.symm
    rw [h2, smul_smul, hd, one_smul]
  | succ i ih =>
    intro j a w hj ha hw h
    have he : S.e (i + 1) ∈ S.alg 0 j := S.e_mem_alg (i := 0) (by simp) (by omega)
    refine ih (w := (S.modulus : ℂ) • (w * S.e (i + 1))) (by omega)
      (S.row_mono (Nat.le_succ _) le_rfl ha) ((S.alg 0 j).smul_mem (mul_mem hw he) _) ?_
    have hc := (S.mem_row_succ.1 ha).2 (i + 1) (by omega) le_rfl
    rw [hs, star_mul, S.star_e (by omega)]
    have h1 : S.e (i + 1) * star w * (w * S.e (i + 1)) =
        (S.modulus : ℂ)⁻¹ ^ 2 • (a * S.e (i + 1)) := by
      rw [mul_assoc, ← mul_assoc (star w), ← h, ← mul_assoc, ← mul_assoc, hc, mul_assoc, mul_assoc,
        ← mul_assoc (S.e (i + 1)), S.e_mul_e_succ_mul_e _ (by omega), mul_smul_comm]
    rw [h1, smul_smul, hd, one_smul]

/-! ### The vertical expectations -/

open Classical in
/-- The vertical expectations of the extension: that of the two rows in the first row, and the map
that `e i` implements in the row `i`. -/
noncomputable def vert : ℕ → ℕ → 𝔄 → 𝔄
  | 0, j, x => S.el j x
  | i + 1, j, x =>
    if h : ∃ y ∈ S.row (i + 2) j, S.e (i + 1) * x * S.e (i + 1) = y * S.e (i + 1) then h.choose
    else 0

/-- Right multiplication by `e (i + 1)` is injective on the row `i + 1`. -/
theorem eq_of_mul_e_eq' {i j : ℕ} {y z : 𝔄} (hy : y ∈ S.row (i + 1) j) (hz : z ∈ S.row (i + 1) j)
    (h : y * S.e (i + 1) = z * S.e (i + 1)) : y = z :=
  sub_eq_zero.1 (S.eq_of_mul_e_eq (sub_mem hy hz) (zero_mem _)
    (by rw [sub_mul, h, sub_self, mul_zero]))

/-- The Jones projection `e (i + 1)` implements the vertical expectation of the row `i + 1`. -/
theorem vert_spec {i j : ℕ} {x : 𝔄} (hx : x ∈ S.row (i + 1) j) :
    S.vert (i + 1) j x ∈ S.row (i + 2) j ∧
      S.e (i + 1) * x * S.e (i + 1) = S.vert (i + 1) j x * S.e (i + 1) := by
  have h : ∃ y ∈ S.row (i + 2) j, S.e (i + 1) * x * S.e (i + 1) = y * S.e (i + 1) := by
    rcases Nat.lt_or_ge (i + 1) j with hij | hji
    · exact S.exists_e_mul_mul_e (fun _ => S.dim_eq) hij (S.row_mono (Nat.le_succ i) le_rfl hx)
    · rw [S.row_eq_bot hji, StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨_, (S.row (i + 2) j).algebraMap_mem c, by
        rw [← Algebra.commutes, mul_assoc, S.e_mul_e (by omega)]⟩
  rw [vert, dif_pos h]
  exact h.choose_spec

/-- The element `y` with `e (i + 1) x e (i + 1) = y e (i + 1)` is the vertical expectation. -/
theorem vert_eq {i j : ℕ} {x y : 𝔄} (hx : x ∈ S.row (i + 1) j) (hy : y ∈ S.row (i + 2) j)
    (h : S.e (i + 1) * x * S.e (i + 1) = y * S.e (i + 1)) : S.vert (i + 1) j x = y :=
  S.eq_of_mul_e_eq' (S.row_mono (Nat.le_succ _) le_rfl (S.vert_spec hx).1)
    (S.row_mono (Nat.le_succ _) le_rfl hy) ((S.vert_spec hx).2.symm.trans h)

/-- The vertical expectation takes its values in the next row. -/
theorem vert_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ S.row i j) : S.vert i j x ∈ S.row (i + 1) j := by
  rcases i with _ | i
  · rw [row_one]
    exact S.el_mem j x
  · exact (S.vert_spec hx).1

/-- The vertical expectation fixes the next row. -/
theorem vert_of_mem {i j : ℕ} {x : 𝔄} (hx : x ∈ S.row (i + 1) j) : S.vert i j x = x := by
  rcases i with _ | i
  · exact S.el_of_mem (S.mem_row_succ.1 hx).1
  · refine S.vert_eq (S.row_mono (Nat.le_succ _) le_rfl hx) hx ?_
    rw [(S.mem_row_succ.1 hx).2 (i + 1) (by omega) le_rfl, mul_assoc, S.e_mul_e (by omega)]

/-- The vertical expectation is additive. -/
theorem vert_add {i j : ℕ} {x y : 𝔄} (hx : x ∈ S.row i j) (hy : y ∈ S.row i j) :
    S.vert i j (x + y) = S.vert i j x + S.vert i j y := by
  rcases i with _ | i
  · simp only [vert]
    rw [S.el_eq hx, S.el_eq hy, S.el_eq (add_mem hx hy)]
    exact congrArg Subtype.val (map_add (S.condL j) ⟨x, hx⟩ ⟨y, hy⟩)
  · refine S.vert_eq (add_mem hx hy) (add_mem (S.vert_mem hx) (S.vert_mem hy)) ?_
    rw [mul_add, add_mul, add_mul, (S.vert_spec hx).2, (S.vert_spec hy).2]

/-- The vertical expectation commutes with scalars. -/
theorem vert_smul {i j : ℕ} (c : ℂ) {x : 𝔄} (hx : x ∈ S.row i j) :
    S.vert i j (c • x) = c • S.vert i j x := by
  rcases i with _ | i
  · simp only [vert]
    rw [S.el_eq hx, S.el_eq ((S.alg 0 j).smul_mem hx c)]
    exact congrArg Subtype.val (map_smul (S.condL j) c ⟨x, hx⟩)
  · refine S.vert_eq ((S.row _ j).smul_mem hx c) ((S.row _ j).smul_mem (S.vert_mem hx) c) ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, (S.vert_spec hx).2]

/-- The vertical expectation is a map of bimodules over the next row. -/
theorem vert_mul_mul {i j : ℕ} {a b x : 𝔄} (ha : a ∈ S.row (i + 1) j) (hb : b ∈ S.row (i + 1) j)
    (hx : x ∈ S.row i j) : S.vert i j (a * x * b) = a * S.vert i j x * b := by
  have hle := S.row_mono (Nat.le_succ i) (le_refl j)
  rcases i with _ | i
  · exact S.el_mul_mul (S.mem_row_succ.1 ha).1 (S.mem_row_succ.1 hb).1 hx
  · refine S.vert_eq (mul_mem (mul_mem (hle ha) hx) (hle hb))
      (mul_mem (mul_mem ha (S.vert_mem hx)) hb) ?_
    have ha1 := (S.mem_row_succ.1 ha).2 (i + 1) (by omega) le_rfl
    have hb1 := (S.mem_row_succ.1 hb).2 (i + 1) (by omega) le_rfl
    rw [← mul_assoc, ← mul_assoc, ha1, mul_assoc, ← hb1, ← mul_assoc, mul_assoc a, mul_assoc a,
      (S.vert_spec hx).2, ← mul_assoc, mul_assoc _ _ b, hb1, ← mul_assoc]

/-- The vertical expectation is positive. -/
theorem exists_vert_star_mul_self {i j : ℕ} {x : 𝔄} (hx : x ∈ S.row i j) :
    ∃ y ∈ S.row (i + 1) j, S.vert i j (star x * x) = star y * y := by
  rcases i with _ | i
  · obtain ⟨y, hy⟩ := S.condL_nonneg j ⟨x, hx⟩
    refine ⟨y, by rw [row_one]; exact y.2, ?_⟩
    rw [vert, S.el_eq (mul_mem (star_mem hx) hx)]
    exact congrArg Subtype.val hy
  · have hjl : j ≤ max j (i + 2) := le_max_left _ _
    have hil : i + 2 ≤ max j (i + 2) := le_max_right _ _
    have hxx := mul_mem (star_mem hx) hx
    have ha := S.vert_mem hxx
    have he : S.e (i + 1) ∈ S.alg 0 (max j (i + 2)) := S.e_mem_alg (i := 0) (by simp) hil
    obtain ⟨y, hy, hay⟩ := S.exists_star_mul_self hil (S.row_mono (Nat.le_succ _) hjl ha)
      (mul_mem (S.alg_mono 0 j _ hjl (S.row_le _ _ hx)) he) (by
        rw [← (S.vert_spec hxx).2, star_mul, S.star_e (by omega)]
        simp only [mul_assoc])
    exact S.exists_star_mul_self_row ha hy hay

/-- The vertical expectation is faithful. -/
theorem eq_zero_of_vert_star_mul_self {i j : ℕ} {x : 𝔄} (hx : x ∈ S.row i j)
    (h : S.vert i j (star x * x) = 0) : x = 0 := by
  have hxx := mul_mem (star_mem hx) hx
  rcases i with _ | i
  · rw [vert, S.el_eq hxx] at h
    exact congrArg Subtype.val (S.condL_faithful j ⟨x, hx⟩ (Subtype.ext h))
  · have h1 : star (x * S.e (i + 1)) * (x * S.e (i + 1)) = 0 := by
      rw [star_mul, S.star_e (by omega), mul_assoc, ← mul_assoc (star x), ← mul_assoc,
        (S.vert_spec hxx).2, h, zero_mul]
    exact S.eq_of_mul_e_eq hx (zero_mem _) ((S.eq_zero_of_star_mul_self h1).trans (mul_zero _).symm)

/-- The commuting squares of the extension. -/
theorem vert_er {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ S.row i (j + 1)) :
    S.vert i j (S.er 0 j x) = S.er 0 j (S.vert i (j + 1) x) := by
  rcases i with _ | i
  · simp only [vert]
    rw [← S.er_one_eq (S.el_mem _ _), S.er_eq (i := 0) hx, S.el_eq hx, S.el_eq (Subtype.mem _),
      S.er_eq (Subtype.mem _)]
    exact congrArg Subtype.val (S.condL_condR j hij ⟨x, hx⟩)
  · refine S.vert_eq (S.er_mem_row (by omega) hx) (S.er_mem_row hij (S.vert_mem hx)) ?_
    have he : S.e (i + 1) ∈ S.alg 0 j := S.e_mem_alg (i := 0) (by simp) hij
    rw [← S.er_mul_mul he he (S.row_le _ _ hx), (S.vert_spec hx).2,
      S.er_mul_right (S.row_le _ _ (S.vert_mem hx)) he]

end Checks.TwoRows
