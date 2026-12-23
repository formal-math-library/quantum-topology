import Canon.Algebra.Vertex.FreeFermion.ChiralState
import Canon.Algebra.Vertex.Rational
import Canon.Lemmas.ComplementaryLemmas.PoleBasis.Existence
import Canon.Lemmas.ComplementaryLemmas.PoleOrderBasis.Exact

open Filter Topology VertexOperator Complex

noncomputable section

namespace FreeFermion

/-- The constant field `i` on a point is not Majorana: `i* = -i ≠ i`. -/
theorem not_isMajorana_I : ¬ IsMajorana (id : Unit → Unit) (fun _ => (I : ℂ)) := by
  intro h
  have h2 := congrArg Complex.im (h ())
  norm_num [Complex.star_def] at h2

/-- A real constant field is Majorana for every involution. -/
theorem isMajorana_ofReal {Y : Type*} (σ : Y → Y) (x : ℝ) :
    IsMajorana σ (fun _ => (x : ℂ)) := by
  intro y
  simp

variable {Y A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-- The first combination (7.128) satisfies the Majorana condition (7.125). -/
theorem isMajorana_majoranaFst {σ : Y → Y} (hσ : Function.Involutive σ) (ψ : Y → A) :
    IsMajorana σ (majoranaFst σ ψ) := by
  intro y
  simp only [majoranaFst, star_smul, star_add, star_star, hσ y]
  rw [add_comm]
  congr 1
  simp

/-- The second combination (7.128) satisfies the Majorana condition (7.125). -/
theorem isMajorana_majoranaSnd {σ : Y → Y} (hσ : Function.Involutive σ) (ψ : Y → A) :
    IsMajorana σ (majoranaSnd σ ψ) := by
  intro y
  simp only [majoranaSnd, star_smul, star_sub, star_star, hσ y]
  have h : star (I / (Real.sqrt 2 : ℂ)) = -(I / (Real.sqrt 2 : ℂ)) := by
    simp [neg_div]
  rw [h, neg_smul, ← smul_neg, neg_sub]

omit [StarModule ℂ A] in
/-- The Dirac fermion is recovered from its two Majorana fermions:
`ψ_D = (ψ_M^(1) - i ψ_M^(2))/√2`. -/
theorem majoranaFst_sub_I_smul_majoranaSnd (σ : Y → Y) (ψ : Y → A) (y : Y) :
    ((Real.sqrt 2 : ℂ)⁻¹) • (majoranaFst σ ψ y - I • majoranaSnd σ ψ y) = ψ y := by
  set s : ℂ := (Real.sqrt 2 : ℂ) with hs_def
  have hs0 : s ≠ 0 := by simp [hs_def]
  have hss : s * s = 2 := by
    rw [hs_def, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI : I * (I / s) = -s⁻¹ := by
    rw [← mul_div_assoc, I_mul_I, neg_div, one_div]
  have hs : s⁻¹ * s⁻¹ * 2 = 1 := by
    rw [← hss]
    field_simp
  simp only [majoranaFst, majoranaSnd]
  rw [smul_smul I, hI]
  linear_combination (norm := module) hs • ψ y

end FreeFermion

namespace ChiralSuperalgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralSuperalgebra V)

/-- The vacuum is even: it has `L₀`-weight `0`. -/
theorem vacuum_mem_even :
    A.vacuum ∈ (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 0 := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [Module.End.mem_eigenspace_iff]
  simp [A.ncoeff_vacuum_of_nonneg _ 1 zero_le_one]

/-- With no fields of half-integer dimension, the Borcherds identity is the bosonic one
(sign `(-1)^r`) for all states, as for an ordinary chiral algebra. -/
theorem borcherds_of_odd_eq_bot
    (h : (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 1 = ⊥)
    (a b v : V) (m n r : ℤ) :
    ∑ᶠ k : ℕ, Ring.choose (m : ℂ) k •
        ncoeff (A.field (ncoeff (A.field a) (r + k) b)) (m + n - k) v =
      ∑ᶠ k : ℕ, ((-1) ^ k * Ring.choose (r : ℂ) k) •
        (ncoeff (A.field a) (m + r - k) (ncoeff (A.field b) (n + k) v) -
          (-1 : ℂ) ^ r • ncoeff (A.field b) (n + r - k) (ncoeff (A.field a) (m + k) v)) := by
  have htop := A.parity_sup
  rw [h, sup_bot_eq] at htop
  have hmem : ∀ x : V, x ∈ (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 0 :=
    fun x => htop ▸ Submodule.mem_top
  have := A.borcherds 0 0 a b (hmem a) (hmem b) v m n r
  simpa using this

/-- Odd fields anticommute: for `a, b` of half-integer dimension the `r = 0` Borcherds identity
is `∑ₖ C(m,k) (a_(k) b)_(m+n-k) = a_(m) b_(n) + b_(n) a_(m)`. -/
theorem anticommutator_of_odd {a b : V}
    (ha : a ∈ (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 1)
    (hb : b ∈ (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 1) (v : V) (m n : ℤ) :
    ∑ᶠ k : ℕ, Ring.choose (m : ℂ) k • ncoeff (A.field (ncoeff (A.field a) k b)) (m + n - k) v =
      ncoeff (A.field a) m (ncoeff (A.field b) n v) +
        ncoeff (A.field b) n (ncoeff (A.field a) m v) := by
  have := A.borcherds 1 1 a b ha hb v m n 0
  conv at this =>
    rhs
    rw [finsum_eq_single _ 0 (fun k hk => by
      simp [Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hk)])]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simpa [h1, Ring.choose_zero_right] using this

/-- The binomial coefficient of `ℂ` at a negative integer,
`C(-k-1, j) = (-1)^j C(k+j, j)`. -/
theorem choose_neg_natCast_sub_one (k j : ℕ) :
    Ring.choose (-(k : ℂ) - 1) j = (-1) ^ j * ((k + j).choose j : ℂ) := by
  rw [show -(k : ℂ) - 1 = -((k + 1 : ℕ) : ℂ) by push_cast; ring, Ring.choose_neg,
    show ((k + 1 : ℕ) : ℂ) + j - 1 = ((k + j : ℕ) : ℂ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_negOnePow_natCast, smul_eq_mul]

/-- A sum over `j : ℕ` of terms supported at `(j : ℤ) = k`. -/
theorem finsum_ite_natCast_eq (k : ℤ) (f : ℕ → ℂ) :
    ∑ᶠ j : ℕ, (if (j : ℤ) = k then f j else 0) = if 0 ≤ k then f k.toNat else 0 := by
  split_ifs with hk
  · rw [finsum_eq_single _ k.toNat fun j hj => if_neg (by omega), if_pos (by omega)]
  · exact finsum_eq_zero_of_forall_eq_zero fun j => if_neg (by omega)

/-- The Borcherds identity of the trivial vertex algebra, `C(m, -1-r)` against
`(-1)^q C(r, q)` at `m + n + r = -2`. -/
theorem choose_borcherds_trivial (m n r : ℤ) (h : m + n + r = -2) :
    (if 0 ≤ -1 - r then Ring.choose (m : ℂ) (-1 - r).toNat else 0) =
      (if 0 ≤ -1 - n then (-1) ^ (-1 - n).toNat * Ring.choose (r : ℂ) (-1 - n).toNat else 0) -
        (-1 : ℂ) ^ r *
          (if 0 ≤ -1 - m then (-1) ^ (-1 - m).toNat * Ring.choose (r : ℂ) (-1 - m).toNat
            else 0) := by
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [if_neg (show ¬0 ≤ -1 - (r : ℤ) by omega), Int.cast_natCast, zpow_natCast]
    rcases le_or_gt 0 m with hm | hm
    · rw [if_neg (show ¬0 ≤ -1 - m by omega), mul_zero, sub_zero,
        if_pos (show 0 ≤ -1 - n by omega), Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rcases le_or_gt 0 n with hn | hn
      · rw [if_neg (show ¬0 ≤ -1 - n by omega), zero_sub, if_pos (show 0 ≤ -1 - m by omega),
          Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, neg_zero]
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, -1 - m = p := ⟨(-1 - m).toNat, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q : ℕ, -1 - n = q := ⟨(-1 - n).toNat, by omega⟩
        obtain rfl : r = p + q := by omega
        rw [if_pos (show 0 ≤ -1 - m by omega), if_pos (show 0 ≤ -1 - n by omega), hp, hq,
          Int.toNat_natCast, Int.toNat_natCast,
          Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm_add]
        have h2 : (-1 : ℂ) ^ (p + q) * (-1) ^ p = (-1) ^ q := by
          rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
            one_mul]
        linear_combination ((p + q).choose q : ℂ) * h2
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, -1 - r = s := ⟨(-1 - r).toNat, by omega⟩
    have hr' : r = -(s : ℤ) - 1 := by omega
    have hz : (-1 : ℂ) ^ r = -(-1) ^ s := by
      rw [hr', zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg, zpow_natCast, zpow_one,
        ← inv_pow, inv_neg_one, div_neg, div_one]
    have hc (j : ℕ) : Ring.choose (r : ℂ) j = (-1) ^ j * ((s + j).choose j : ℂ) := by
      rw [hr', Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
        choose_neg_natCast_sub_one]
    rw [if_pos (show 0 ≤ -1 - r by omega), hs, Int.toNat_natCast, hz, hc, hc]
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Int.cast_natCast, Ring.choose_natCast, if_neg (show ¬0 ≤ -1 - (m : ℤ) by omega),
        mul_zero, sub_zero]
      rcases le_or_gt 0 n with hn | hn
      · rw [if_neg (show ¬0 ≤ -1 - n by omega), Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero]
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, -1 - n = q := ⟨(-1 - n).toNat, by omega⟩
        obtain rfl : m = q + s := by omega
        rw [if_pos (show 0 ≤ -1 - n by omega), hq, Int.toNat_natCast, ← mul_assoc, ← pow_add,
          ← two_mul, pow_mul,
          neg_one_sq, one_pow, one_mul, Nat.add_comm s q, Nat.choose_symm_add]
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, -1 - m = p := ⟨(-1 - m).toNat, by omega⟩
      have hm' : m = -(p : ℤ) - 1 := by omega
      rw [if_pos (show 0 ≤ -1 - m by omega), if_neg (show ¬0 ≤ -1 - n by omega), hp,
        Int.toNat_natCast, hm', Int.cast_sub,
        Int.cast_neg, Int.cast_natCast, Int.cast_one, choose_neg_natCast_sub_one,
        Nat.add_comm s p, Nat.choose_symm_add]
      have h2 : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-(-1) ^ s * ((p + s).choose s : ℂ)) * h2

/-- A function on `ℕ` supported at `(j : ℤ) = k` has finite support. -/
theorem finite_support_ite_natCast_eq (k : ℤ) (f : ℕ → ℂ) :
    (Function.support fun j : ℕ => if (j : ℤ) = k then f j else 0).Finite :=
  (Set.finite_singleton k.toNat).subset fun j hj => by
    by_contra h
    exact hj (if_neg (by rw [Set.mem_singleton_iff] at h; omega))

/-- The coefficients of the identity field on `ℂ` are bounded below. -/
theorem bddBelow_idCoeff (x : ℂ) :
    BddBelow (Function.support fun y : ℤ => (if y = 0 then (1 : Module.End ℂ ℂ) else 0) x) :=
  ⟨0, fun k hk => by
    by_contra h
    exact hk (show (if k = 0 then (1 : Module.End ℂ ℂ) else 0) x = 0 by
      rw [if_neg (by omega)]; rfl)⟩

/-- The identity field on `ℂ`. -/
def idField : VertexOperator ℂ ℂ :=
  VertexOperator.of_coeff (fun k => if k = 0 then 1 else 0) bddBelow_idCoeff

/-- The modes of the identity field. -/
theorem ncoeff_idField (n : ℤ) : ncoeff idField n = if n = -1 then 1 else 0 := by
  rw [idField, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- The state-field map `a ↦ a • 1` of the trivial vertex algebra `ℂ`. -/
def trivialField : ℂ →ₗ[ℂ] VertexOperator ℂ ℂ := LinearMap.toSpanSingleton ℂ _ idField

/-- The modes of `Y(a, z) = a` on a vector. -/
theorem ncoeff_trivialField_apply (a : ℂ) (n : ℤ) (v : ℂ) :
    ncoeff (trivialField a) n v = if n = -1 then a * v else 0 := by
  rw [trivialField, LinearMap.toSpanSingleton_apply, map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ncoeff_idField]
  split_ifs
  · rw [Module.End.one_apply, smul_eq_mul]
  · rw [LinearMap.zero_apply, smul_zero]

/-- The modes of `Y(a, z) = a`. -/
theorem ncoeff_trivialField (a : ℂ) (n : ℤ) :
    ncoeff (trivialField a) n = if n = -1 then a • (1 : Module.End ℂ ℂ) else 0 := by
  ext
  rw [ncoeff_trivialField_apply]
  split_ifs
  · rw [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul]
  · rfl

/-- The bosonic Borcherds identity (sign `(-1)^r`) of the trivial field on `ℂ`. -/
theorem borcherds_trivialField (a b v : ℂ) (m n r : ℤ) :
    ∑ᶠ k : ℕ, Ring.choose (m : ℂ) k •
        ncoeff (trivialField (ncoeff (trivialField a) (r + k) b)) (m + n - k) v =
      ∑ᶠ k : ℕ, ((-1) ^ k * Ring.choose (r : ℂ) k) •
        (ncoeff (trivialField a) (m + r - k) (ncoeff (trivialField b) (n + k) v) -
          (-1 : ℂ) ^ r •
            ncoeff (trivialField b) (n + r - k) (ncoeff (trivialField a) (m + k) v)) := by
  have hL (j : ℕ) : Ring.choose (m : ℂ) j •
      ncoeff (trivialField (ncoeff (trivialField a) (r + j) b)) (m + n - j) v =
        if (j : ℤ) = -1 - r then
          (if m + n + r = -2 then Ring.choose (m : ℂ) j * (a * b * v) else 0) else 0 := by
    simp only [ncoeff_trivialField_apply]
    split_ifs <;> first | omega | simp only [smul_eq_mul, mul_assoc, zero_mul, mul_zero]
  have hR (j : ℕ) : ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (ncoeff (trivialField a) (m + r - j) (ncoeff (trivialField b) (n + j) v) -
        (-1 : ℂ) ^ r • ncoeff (trivialField b) (n + r - j) (ncoeff (trivialField a) (m + j) v)) =
        (if (j : ℤ) = -1 - n then (if m + n + r = -2 then
          (-1) ^ j * Ring.choose (r : ℂ) j * (a * b * v) else 0) else 0) +
        (if (j : ℤ) = -1 - m then (if m + n + r = -2 then
          -((-1 : ℂ) ^ r * ((-1) ^ j * Ring.choose (r : ℂ) j)) * (a * b * v) else 0) else 0) := by
    simp only [ncoeff_trivialField_apply]
    split_ifs <;> first | omega | (simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub,
      add_zero, zero_add] <;> ring)
  rw [finsum_congr hL, finsum_congr hR, finsum_add_distrib (finite_support_ite_natCast_eq _ _)
    (finite_support_ite_natCast_eq _ _), finsum_ite_natCast_eq, finsum_ite_natCast_eq,
    finsum_ite_natCast_eq]
  have hc := choose_borcherds_trivial m n r
  by_cases hs : m + n + r = -2
  · have hc := hc hs
    simp only [if_pos hs] at hc ⊢
    split_ifs at hc ⊢ <;> linear_combination (a * b * v) * hc
  · simp only [if_neg hs, ite_self, add_zero]

/-- `L₀ = 0` has no half-integer eigenvalue, so the odd part of `ℂ` is `0`. -/
theorem halfIntegerParity_zero_one :
    (0 : Module.End ℂ ℂ).halfIntegerParity 1 = ⊥ := by
  refine iSup_eq_bot.2 fun k => eq_bot_iff.2 fun x hx => ?_
  rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply] at hx
  have hk : ((k : ℂ) + ((1 : ZMod 2).val : ℂ) / 2) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp only [h1, Complex.add_re, Complex.natCast_re, Complex.div_re, Complex.one_re,
      Nat.cast_one, Complex.zero_re] at h'
    norm_num at h'
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 hx.symm).resolve_left hk)

/-- Degenerate witness: the trivial vertex superalgebra `ℂ` (`|0⟩ = 1`, `Y(a, z) = a`, `ω = 0`,
`c = 0`), with no odd part.
Catalogue: qt-def-chiral-superalgebra. -/
def trivialChiralSuperalgebra : ChiralSuperalgebra ℂ where
  vacuum := 1
  field := trivialField
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := one_ne_zero
  ncoeff_field_vacuum n := by rw [ncoeff_trivialField, one_smul]
  ncoeff_neg_one_vacuum a := by rw [ncoeff_trivialField_apply, if_pos rfl, mul_one]
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_trivialField_apply, if_neg (by omega)]
  parity_sup := by
    refine eq_top_iff.mpr fun x _ => Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 0 ?_)
    simp only [map_zero, Pi.zero_apply, Module.End.mem_eigenspace_iff, LinearMap.zero_apply,
      ZMod.val_zero, CharP.cast_eq_zero, zero_div, add_zero, zero_smul]
  borcherds i j a b ha hb v m n r := by
    simp only [map_zero, Pi.zero_apply] at ha hb ⊢
    by_cases hi : i = 1
    · rw [hi, halfIntegerParity_zero_one, Submodule.mem_bot] at ha
      subst ha
      simp
    by_cases hj : j = 1
    · rw [hj, halfIntegerParity_zero_one, Submodule.mem_bot] at hb
      subst hb
      simp
    obtain rfl : i = 0 := by clear ha; revert i hi; decide
    obtain rfl : j = 0 := by clear hb; revert j hj; decide
    simpa [ZMod.val_zero] using borcherds_trivialField a b v m n r
  ncoeff_one_conformalVector := by
    simp only [map_zero, Pi.zero_apply, smul_zero]
  ncoeff_two_conformalVector := by simp only [map_zero, Pi.zero_apply]
  ncoeff_three_conformalVector := by
    simp only [map_zero, Pi.zero_apply, zero_div, zero_smul]
  ncoeff_conformalVector_of_four_le j _ := by simp only [map_zero, Pi.zero_apply]
  translation a n := by
    refine LinearMap.ext fun v => ?_
    simp only [ncoeff_trivialField_apply, LinearMap.smul_apply, zero_mul, ite_self, smul_ite,
      smul_zero]
    split_ifs with h
    · rw [show n = 0 by omega, Int.cast_zero, neg_zero, zero_smul]
    · rfl

/-- The even part is the sum of the integer-weight eigenspaces. -/
theorem halfIntegerParity_zero (L : Module.End ℂ V) :
    L.halfIntegerParity 0 = ⨆ k : ℕ, L.eigenspace (k : ℂ) := by
  simp only [Module.End.halfIntegerParity, ZMod.val_zero, Nat.cast_zero, zero_div, add_zero]

/-- If `L` is diagonalizable with spectrum in `ℕ`, it has no half-integer eigenvector, so
the odd part is `0`. -/
theorem halfIntegerParity_one_eq_bot {L : Module.End ℂ V}
    (hL : ⨆ k : ℕ, L.eigenspace (k : ℂ) = ⊤) : L.halfIntegerParity 1 = ⊥ := by
  refine iSup_eq_bot.2 fun k => ?_
  set μ : ℂ := (k : ℂ) + ((1 : ZMod 2).val : ℂ) / 2 with hμ
  refine (L.eigenspaces_iSupIndep μ).eq_bot_of_le (le_top.trans (hL.symm.le.trans ?_))
  refine iSup_le fun j => le_iSup₂_of_le (j : ℂ) (fun h => ?_) le_rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [hμ, h1, Nat.cast_one] at h
  have h2 : ((2 * j : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by
    push_cast
    rw [h]
    ring
  have := Nat.cast_injective h2
  omega

/-- Test (bosonic reduction, direction (i)): a chiral superalgebra with no fields of
half-integer dimension is a bosonic chiral algebra (`ChiralAlgebra` of
`Canon.Algebra.Vertex.Rational`) with the same vacuum, fields, conformal vector and central
charge. -/
theorem exists_chiralAlgebra_of_odd_eq_bot
    (h : (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 1 = ⊥) :
    ∃ B : ChiralAlgebra V, B.vacuum = A.vacuum ∧ B.field = A.field ∧
      B.conformalVector = A.conformalVector ∧ B.centralCharge = A.centralCharge := by
  have htop := A.parity_sup
  rw [h, sup_bot_eq, halfIntegerParity_zero] at htop
  exact ⟨{ vacuum := A.vacuum
           field := A.field
           conformalVector := A.conformalVector
           centralCharge := A.centralCharge
           vacuum_ne_zero := A.vacuum_ne_zero
           ncoeff_field_vacuum := A.ncoeff_field_vacuum
           ncoeff_neg_one_vacuum := A.ncoeff_neg_one_vacuum
           ncoeff_vacuum_of_nonneg := A.ncoeff_vacuum_of_nonneg
           borcherds := A.borcherds_of_odd_eq_bot h
           ncoeff_one_conformalVector := A.ncoeff_one_conformalVector
           ncoeff_two_conformalVector := A.ncoeff_two_conformalVector
           ncoeff_three_conformalVector := A.ncoeff_three_conformalVector
           ncoeff_conformalVector_of_four_le := A.ncoeff_conformalVector_of_four_le
           translation := A.translation
           iSup_eigenspace := htop }, rfl, rfl, rfl, rfl⟩

omit A in
/-- Test (bosonic reduction, direction (ii)): every bosonic chiral algebra (`ChiralAlgebra` of
`Canon.Algebra.Vertex.Rational`) is a chiral superalgebra with the same vacuum, fields, conformal
vector and central charge, and with odd part `0`. -/
theorem exists_of_chiralAlgebra (B : ChiralAlgebra V) :
    ∃ A : ChiralSuperalgebra V, A.vacuum = B.vacuum ∧ A.field = B.field ∧
      A.conformalVector = B.conformalVector ∧ A.centralCharge = B.centralCharge ∧
      (ncoeff (A.field A.conformalVector) 1).halfIntegerParity 1 = ⊥ := by
  have hodd := halfIntegerParity_one_eq_bot B.iSup_eigenspace
  have heven : (ncoeff (B.field B.conformalVector) 1).halfIntegerParity 0 = ⊤ := by
    rw [halfIntegerParity_zero, B.iSup_eigenspace]
  refine ⟨{ vacuum := B.vacuum
            field := B.field
            conformalVector := B.conformalVector
            centralCharge := B.centralCharge
            vacuum_ne_zero := B.vacuum_ne_zero
            ncoeff_field_vacuum := B.ncoeff_field_vacuum
            ncoeff_neg_one_vacuum := B.ncoeff_neg_one_vacuum
            ncoeff_vacuum_of_nonneg := B.ncoeff_vacuum_of_nonneg
            parity_sup := by rw [heven, top_sup_eq]
            borcherds := fun i j a b ha hb v m n r => ?_
            ncoeff_one_conformalVector := B.ncoeff_one_conformalVector
            ncoeff_two_conformalVector := B.ncoeff_two_conformalVector
            ncoeff_three_conformalVector := B.ncoeff_three_conformalVector
            ncoeff_conformalVector_of_four_le := B.ncoeff_conformalVector_of_four_le
            translation := B.translation }, rfl, rfl, rfl, rfl, hodd⟩
  by_cases hi : i = 1
  · rw [hi, hodd, Submodule.mem_bot] at ha
    subst ha
    simp
  by_cases hj : j = 1
  · rw [hj, hodd, Submodule.mem_bot] at hb
    subst hb
    simp
  obtain rfl : i = 0 := by clear ha; revert i hi; decide
  obtain rfl : j = 0 := by clear hb; revert j hj; decide
  simpa [ZMod.val_zero] using B.borcherds a b v m n r

end ChiralSuperalgebra

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `a[t^m] = -J_(-1-m)`, minus the coefficient of `t^{-1-m}` in `J(t)`; on the plane
(`z = 1/t`) this is the mode `a_{-m}` of `∂φ(z)`. -/
theorem smear_single (J : VertexOperator ℂ V) (m : ℤ) :
    smear J (HahnSeries.single m 1) = -HVertexOperator.coeff J (-1 - m) := by
  ext v
  have h := HahnModule.coeff_single_smul_vadd (r := (1 : ℂ)) (x := J v) (a := -1 - m) (b := m)
  rw [vadd_eq_add, show m + (-1 - m) = -1 by ring, one_smul] at h
  simp only [smear, LinearMap.neg_apply, HVertexOperator.coeff_apply_apply, LinearMap.smul_apply,
    neg_inj]
  exact h

/-- `a[f]` is additive in the smearing function. -/
theorem smear_add (J : VertexOperator ℂ V) (f g : LaurentSeries ℂ) :
    smear J (f + g) = smear J f + smear J g := by
  rw [smear, smear, smear, add_smul, map_add, Pi.add_apply, neg_add]

/-- With no smearing functions every state is annihilated. -/
theorem annihilatedStates_bot (J : VertexOperator ℂ V) : annihilatedStates J ⊥ = ⊤ := by
  refine eq_top_iff.2 fun s _ => ?_
  simp only [annihilatedStates, Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
  rintro f rfl
  have h0 : smear J 0 = 0 := by
    have := smear_add J 0 0
    rw [add_zero] at this
    simpa using this
  rw [h0, LinearMap.dualMap_apply']
  exact LinearMap.comp_zero s

/-- Every state is annihilated by the zero current. -/
theorem annihilatedStates_zero (W : Submodule ℂ (LaurentSeries ℂ)) :
    annihilatedStates (0 : VertexOperator ℂ V) W = ⊤ := by
  refine eq_top_iff.2 fun s _ => ?_
  simp only [annihilatedStates, Submodule.mem_iInf, LinearMap.mem_ker]
  intro f _
  have h0 : smear (0 : VertexOperator ℂ V) f = 0 := by simp [smear]
  rw [h0, LinearMap.dualMap_apply']
  exact LinearMap.comp_zero s

end VertexOperator

/-- A single power `w^{-N}` has the Laurent expansion `t^{-N}`. -/
theorem hasLaurentSeriesAt_single (N : ℕ) (g : ℂ → ℂ)
    (hg : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = w ^ (-(N : ℤ))) :
    HasLaurentSeriesAt g (HahnSeries.single (-(N : ℤ)) 1) 0 := by
  refine ⟨N, fun n hn => ?_, hg.mono fun w hw => ?_⟩
  · rw [HahnSeries.coeff_single, if_neg (by omega)]
  · rw [hw]
    convert hasSum_single (f := fun k : ℕ => (HahnSeries.single (-(N : ℤ)) (1 : ℂ)).coeff
      ((k : ℤ) - N) * (w - 0) ^ ((k : ℤ) - N)) 0 (fun k hk => ?_) using 1
    · simp
    · rw [HahnSeries.coeff_single, if_neg (by omega), zero_mul]

/-- `t⁻¹` is the Laurent expansion of `w ↦ w⁻¹` at `0` (the shift convention). -/
theorem hasLaurentSeriesAt_inv :
    HasLaurentSeriesAt (fun w : ℂ => w⁻¹) (HahnSeries.single (-1) 1) 0 := by
  have := hasLaurentSeriesAt_single 1 (fun w : ℂ => w⁻¹)
    (Eventually.of_forall fun w => by simp)
  simpa using this

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Constants lie in `H⁰(Σ - Q)`. -/
theorem one_mem_functionsRegularAway (Q : X) :
    ((fun _ => (1 : ℂ) : X → ℂ) : Germ (codiscrete X) ℂ) ∈ functionsRegularAway Q := by
  refine Submodule.mem_iSup_of_mem 0 ((mem_riemannRochSpace _ _).2
    ⟨fun _ => 1, rfl, fun P _ => MeromorphicAt.const 1 _, fun P => ?_⟩)
  simp [RiemannSurface.order, Function.comp_def, meromorphicOrderAt_const]

/-- On the plane, `z ↦ 1/z` lies in `H⁰(ℂ - {0})`: it has a simple pole at `0`. -/
theorem inv_mem_functionsRegularAway :
    ((fun z : ℂ => z⁻¹ : ℂ → ℂ) : Germ (codiscrete ℂ) ℂ) ∈ functionsRegularAway (0 : ℂ) := by
  refine Submodule.mem_iSup_of_mem 1 ((mem_riemannRochSpace _ _).2
    ⟨_, rfl, fun P _ => ?_, fun P => ?_⟩)
  · show _root_.MeromorphicAt ((fun z : ℂ => z⁻¹) ∘ (chartAt ℂ P).symm) (chartAt ℂ P P)
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      Function.comp_id, id]
    exact (MeromorphicAt.id P).inv
  · simp only [RiemannSurface.order, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, Function.comp_id, id]
    by_cases hP : P = 0
    · subst hP
      have h := meromorphicOrderAt_zpow_id_sub_const (x := (0 : ℂ)) (n := -1)
      have hf : ((· - (0 : ℂ)) ^ (-1 : ℤ)) = fun z : ℂ => z⁻¹ := by
        funext z
        simp
      rw [hf] at h
      rw [h]
      simp
    · have h := (analyticAt_inv (𝕜 := ℂ) hP).meromorphicOrderAt_nonneg
      simp only [Finsupp.single_apply, if_neg (Ne.symm hP), WithTop.coe_zero, add_zero]
      exact h

/-- In an adapted basis `f^(n)` has a pole of exact order `n ≥ 1` at `Q` in the coordinate `t`. -/
theorem PoleBasis.meromorphicOrderAt_eq {c : BoundaryCoordinates X 1} (B : PoleBasis c)
    (n : B.index) (hn : 1 ≤ (n : ℕ)) :
    ∃ f : X → ℂ, (f : Germ (codiscrete X) ℂ) = B.basis n ∧
      meromorphicOrderAt (fun w => f ((c.coord 0).symm w)) 0 = ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
  obtain ⟨f, p, hf, hp, hpn, -, hmer, hord⟩ := B.regular n
  refine ⟨f, hf, ?_⟩
  have h1 := ComplementaryLemmas.PoleBasis.meromorphicOrderAt_eval_inv hp.ne_zero
  rw [hpn] at h1
  have hsplit : (fun w => f ((c.coord 0).symm w)) = (fun w : ℂ => p.eval w⁻¹) +
      (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) := by
    funext w
    simp
  rw [hsplit, _root_.meromorphicOrderAt_add_eq_left_of_lt hmer, h1]
  rw [h1]
  refine lt_of_lt_of_le ?_ hord
  exact_mod_cast (show -((n : ℕ) : ℤ) < 0 by omega)

/-- Where every lower order is admissible, `f^(n)` is `z^n`, `z = 1/t`, up to a function regular at
`Q`: the condition of (7.101). -/
theorem PoleBasis.sub_zpow_of_forall_mem {c : BoundaryCoordinates X 1} (B : PoleBasis c)
    (n : B.index) (hn : ∀ m < (n : ℕ), m ∈ B.index) :
    ∃ f : X → ℂ, (f : Germ (codiscrete X) ℂ) = B.basis n ∧
      _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 ∧
      0 ≤ meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 := by
  obtain ⟨f, p, hf, hp, hpn, hpc, hmer, hord⟩ := B.regular n
  have hpX : p = Polynomial.X ^ (n : ℕ) := Polynomial.ext fun m => by
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy m n with h | h | h
    · rw [if_neg h.ne, hpc m (hn m h) h]
    · rw [if_pos h, h, ← hpn, hp.coeff_natDegree]
    · rw [if_neg h.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hpn.trans_lt h)]
  have hz : ∀ w : ℂ, p.eval w⁻¹ = w ^ (-(n : ℤ)) := fun w => by
    rw [hpX, Polynomial.eval_pow, Polynomial.eval_X, zpow_neg, zpow_natCast, inv_pow]
  simp only [hz] at hmer hord
  exact ⟨f, hf, hmer, hord⟩

section Compact

variable [CompactSpace X] [ConnectedSpace X]

/-- A compact connected Riemann surface has an adapted basis for every coordinate at every point. -/
theorem nonempty_poleBasis (c : BoundaryCoordinates X 1) : Nonempty (PoleBasis c) :=
  ComplementaryLemmas.PoleBasis.nonempty_poleBasis c

/-- The admissible pole orders are those of the functions with poles at `Q` only. -/
theorem PoleBasis.mem_index_iff {c : BoundaryCoordinates X 1} (B : PoleBasis c) {n : ℕ} :
    n ∈ B.index ↔ ∃ f : X → ℂ, MeromorphicOn f Set.univ ∧ (∀ P ≠ c.point 0, 0 ≤ order f P) ∧
      order f (c.point 0) = ((-n : ℤ) : WithTop ℤ) :=
  ComplementaryLemmas.PoleBasis.mem_index_iff B

/-- On a surface with `g` handles all orders but `g` are admissible. -/
theorem PoleBasis.encard_compl_index {c : BoundaryCoordinates X 1} (B : PoleBasis c) :
    B.indexᶜ.encard = Surface.genus X := by
  rw [← ComplementaryLemmas.PoleOrderBasis.encard_compl_poleOrders (c := c)]
  congr 2
  exact Set.ext fun n => B.mem_index_iff.trans ComplementaryLemmas.PoleOrderBasis.mem_poleOrders_iff.symm

end Compact

section Torus

open Manifold

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The torus `ℂ / (ℤ + iℤ)` has an adapted basis for every coordinate at every point. -/
theorem nonempty_poleBasis_squareTorus (c : BoundaryCoordinates SquareTorus 1) :
    Nonempty (PoleBasis c) :=
  nonempty_poleBasis c

/-- On the torus all orders but `1` are admissible. -/
theorem index_squareTorus {c : BoundaryCoordinates SquareTorus 1} (B : PoleBasis c) :
    B.index = {1}ᶜ := by
  rw [← ComplementaryLemmas.PoleOrderBasis.poleOrders_squareTorus c]
  exact Set.ext fun n => B.mem_index_iff.trans ComplementaryLemmas.PoleOrderBasis.mem_poleOrders_iff.symm

/-- The terms of lower order cannot be left out: in some coordinate on the torus no basis has
members `z^n`, `z = 1/t`, up to a function regular at `Q`. -/
theorem exists_squareTorus_not_sub_zpow : ∃ c : BoundaryCoordinates SquareTorus 1,
    ∀ (s : Set ℕ) (b : Module.Basis s ℂ (functionsRegularAway (c.point 0))),
      ¬ ∀ n : s, ∃ f : SquareTorus → ℂ, (f : Germ (codiscrete SquareTorus) ℂ) = b n ∧
        _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 ∧
        0 ≤ meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - w ^ (-(n : ℤ))) 0 :=
  ComplementaryLemmas.PoleOrderBasis.exists_torus_coordinates_not_exact

end Torus

/-- Constants (expansion `1 = t⁰`) are among the smearing functions of the annihilation
condition. -/
theorem single_zero_mem_laurentSubspace (c : BoundaryCoordinates X 1) :
    (HahnSeries.single 0 1 : LaurentSeries ℂ) ∈ laurentSubspace c := by
  refine Submodule.subset_span ⟨fun _ => 1, one_mem_functionsRegularAway _, ?_⟩
  have := hasLaurentSeriesAt_single 0 ((fun _ : X => (1 : ℂ)) ∘ (c.coord 0).symm)
    (Eventually.of_forall fun w => by simp)
  simpa using this

end RiemannSurface

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X]

/-- A vacuum state is annihilated by the zero mode `a[1] = -J_(-1)`. -/
theorem comp_coeff_eq_zero_of_mem_vacuumSpace (J : VertexOperator ℂ V)
    (c : BoundaryCoordinates X 1) {s : Module.Dual ℂ V} (hs : s ∈ vacuumSpace J c) :
    s ∘ₗ HVertexOperator.coeff J (-1) = 0 := by
  simp only [vacuumSpace, annihilatedStates, Submodule.mem_iInf, LinearMap.mem_ker] at hs
  have h := hs _ (RiemannSurface.single_zero_mem_laurentSubspace c)
  rw [LinearMap.dualMap_apply', smear_single, sub_zero, LinearMap.comp_neg, neg_eq_zero] at h
  exact h

/-- For the zero current the vacuum space is everything. -/
theorem vacuumSpace_zero (c : BoundaryCoordinates X 1) :
    vacuumSpace (0 : VertexOperator ℂ V) c = ⊤ :=
  annihilatedStates_zero _

end VertexOperator

namespace LaurentSeries

variable {k : Type*} [Field k]

variable (k) in
/-- The series with no terms of degree `> N`. -/
def lowerPart (N : ℤ) : Submodule k (LaurentSeries k) :=
  ⨅ (n : ℤ) (_ : N < n), LinearMap.ker (HahnSeries.coeff.linearMap (R := k) n)

variable (k) in
/-- The series with no terms of degree `< N`. -/
def upperPart (N : ℤ) : Submodule k (LaurentSeries k) :=
  ⨅ (n : ℤ) (_ : n < N), LinearMap.ker (HahnSeries.coeff.linearMap (R := k) n)

lemma mem_lowerPart {N : ℤ} {f : LaurentSeries k} :
    f ∈ lowerPart k N ↔ ∀ n, N < n → f.coeff n = 0 := by
  simp [lowerPart]

lemma mem_upperPart {N : ℤ} {f : LaurentSeries k} :
    f ∈ upperPart k N ↔ ∀ n, n < N → f.coeff n = 0 := by
  simp [upperPart]

lemma positivePart_eq : positivePart k = upperPart k 1 := by
  ext f
  simp only [positivePart, mem_upperPart, Submodule.mem_iInf, LinearMap.mem_ker,
    HahnSeries.coeff.linearMap_apply]
  exact ⟨fun h n hn => h n (by omega), fun h n hn => h n (by omega)⟩

lemma lowerPart_inf_upperPart {N M : ℤ} (h : N < M) : lowerPart k N ⊓ upperPart k M = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [Submodule.mem_inf, mem_lowerPart, mem_upperPart] at hf
  rw [Submodule.mem_bot]
  refine HahnSeries.coeff_injective (funext fun n => ?_)
  by_cases hn : N < n
  · simpa using hf.1 n hn
  · simpa using hf.2 n (by omega)

lemma mem_lowerPart_sup_upperPart {N M : ℤ} (f : LaurentSeries k)
    (hf : ∀ n, N < n → n < M → f.coeff n = 0) : f ∈ lowerPart k N ⊔ upperPart k M := by
  refine Submodule.mem_sup.2 ⟨HahnSeries.truncLT (N + 1) f, mem_lowerPart.2 fun n hn => ?_,
    f - HahnSeries.truncLT (N + 1) f, mem_upperPart.2 fun n hn => ?_, add_sub_cancel _ _⟩
  · rw [HahnSeries.coeff_truncLT, if_neg (by omega)]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT]
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero]
      exact hf n (by omega) hn

lemma linearIndependent_single (e : ℕ → ℤ) (he : Function.Injective e) :
    LinearIndependent k (fun i : ℕ => (HahnSeries.single (e i) (1 : k) : LaurentSeries k)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (fun x : LaurentSeries k => x.coeff (e i)) hg
  simpa [HahnSeries.coeff_single, he.eq_iff, hi] using this

lemma not_finiteDimensional_upperPart (N : ℤ) : ¬ FiniteDimensional k (upperPart k N) := by
  intro h
  have hli := linearIndependent_single (k := k) (fun i : ℕ => N + i)
    (fun i j hij => by simpa using hij)
  let v : ℕ → upperPart k N := fun i => ⟨HahnSeries.single (N + i) 1,
    mem_upperPart.2 fun n hn => by rw [HahnSeries.coeff_single, if_neg (by omega)]⟩
  exact Module.Finite.not_linearIndependent_of_infinite v
    (LinearIndependent.of_comp (upperPart k N).subtype hli)

lemma not_finiteDimensional_lowerPart (N : ℤ) : ¬ FiniteDimensional k (lowerPart k N) := by
  intro h
  have hli := linearIndependent_single (k := k) (fun i : ℕ => N - i)
    (fun i j hij => by simpa using hij)
  let v : ℕ → lowerPart k N := fun i => ⟨HahnSeries.single (N - i) 1,
    mem_lowerPart.2 fun n hn => by rw [HahnSeries.coeff_single, if_neg (by omega)]⟩
  exact Module.Finite.not_linearIndependent_of_infinite v
    (LinearIndependent.of_comp (lowerPart k N).subtype hli)

lemma finiteDimensional_quotient (W : Submodule k (LaurentSeries k)) (x : LaurentSeries k)
    (h : W ⊔ Submodule.span k {x} = ⊤) : FiniteDimensional k (LaurentSeries k ⧸ W) := by
  refine Module.Finite.of_surjective (W.mkQ.comp (LinearMap.toSpanSingleton k _ x)) fun q => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W q
  have hy : y ∈ W ⊔ Submodule.span k {x} := h ▸ Submodule.mem_top
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨c, ?_⟩
  simp [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero W).2 hw]

lemma lowerPart_mem_satoGrassmannian {N : ℤ} (h1 : -1 ≤ N) (h2 : N ≤ 0) :
    lowerPart k N ∈ satoGrassmannian k := by
  refine ⟨?_, finiteDimensional_quotient _ (HahnSeries.single 0 1) (eq_top_iff.2 fun f _ => ?_)⟩
  · rw [positivePart_eq, lowerPart_inf_upperPart (by omega)]
    infer_instance
  · rw [positivePart_eq]
    have key : f - f.coeff 0 • HahnSeries.single 0 1 ∈ lowerPart k N ⊔ upperPart k 1 :=
      mem_lowerPart_sup_upperPart _ fun n hn1 hn2 => by
        obtain rfl : n = 0 := by omega
        simp
    have := Submodule.add_mem_sup key
      (Submodule.smul_mem _ (f.coeff 0)
        (Submodule.mem_span_singleton_self (HahnSeries.single 0 (1 : k))))
    simpa using this

/-- The standard vacuum `k[t⁻¹]` is a point of the Sato Grassmannian. -/
theorem lowerPart_zero_mem_satoGrassmannian : lowerPart k 0 ∈ satoGrassmannian k :=
  lowerPart_mem_satoGrassmannian (by norm_num) le_rfl

/-- The whole space is not a point: `k((t)) ∩ t k[[t]]` is infinite dimensional. -/
theorem top_not_mem_satoGrassmannian :
    (⊤ : Submodule k (LaurentSeries k)) ∉ satoGrassmannian k := by
  rintro ⟨h, -⟩
  rw [top_inf_eq, positivePart_eq] at h
  exact not_finiteDimensional_upperPart 1 h

/-- The zero subspace is not a point: `k((t)) / t k[[t]]` is infinite dimensional. -/
theorem bot_not_mem_satoGrassmannian :
    (⊥ : Submodule k (LaurentSeries k)) ∉ satoGrassmannian k := by
  rintro ⟨-, h⟩
  rw [bot_sup_eq, positivePart_eq] at h
  have hinj : Function.Injective ((upperPart k 1).mkQ.comp (lowerPart k 0).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.ker_mkQ, eq_bot_iff]
    intro x hx
    have hx' : (x : LaurentSeries k) ∈ lowerPart k 0 ⊓ upperPart k 1 := ⟨x.2, hx⟩
    rw [lowerPart_inf_upperPart (by norm_num)] at hx'
    simpa using hx'
  exact not_finiteDimensional_lowerPart 0 (FiniteDimensional.of_injective _ hinj)

/-- The coefficients of `f(-t)`. -/
lemma coeff_negVar (f : LaurentSeries k) (n : ℤ) :
    (negVar k f).coeff n = (-1 : k) ^ n * f.coeff n :=
  rfl

/-- `⟨t^m, u⟩ = (-1)^{-m} u_{-m}`. -/
lemma neutralFermionPairing_single_left (m : ℤ) (u : LaurentSeries k) :
    neutralFermionPairing k (HahnSeries.single m 1) u = (-1 : k) ^ (-m) * u.coeff (-m) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := negVar k u) (a := -m) (b := m)
  rw [neg_add_cancel, one_mul] at h
  simp only [neutralFermionPairing, LinearMap.mk₂_apply]
  rw [h, coeff_negVar]

variable (k) in
/-- `⟨t^m, t^n⟩ = (-1)ⁿ δ_{m+n,0}`, the Clifford relation `{φ_m, φ_n}` of the
neutral-fermion modes (Date–Jimbo–Kashiwara–Miwa), with the self-paired zero mode. -/
theorem neutralFermionPairing_single (m n : ℤ) :
    neutralFermionPairing k (HahnSeries.single m 1) (HahnSeries.single n 1) =
      if m + n = 0 then (-1 : k) ^ n else 0 := by
  rw [neutralFermionPairing_single_left, HahnSeries.coeff_single]
  by_cases h : m + n = 0
  · rw [if_pos (by omega), if_pos h, mul_one, show -m = n by omega]
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma neutralFermionPairing_eq_zero_of_lowerPart {N M : ℤ} {f g : LaurentSeries k}
    (hf : f ∈ lowerPart k N) (hg : g ∈ lowerPart k M) (h : N + M < 0) :
    neutralFermionPairing k f g = 0 := by
  rw [mem_lowerPart] at hf hg
  simp only [neutralFermionPairing, LinearMap.mk₂_apply, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hsum : ij.1 + ij.2 = 0 := (Finset.mem_antidiagonal.1 hij).2.2
  by_cases h1 : N < ij.1
  · rw [hf _ h1, zero_mul]
  · rw [coeff_negVar, hg _ (by omega), mul_zero, mul_zero]

lemma neutralFermionPairing_eq_zero_of_upperPart {N M : ℤ} {f g : LaurentSeries k}
    (hf : f ∈ upperPart k N) (hg : g ∈ upperPart k M) (h : 0 < N + M) :
    neutralFermionPairing k f g = 0 := by
  rw [mem_upperPart] at hf hg
  simp only [neutralFermionPairing, LinearMap.mk₂_apply, HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hsum : ij.1 + ij.2 = 0 := (Finset.mem_antidiagonal.1 hij).2.2
  by_cases h1 : ij.1 < N
  · rw [hf _ h1, zero_mul]
  · rw [coeff_negVar, hg _ (by omega), mul_zero, mul_zero]

lemma single_mem_lowerPart {N m : ℤ} (h : m ≤ N) :
    (HahnSeries.single m (1 : k) : LaurentSeries k) ∈ lowerPart k N :=
  mem_lowerPart.2 fun n hn => by rw [HahnSeries.coeff_single, if_neg (by omega)]

lemma single_mem_upperPart {N m : ℤ} (h : N ≤ m) :
    (HahnSeries.single m (1 : k) : LaurentSeries k) ∈ upperPart k N :=
  mem_upperPart.2 fun n hn => by rw [HahnSeries.coeff_single, if_neg (by omega)]

lemma isotropic_lowerPart {N : ℤ} (hN : N ≤ -1) :
    lowerPart k N ≤ (neutralFermionPairing k).orthogonal (lowerPart k N) :=
  fun _ hu => (LinearMap.BilinForm.mem_orthogonal_iff).2 fun _ hw =>
    neutralFermionPairing_eq_zero_of_lowerPart hw hu (by omega)

lemma isotropic_upperPart {N : ℤ} (hN : 1 ≤ N) :
    upperPart k N ≤ (neutralFermionPairing k).orthogonal (upperPart k N) :=
  fun _ hu => (LinearMap.BilinForm.mem_orthogonal_iff).2 fun _ hw =>
    neutralFermionPairing_eq_zero_of_upperPart hw hu (by omega)

/-- An isotropic subspace cut out by the vanishing of the coefficients in `S`, and
containing `t^{-n}` for every other `n ∈ S`, is maximal isotropic (the zero mode is excluded
because `⟨1, 1⟩ = 1`). -/
lemma maximal_isotropic_of_coeff {W : Submodule k (LaurentSeries k)} (S : Set ℤ)
    (hW : ∀ u, u ∈ W ↔ ∀ n ∈ S, u.coeff n = 0)
    (hiso : W ≤ (neutralFermionPairing k).orthogonal W)
    (hS : ∀ n ∈ S, n ≠ 0 → (HahnSeries.single (-n) (1 : k) : LaurentSeries k) ∈ W) :
    Maximal (fun U : Submodule k (LaurentSeries k) =>
      U ≤ (neutralFermionPairing k).orthogonal U) W := by
  refine ⟨hiso, fun U hU hle u hu => ?_⟩
  have horth : ∀ x ∈ U, ∀ y ∈ U, neutralFermionPairing k x y = 0 := fun x hx y hy =>
    (LinearMap.BilinForm.mem_orthogonal_iff).1 (hU hy) x hx
  have hne : ∀ n ∈ S, n ≠ 0 → u.coeff n = 0 := fun n hn hn0 => by
    have h := horth _ (hle (hS n hn hn0)) u hu
    rw [neutralFermionPairing_single_left, neg_neg] at h
    exact (mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  have hw : u - u.coeff 0 • HahnSeries.single 0 (1 : k) ∈ W := (hW _).2 fun n hn => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
    by_cases hn0 : n = 0
    · rw [if_pos hn0, hn0, mul_one, sub_self]
    · rw [if_neg hn0, mul_zero, sub_zero, hne n hn hn0]
  have hs : u.coeff 0 • HahnSeries.single 0 (1 : k) ∈ U := by
    have := U.sub_mem hu (hle hw)
    rwa [sub_sub_cancel] at this
  have h := horth _ hs _ hs
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [neutralFermionPairing_single, if_pos (add_zero 0), zpow_zero, mul_one,
    mul_self_eq_zero] at h
  refine (hW u).2 fun n hn => ?_
  by_cases hn0 : n = 0
  · rw [hn0, h]
  · exact hne n hn hn0

lemma maximal_isotropic_lowerPart_neg_one :
    Maximal (fun U : Submodule k (LaurentSeries k) =>
      U ≤ (neutralFermionPairing k).orthogonal U) (lowerPart k (-1)) :=
  maximal_isotropic_of_coeff {n | -1 < n} (fun _ => mem_lowerPart) (isotropic_lowerPart le_rfl)
    fun n (hn : -1 < n) hn0 => single_mem_lowerPart (by omega)

/-- `t k[[t]]` is maximal isotropic. -/
lemma maximal_isotropic_upperPart_one :
    Maximal (fun U : Submodule k (LaurentSeries k) =>
      U ≤ (neutralFermionPairing k).orthogonal U) (upperPart k 1) :=
  maximal_isotropic_of_coeff {n | n < 1} (fun _ => mem_upperPart) (isotropic_upperPart le_rfl)
    fun n (hn : n < 1) hn0 => single_mem_upperPart (by omega)

/-- The orthogonal of the standard Majorana vacuum `t⁻¹ k[t⁻¹]` is `k[t⁻¹]`. -/
lemma orthogonal_lowerPart_neg_one :
    (neutralFermionPairing k).orthogonal (lowerPart k (-1)) = lowerPart k 0 := by
  ext g
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h => mem_lowerPart.2 fun n hn => ?_, fun hg f hf =>
    neutralFermionPairing_eq_zero_of_lowerPart hf hg (by norm_num)⟩
  have h' : neutralFermionPairing k (HahnSeries.single (-n) 1) g = 0 :=
    h _ (single_mem_lowerPart (k := k) (show -n ≤ -1 by omega))
  rw [neutralFermionPairing_single_left, neg_neg] at h'
  exact (mul_eq_zero.1 h').resolve_left (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- At the standard point `W = t⁻¹ k[t⁻¹]` the quotient `W^⊥ / W` is one-dimensional
(spanned by the zero mode `1`), so `W` is maximal isotropic but not Lagrangian. -/
theorem finrank_orthogonal_quotient_lowerPart_neg_one :
    Module.finrank k (↥((neutralFermionPairing k).orthogonal (lowerPart k (-1))) ⧸
      (lowerPart k (-1)).comap ((neutralFermionPairing k).orthogonal (lowerPart k (-1))).subtype)
      = 1 := by
  set O := (neutralFermionPairing k).orthogonal (lowerPart k (-1)) with hO
  let φ : O →ₗ[k] k := (HahnSeries.coeff.linearMap (R := k) 0).comp O.subtype
  have hsurj : Function.Surjective φ := fun c => by
    refine ⟨⟨c • HahnSeries.single 0 1, ?_⟩, ?_⟩
    · rw [hO, orthogonal_lowerPart_neg_one]
      exact Submodule.smul_mem _ c (single_mem_lowerPart le_rfl)
    · simp [φ]
  have hker : LinearMap.ker φ = (lowerPart k (-1)).comap O.subtype := by
    ext ⟨x, hx⟩
    rw [hO, orthogonal_lowerPart_neg_one, mem_lowerPart] at hx
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_lowerPart, φ,
      LinearMap.comp_apply, HahnSeries.coeff.linearMap_apply]
    refine ⟨fun h n hn => ?_, fun h => h 0 (by norm_num)⟩
    by_cases hn0 : n = 0
    · rwa [hn0]
    · exact hx n (by omega)
  rw [← hker, (φ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]

variable [Invertible (2 : k)]

/-- The standard Majorana vacuum `t⁻¹ k[t⁻¹]` is a point of the orthogonal Grassmannian. -/
theorem lowerPart_neg_one_mem_orthogonalGrassmannian :
    lowerPart k (-1) ∈ orthogonalGrassmannian k :=
  ⟨lowerPart_mem_satoGrassmannian le_rfl (by norm_num), maximal_isotropic_lowerPart_neg_one⟩

/-- A non-maximal isotropic point `t⁻² k[t⁻¹]` of the Sato Grassmannian is not in the orthogonal
Grassmannian. -/
theorem lowerPart_neg_two_not_mem_orthogonalGrassmannian :
    lowerPart k (-2) ∉ orthogonalGrassmannian k := by
  rintro ⟨-, -, hmax⟩
  have hle : lowerPart k (-2) ≤ lowerPart k (-1) :=
    fun f hf => mem_lowerPart.2 fun n hn => mem_lowerPart.1 hf n (by omega)
  have h := hmax (isotropic_lowerPart (k := k) le_rfl) hle
    (single_mem_lowerPart (k := k) (m := -1) le_rfl)
  have := mem_lowerPart.1 h (-1) (by norm_num)
  simp at this

/-- The maximal isotropic subspace `t k[[t]]` (`maximal_isotropic_upperPart_one`) is not in the
orthogonal Grassmannian: it is not a point of the Sato Grassmannian. -/
theorem upperPart_one_not_mem_orthogonalGrassmannian :
    upperPart k 1 ∉ orthogonalGrassmannian k := by
  rintro ⟨⟨h, -⟩, -⟩
  rw [positivePart_eq, inf_idem] at h
  exact not_finiteDimensional_upperPart 1 h

end LaurentSeries
