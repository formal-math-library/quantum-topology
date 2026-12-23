import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.BorelNilpotent
import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.Exponential

/-!
# Principal triples in the Borel subalgebra of `sl_n`

Let `b` be the subalgebra of the upper triangular matrices in the traceless complex matrices of size
`n`. Two principal `sl₂`-triples with `h` and `e` in `b` are joined by two exponentials of inner
derivations of `b`, and a product of such exponentials that fixes one of the triples is the
identity. So the invariants of `ad e` in `b`, with their grading by `h`, are canonically the same
for all these triples. They have the powers `e, e ^ 2, …, e ^ (n - 1)` as a basis.

## Main results

* `ComplementaryLemmas.PrincipalTriple.exists_expAdjoint_eq`: two triples are joined.
* `ComplementaryLemmas.PrincipalTriple.eq_one_of_mem_closure`: the stabiliser is trivial.
* `ComplementaryLemmas.PrincipalTriple.exists_eq_smul_pow`: the invariants are multiples of powers of `e`.
* `ComplementaryLemmas.PrincipalTriple.finrank_invariants`: the dimensions of their graded parts.
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix NormedSpace

noncomputable section

namespace ComplementaryLemmas.PrincipalTriple

variable {n : ℕ} {b : LieSubalgebra ℂ (sl (Fin n) ℂ)}
  (hb : ∀ X, X ∈ b ↔ ∀ i j, j < i → X.1 i j = 0) {h e f h' e' f' : sl (Fin n) ℂ}

include hb in
/-- A principal triple with `h` and `e` upper triangular is conjugate to the standard one by an
invertible upper triangular matrix. -/
theorem exists_conjugate_std (t : IsSl2Triple h e f) (hh : h ∈ b) (he : e ∈ b)
    (hp : IsPrincipalNilpotent ℂ e) : ∃ g ∈ upper n, (∀ i, g i i ≠ 0) ∧
      h.1 * g = g * stdH n ∧ e.1 * g = g * stdE n ∧ f.1 * g = g * stdF n := by
  have hef : e.1 * f.1 - f.1 * e.1 = h.1 := congrArg Subtype.val t.lie_e_f
  have hhe : h.1 * e.1 - e.1 * h.1 = (2 : ℂ) • e.1 := congrArg Subtype.val (t.lie_h_e_smul ℂ)
  have hhf : h.1 * f.1 - f.1 * h.1 = -((2 : ℂ) • f.1) := congrArg Subtype.val (t.lie_lie_smul_f ℂ)
  have hh' := (hb h).1 hh
  have he' := (hb e).1 he
  have he'' (i j : Fin n) (hij : j ≤ i) : e.1 i j = 0 := by
    rcases hij.lt_or_eq with hij | rfl
    · exact he' i j hij
    · exact diag_eq_zero hhe hh' he' j
  obtain ⟨g, hg, hg', h1, h2, h3⟩ := exists_conjugate hef hhe hhf hh' he'
    fun i j hij => superdiag_ne_zero he'' hp hij
  exact ⟨g, hg, hg', h1, h2, h3⟩

/-- An upper triangular matrix without zeros on the diagonal has an upper triangular inverse. -/
theorem exists_upper_inverse {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ upper n)
    (hg' : ∀ i, g i i ≠ 0) : ∃ g' ∈ upper n, (∀ i, g' i i ≠ 0) ∧ g * g' = 1 ∧ g' * g = 1 := by
  have hu : IsUnit g.det := by
    rw [det_of_isUpperTriangular fun i j hij => hg i j hij]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hg' i).isUnit
  let := invertibleOfIsUnitDet g hu
  have h1 : g⁻¹ ∈ upper n := fun i j hij =>
    blockTriangular_inv_of_blockTriangular (b := id) (fun i j hij => hg i j hij) hij
  refine ⟨g⁻¹, h1, fun i h0 => ?_, mul_nonsing_inv g hu, nonsing_inv_mul g hu⟩
  have h2 := mul_diag hg h1 i
  rw [mul_nonsing_inv g hu, one_apply_eq, h0, mul_zero] at h2
  exact one_ne_zero h2

include hb in
/-- **Two principal triples with `h` and `e` in the Borel subalgebra** are joined by two
exponentials of inner derivations of this subalgebra. -/
theorem exists_expAdjoint_eq (t : IsSl2Triple h e f) (hh : h ∈ b) (he : e ∈ b)
    (hp : IsPrincipalNilpotent ℂ e) (t' : IsSl2Triple h' e' f') (hh' : h' ∈ b) (he' : e' ∈ b)
    (hp' : IsPrincipalNilpotent ℂ e') : ∃ x ∈ b, ∃ y ∈ b, expAdjoint x 1 (expAdjoint y 1 h) = h' ∧
      expAdjoint x 1 (expAdjoint y 1 e) = e' ∧ expAdjoint x 1 (expAdjoint y 1 f) = f' := by
  obtain ⟨g₁, hg₁, hd₁, h1, h2, h3⟩ := exists_conjugate_std hb t hh he hp
  obtain ⟨g₂, hg₂, hd₂, h1', h2', h3'⟩ := exists_conjugate_std hb t' hh' he' hp'
  obtain ⟨k₁, hk₁, hc₁, hgk₁, hkg₁⟩ := exists_upper_inverse hg₁ hd₁
  obtain ⟨k₂, hk₂, hc₂, hgk₂, hkg₂⟩ := exists_upper_inverse hg₂ hd₂
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_expAdjoint_mul_eq ((upper n).mul_mem hg₂ hk₁) fun i => by
    rw [mul_diag hg₂ hk₁]
    exact mul_ne_zero (hd₂ i) (hc₁ i)
  have key {z z' : sl (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ} (hz : z.1 * g₁ = g₁ * s)
      (hz' : z'.1 * g₂ = g₂ * s) : expAdjoint X 1 (expAdjoint Y 1 z) = z' := by
    refine Subtype.ext ?_
    have h4 : (expAdjoint X 1 (expAdjoint Y 1 z)).1 * (g₂ * k₁) * (g₁ * k₂) =
        g₂ * k₁ * z.1 * (g₁ * k₂) := congrArg (· * (g₁ * k₂)) (hXY z)
    have h5 : g₂ * k₁ * (g₁ * k₂) = 1 := by
      rw [mul_assoc, ← mul_assoc k₁, hkg₁, one_mul, hgk₂]
    rw [mul_assoc, h5, mul_one] at h4
    rw [h4]
    calc g₂ * k₁ * z.1 * (g₁ * k₂) = g₂ * k₁ * (z.1 * g₁) * k₂ := by simp only [mul_assoc]
      _ = g₂ * (k₁ * g₁) * s * k₂ := by rw [hz]; simp only [mul_assoc]
      _ = z'.1 * (g₂ * k₂) := by rw [hkg₁, mul_one, ← hz', mul_assoc]
      _ = z'.1 := by rw [hgk₂, mul_one]
  exact ⟨X, (hb X).2 hX, Y, (hb Y).2 hY, key h1 h1', key h2 h2', key h3 h3'⟩

/-- A matrix that commutes with `h` and `e` of the standard triple is scalar. -/
theorem exists_eq_smul_one {a : Matrix (Fin n) (Fin n) ℂ} (hH : stdH n * a = a * stdH n)
    (hE : stdE n * a = a * stdE n) : ∃ c : ℂ, a = c • 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, Matrix.ext fun i => i.elim0⟩
  have h1 (i j : Fin n) (hij : i ≠ j) : a i j = 0 := by
    have h2 := congrFun (congrFun hH i) j
    rw [stdH, diagonal_mul, mul_diagonal] at h2
    refine (mul_eq_zero.1 (by linear_combination (-1 / 2 : ℂ) * h2 :
      (((i : ℕ) : ℂ) - (j : ℕ)) * a i j = 0)).resolve_left fun h => hij (Fin.ext ?_)
    exact Nat.cast_injective (sub_eq_zero.1 h)
  have h3 (k : ℕ) (hk : k < n) : a ⟨k, hk⟩ ⟨k, hk⟩ = a ⟨0, hn⟩ ⟨0, hn⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h4 := congrFun (congrFun hE ⟨k, by omega⟩) ⟨k + 1, hk⟩
      have h5 : stdE n ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0 := by
        rw [stdE_apply, if_pos rfl]
        refine mul_ne_zero (Nat.cast_add_one_ne_zero k) ?_
        rw [← Nat.cast_one, ← Nat.cast_sub (by omega), ← Nat.cast_sub (by simp only; omega)]
        exact Nat.cast_ne_zero.2 (by simp only; omega)
      rw [mul_apply, mul_apply, Finset.sum_eq_single ⟨k + 1, hk⟩ (fun l _ hl => by
          rw [h1 _ _ hl, mul_zero]) (by simp), Finset.sum_eq_single ⟨k, by omega⟩ (fun l _ hl => by
          rw [h1 _ _ hl.symm, zero_mul]) (by simp), mul_comm] at h4
      rw [mul_right_cancel₀ h5 h4, ih]
  refine ⟨a ⟨0, hn⟩ ⟨0, hn⟩, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, one_apply, smul_eq_mul]
  split_ifs with hij
  · rw [← hij, mul_one, h3 i i.2]
  · rw [mul_zero, h1 i j hij]

include hb in
/-- **The stabiliser of a principal triple is trivial.** A product of exponentials of inner
derivations that fixes `h` and `e` is the identity. -/
theorem eq_one_of_mem_closure (t : IsSl2Triple h e f) (hh : h ∈ b) (he : e ∈ b)
    (hp : IsPrincipalNilpotent ℂ e) {φ : Module.End ℂ (sl (Fin n) ℂ)}
    (hφ : φ ∈ Submonoid.closure (Set.range fun x => expAdjoint x 1)) (h1 : φ h = h) (h2 : φ e = e) :
    φ = 1 := by
  obtain ⟨g, hg, hd, h3, h4, -⟩ := exists_conjugate_std hb t hh he hp
  obtain ⟨k, hk, hc, hgk, hkg⟩ := exists_upper_inverse hg hd
  obtain ⟨u, hu⟩ : ∃ u : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ z, (φ z).1 * u = u * z.1 := by
    clear h1 h2
    induction hφ using Submonoid.closure_induction with
    | mem φ hφ =>
      obtain ⟨x, rfl⟩ := hφ
      obtain ⟨u, hu⟩ := Matrix.isUnit_exp x.1
      exact ⟨u, fun z => by rw [hu]; exact coe_expAdjoint_mul_exp x z⟩
    | one => exact ⟨1, fun z => by rw [Units.val_one, mul_one, one_mul]; rfl⟩
    | mul φ ψ _ _ hφ hψ =>
      obtain ⟨u, hu⟩ := hφ
      obtain ⟨v, hv⟩ := hψ
      exact ⟨u * v, fun z => by
        rw [Units.val_mul, ← mul_assoc, mul_assoc _ _ z.1, ← hv, ← mul_assoc, ← hu]
        rfl⟩
  have h5 {z : sl (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ} (hz : φ z = z) (hs : z.1 * g = g * s) :
      s * (k * u * g) = k * u * g * s := by
    have h6 := hu z
    rw [hz] at h6
    have h7 : k * z.1 = s * k := by
      calc k * z.1 = k * (z.1 * g) * k := by rw [mul_assoc, mul_assoc, hgk, mul_one]
        _ = k * g * s * k := by rw [hs]; simp only [mul_assoc]
        _ = s * k := by rw [hkg, one_mul]
    calc s * (k * u * g) = s * k * u * g := by simp only [mul_assoc]
      _ = k * (z.1 * u) * g := by rw [← h7, mul_assoc k]
      _ = k * u * (z.1 * g) := by rw [h6]; simp only [mul_assoc]
      _ = k * u * g * s := by rw [hs, mul_assoc _ g]
  obtain ⟨c, hc⟩ := exists_eq_smul_one (h5 h1 h3) (h5 h2 h4)
  have h8 : (u : Matrix (Fin n) (Fin n) ℂ) = c • 1 := by
    calc (u : Matrix (Fin n) (Fin n) ℂ) = g * k * u * (g * k) := by rw [hgk, one_mul, mul_one]
      _ = g * (k * u * g) * k := by simp only [mul_assoc]
      _ = c • 1 := by rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, hgk]
  refine LinearMap.ext fun z => Subtype.ext (u.isUnit.mul_right_cancel ((hu z).trans ?_))
  rw [h8, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rfl

/-- A matrix of weight `2 μ` that commutes with the standard raising element is a multiple of its
power `μ`, and it vanishes if `μ` is no natural number below the size. -/
theorem eq_smul_stdE_pow {a : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hH : stdH n * a - a * stdH n = (2 * μ) • a) (hE : stdE n * a = a * stdE n) (ha : a ≠ 0) :
    ∃ i < n, μ = i ∧ ∃ c : ℂ, a = c • stdE n ^ i := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => ha (by subst h; exact Matrix.ext fun i => i.elim0)
  let v : Fin n → ℂ := Pi.single ⟨n - 1, by omega⟩ 1
  -- a matrix that commutes with the raising element is determined by its value at `v`
  have hv {a : Matrix (Fin n) (Fin n) ℂ} (hE : stdE n * a = a * stdE n) (h0 : a *ᵥ v = 0) :
      a = 0 := by
    have h1 : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ LinearMap.ker a.mulVecLin := by
      rw [← span_stdE_pow hn, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have h2 : a * stdE n ^ k = stdE n ^ k * a := ((Commute.pow_left hE k).eq).symm
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, h2, ← mulVec_mulVec]
      exact (congrArg (stdE n ^ k *ᵥ ·) h0).trans (mulVec_zero _)
    exact Matrix.ext_of_mulVec_single fun i => by
      rw [zero_mulVec]
      exact LinearMap.mem_ker.1 (h1 (Submodule.mem_top (x := Pi.single i 1)))
  -- the entries of the value at `v` have the weight of `a`
  have h3 (j : Fin n) (hj : (a *ᵥ v) j ≠ 0) : μ = (n - 1 - j : ℕ) := by
    have h4 := congrFun (congrFun hH j) ⟨n - 1, by omega⟩
    rw [stdH, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h4
    have h5 : (a *ᵥ v) j = a j ⟨n - 1, by omega⟩ := by rw [mulVec_single_one, col_apply]
    rw [h5] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [Fin.val_mk, Nat.cast_sub (by omega), Nat.cast_one] at h4
    refine mul_right_cancel₀ hj ?_
    linear_combination (-1 / 2 : ℂ) * h4
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h0 => ha (hv hE h0)
  obtain ⟨c, hc, h6⟩ := stdE_pow_mulVec hn (n - 1 - j) (by omega)
  have h7 : (⟨n - 1 - (n - 1 - j), by omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
  rw [h7] at h6
  refine ⟨n - 1 - j, by omega, h3 j hj, (a *ᵥ v) j / c, sub_eq_zero.1 (hv ?_ ?_)⟩
  · rw [mul_sub, sub_mul, hE, mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']
  · rw [sub_mulVec, smul_mulVec, h6, smul_smul, div_mul_cancel₀ _ hc, sub_eq_zero]
    funext l
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hl
    · rw [hl, mul_one]
    · rw [mul_zero]
      by_contra h8
      have h9 := (h3 l h8).symm.trans (h3 j hj)
      exact hl (Fin.ext (by have := Nat.cast_injective h9; omega))

/-- The powers of the raising element have even weights. -/
theorem lie_pow {h e : Matrix (Fin n) (Fin n) ℂ} (hhe : h * e - e * h = (2 : ℂ) • e) (i : ℕ) :
    h * e ^ i - e ^ i * h = (2 * i : ℂ) • e ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : h * e ^ (i + 1) - e ^ (i + 1) * h =
        (h * e ^ i - e ^ i * h) * e + e ^ i * (h * e - e * h) := by
      rw [pow_succ]
      noncomm_ring
    rw [h1, ih, hhe, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    push_cast
    ring_nf

include hb in
/-- **The invariants of a principal triple have exponents as degrees.** If `[e, x] = 0` and
`[h, x] = 2 μ x` for some `x` that is not zero, then `μ` is one of the numbers `1, …, n - 1`, and
`x` is a multiple of the power `μ` of the matrix `e`. -/
theorem exists_eq_smul_pow (t : IsSl2Triple h e f) (hh : h ∈ b) (he : e ∈ b)
    (hp : IsPrincipalNilpotent ℂ e) {x : sl (Fin n) ℂ} {μ : ℂ} (hx : ⁅e, x⁆ = 0)
    (hx' : ⁅h, x⁆ = (2 * μ) • x) (h0 : x ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ i < n ∧ μ = i ∧ ∃ c : ℂ, x.1 = c • e.1 ^ i := by
  obtain ⟨g, hg, hd, h3, h4, -⟩ := exists_conjugate_std hb t hh he hp
  obtain ⟨k, hk, hc, hgk, hkg⟩ := exists_upper_inverse hg hd
  have h5 {z s : Matrix (Fin n) (Fin n) ℂ} (hs : z * g = g * s) :
      s * (k * x.1 * g) - k * x.1 * g * s = k * (z * x.1 - x.1 * z) * g := by
    have h7 : s * k = k * z := by
      calc s * k = k * g * s * k := by rw [hkg, one_mul]
        _ = k * (z * g) * k := by rw [hs]; simp only [mul_assoc]
        _ = k * z := by rw [mul_assoc, mul_assoc, hgk, mul_one]
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, h7, mul_assoc _ g s, ← hs]
    simp only [mul_assoc]
  have h6 : k * x.1 * g ≠ 0 := fun h0' => h0 <| Subtype.ext <| by
    calc x.1 = g * k * x.1 * (g * k) := by rw [hgk, one_mul, mul_one]
      _ = g * (k * x.1 * g) * k := by simp only [mul_assoc]
      _ = 0 := by rw [h0', mul_zero, zero_mul]
  have h7 : h.1 * x.1 - x.1 * h.1 = (2 * μ) • x.1 := congrArg Subtype.val hx'
  have h8 : e.1 * x.1 - x.1 * e.1 = 0 := congrArg Subtype.val hx
  obtain ⟨i, hi, hμ, c, h9⟩ := eq_smul_stdE_pow (a := k * x.1 * g) (μ := μ)
    (by rw [h5 h3, h7, mul_smul_comm, smul_mul_assoc])
    (sub_eq_zero.1 (by rw [h5 h4, h8, mul_zero, zero_mul])) h6
  have h10 (i : ℕ) : e.1 ^ i * g = g * stdE n ^ i := by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ i ih => rw [pow_succ, mul_assoc, h4, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have h11 : x.1 = c • e.1 ^ i := by
    calc x.1 = g * k * x.1 * (g * k) := by rw [hgk, one_mul, mul_one]
      _ = g * (k * x.1 * g) * k := by simp only [mul_assoc]
      _ = c • (e.1 ^ i * (g * k)) := by
        rw [h9, mul_smul_comm, smul_mul_assoc, ← h10, mul_assoc]
      _ = c • e.1 ^ i := by rw [hgk, mul_one]
  refine ⟨i, Nat.pos_of_ne_zero fun hi0 => ?_, hi, hμ, c, h11⟩
  -- a scalar matrix without trace is zero
  subst hi0
  have h12 : x.1.trace = 0 := x.2
  rw [h11, pow_zero, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at h12
  refine h0 (Subtype.ext ?_)
  rw [h11, (mul_eq_zero.1 h12).resolve_right (Nat.cast_ne_zero.2 hi.ne'), zero_smul]
  rfl

include hb in
/-- **The dimensions of the invariants of a principal triple.** In the Borel subalgebra of `sl_n`
the part of degree `i` has dimension one for the exponents `i = 1, …, n - 1`, and it vanishes
otherwise. -/
theorem finrank_invariants (t : IsSl2Triple h e f) (hh : h ∈ b) (he : e ∈ b)
    (hp : IsPrincipalNilpotent ℂ e) (i : ℕ) :
    Module.finrank ℂ ↥(b.toSubmodule ⊓ (ad ℂ (sl (Fin n) ℂ) e).ker ⊓
      Module.End.eigenspace (ad ℂ (sl (Fin n) ℂ) h) (2 * i)) = if 0 < i ∧ i < n then 1 else 0 := by
  have hhe : h.1 * e.1 - e.1 * h.1 = (2 : ℂ) • e.1 := congrArg Subtype.val (t.lie_h_e_smul ℂ)
  split_ifs with hi
  · have htr : (e.1 ^ i).trace = 0 := by
      have h1 := congrArg Matrix.trace (lie_pow hhe i)
      rw [trace_sub, trace_mul_comm, sub_self, trace_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left
        (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hi.1.ne'))
    let v : sl (Fin n) ℂ := ⟨e.1 ^ i, htr⟩
    have hv : v ∈ b := (hb v).2 ((upper n).pow_mem ((hb e).1 he) i)
    have hv0 : v ≠ 0 := fun h0 => by
      obtain ⟨g, hg, hd, -, h4, -⟩ := exists_conjugate_std hb t hh he hp
      obtain ⟨k, hk, hc, hgk, hkg⟩ := exists_upper_inverse hg hd
      have h1 (i : ℕ) : e.1 ^ i * g = g * stdE n ^ i := by
        induction i with
        | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
        | succ i ih => rw [pow_succ, mul_assoc, h4, ← mul_assoc, ih, mul_assoc, ← pow_succ]
      have h2 : stdE n ^ i = 0 := by
        have h5 : e.1 ^ i = 0 := congrArg Subtype.val h0
        rw [← one_mul (stdE n ^ i), ← hkg, mul_assoc, ← h1, h5, zero_mul, mul_zero]
      obtain ⟨c, hc, h3⟩ := stdE_pow_mulVec (by omega) i hi.2
      rw [h2, zero_mulVec] at h3
      exact hc ((smul_eq_zero.1 h3.symm).resolve_right fun h5 => one_ne_zero (α := ℂ)
        ((Pi.single_eq_same _ _).symm.trans (congrFun h5 _)))
    have hev : ⁅e, v⁆ = 0 := Subtype.ext (sub_eq_zero.2 ((Commute.refl e.1).pow_right i).eq)
    have hhv : ⁅h, v⁆ = (2 * i : ℂ) • v := Subtype.ext (lie_pow hhe i)
    refine (finrank_eq_one_iff_of_nonzero' ⟨v, ⟨hv, LinearMap.mem_ker.2 hev⟩,
      Module.End.mem_eigenspace_iff.2 hhv⟩ fun h0 => hv0 (congrArg Subtype.val h0)).2 fun x => ?_
    by_cases hx : x.1 = 0
    · exact ⟨0, (zero_smul _ _).trans (Subtype.ext hx.symm)⟩
    obtain ⟨j, -, -, hj, c, h1⟩ := exists_eq_smul_pow hb t hh he hp
      (LinearMap.mem_ker.1 x.2.1.2) (Module.End.mem_eigenspace_iff.1 x.2.2) hx
    obtain rfl := Nat.cast_injective hj
    exact ⟨c, Subtype.ext (Subtype.ext h1.symm)⟩
  · refine (congrArg (fun p : Submodule ℂ (sl (Fin n) ℂ) => Module.finrank ℂ p)
      ((Submodule.eq_bot_iff _).2 fun x hx => ?_)).trans (finrank_bot _ _)
    by_contra hx0
    obtain ⟨j, h1, h2, hj, -⟩ := exists_eq_smul_pow hb t hh he hp
      (LinearMap.mem_ker.1 hx.1.2) (Module.End.mem_eigenspace_iff.1 hx.2) hx0
    obtain rfl := Nat.cast_injective hj
    exact hi ⟨h1, h2⟩

end ComplementaryLemmas.PrincipalTriple
