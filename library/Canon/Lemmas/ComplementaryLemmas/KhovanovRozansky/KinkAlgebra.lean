import Canon.Lemmas.KhovanovRozansky.Potential
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The algebra behind the unknot with one crossing

At a crossing that is closed up to a curl the marks satisfy `x₁ = x₄ = x` and `x₂ = x₃ = y`. Then
the polynomials of the two resolutions are `a = (n + 1) xⁿ`, `b = (n + 1) yⁿ` and `u₁`, `u₂` with
`u₁ + y u₂ = a` and `u₁ + x u₂ = b`. Both pairs are regular sequences.
-/

open MvPolynomial

namespace ComplementaryLemmas.KhovanovRozansky

open _root_.KhovanovRozansky

section Pair

variable {R : Type*} [CommRing R] [IsDomain R] {x y a b u₁ u₂ : R}

/-- If `a` and `b` are a regular sequence, so are `u₁` and `u₂`, where `a = u₁ + y u₂` and
`b = u₁ + x u₂`. -/
theorem exists_eq_mul_of_mul_eq (ha : u₁ + y * u₂ = a) (hb : u₁ + x * u₂ = b) (hxy : x ≠ y)
    (ha0 : a ≠ 0) (hab : ∀ s t, b * s = a * t → a ∣ s) {s t : R} (h : u₂ * s = u₁ * t) :
    ∃ c, s = c * u₁ ∧ t = c * u₂ := by
  have h₁ : b * (s + t * y) = a * (s + t * x) := by
    rw [← ha, ← hb]
    linear_combination (x - y) * h
  obtain ⟨c, hc⟩ := hab _ _ h₁
  have h₂ : b * c = s + t * x := mul_left_cancel₀ ha0 (by rw [← h₁, hc]; ring)
  have h₃ : t = c * u₂ := mul_left_cancel₀ (sub_ne_zero.2 hxy) (by
    linear_combination -h₂ - hc - c * hb + c * ha)
  refine ⟨c, ?_, h₃⟩
  rw [h₃] at hc
  linear_combination hc - c * ha

end Pair

variable {k : Type*} [Field k] {σ : Type*} {x y : σ} {n : ℕ}

/-- Powers of two variables are a regular sequence. -/
theorem pow_dvd_of_mul_eq (hxy : x ≠ y) {s t : MvPolynomial σ k}
    (h : X y ^ n * s = X x ^ n * t) : X x ^ n ∣ s := by
  refine (X_prime (R := k) (i := x)).pow_dvd_of_dvd_mul_left n (fun h' => ?_) ⟨t, h⟩
  exact hxy (X_dvd_X.1 ((X_prime (R := k)).dvd_of_dvd_pow h'))

/-- The quotient `π` at two equal places. -/
theorem arcPoly_self {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    arcPoly n t t = (n + 1) * t ^ n := by
  rw [arcPoly, Finset.sum_congr rfl fun i hi => by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]]
  simp

/-- The first of the two quotients `π` at equal variables is not zero. -/
theorem arcPoly_self_ne_zero [CharZero k] (n : ℕ) (x : σ) :
    arcPoly n (X x) (X x : MvPolynomial σ k) ≠ 0 := by
  rw [arcPoly_self]
  exact mul_ne_zero (by exact_mod_cast n.succ_ne_zero) (pow_ne_zero _ (X_ne_zero _))

/-- The quotients `π` at equal variables are a regular sequence. -/
theorem arcPoly_self_dvd [CharZero k] (hxy : x ≠ y) (s t : MvPolynomial σ k)
    (h : arcPoly n (X y) (X y) * s = arcPoly n (X x) (X x) * t) : arcPoly n (X x) (X x) ∣ s := by
  have hn : IsUnit ((n : MvPolynomial σ k) + 1) := by
    have : ((n : k) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simpa using (isUnit_iff_ne_zero.2 this).map (C : k →+* MvPolynomial σ k)
  rw [arcPoly_self, hn.mul_left_dvd]
  rw [arcPoly_self, arcPoly_self, mul_assoc, mul_assoc, hn.mul_right_inj] at h
  exact pow_dvd_of_mul_eq hxy h

/-- The syzygies of the quotients `π` at equal variables. -/
theorem exists_eq_mul_arcPoly [CharZero k] (hxy : x ≠ y) {s t : MvPolynomial σ k}
    (h : arcPoly n (X y) (X y) * s = arcPoly n (X x) (X x) * t) :
    ∃ c, s = c * arcPoly n (X x) (X x) ∧ t = c * arcPoly n (X y) (X y) := by
  obtain ⟨c, rfl⟩ := arcPoly_self_dvd hxy s t h
  refine ⟨c, mul_comm _ _, mul_left_cancel₀ (arcPoly_self_ne_zero n x) ?_⟩
  rw [← h]
  ring

/-- The relation between the polynomials of a wide edge and those of the arcs of a curl. -/
theorem wideEdge_add_mul {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    wideEdgeU₁ n x y y x + y * wideEdgeU₂ n x y y x = arcPoly n x x := by
  rw [arcPoly_eq_add_crossingQuot n x y y x, sub_self, mul_zero, add_zero]

/-- The polynomials of the wide edge of a curl are not both zero. -/
theorem eq_zero_of_wideEdge_mul [CharZero k] (n : ℕ) {r : MvPolynomial σ k}
    (h₁ : wideEdgeU₁ n (X x) (X y) (X y) (X x) * r = 0)
    (h₂ : wideEdgeU₂ n (X x) (X y) (X y) (X x) * r = 0) : r = 0 :=
  (mul_eq_zero.1 (by
    rw [← wideEdge_add_mul n _ (X y), add_mul, h₁, mul_assoc, h₂, mul_zero, add_zero] :
      arcPoly n (X x) (X x) * r = 0)).resolve_left (arcPoly_self_ne_zero n x)

/-- The syzygies of the polynomials of the wide edge of a curl. -/
theorem exists_eq_mul_wideEdge [CharZero k] (hxy : x ≠ y) {s t : MvPolynomial σ k}
    (h : wideEdgeU₂ n (X x) (X y) (X y) (X x) * s = wideEdgeU₁ n (X x) (X y) (X y) (X x) * t) :
    ∃ c, s = c * wideEdgeU₁ n (X x) (X y) (X y) (X x) ∧
      t = c * wideEdgeU₂ n (X x) (X y) (X y) (X x) :=
  exists_eq_mul_of_mul_eq (wideEdge_add_mul n _ _) (crossing_key n _ _ _)
    (fun h => hxy (X_injective h)) (arcPoly_self_ne_zero n x) (arcPoly_self_dvd hxy) h

/-- A polynomial that is homogeneous of degree `m`, every variable having degree `2`, is
homogeneous of degree `a` with `m = 2 a`, or zero. -/
theorem isHomogeneous_of_mem {m : ℤ} {p : MvPolynomial σ k}
    (hp : p ∈ weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) m) (h0 : p ≠ 0) :
    ∃ a : ℕ, m = 2 * a ∧ p.IsHomogeneous a := by
  have hw (d : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (2 : ℤ)) d = 2 * (d.degree : ℤ) := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul, mul_comm]
  obtain ⟨d, hd⟩ := ne_zero_iff.1 h0
  refine ⟨d.degree, ((hw d).symm.trans (hp hd)).symm, fun e he => ?_⟩
  have h := (hp he).trans (hp hd).symm
  rw [hw, hw] at h
  refine (DFunLike.congr_fun Finsupp.degree_eq_weight_one e).symm.trans ?_
  omega

/-- The value of a homogeneous polynomial at a point with equal coordinates. -/
theorem aeval_const {A : Type*} [CommRing A] [Algebra k A] {a : ℕ} {p : MvPolynomial σ k}
    (hp : p.IsHomogeneous a) (t : A) : aeval (fun _ => t) p = eval 1 p • t ^ a := by
  rw [aeval_def, eval₂_eq, eval_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.degree = a :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans (hp (mem_support_iff.1 hd))
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, ← h, Algebra.smul_def]
  simp

/-- The ideal of the diagonal and the `n`-th power of a variable. -/
noncomputable def diagonalIdeal (k : Type*) [Field k] {σ : Type*} (x y : σ) (n : ℕ) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span {X x - X y, X x ^ n}

/-- A homogeneous polynomial in two variables is its value at one times a power of a variable, up
to a multiple of the difference of the variables. -/
theorem sub_mem_diagonalIdeal (hσ : ∀ z : σ, z = x ∨ z = y) {a : ℕ} {p : MvPolynomial σ k}
    (hp : p.IsHomogeneous a) : p - C (eval 1 p) * X x ^ a ∈ diagonalIdeal k x y n := by
  have h : Ideal.Quotient.mkₐ k (diagonalIdeal k x y n) =
      aeval fun _ => Ideal.Quotient.mkₐ k (diagonalIdeal k x y n) (X x) := by
    refine algHom_ext fun z => ?_
    rw [aeval_X]
    rcases hσ z with rfl | rfl
    · rfl
    · exact (Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert _ _))).symm
  refine Ideal.Quotient.eq.1 ?_
  change Ideal.Quotient.mkₐ k (diagonalIdeal k x y n) p =
    Ideal.Quotient.mkₐ k (diagonalIdeal k x y n) (C (eval 1 p) * X x ^ a)
  rw [DFunLike.congr_fun h p, aeval_const hp, map_mul, map_pow, Algebra.smul_def]
  rfl

/-- A homogeneous polynomial of degree less than `n` in the ideal vanishes where all coordinates are
one. -/
theorem eval_one_eq_zero {a : ℕ} (ha : a < n) {p : MvPolynomial σ k} (hp : p.IsHomogeneous a)
    (h : p ∈ diagonalIdeal k x y n) : eval 1 p = 0 := by
  have h' : diagonalIdeal k x y n ≤ (Ideal.span {(Polynomial.X : Polynomial k) ^ n}).comap
      (aeval fun _ : σ => (Polynomial.X : Polynomial k)) := by
    refine Ideal.span_le.2 ?_
    rintro _ (rfl | rfl)
    · simp
    · simp
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (h' h)
  have := congrArg (fun r : Polynomial k => r.coeff a) hq
  rw [aeval_const hp] at this
  simpa [Polynomial.coeff_X_pow_mul', ha.not_ge] using this

/-- The dimension of the pieces of the polynomial ring in two variables modulo the difference of
the variables and the `n`-th power of one. -/
theorem finrank_quotient_diagonalIdeal (hσ : ∀ z : σ, z = x ∨ z = y) (m : ℤ) :
    Module.finrank k (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) m ⧸
      ((diagonalIdeal k x y n).restrictScalars k).comap
        (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) m).subtype) =
      if ∃ a < n, m = 2 * (a : ℤ) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a, ha, rfl⟩ := h
    let φ : weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) (2 * a) →ₗ[k] k :=
      (aeval (1 : σ → k)).toLinearMap.comp (Submodule.subtype _)
    have hφ : Function.Surjective φ := by
      intro c
      refine ⟨⟨C c * X x ^ a, ?_⟩, ?_⟩
      · change IsWeightedHomogeneous _ _ _
        convert (isWeightedHomogeneous_C (fun _ : σ => (2 : ℤ)) c).mul
          ((isWeightedHomogeneous_X k (fun _ : σ => (2 : ℤ)) x).pow a) using 1
        rw [zero_add, nsmul_eq_mul, mul_comm]
      · change aeval (1 : σ → k) (C c * X x ^ a) = c
        simp
    have hker : LinearMap.ker φ = ((diagonalIdeal k x y n).restrictScalars k).comap
        (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) (2 * a)).subtype := by
      ext ⟨p, hp⟩
      change aeval (1 : σ → k) p = 0 ↔ p ∈ diagonalIdeal k x y n
      by_cases h0 : p = 0
      · simp [h0]
      obtain ⟨a', ha', hp'⟩ := isHomogeneous_of_mem hp h0
      obtain rfl : a = a' := by omega
      refine ⟨fun h => ?_, fun h => eval_one_eq_zero ha hp' h⟩
      have := sub_mem_diagonalIdeal (n := n) hσ hp'
      rwa [show eval 1 p = 0 from h, map_zero, zero_mul, sub_zero] at this
    rw [← hker, (φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_self]
  · have : Subsingleton (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) m ⧸
        ((diagonalIdeal k x y n).restrictScalars k).comap
          (weightedHomogeneousSubmodule k (fun _ : σ => (2 : ℤ)) m).subtype) := by
      rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
      rintro ⟨p, hp⟩
      change p ∈ diagonalIdeal k x y n
      by_cases h0 : p = 0
      · rw [h0]
        exact zero_mem _
      obtain ⟨a, ha, hp'⟩ := isHomogeneous_of_mem hp h0
      have hna : n ≤ a := not_lt.1 fun h' => h ⟨a, h', ha⟩
      have h₁ : (X x : MvPolynomial σ k) ^ a ∈ diagonalIdeal k x y n :=
        Ideal.mem_of_dvd _ (pow_dvd_pow _ hna) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      simpa using add_mem (sub_mem_diagonalIdeal hσ hp') (Ideal.mul_mem_left _ (C (eval 1 p)) h₁)
    exact Module.finrank_zero_of_subsingleton

/-- The difference of the quotients `π` at equal variables. -/
theorem sub_mul_wideEdge {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    (x - y) * wideEdgeU₂ n x y y x = arcPoly n y y - arcPoly n x x := by
  rw [← crossing_key n y y x, ← wideEdge_add_mul]
  ring

/-- The quotient `π` at equal variables lies in the ideal. -/
theorem arcPoly_mem_diagonalIdeal : arcPoly n (X x) (X x) ∈ diagonalIdeal k x y n := by
  rw [arcPoly_self]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- The difference of the variables lies in the ideal. -/
theorem sub_mem_diagonalIdeal' : X x - X y ∈ diagonalIdeal k x y n :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- An element of the ideal, written with the quotient `π`. -/
theorem exists_eq_of_mem_diagonalIdeal [CharZero k] {r : MvPolynomial σ k}
    (h : r ∈ diagonalIdeal k x y n) : ∃ s t, r = (X x - X y) * s + arcPoly n (X x) (X x) * t := by
  obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.1 h
  have hn : (C ((n : k) + 1)⁻¹ : MvPolynomial σ k) * ((n : MvPolynomial σ k) + 1) = 1 := by
    have : ((n : k) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [← map_natCast (C : k →+* MvPolynomial σ k), ← C_1, ← C_add, ← C_mul, inv_mul_cancel₀ this]
  refine ⟨s, C ((n : k) + 1)⁻¹ * t, ?_⟩
  rw [arcPoly_self]
  linear_combination -(X x ^ n * t) * hn

/-- The multiples of `u₂` that lie in the ideal of the quotients `π`. -/
theorem mem_diagonalIdeal_of_mul_eq [CharZero k] (hxy : x ≠ y) {r s t : MvPolynomial σ k}
    (h : r * wideEdgeU₂ n (X x) (X y) (X y) (X x) =
      arcPoly n (X y) (X y) * s - arcPoly n (X x) (X x) * t) : r ∈ diagonalIdeal k x y n := by
  have h₁ := sub_mul_wideEdge n (X x : MvPolynomial σ k) (X y)
  obtain ⟨c, hc⟩ := arcPoly_self_dvd (n := n) hxy (r - (X x - X y) * s) (r - (X x - X y) * t)
    (by linear_combination (X x - X y) * h - r * h₁)
  rw [sub_eq_iff_eq_add.1 hc]
  exact add_mem (Ideal.mul_mem_right _ _ arcPoly_mem_diagonalIdeal)
    (Ideal.mul_mem_right _ _ sub_mem_diagonalIdeal')

/-- An element whose multiple by the difference of the variables lies in the ideal of the quotients
`π` lies in the ideal of `u₁` and `u₂`. -/
theorem exists_eq_of_sub_mul_eq [CharZero k] (hxy : x ≠ y) {r s t : MvPolynomial σ k}
    (h : (X x - X y) * r = arcPoly n (X y) (X y) * s - arcPoly n (X x) (X x) * t) :
    ∃ s' t', r = wideEdgeU₂ n (X x) (X y) (X y) (X x) * s' -
      wideEdgeU₁ n (X x) (X y) (X y) (X x) * t' := by
  have h₁ := sub_mul_wideEdge n (X x : MvPolynomial σ k) (X y)
  have h₂ := wideEdge_add_mul n (X x : MvPolynomial σ k) (X y)
  obtain ⟨c, hc⟩ := arcPoly_self_dvd (n := n) hxy
    (r - wideEdgeU₂ n (X x) (X y) (X y) (X x) * s) (r - wideEdgeU₂ n (X x) (X y) (X y) (X x) * t)
    (by linear_combination wideEdgeU₂ n (X x) (X y) (X y) (X x) * h - r * h₁)
  exact ⟨s + X y * c, -c, by linear_combination hc - c * h₂⟩

end ComplementaryLemmas.KhovanovRozansky
