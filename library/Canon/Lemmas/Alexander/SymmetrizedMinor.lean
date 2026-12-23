/-
The symmetrised Alexander polynomial of a link from a maximal minor of its Alexander matrix.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.MultiFoxMatrix

/-!
# The symmetrised Alexander polynomial and a maximal minor of the Alexander matrix

Let a group with a homomorphism `ψ` onto `ℤⁿ`, `n ≥ 2`, be presented by one relator fewer than
generators.  The determinant of the Alexander matrix without the column of the generator `x` is,
up to a unit, `t^{ψ x} - 1` times an order of the Alexander module
(`Alexander.associated_det_submatrix_succAbove`).  For a link in the 3-sphere with at least two
components this computes the symmetrised Alexander polynomials
(`Knot.Link.isSymmetrizedAlexanderPolynomial_iff_det`).
-/

open scoped Manifold Matrix
open Metric AddMonoidAlgebra

/-- In a domain with greatest common divisors, let `D` and `w` be families such that `D i * w j`
and `D j * w i` divide each other, let the `w j` have no common divisor in the strong sense `hw`,
and let `d` be a greatest common divisor of `D`.  Then `D i` is `d * w i` up to a unit. -/
theorem associated_mul_of_dvd_dvd {R ι : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {D w : ι → R} {d : R} (h : ∀ i j, D i * w j ∣ D j * w i)
    (hw : ∀ c a, (∀ j, c ∣ a * w j) → c ∣ a) (hd : ∀ j, d ∣ D j)
    (hd' : ∀ c, (∀ j, c ∣ D j) → c ∣ d) (i : ι) : Associated (D i) (d * w i) := by
  refine associated_of_dvd_dvd ?_
    (hw _ _ fun j => (mul_dvd_mul_right (hd j) (w i)).trans (h j i))
  obtain ⟨inst⟩ := (inferInstance : IsGCDMonoid R)
  obtain ⟨a, b, ha, hb, hab⟩ := extract_gcd (D i) (w i)
  rcases eq_or_ne (gcd (D i) (w i)) 0 with h0 | h0
  · rw [((gcd_eq_zero_iff _ _).1 h0).2, mul_zero]
    exact dvd_zero _
  · have h1 : a ∣ d := hd' a fun j => by
      refine (gcd_isUnit_iff_isRelPrime.1 hab).dvd_of_dvd_mul_right
        ((mul_dvd_mul_iff_left h0).1 ?_)
      rw [← ha, mul_left_comm, ← hb]
      exact (dvd_mul_right _ _).trans (h i j)
    rw [mul_comm d, ha]
    exact mul_dvd_mul (gcd_dvd_right _ _) h1

/-- An ideal that contains the determinants of a matrix with `k` rows and `k + 1` columns without
one column contains the first elementary ideal. -/
theorem Matrix.elementaryIdeal_one_le_of_succAbove {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin (k + 1)) R) {I : Ideal R}
    (h : ∀ j : Fin (k + 1), (A.submatrix id j.succAbove).det ∈ I) : A.elementaryIdeal 1 ≤ I := by
  refine elementaryIdeal_le_of_forall 1 A I fun r hr f g => ?_
  obtain rfl : r = k := by simpa using hr
  by_cases hf : Function.Injective f
  swap
  · rw [det_submatrix_eq_zero_of_not_injective_left A f g hf]
    exact I.zero_mem
  by_cases hg : Function.Injective g
  swap
  · rw [det_submatrix_eq_zero_of_not_injective_right A f g hg]
    exact I.zero_mem
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, g i ≠ j := by
    by_contra! hsurj
    simpa using Fintype.card_le_of_surjective g hsurj
  choose g' hg' using fun i => Fin.exists_succAbove_eq (hj i)
  have hinj : Function.Injective g' := fun a b hab => hg (by rw [← hg' a, ← hg' b, hab])
  set σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  set τ := Equiv.ofBijective g' (Finite.injective_iff_bijective.1 hinj)
  have h1 : A.submatrix f g =
      ((A.submatrix id j.succAbove).submatrix σ id).submatrix id τ := by
    ext a b
    exact congrArg (A (f a)) (hg' b).symm
  rw [h1, det_permute', det_permute]
  exact I.mul_mem_left _ (I.mul_mem_left _ (h j))

namespace Alexander

variable {n k : ℕ}

/-- Let `χ` be a homomorphism of the free group on `k + 1` generators onto `ℤⁿ`, `n ≥ 2`, that is
trivial on the `k` words `r i`, and let `Δ` be a greatest common divisor of the first elementary
ideal of the matrix of their free differentials.  The determinant of the matrix without the column
`j` is, up to a unit, `Δ` times `χ xⱼ - 1`. -/
theorem associated_det_multiMatrix (hn : 2 ≤ n) (r : Fin k → FreeGroup (Fin (k + 1)))
    {χ : FreeGroup (Fin (k + 1)) →* Multiplicative (Fin n → ℤ)} (hχ : Function.Surjective χ)
    (hr : ∀ i, χ (r i) = 1) {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hΔ : (multiMatrix r χ).elementaryIdeal 1 ≤ Ideal.span {Δ})
    (hΔ' : ∀ d, (multiMatrix r χ).elementaryIdeal 1 ≤ Ideal.span {d} → d ∣ Δ)
    (j : Fin (k + 1)) :
    Associated ((multiMatrix r χ).submatrix id j.succAbove).det (Δ * augVec χ j) := by
  have := isGCDMonoid_int_pi n
  have hdet : ∀ i : Fin (k + 1), ((multiMatrix r χ).submatrix id i.succAbove).det ∈
      (multiMatrix r χ).elementaryIdeal 1 := fun i =>
    Matrix.det_submatrix_mem_elementaryIdeal_of_eq (by simp) _ _ _
  set D : Fin (k + 1) → AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    fun i => ((multiMatrix r χ).submatrix id i.succAbove).det with hD
  have h1 : ∀ i j, D i * augVec χ j ∣ D j * augVec χ i := by
    intro i j
    have h4 := Matrix.det_submatrix_succAbove_mul_eq_of_mulVec_eq_zero (multiMatrix r χ)
      (augVec χ) (multiMatrix_mulVec_augVec χ r hr) i j
    have h5 : ∀ m : ℕ, IsUnit ((-1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) ^ m) := fun m =>
      isUnit_one.neg.pow m
    rw [mul_assoc, mul_assoc] at h4
    rw [← (h5 i).mul_left_dvd, h4]
    exact (h5 j).mul_left_dvd.2 dvd_rfl
  have h2 : ∀ c a, (∀ j, c ∣ a * augVec χ j) → c ∣ a := by
    intro c a hc
    have h3 : ∀ v : Fin n → ℤ, c ∣ a * (single v 1 - 1) := fun v => by
      obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd v)
      rw [← toAdd_ofAdd v, ← hg, ← sum_multiRow_mul χ g, Finset.mul_sum]
      refine Finset.dvd_sum fun i _ => ?_
      rw [mul_left_comm]
      exact (hc i).mul_left _
    have h4 := isRelPrime_single_sub_one (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
      (by simp)
    obtain ⟨inst⟩ := (inferInstance : IsGCDMonoid (AddMonoidAlgebra ℤ (Fin n → ℤ)))
    have h5 := (dvd_gcd (h3 (Pi.single ⟨0, by omega⟩ 1)) (h3 (Pi.single ⟨1, by omega⟩ 1))).trans
      (gcd_mul_left' a _ _).dvd
    exact (gcd_isUnit_iff_isRelPrime.2 h4).dvd_mul_right.1 h5
  have h3 : ∀ c, (∀ j, c ∣ D j) → c ∣ Δ := fun c hc =>
    hΔ' c (Matrix.elementaryIdeal_one_le_of_succAbove _ fun j =>
      Ideal.mem_span_singleton.2 (hc j))
  exact associated_mul_of_dvd_dvd h1 h2 (fun i => Ideal.mem_span_singleton.1 (hΔ (hdet i))) h3 j

/-- **A maximal minor of the Alexander matrix.**  Let the group `G` with a homomorphism `ψ` onto
`ℤⁿ`, `n ≥ 2`, be presented by `k + 1` generators and `k` relators, and let `Δ` be an order of its
Alexander module.  The determinant of the Alexander matrix without the column of the generator
`xⱼ` is, up to a unit, `Δ` times `t^{ψ xⱼ} - 1`. -/
theorem associated_det_submatrix_succAbove (hn : 2 ≤ n) {G : Type*} [Group G]
    (ψ : G →* Multiplicative (Fin n → ℤ)) (hψ : Function.Surjective ψ)
    (r : Fin k → FreeGroup (Fin (k + 1))) (e : PresentedGroup (Set.range r) ≃* G)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (MultiModule ψ hψ) Δ)
    (j : Fin (k + 1)) :
    Associated (((matrix r).map (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
        ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
          (Abelianization.lift (ψ.comp e.toMonoidHom))))).submatrix id j.succAbove).det
      (Δ * (single (ψ (e (PresentedGroup.of j))).toAdd 1 - 1)) := by
  have h := (isOrder_multiModule_iff_matrix hn ψ hψ r e Δ).1 hΔ
  rw [matrix_map_lift] at h ⊢
  refine associated_det_multiMatrix hn r
    (hψ.comp (e.surjective.comp (PresentedGroup.mk_surjective _))) (fun i => ?_) h.1 h.2 j
  have h1 : PresentedGroup.mk (Set.range r) (r i) = 1 := PresentedGroup.one_of_mem ⟨i, rfl⟩
  rw [MonoidHom.comp_apply, h1, map_one]

end Alexander

namespace Knot.Link

variable {n k : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The symmetrised polynomial from a maximal minor.**  Let the group of a link with `n ≥ 2`
components in the 3-sphere be presented by `k + 1` generators and `k` relators, let `ψ` be its
homomorphism onto `ℤⁿ` that counts the meridians, and let `D` be the determinant of the Alexander
matrix, read in `ℤ[t₁^{±1}, …, tₙ^{±1}]` along `ψ`, without the column of a generator `xⱼ` with
`ψ xⱼ ≠ 0`.  Then `Δ` is a symmetrised Alexander polynomial of the link exactly when
`D = ± t^s (t^{ψ xⱼ} - 1) Δ` for a vector `s` of rational exponents and `Δ` is symmetric up to sign
under the inversion of all variables.  Such presentations exist at every base point, as the link
is a closed braid. -/
theorem isSymmetrizedAlexanderPolynomial_iff_det (hn : 2 ≤ n) {x : L.complement}
    (r : Fin k → FreeGroup (Fin (k + 1)))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    {ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)}
    (hψ : Function.Surjective ψ)
    (hmer : ∀ i g, L.IsMeridian i g → ψ g = Multiplicative.ofAdd (Pi.single i 1))
    {j : Fin (k + 1)} (hj : ψ (e (PresentedGroup.of j)) ≠ 1)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔
      (∃ (s : Fin n → ℚ) (ε : ℤˣ), mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ))
          ((((Alexander.matrix r).map (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
            ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
              (Abelianization.lift (ψ.comp e.toMonoidHom))))).submatrix id j.succAbove).det) =
        single s (ε : ℤ) *
          (single (fun i => ((ψ (e (PresentedGroup.of j))).toAdd i : ℚ)) 1 - 1) * Δ) ∧
      (mapDomain (fun v : Fin n → ℚ => -v) Δ = Δ ∨
        mapDomain (fun v : Fin n → ℚ => -v) Δ = -Δ) := by
  obtain ⟨a⟩ := L.nonempty_abelianization_addEquiv_sphere x
  have hker := Abelianization.ker_eq_commutator_of_surjective a ψ hψ
  have := isGCDMonoid_int_pi n
  obtain ⟨Δ₁, hΔ₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  have hL : L.IsMultivariableAlexanderPolynomial Δ₁ := ⟨x, ψ, hψ, hker, hmer, hΔ₁⟩
  have hdet := Alexander.associated_det_submatrix_succAbove hn ψ hψ r e hΔ₁ j
  set D := (((Alexander.matrix r).map (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
    ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
      (Abelianization.lift (ψ.comp e.toMonoidHom))))).submatrix id j.succAbove).det
  set v := (ψ (e (PresentedGroup.of j))).toAdd with hv
  let ι : AddMonoidAlgebra ℤ (Fin n → ℤ) →+* AddMonoidAlgebra ℤ (Fin n → ℚ) :=
    mapDomainRingHom ℤ ((Int.castAddHom ℚ).compLeft (Fin n))
  have hι : ∀ p, mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) p = ι p := fun _ => rfl
  have hι1 : ∀ (b : Fin n → ℤ) (c : ℤ), ι (single b c) = single (fun i => (b i : ℚ)) c :=
    fun b c => mapDomain_single
  -- a multivariable polynomial gives the minor up to a signed monomial
  have key : ∀ Δ₀, L.IsMultivariableAlexanderPolynomial Δ₀ → ∃ (b : Fin n → ℚ) (ε : ℤˣ),
      ι D = single b (ε : ℤ) * (single (fun i => (v i : ℚ)) 1 - 1) * ι Δ₀ := by
    intro Δ₀ h₀
    obtain ⟨u, hu⟩ := (hdet.trans ((hL.associated_sphere h₀).mul_right _)).symm
    obtain ⟨b, hb⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (u : AddMonoidAlgebra ℤ (Fin n → ℤ)) = single b (ε : ℤ) := by
      rcases hb with hb | hb
      · exact ⟨1, hb⟩
      · exact ⟨-1, hb⟩
    refine ⟨fun i => (b i : ℚ), ε, ?_⟩
    rw [← hu, hε, map_mul, map_mul, map_sub, map_one, hι1, hι1]
    ring
  simp only [hι]
  constructor
  · rintro ⟨Δ₀, s, h₀, rfl, hs⟩
    refine ⟨?_, hs⟩
    obtain ⟨b, ε, h⟩ := key Δ₀ h₀
    refine ⟨b - s, ε, ?_⟩
    have h1 : (single b (ε : ℤ) : AddMonoidAlgebra ℤ (Fin n → ℚ)) =
        single (b - s) (ε : ℤ) * single s 1 := by
      rw [single_mul_single, sub_add_cancel, mul_one]
    rw [h, h1, hι]
    ring
  · rintro ⟨⟨s, ε, h⟩, hs⟩
    obtain ⟨b, ε', h'⟩ := key Δ₁ hL
    have hw : (single (fun i => (v i : ℚ)) 1 - 1 : AddMonoidAlgebra ℤ (Fin n → ℚ)) ≠ 0 := by
      intro h0
      rw [sub_eq_zero, one_def] at h0
      have h1 := (single_left_inj (one_ne_zero (α := ℤ))).1 h0
      refine hj (Multiplicative.toAdd.injective (funext fun i => ?_))
      exact Int.cast_injective ((congrFun h1 i).trans Int.cast_zero.symm)
    have h1 : single s (ε : ℤ) * Δ = single b (ε' : ℤ) * ι Δ₁ := by
      refine mul_left_cancel₀ hw ?_
      rw [mul_left_comm, ← mul_assoc, ← h, h']
      ring
    have h2 : Δ = single (b - s) ((ε * ε' : ℤˣ) : ℤ) * ι Δ₁ := by
      have h3 : single (-s) (ε : ℤ) * single s (ε : ℤ) = (1 : AddMonoidAlgebra ℤ (Fin n → ℚ)) := by
        rw [single_mul_single, neg_add_cancel, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          one_def]
      rw [← one_mul Δ, ← h3, mul_assoc, h1, ← mul_assoc, single_mul_single, neg_add_eq_sub,
        Units.val_mul]
    rcases Int.units_eq_one_or (ε * ε') with h3 | h3
    · exact ⟨Δ₁, b - s, hL, by rw [h2, h3]; rfl, hs⟩
    · refine ⟨-Δ₁, b - s, hL.of_associated ⟨-1, by simp⟩, ?_, hs⟩
      rw [h2, h3, hι, map_neg, mul_neg, ← neg_mul, ← single_neg]
      rfl

end Knot.Link
