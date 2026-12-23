/-
Normalised stable polynomials in a = -t^N and their values.
-/
import Canon.DAHA.TypeA.Superpolynomial
import Canon.Lemmas.DAHA.TypeA.RationalParameters

/-!
# Stable polynomials in `a = -t^N`

A polynomial in `a` over `ℤ[q][t, t⁻¹]` whose part free of `a` is in `ℤ[q, t]` with constant term
`1` becomes, at `a = -t^N` for large `N`, a polynomial in `q`, `t` with constant term `1`.  It is
therefore a superpolynomial of its values.

## Main results

* `DAHA.TypeA.exists_normalised_stable`: such a polynomial from its two parts.
* `DAHA.TypeA.exists_qt_eval_rank`: its values in large rank.
-/

noncomputable section

open MvPolynomial LaurentPolynomial

namespace DAHA.TypeA

/-- The map to a field sends `ℤ[q, t]` to its values. -/
theorem eval₂_qtToLaurent {K : Type*} [Field K] (x : K) (y : Kˣ) (p : MvPolynomial (Fin 2) ℤ) :
    LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y (qtToLaurent p) =
      MvPolynomial.eval₂ (Int.castRingHom K) ![x, (y : K)] p := by
  refine RingHom.congr_fun (f := (LaurentPolynomial.eval₂
    (Polynomial.eval₂RingHom (Int.castRingHom K) x) y).comp qtToLaurent) (g := eval₂Hom _ _) ?_ p
  refine MvPolynomial.ringHom_ext (fun r => by simp [qtToLaurent]) fun i => ?_
  fin_cases i <;> simp [qtToLaurent, eval₂_T]

/-- `ℤ[q][t]` inside `ℤ[q, t]`. -/
def nestedToPair : Polynomial (Polynomial ℤ) →+* MvPolynomial (Fin 2) ℤ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

/-- Both ways into `ℤ[q][t, t⁻¹]` agree. -/
theorem qtToLaurent_nestedToPair (f : Polynomial (Polynomial ℤ)) :
    qtToLaurent (nestedToPair f) = Polynomial.toLaurent f := by
  refine RingHom.congr_fun (f := qtToLaurent.comp nestedToPair) (g := Polynomial.toLaurent) ?_ f
  refine Polynomial.ringHom_ext (fun c => ?_) (by simp [qtToLaurent, nestedToPair])
  refine RingHom.congr_fun (f := (qtToLaurent.comp nestedToPair).comp Polynomial.C)
    (g := Polynomial.toLaurent.comp Polynomial.C) ?_ c
  exact Polynomial.ringHom_ext (fun r => by simp [qtToLaurent, nestedToPair])
    (by simp [qtToLaurent, nestedToPair])

/-- Every element of `ℤ[q, t]` comes from `ℤ[q][t]`. -/
theorem nestedToPair_surjective : Function.Surjective nestedToPair := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨Polynomial.C (Polynomial.C r), by simp [nestedToPair]⟩
  | add a b ha hb =>
    obtain ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩ := ha, hb
    exact ⟨f + g, map_add _ _ _⟩
  | mul_X a i ha =>
    obtain ⟨f, rfl⟩ := ha
    fin_cases i
    · exact ⟨f * Polynomial.C Polynomial.X, by simp [nestedToPair]⟩
    · exact ⟨f * Polynomial.X, by simp [nestedToPair]⟩

/-- The constant term of an element of `ℤ[q, t]` in `ℤ[q][t, t⁻¹]`. -/
theorem coeff_qtToLaurent_zero (p : MvPolynomial (Fin 2) ℤ) :
    ((qtToLaurent p).coeff 0).coeff 0 = MvPolynomial.coeff 0 p := by
  obtain ⟨f, rfl⟩ := nestedToPair_surjective p
  rw [qtToLaurent_nestedToPair, ← constantCoeff_eq]
  have h : constantCoeff.comp nestedToPair =
      (Polynomial.constantCoeff : Polynomial ℤ →+* ℤ).comp Polynomial.constantCoeff :=
    Polynomial.ringHom_ext (fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      simp [nestedToPair, Polynomial.hom_eval₂, Polynomial.eval₂_at_zero]
      ) (by simp [nestedToPair])
  refine Eq.trans ?_ (RingHom.congr_fun h f).symm
  rw [coeff_toLaurent, show (0 : ℤ) = (Nat.castEmbedding : ℕ ↪ ℤ) 0 from rfl,
    Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  rfl

/-- A polynomial in `t` has no negative exponents. -/
theorem coeff_qtToLaurent_of_neg (p : MvPolynomial (Fin 2) ℤ) {j : ℤ} (hj : j < 0) :
    (qtToLaurent p).coeff j = 0 := by
  obtain ⟨f, rfl⟩ := nestedToPair_surjective p
  rw [qtToLaurent_nestedToPair, coeff_toLaurent]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => by simp at hk; omega

/-- An element of `ℤ[q][t, t⁻¹]` without negative exponents lies in `ℤ[q, t]`. -/
theorem exists_qtToLaurent_eq {g : LaurentPolynomial (Polynomial ℤ)}
    (h : ∀ j : ℤ, j < 0 → g.coeff j = 0) : ∃ p, qtToLaurent p = g := by
  refine ⟨nestedToPair (∑ j ∈ g.coeff.support,
    Polynomial.C (g.coeff j) * Polynomial.X ^ j.toNat), ?_⟩
  rw [qtToLaurent_nestedToPair, map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single g, Finsupp.sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj0 : 0 ≤ j := not_lt.1 fun hneg => Finsupp.mem_support_iff.1 hj (h j hneg)
  rw [Polynomial.toLaurent_C_mul_X_pow, Int.toNat_of_nonneg hj0, single_eq_C_mul_T]

/-- The values at `a = -t^N` of a normalised polynomial lie in `ℤ[q, t]` with constant term `1`
for large `N`. -/
theorem exists_qt_eval_rank {HD : Polynomial (LaurentPolynomial (Polynomial ℤ))}
    (h0 : ((HD.coeff 0).coeff 0).coeff 0 = 1) (h1 : ∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ p : MvPolynomial (Fin 2) ℤ, MvPolynomial.coeff 0 p = 1 ∧
      HD.eval (-T ((N : ℤ) + 1)) = qtToLaurent p := by
  refine ⟨∑ i ∈ HD.support, ∑ s ∈ (HD.coeff i).coeff.support, s.natAbs, fun N hN => ?_⟩
  have key : ∀ j : ℤ, j ≤ 0 → (HD.eval (-T ((N : ℤ) + 1))).coeff j = (HD.coeff 0).coeff j := by
    intro j hj
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single 0 (fun i hi hne => ?_) fun h => by simp [Polynomial.notMem_support_iff.1 h]]
    · simp
    · have ht : (-T ((N : ℤ) + 1) : LaurentPolynomial (Polynomial ℤ)) ^ i =
          AddMonoidAlgebra.single ((i : ℤ) * ((N : ℤ) + 1)) ((-1) ^ i) := by
        rw [show (-T ((N : ℤ) + 1) : LaurentPolynomial (Polynomial ℤ)) =
            AddMonoidAlgebra.single ((N : ℤ) + 1) (-1) from
          (AddMonoidAlgebra.single_neg _ _).symm, AddMonoidAlgebra.single_pow, nsmul_eq_mul]
      rw [ht, AddMonoidAlgebra.coeff_mul_single_apply]
      refine mul_eq_zero_of_left (Finsupp.notMem_support_iff.1 fun hs => ?_) _
      have h2 : (j - (i : ℤ) * ((N : ℤ) + 1)).natAbs ≤ N := le_trans (le_trans
        (Finset.single_le_sum (fun s _ => Nat.zero_le s.natAbs) hs)
        (Finset.single_le_sum (f := fun i => ∑ s ∈ (HD.coeff i).coeff.support, s.natAbs)
          (fun i _ => Nat.zero_le _) hi)) hN
      have h3 : (1 : ℤ) * ((N : ℤ) + 1) ≤ (i : ℤ) * ((N : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  obtain ⟨p, hp⟩ := exists_qtToLaurent_eq (g := HD.eval (-T ((N : ℤ) + 1)))
    fun j hj => (key j hj.le).trans (h1 j hj)
  refine ⟨p, ?_, hp.symm⟩
  rw [← coeff_qtToLaurent_zero, hp, key 0 le_rfl, h0]

/-- The value of a polynomial in `a` at `-t^(N+1)`. -/
theorem eval₂_neg_pow {K : Type*} [Field K] (x : K) (y : Kˣ)
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (N : ℕ) :
    HD.eval₂ (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y)
        (-(y : K) ^ (N + 1)) =
      LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y
        (HD.eval (-T ((N : ℤ) + 1))) := by
  rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, map_neg, eval₂_T,
    show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Units.val_pow_eq_pow_val]

/-- **A normalised polynomial from its parts**: `HD₀ + a t^(-e) HD₁` at `a = -t^(n+1)`. -/
theorem exists_normalised_stable (HD₀ : MvPolynomial (Fin 2) ℤ) (HD₁ : MvPolynomial (Fin 3) ℤ)
    (e : ℕ) (h : MvPolynomial.coeff 0 HD₀ = 1) :
    ∃ HD : Polynomial (LaurentPolynomial (Polynomial ℤ)),
      (((HD.coeff 0).coeff 0).coeff 0 = 1 ∧ ∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0) ∧
      ∀ (K : Type*) [Field K] (x : K) (y : Kˣ) (n : ℕ),
        HD.eval₂ (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y)
            (-(y : K) ^ (n + 1)) =
          MvPolynomial.eval₂ (Int.castRingHom K) ![x, (y : K)] HD₀ +
            -(y : K) ^ (n + 1) * ((y : K) ^ e)⁻¹ *
              MvPolynomial.eval₂ (Int.castRingHom K) ![x, (y : K), -(y : K) ^ (n + 1)] HD₁ := by
  refine ⟨Polynomial.C (qtToLaurent HD₀) + Polynomial.X * Polynomial.C (T (-(e : ℤ))) *
    eval₂Hom (S₁ := Polynomial (LaurentPolynomial (Polynomial ℤ)))
      (Int.castRingHom (Polynomial (LaurentPolynomial (Polynomial ℤ))))
      ![Polynomial.C (LaurentPolynomial.C Polynomial.X), Polynomial.C (T 1), Polynomial.X] HD₁,
    ?_, fun K _ x y n => ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, mul_assoc, Polynomial.coeff_X_mul_zero,
      add_zero, coeff_qtToLaurent_zero]
    exact ⟨h, fun j hj => coeff_qtToLaurent_of_neg _ hj⟩
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_C, eval₂_qtToLaurent, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, eval₂_T, zpow_neg,
      zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    congr 2
    refine RingHom.congr_fun (f := (Polynomial.eval₂RingHom _ _).comp
      (eval₂Hom (S₁ := Polynomial (LaurentPolynomial (Polynomial ℤ))) _ _))
      (g := eval₂Hom _ _) ?_ HD₁
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
    fin_cases i <;> simp [eval₂_T]

end DAHA.TypeA
