/-
Proof of the topological invariance of the DAHA-Jones polynomials of torus knots.
-/
import Canon.DAHA.TypeA.Statements
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.DAHA.TypeA.TorusWord
import Canon.Lemmas.DAHA.TypeA.WeightWord

/-!
# DAHA-Jones polynomials of torus knots

The proof of `DAHA.TypeA.weightJonesValue_torusKnot_invariant`.
-/

noncomputable section

open MvPolynomial Matrix

namespace DAHA.TypeA

/-- Topological invariance of the DAHA-Jones polynomials and superpolynomials of torus knots on
the weight lattice of `A_n`, for the colour `ω_1`.

Route: Cherednik's symmetries and a stable form of the Demazure–Lusztig operators. The evaluation is
fixed by its rules on the generators (`DAHA.TypeA.eq_evaluation`), so it does not see the reflection
`T_i ↦ T_(N-i)`, `X_1 ↦ X_N⁻¹` or the anti-involution `X_1 ↦ Y_1⁻¹`
(`DAHA.TypeA.evaluation_reflectHom`, `DAHA.TypeA.evaluation_reverseHom`); with the braid relation of
`τ₊`, `τ₋` (`DAHA.TypeA.scalarTauWord_braid`) and a normal form for braided words
(`DAHA.TypeA.eq_of_modularImage_column`) the value of a word depends only on its first column up to
sign and exchange of the entries. A positive word carries `X_1` to a word in `X_1`, `Y_1`; on
polynomials in `X_1` and the coefficients of `∏ (1 - t X_j z) / (1 - X_j z)` the operator of `Y_1`
does not depend on the rank (`DAHA.TypeA.realize_stableY`), which gives one polynomial in `q`, `t`,
`a = t^N` with constant term `1` (`DAHA.TypeA.evaluation_letterProd`,
`DAHA.TypeA.constantCoeff_stableWord`), the constant `1` for the unknots
(`DAHA.TypeA.stableWord_eq_one`). The Macdonald polynomial of one box is the sum of the variables
(`DAHA.TypeA.isMacdonaldPolynomial_box_iff`). Departure from the sources: the stable limit of the
operators of torus knots, their matrix coefficients with the norm and evaluation formulas of
Macdonald polynomials, the elliptic Hall algebra and the Poincaré–Birkhoff–Witt theorem are not
used; the kernel of the action of words is found from the values themselves, as a word outside `±1`
has a conjugate of the type of a torus knot. -/
theorem weightJonesValue_torusKnot_invariant_proved :
    ∀ (u v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ),
    (u : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) →
    (v : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) →
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let q : ℕ → Kˣ := fun n => u ^ (2 * (n + 1))
    let box := YoungDiagram.ofRowLens [1]
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))
    Function.Surjective modularImage ∧
    (∀ n, 1 ≤ n → ∀ g, weightTauWord n u v g = 1 → modularImage g = 1 ∨ modularImage g = -1) ∧
    (∀ n, 1 ≤ n → ∃! P, IsMacdonaldPolynomial (n := n) (q n) v box P) ∧
    ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
      ∃ (J : ℕ → K) (J' : ℕ → MvPolynomial (Fin 2) ℤ),
        (∀ n, 1 ≤ n → (∀ P, IsMacdonaldPolynomial (n := n) (q n) v box P → evalRho v P ≠ 0) ∧
          ∀ F, (IsWeightJonesPolynomial n u v r s box F ↔ F = J n) ∧
            (IsWeightJonesPolynomial n u v s r box F ↔ F = J n)) ∧
        (∀ n, 1 ≤ n → coeff 0 (J' n) = 1) ∧
        (r = 1 ∨ s = 1 → ∀ n, 1 ≤ n → J' n = 1) ∧
        (∀ n, 1 ≤ n → ∀ p, IsTildeNormalization u v (2 * (n + 1)) (J n) p ↔ p = J' n) ∧
        (∃! HD, IsSuperpolynomial 1 J' HD) ∧
        ∀ HD, IsSuperpolynomial 1 J' HD → ∀ (l : ℕ) (k : ℤ), k < 0 → (HD.coeff l).coeff k = 0 := by
  intro u v hu hv K q box
  have hv2 : (v : K) ^ 2 ≠ 1 := sq_ne_one hv
  have hm : ∀ n : ℕ, 0 < 2 * (n + 1) := fun n => by omega
  have hbox : ∀ n, ∀ P : Laurent K n,
      IsMacdonaldPolynomial (q n) v box P ↔ P = variableSum K n := by
    refine fun n => isMacdonaldPolynomial_box_iff (q n) v box ?_ ?_ fun j hj => ?_
    · refine le_antisymm (not_lt.1 fun h => ?_) ?_
      · have := (YoungDiagram.mem_iff_lt_colLen (μ := box) (i := 1) (j := 0)).2 h
        simp [box, YoungDiagram.mem_ofRowLens] at this
      · exact (YoungDiagram.mem_iff_lt_colLen (μ := box) (i := 0) (j := 0)).1 (by
          simp [box, YoungDiagram.mem_ofRowLens])
    · exact YoungDiagram.rowLen_ofRowLens (⟨0, by simp⟩ : Fin [1].length)
    · by_contra h
      have := (YoungDiagram.mem_iff_lt_rowLen (μ := box) (i := j) (j := 0)).2 (Nat.pos_of_ne_zero h)
      simp [box, YoungDiagram.mem_ofRowLens] at this
      omega
  have hne : ∀ n, evalRho v (variableSum K n) ≠ 0 := fun n => by
    have h : evalRho v (variableSum K n) = ((v ^ (-(n : ℤ)) : Kˣ) : K) *
        ∑ j : Fin (n + 1), ((v : K) ^ 2) ^ (j : ℕ) := by
      rw [variableSum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply, neg_add_eq_sub]
    rw [h]
    exact mul_ne_zero (Units.ne_zero _) (sum_sq_pow_ne_zero hv n)
  have hsub : ∀ n (R : MvPolynomial (Fin 3) ℤ),
      eval₂ (Int.castRingHom K) ![(q n : K), (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)] R =
        eval₂ (Int.castRingHom K) ![(q n : K), (v : K) ^ 2]
          (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)] R) := fun n R => by
    refine RingHom.congr_fun (f := eval₂Hom _ _)
      (g := (eval₂Hom (Int.castRingHom K) ![(q n : K), (v : K) ^ 2]).comp
        (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)]).toRingHom) ?_ R
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp
  have hcoeff : ∀ n (R : MvPolynomial (Fin 3) ℤ), constantCoeff R = 1 →
      coeff 0 (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)] R) = 1 :=
    fun n R hR => by
    rw [← constantCoeff_eq]
    refine Eq.trans (RingHom.congr_fun (f := constantCoeff.comp (aeval _).toRingHom)
      (g := constantCoeff) ?_ R) hR
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp
  have hval : ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
      ∃ R : MvPolynomial (Fin 3) ℤ, constantCoeff R = 1 ∧ (r = 1 ∨ s = 1 → R = 1) ∧
        ∀ n (g : FreeGroup (Fin 2)),
        ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
            ({((r : ℤ), (s : ℤ)), (-(r : ℤ), -(s : ℤ)), ((s : ℤ), (r : ℤ)),
              (-(s : ℤ), -(r : ℤ))} : Set (ℤ × ℤ)) →
          weightEvaluation n u v
              (weightTauWord n u v g (toWeight n u v (scaledOfLaurent (variableSum K n)))) /
              evalRho v (variableSum K n) =
            ((u ^ (-((n : ℤ) * (r * s))) * v ^ (-((n : ℤ) * (r + s - 1))) : Kˣ) : K) *
              eval₂ (Int.castRingHom K) ![(q n : K), (v : K) ^ 2]
                (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)] R) := by
    intro r s hr hs hco
    obtain ⟨w, hw, hR⟩ := exists_stableWord_evaluation_word r s hr hco
    refine ⟨stableWord w, constantCoeff_stableWord w, fun h => stableWord_eq_one (hw h),
      fun n g hg => ?_⟩
    rw [weightQuotient_variableSum hv2 (hne n),
      hR n (q n) (u ^ 2) v (u ^ n) hv2 (by rw [← pow_add, ← pow_add]; congr 1; omega) g hg,
      ← hsub, ← mul_assoc, ← Units.val_mul]
    congr 2
    rw [mul_left_comm, ← zpow_natCast, ← zpow_natCast v n, ← zpow_mul, ← zpow_add]
    congr 2 <;> ring
  refine ⟨modularImage_surjective, fun n hn g hg => ?_,
    fun n _ => ⟨variableSum K n, (hbox n _).2 rfl, fun P hP => (hbox n P).1 hP⟩,
    fun r s hr hs hco => ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    obtain ⟨H, hH⟩ := exists_conjugate_column_pos _ hcon.1 hcon.2
    obtain ⟨h, rfl⟩ := modularImage_surjective H
    have hg' : weightTauWord n u v (h * g * h⁻¹) = 1 := by
      rw [map_mul, map_mul, hg, mul_one, map_inv, mul_inv_cancel]
    rw [← map_inv, ← map_mul, ← map_mul] at hH
    set M := modularImage (h * g * h⁻¹)
    have hr : 0 < (M.1 0 0).natAbs := Int.natAbs_pos.2 (left_ne_zero_of_mul hH.ne')
    have hs : 0 < (M.1 1 0).natAbs := Int.natAbs_pos.2 (right_ne_zero_of_mul hH.ne')
    have hco : (M.1 0 0).natAbs.Coprime (M.1 1 0).natAbs := by
      refine Int.isCoprime_iff_gcd_eq_one.1 ⟨M.1 1 1, -M.1 0 1, ?_⟩
      have hd := M.2
      rw [Matrix.det_fin_two] at hd
      linear_combination hd
    obtain ⟨R, hR0, -, hR⟩ := hval _ _ hr hs hco
    have hmem : (M.1 0 0, M.1 1 0) ∈
        ({(((M.1 0 0).natAbs : ℤ), ((M.1 1 0).natAbs : ℤ)),
          (-((M.1 0 0).natAbs : ℤ), -((M.1 1 0).natAbs : ℤ)),
          (((M.1 1 0).natAbs : ℤ), ((M.1 0 0).natAbs : ℤ)),
          (-((M.1 1 0).natAbs : ℤ), -((M.1 0 0).natAbs : ℤ))} : Set (ℤ × ℤ)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Int.natCast_natAbs]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(abs_of_pos h1).symm, (abs_of_pos h2).symm⟩
      · exact Or.inr (Or.inl (by simp [abs_of_neg h1, abs_of_neg h2]))
    have h1 := hR n _ hmem
    have hone : weightEvaluation n u v (weightTauWord n u v (h * g * h⁻¹)
        (toWeight n u v (scaledOfLaurent (variableSum K n)))) / evalRho v (variableSum K n) =
          1 := by
      have h' := weightQuotient_variableSum (u := u) hv2 (hne n) 1
      rw [map_one] at h'
      have hX := evaluation_xUnit_mul (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v) 1
      rw [mul_one, evaluation_one, mul_one] at hX
      rw [hg', h', map_one, AlgEquiv.one_apply, hX, ← Units.val_mul,
        ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [hone] at h1
    have h2 := monomial_factor_unique hu hv (hm n) (a := 0) (b := 0) (p := 1) (coeff_zero_one)
      (hcoeff n R hR0) (Eq.trans (by simp) h1)
    have : (0 : ℤ) < (n : ℤ) * ((M.1 0 0).natAbs * (M.1 1 0).natAbs) :=
      mul_pos (by exact_mod_cast hn) (mul_pos (by exact_mod_cast hr) (by exact_mod_cast hs))
    linarith [h2.1]
  obtain ⟨R, hR0, hR1, hR⟩ := hval r s hr hs hco
  set J' : ℕ → MvPolynomial (Fin 2) ℤ := fun n =>
    aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)] R
  have hex : ∀ a b : ℤ, IsCoprime a b → ∃ g, IsTorusKnotWord a b g := fun a b h => by
    obtain ⟨M, ha, hb⟩ := h.exists_SL2_col 0
    obtain ⟨g, rfl⟩ := modularImage_surjective M
    exact ⟨g, Or.inl ⟨ha, hb⟩⟩
  have hrs : IsCoprime (r : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hco
  have hw : ∀ g : FreeGroup (Fin 2), IsTorusKnotWord r s g ∨ IsTorusKnotWord s r g →
      ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
        ({((r : ℤ), (s : ℤ)), (-(r : ℤ), -(s : ℤ)), ((s : ℤ), (r : ℤ)),
          (-(s : ℤ), -(r : ℤ))} : Set (ℤ × ℤ)) := fun g hg => by
    simp only [IsTorusKnotWord] at hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  refine ⟨fun n => ((u ^ (-((n : ℤ) * (r * s))) * v ^ (-((n : ℤ) * (r + s - 1))) : Kˣ) : K) *
    eval₂ (Int.castRingHom K) ![(q n : K), (v : K) ^ 2] (J' n), J', fun n _ => ?_,
    fun n _ => hcoeff n R hR0, fun h n _ => by simp only [J', hR1 h, map_one],
    fun n _ p => ⟨?_, fun h => h ▸
      ⟨hm n, algebraicIndependent_of_injective (eval₂Hom_variables_injective hu hv),
        (hcoeff n R hR0).trans_ne one_ne_zero, _, _, rfl⟩⟩, ?_⟩
  · refine ⟨fun P hP => (hbox n P).1 hP ▸ hne n, fun F => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · rintro ⟨P, g, hP, -, hg, rfl⟩
      obtain rfl := (hbox n P).1 hP
      exact hR n g (hw g (Or.inl hg))
    · rintro rfl
      obtain ⟨g, hg⟩ := hex _ _ hrs
      exact ⟨variableSum K n, g, (hbox n _).2 rfl, hne n, hg, hR n g (hw g (Or.inl hg))⟩
    · rintro ⟨P, g, hP, -, hg, rfl⟩
      obtain rfl := (hbox n P).1 hP
      exact hR n g (hw g (Or.inr hg))
    · rintro rfl
      obtain ⟨g, hg⟩ := hex _ _ hrs.symm
      exact ⟨variableSum K n, g, (hbox n _).2 rfl, hne n, hg, hR n g (hw g (Or.inr hg))⟩
  · rintro ⟨-, -, hp, a, b, h⟩
    exact (monomial_factor_unique_of_ne_zero hu hv (hm n)
      ((hcoeff n R hR0).trans_ne one_ne_zero) hp h).2.2.symm
  set Ψ : MvPolynomial (Fin 3) ℤ →+* Polynomial (LaurentPolynomial (Polynomial ℤ)) :=
    eval₂Hom (S₁ := Polynomial (LaurentPolynomial (Polynomial ℤ)))
      (Int.castRingHom (Polynomial (LaurentPolynomial (Polynomial ℤ))))
      ![Polynomial.C (LaurentPolynomial.C Polynomial.X),
      Polynomial.C (LaurentPolynomial.T 1), -Polynomial.X]
  have hΨ : ∀ n : ℕ, (Ψ R).eval (-LaurentPolynomial.T ((n : ℤ) + 1)) = qtToLaurent (J' n) :=
    fun n => by
    refine RingHom.congr_fun (f := (Polynomial.evalRingHom _).comp Ψ)
      (g := qtToLaurent.comp
        (aeval ![X 0, X 1, (X 1 : MvPolynomial (Fin 2) ℤ) ^ (n + 1)]).toRingHom) ?_ R
    exact MvPolynomial.ringHom_ext (fun r => by simp [Ψ, qtToLaurent]) fun i => by
      fin_cases i <;> simp [Ψ, qtToLaurent, LaurentPolynomial.T_pow]
  have huniq : ∀ HD, IsSuperpolynomial 1 J' HD → HD = Ψ R := by
    rintro HD ⟨_, _, _, hHD⟩
    exact eq_of_eval_rank fun n hn => (hHD n hn).1.trans (hΨ n).symm
  obtain ⟨g, hg⟩ := hex _ _ hrs
  refine ⟨⟨Ψ R, ⟨r, s, box, fun n _ => ⟨hΨ n, ⟨u, v, _, hu, hv,
    ⟨variableSum K n, g, (hbox n _).2 rfl, hne n, hg, hR n g (hw g (Or.inl hg))⟩,
    ⟨hm n, algebraicIndependent_of_injective (eval₂Hom_variables_injective hu hv),
      (hcoeff n R hR0).trans_ne one_ne_zero, _, _, rfl⟩⟩⟩⟩, huniq⟩, fun HD hHD l k hk => ?_⟩
  rw [huniq HD hHD]
  obtain ⟨f, hf⟩ : ∃ f, Polynomial.mapRingHom (Polynomial.toLaurent (R := Polynomial ℤ)) f = Ψ R :=
    by
      set Φ : MvPolynomial (Fin 3) ℤ →+* Polynomial (Polynomial (Polynomial ℤ)) :=
        eval₂Hom (S₁ := Polynomial (Polynomial (Polynomial ℤ)))
          (Int.castRingHom (Polynomial (Polynomial (Polynomial ℤ))))
          ![Polynomial.C (Polynomial.C Polynomial.X), Polynomial.C Polynomial.X, -Polynomial.X]
      refine ⟨Φ R, RingHom.congr_fun (f := (Polynomial.mapRingHom _).comp Φ) (g := Ψ) ?_ R⟩
      refine MvPolynomial.ringHom_ext (fun r => by simp [Φ, Ψ]) fun i => ?_
      fin_cases i <;> simp [Φ, Ψ]
  rw [← hf, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent, Finset.mem_map]
  rintro ⟨j, -, hj⟩
  simp at hj
  omega

end DAHA.TypeA
