/-
The crossing in one stack chart.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CapUniversal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.Crossing
import Canon.Lemmas.RingTheory.PrincipalUnion

/-!
# The crossing in one stack chart

Over the polynomial ring `P` of a stack chart let `r` be the equation of the cap at `a`.  The pairs
of chains of this chart related by the crossing at `a` are the points of
`P[U] ⧸ (r (U - X a))`: in the affine line over the chart the crossing is the union of the two
divisors `U = X a`, the diagonal, and `r = 0`, the locus over the correspondence of the cap, and
each equation is regular on the other divisor.  So the results on unions of principal divisors
give the extension `O_V → O_Z → O_Δ` and the two Tor groups of `O_Z` with `O_X`.

## Main result

* `CautisKamnitzer.exists_crossingChart`
-/

noncomputable section

namespace CautisKamnitzer

open MvPolynomial

variable {N n a : ℕ}

/-- **The crossing in one stack chart**: with `r` the equation of the cap at `a` and `U` a further
variable, the related pairs are the roots of `r (U - X a)`, and the two factors meet properly. -/
theorem exists_crossingChart (w : ℕ → Fin 2) (hn : n ≤ N) (ha : a + 2 ≤ n)
    {L : Chain (MvPolynomial (Fin n) ℂ) N n} (hL : IsStackUniversal w hn L)
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) L (X i)) :
    ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧
      IsSMulRegular (Polynomial (MvPolynomial (Fin n) ℂ) ⧸ Ideal.span {Polynomial.C r})
        (Polynomial.X - Polynomial.C (X (R := ℂ) (⟨a, by omega⟩ : Fin n))) ∧
      IsSMulRegular (Polynomial (MvPolynomial (Fin n) ℂ) ⧸
        Ideal.span {Polynomial.X - Polynomial.C (X (R := ℂ) (⟨a, by omega⟩ : Fin n))}) (Polynomial.C r) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
        (((L.map φ.toRingHom).member (a + 2)).map (shift A N) ≤ (L.map φ.toRingHom).member a ↔
          φ r = 0) ∧
        ∀ u : A, (∃ L' : Chain A N n, Chain.CrossRel a (L.map φ.toRingHom) L' ∧
            IsStepCoord w (show a < N by omega) L' u) ↔
          Polynomial.eval₂ φ.toRingHom u
            (Polynomial.C r * (Polynomial.X - Polynomial.C (X (R := ℂ) (⟨a, by omega⟩ : Fin n)))) = 0 := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin n) ℂ),
      (L.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) M₀ := by
    obtain ⟨M₀, h, -⟩ := hX ⟨a, by omega⟩
    exact ⟨M₀, h⟩
  obtain ⟨M, s, hs, hcap⟩ := exists_capPolynomial w hn ha hL hX
  let x₁ : MvPolynomial (Fin n) ℂ := X ⟨a + 1, by omega⟩
  let r := capEquation w (show a < N by omega) M₀ x₁
  have hmap : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
      φ r = capEquation w (show a < N by omega) (M₀.map φ.toRingHom) (φ x₁) := fun A _ _ φ => by
    have hs (c : Fin 2) (t : MvPolynomial (Fin n) ℂ) :
        φ (Chain.stepValues (w (a + 1)) t c) = Chain.stepValues (w (a + 1)) (φ t) c := by
      simp only [Chain.stepValues]
      split_ifs <;> simp
    simp only [r, capEquation, map_sub, map_mul, hs, capEntry_map φ.toRingHom]
    rfl
  have hiff : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A),
      ((L.map φ.toRingHom).member (a + 2)).map (shift A N) ≤ (L.map φ.toRingHom).member a ↔
        φ r = 0 := fun A _ _ φ => by
    rw [hmap]
    exact Chain.map_shift_member_le_iff_capEquation (hn := hn) (hL.1.map φ.toRingHom) ha
      (hM₀.coordMap φ.toRingHom) ((hX ⟨a + 1, by omega⟩).map φ.toRingHom)
  have hr : r ≠ 0 := by
    intro h0
    -- the point with `X (a+1)` chosen off the zero set
    have hpt : ∀ v : Fin n → ℂ, aeval v (capEquation w (show a < N by omega) M x₁) = 0 := fun v =>
      (hcap ℂ (aeval v)).1 ((hiff ℂ (aeval v)).2 (by rw [h0, map_zero]))
    let v (c : ℂ) : Fin n → ℂ := fun i => if (i : ℕ) = a + 1 then c else 0
    have hsv : ∀ c, aeval (v c) (capEntry w (show a < N by omega) M) =
        aeval (fun _ : Fin a => (0 : ℂ)) s := fun c => by
      rw [hs, aeval_rename]
      congr 2
      funext i
      exact if_neg (by simp only [Fin.val_castLE]; omega)
    have hxv : ∀ c, aeval (v c) x₁ = c := fun c => by simp [x₁, v]
    rcases eq_or_ne (w (a + 1)) (w a) with hw | hw
    · have := hpt (v 0)
      rw [capEquation_of_eq hw, map_sub, map_mul, map_one, hxv, zero_mul, sub_zero] at this
      exact one_ne_zero this
    · have h1 := hpt (v 1)
      have h2 := hpt (v 0)
      rw [capEquation_of_ne hw, map_sub, hxv, hsv] at h1 h2
      exact one_ne_zero ((sub_eq_zero.1 h1).trans (sub_eq_zero.1 h2).symm)
  refine ⟨r, hr, Polynomial.isSMulRegular_quotient_C_X_sub_C _ _,
    Polynomial.isSMulRegular_quotient_X_sub_C_C (.of_right_eq_zero_of_smul fun x hx =>
      (mul_eq_zero.1 hx).resolve_left hr) _, fun A _ _ φ => ⟨hiff A φ, fun u => ?_⟩⟩
  rw [Chain.exists_crossRel_iff (hn := hn) (hL.1.map φ.toRingHom) ha
    (hM₀.coordMap φ.toRingHom) ((hX ⟨a, by omega⟩).map φ.toRingHom)
    ((hX ⟨a + 1, by omega⟩).map φ.toRingHom) u, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_comm]
  exact Iff.of_eq (congrArg (fun y => y * _ = 0) (hmap A φ).symm)

end CautisKamnitzer
