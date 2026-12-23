import Canon.Bridge.Proofs.Lescop.KnotExteriorMinor
import Canon.Lemmas.Alexander.Multivariable

/-!
# The numerator along the line of ones from the order of the closed manifold

When a surgery on a link of two or more components has the vector of ones in the kernel of its
linking matrix, the order of its Alexander module along that line and the Fox minor of a closed
braid of the link agree up to powers of `t - 1`.  With the minor identity of the numerator this
gives the numerator along the line as a unit times the order times brackets.

## Main results

* `Canon.Link.IsAlexanderConwayFunction.exists_line_eq_pow_bracket_mul`.
-/

noncomputable section

open AddMonoidAlgebra

namespace Lescop

/-- The bracket of one is not zero. -/
theorem lineBracket_one_ne_zero : lineBracket 1 ≠ 0 := by
  rw [lineBracket, sub_ne_zero]
  exact fun h => by
    have h1 := (AddMonoidAlgebra.single_left_inj one_ne_zero).1 h
    norm_num at h1

/-- The variable less one is a bracket, up to a monomial. -/
theorem castHom_single_one_sub_one :
    mapDomainRingHom ℤ (Int.castAddHom ℚ) (single 1 1 - 1 : AddMonoidAlgebra ℤ ℤ) =
      single (1 / 2) 1 * lineBracket 1 := by
  rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, lineBracket, mul_sub,
    single_mul_single, single_mul_single, one_mul, ← sub_eq_add_neg, sub_self, ← one_def]
  norm_num

/-- A minor identity and an identity of the order along the line give the sum as the order times
brackets. -/
theorem exists_eq_pow_lineBracket_mul {n : ℕ} {Δ D : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Associated ((single 1 1 - 1) ^ (n + 2) * Δ) ((single 1 1 - 1) * D))
    {X : AddMonoidAlgebra ℤ ℚ} {s : ℚ} {ε : ℤˣ}
    (hX : X * lineBracket 1 =
      (ε : ℤ) • (single s 1 * mapDomainRingHom ℤ (Int.castAddHom ℚ) D)) :
    ∃ (S : ℚ) (σ : ℤˣ), X = (σ : ℤ) • (single S 1 * lineBracket 1 ^ n *
      mapDomainRingHom ℤ (Int.castAddHom ℚ) Δ) := by
  obtain ⟨U, hU⟩ := hΔ
  obtain ⟨z, τ, hz⟩ : ∃ (z : ℤ) (τ : ℤˣ), (U : AddMonoidAlgebra ℤ ℤ) = single z (τ : ℤ) := by
    obtain ⟨z, h | h⟩ := AddMonoidAlgebra.int_isUnit_iff.1 U.isUnit
    · exact ⟨z, 1, by simpa using h⟩
    · exact ⟨z, -1, by simpa using h⟩
  set T := mapDomainRingHom ℤ (Int.castAddHom ℚ)
  have h := congrArg T hU
  rw [map_mul, map_mul, map_mul, map_pow, castHom_single_one_sub_one, hz, mul_pow, single_pow,
    one_pow] at h
  set B := lineBracket 1
  have hT : T (single z (τ : ℤ)) = (τ : ℤ) • single (z : ℚ) 1 := by
    rw [mapDomainRingHom_apply, mapDomain_single, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [hT] at h
  refine ⟨s + -(1 / 2 : ℚ) + (n + 2) • (1 / 2 : ℚ) + z, ε * τ, ?_⟩
  refine mul_right_cancel₀ (mul_ne_zero lineBracket_one_ne_zero lineBracket_one_ne_zero) ?_
  have h1 : single (-(1 / 2 : ℚ)) (1 : ℤ) * single (1 / 2) 1 = (1 : AddMonoidAlgebra ℤ ℚ) := by
    rw [single_mul_single, neg_add_cancel, one_mul, one_def]
  have h2 : (single (s + -(1 / 2 : ℚ) + (n + 2) • (1 / 2 : ℚ) + z) 1 : AddMonoidAlgebra ℤ ℚ) =
      single s 1 * single (-(1 / 2)) 1 * single ((n + 2) • (1 / 2 : ℚ)) 1 * single (z : ℚ) 1 := by
    simp only [single_mul_single, one_mul]
  rw [Units.val_mul, h2, zsmul_eq_mul, Int.cast_mul]
  rw [zsmul_eq_mul] at h hX
  calc X * (B * B) = X * B * B * (single (-(1 / 2 : ℚ)) 1 * single (1 / 2) 1) := by
        rw [h1, mul_one, mul_assoc]
    _ = (((ε : ℤ) : AddMonoidAlgebra ℤ ℚ) * single s 1 * single (-(1 / 2 : ℚ)) 1) *
        (single (1 / 2) 1 * B * T D) := by
        rw [hX]; ring
    _ = _ := by
        rw [← h]; ring

end Lescop

namespace Canon.Link

open Lescop

variable {M : Link} {p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)}
  {φ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {N : ℕ} {w : BraidWord (N + 1)}
  {c : Fin (N + 1) → Fin M.numComponents}

/-- **The numerator along the line of ones.**  If the order along the line times
`(t - 1) ^ (n + 2)` is `t - 1` times the minor of a labelled closed braid of a link of several
components, then the numerator along the line is, up to sign and monomial, `n` brackets times
that order. -/
theorem IsAlexanderConwayFunction.exists_line_eq_pow_bracket_mul
    (hp : M.IsAlexanderConwayFunction (alexanderConwayValue p))
    (hc : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) ⟨M, φ, hφ⟩ c)
    (hM : M.numComponents ≠ 1) {n : ℕ} {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Associated ((single 1 1 - 1) ^ (n + 2) * Δ)
      ((single 1 1 - 1) * (Alexander.multiMatrix (_root_.Braid.artinRelator w)
        (FreeGroup.lift fun _ => Multiplicative.ofAdd (-1 : ℤ))).adjugate
          (Fin.last N) (Fin.last N))) :
    ∃ (S : ℚ) (σ : ℤˣ), mapDomain (fun v => ∑ i, v i) p =
      (σ : ℤ) • (single S 1 * lineBracket 1 ^ n *
        mapDomainRingHom ℤ (Int.castAddHom ℚ) Δ) := by
  obtain ⟨s, h⟩ := hp.exists_mapDomain_mul_eq_adjugate hc fun _ => 1
  simp only [Int.cast_one, mul_one, if_neg hM] at h
  exact exists_eq_pow_lineBracket_mul (ε := (-1) ^ N) hΔ (by simpa using h)

end Canon.Link

end
