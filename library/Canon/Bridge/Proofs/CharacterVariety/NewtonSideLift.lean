import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Bridge.Proofs.CharacterVariety.CurveOfIdeal
import Canon.Bridge.Proofs.CharacterVariety.EigenvaluePoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.Exterior

/-!
# A side of the Newton polygon gives a lifted ideal point of characters

For a group marked by the fundamental group of a torus, the pair of the images of the longitude
and the meridian has its A-polynomial, and a side of its Newton polygon gives an ideal point of a
curve of characters, with a lift, at which the peripheral elements of regular trace are the powers
of the class of the slope of the side, and over it the eigenvalues give a zero of the polynomial
on the side.

## Main result

* `CharacterVariety.exists_isLift_of_marked_isNewtonSide`.
-/

noncomputable section

open Canon (Torus torusBaseClass)

namespace CharacterVariety

/-- Two straight loops of the torus with the same class have the same pairs of integers. -/
theorem torusBaseClass_inj {p q p' q' : ℤ} (h : torusBaseClass p q = torusBaseClass p' q') :
    p = p' ∧ q = q' := by
  have h1 : torusBaseClass (p + -p') (q + -q') = 1 := by
    rw [← Canon.torusBaseClass_mul, Canon.torusBaseClass_neg, h, mul_inv_cancel]
  obtain ⟨hp, hq⟩ := Canon.CharacterVariety.torusBaseClass_eq_one_iff.1 h1
  omega

/-- A side of the Newton polygon of an A-polynomial of a pair of elements marked by a torus gives
an ideal point of a curve of characters with a lift, at which the peripheral elements of regular
trace are the powers of the class of coprime integers `(p, q)` in the direction of the side, and
a zero of the polynomial over that point at which the monomials at the ends of the side are the
largest. -/
theorem exists_isLift_of_marked_isNewtonSide.{w} {G : Type w} [Group G] [Group.FG G]
    (ι : FundamentalGroup Torus 1 →* G)
    {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsAPolynomial G (ι (torusBaseClass 0 1)) (ι (torusBaseClass 1 0)) A) {u v : ℤ × ℤ}
    (h : A.IsNewtonSide u v) :
    ∃ (p q : ℤ) (C : AlgebraicSet.Curve (characterCoordinateRing G))
      (x' : AlgebraicSet.Place ℂ C.functionField) (D : AlgebraicSet.Curve (coordinateRing G))
      (y : AlgebraicSet.Place ℂ D.functionField),
      IsCoprime p q ∧ q * (v.2 - u.2) = p * (v.1 - u.1) ∧ C.IsIdealPoint x' ∧ IsLift D y C x' ∧
      (∀ g, curveTrace C (ι g) ∈ x'.ring ↔ ∃ n : ℤ, torusBaseClass p q ^ n = g) ∧
      (∀ i j : ℤ, curveTrace C (ι (torusBaseClass 0 1) ^ i * ι (torusBaseClass 1 0) ^ j) ∈ x'.ring ↔
        i * (v.2 - u.2) = j * (v.1 - u.1)) ∧
      ∃ (L : Type w) (_ : Field L) (φ : C.functionField →+* L) (O : ValuationSubring L) (l m : L),
        O.comap φ = x'.ring ∧ l ≠ 0 ∧ m ≠ 0 ∧ MvPolynomial.aeval ![l, m] A = 0 ∧
          (∀ i j : ℤ, φ (curveTrace C (ι (torusBaseClass 0 1) ^ i * ι (torusBaseClass 1 0) ^ j)) =
            l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹) ∧
          ∀ e ∈ A.support, l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2) ∈ O ∧
            l ^ ((e 0 : ℤ) - v.1) * m ^ ((e 1 : ℤ) - v.2) ∈ O := by
  obtain ⟨B, hB, hside⟩ := hA.exists_isAPolynomialOf_isNewtonSide h
  obtain ⟨p, q, ⟨huv, hpq, hsl⟩, Q, hQ, y₀, P, hP, x, hlift, -, hpole, hgen⟩ :=
    Canon.CharacterVariety.exists_isLift_of_marking ⟨Homeomorph.refl Torus⟩ ι
      (MulEquiv.refl _) (s := 1) (Or.inl rfl)
      (A := B) (by simpa using hB) hside
  simp only [MulEquiv.refl_apply] at hgen
  obtain ⟨C, x', e, hx', hmem, he⟩ := exists_curve_isIdealPoint hlift.isIdealPoint
  have htr : ∀ γ : G, curveTrace C γ ∈ x'.ring ↔ Canon.CharacterVariety.IsRegularAt P x
      (Canon.CharacterVariety.regularTraceFunction G γ) := fun γ => by
    rw [hmem, he]
    rfl
  obtain ⟨D, y, hy⟩ := exists_isLift_of_isIdealPoint C x' hx'
  -- the class of slope `p / q` has regular trace
  obtain ⟨c, hc, hcreg, -, -⟩ := Canon.CharacterVariety.exists_primitive_isRegularAt
    ⟨Homeomorph.refl Torus⟩ ι hlift.isIdealPoint hpole
  obtain ⟨m, hm⟩ := hgen c hcreg
  obtain ⟨v₀, hv₀⟩ := hlift.exists_fixed_of_isRegularAt hcreg
  let S : Subgroup (FundamentalGroup Torus 1) :=
    (MulAction.stabilizer _ v₀).comap
      ((Canon.CharacterVariety.tautologicalRepresentation Q).comp ι)
  have hcS : c ∈ S := hv₀
  have hbase : torusBaseClass p q ∈ S := by
    rcases hc.2 _ m hm with rfl | rfl
    · rwa [← hm, zpow_one] at hcS
    · rw [← hm, zpow_neg_one] at hcS
      exact inv_mem_iff.1 hcS
  have hiff : ∀ g, curveTrace C (ι g) ∈ x'.ring ↔ ∃ n : ℤ, torusBaseClass p q ^ n = g := by
    intro g
    rw [htr]
    exact ⟨hgen g, fun ⟨n, hn⟩ => hn ▸ hlift.isRegularAt_of_fixed (S.zpow_mem hbase n)⟩
  have hij : ∀ i j : ℤ,
      curveTrace C (ι (torusBaseClass 0 1) ^ i * ι (torusBaseClass 1 0) ^ j) ∈ x'.ring ↔
        i * (v.2 - u.2) = j * (v.1 - u.1) := by
    intro i j
    rw [← map_zpow, ← map_zpow, ← map_mul, Canon.torusBaseClass_zpow, Canon.torusBaseClass_zpow,
      Canon.torusBaseClass_mul, hiff]
    simp only [mul_zero, mul_one, zero_add, add_zero, Canon.torusBaseClass_zpow]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨h1, h2⟩ := torusBaseClass_inj hn
      linear_combination n * hsl + (v.1 - u.1) * h1 - (v.2 - u.2) * h2
    · intro hij
      obtain ⟨a, b, hab⟩ := hpq
      have key : i * p = j * q := by
        by_cases h1 : v.1 - u.1 = 0
        · have h2 : v.2 - u.2 ≠ 0 := fun h2 => huv (Prod.ext (by omega) (by omega))
          have hi : i * (v.2 - u.2) = 0 := by rw [hij, h1, mul_zero]
          have hq : q * (v.2 - u.2) = 0 := by rw [hsl, h1, mul_zero]
          simp [(mul_eq_zero.1 hi).resolve_right h2, (mul_eq_zero.1 hq).resolve_right h2]
        · refine mul_right_cancel₀ h1 ?_
          linear_combination (-i) * hsl + q * hij
      refine ⟨a * j + b * i, ?_⟩
      congr 1
      · linear_combination j * hab + b * key
      · linear_combination i * hab - a * key
  refine ⟨p, q, C, x', D, y, hpq, hsl, hx', hy, hiff, hij,
    exists_zero_mem_of_isNewtonSide ?_ hA h hlift e hmem he hij⟩
  exact (show Commute (torusBaseClass 0 1) (torusBaseClass 1 0) from by
    rw [Commute, SemiconjBy, Canon.torusBaseClass_mul, Canon.torusBaseClass_mul,
      add_comm (0 : ℤ) 1, add_comm (1 : ℤ) 0]).map ι

end CharacterVariety
