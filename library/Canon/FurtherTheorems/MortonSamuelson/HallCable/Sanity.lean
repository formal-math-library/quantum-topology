
/-
Tests for the three-variable invariants of iterated cables.
-/
import Canon.Lemmas.EllipticHall.HilbertInvariant.Invariant
import Canon.Lemmas.FurtherTheory.EllipticHall.PrincipalValue
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.TrefoilCable
import Canon.FurtherTheorems.MortonSamuelson.HallCable

/-!
# Tests for `FurtherTheorems.MortonSamuelson.HallCable`

For algebraically independent `q` and `t`:

* every sequence of coprime pairs `(m, n)` with `m > 0` and every colour have exactly one invariant;
* without pairs it is the product over the cells of `(t^i - u q^j) / (1 - q^arm t^(leg + 1))`;
* with one cell as colour the sequences of one pair `(m, 1)` and `(m, -1)`, which are unknots, have
  `(u / t)^(m - 1)` and `q^(1 - m)` times the invariant of the unknot;
* the last pair acts first.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall EllipticHall.HallAlgebra SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K} (u : K)

/-- Algebraic independence of the inverse parameters. -/
theorem algebraicIndependent_inv (h : AlgebraicIndependent ℚ ![q, t]) :
    AlgebraicIndependent ℚ ![q⁻¹, t⁻¹] :=
  FurtherTheory.algebraicIndependent_inv_left (FurtherTheory.algebraicIndependent_inv_right h)

/-- Every sequence of coprime pairs `(m, n)` with `m > 0` and every colour have exactly one
invariant. -/
theorem existsUnique_isHallInvariant (h : AlgebraicIndependent ℚ ![q, t]) {xs : List (ℤ × ℤ)}
    (hxs : ∀ x ∈ xs, 0 < x.1 ∧ IsCoprime x.1 x.2) (μ : YoungDiagram) :
    ∃! J, IsHallInvariant q t u xs μ J := by
  lift xs to List Index using fun x hx h0 => (hxs x hx).1.ne' (by rw [h0]; rfl) with ys
  obtain ⟨ρ, hρ, hu⟩ := FurtherTheory.existsUnique_isMacdonaldRepresentation
    (algebraicIndependent_inv h)
  obtain ⟨P, hP, hPu⟩ := existsUnique_isMacdonaldFunction h μ
  have key : ∀ ys : List Index,
      (∀ y ∈ ys, 0 < (y : ℤ × ℤ).1 ∧ IsCoprime (y : ℤ × ℤ).1 (y : ℤ × ℤ).2) →
        ∃! g, IsCableValue q⁻¹ t⁻¹ ys P g := by
    intro ys
    induction ys with
    | nil =>
      refine fun _ => ⟨P, rfl, fun g hg => ?_⟩
      obtain rfl := hg
      rfl
    | cons y ys ih =>
      intro hys
      obtain ⟨hy, hys⟩ := List.forall_mem_cons.1 hys
      obtain ⟨f, hf, hfu⟩ := ih hys
      open SkeinStructure SkeinStructure.Deformation EllipticHall.FixedPoint in
      obtain ⟨φ, hφ, hφu⟩ := existsUnique_isRayMap (t := t⁻¹) hρ.not_root
        (fun k => q ^ k - 1) y hy.1.le
      refine ⟨ρ (φ f) 1, ⟨hy.1, ?_, ρ, φ, f, hρ, ?_, hf, rfl⟩, ?_⟩
      · first
          | exact hy.2
          | exact Int.isCoprime_iff_gcd_eq_one.1 hy.2
      · simpa only [inv_inv] using hφ
      · rintro _ ⟨-, -, ρ', φ', f', hρ', hφ', hf', rfl⟩
        simp only [inv_inv] at hφ'
        obtain rfl := hu ρ' hρ'
        obtain rfl := hφu φ' hφ'
        obtain rfl := hfu f' hf'
        rfl
  obtain ⟨g, hg, hgu⟩ := key ys fun y hy => hxs y (List.mem_map_of_mem hy)
  refine ⟨_, ⟨hxs, ρ, ys, P, g, hρ, rfl, hP, hg, rfl⟩, ?_⟩
  rintro J ⟨-, ρ', ys', P', g', hρ', hys', hP', hg', rfl⟩
  obtain rfl := List.map_injective_iff.2 Subtype.val_injective hys'
  obtain rfl := hPu P' hP'
  rw [hgu g' hg']

/-- There are invariants for these sequences only: the pairs are coprime, with positive first
entries. -/
theorem exists_isHallInvariant_iff (h : AlgebraicIndependent ℚ ![q, t]) (xs : List (ℤ × ℤ))
    (μ : YoungDiagram) :
    (∃ J, IsHallInvariant q t u xs μ J) ↔ ∀ x ∈ xs, 0 < x.1 ∧ IsCoprime x.1 x.2 :=
  ⟨fun ⟨_, hJ⟩ => hJ.1, fun hxs => (existsUnique_isHallInvariant u h hxs μ).exists⟩

omit [CharZero K] in
/-- The value at `u` of the principal specialisation with a variable. -/
theorem eval_principalSpecialization (t u : K) (f : MvPolynomial ℕ K) :
    (principalSpecialization t (Polynomial.X : Polynomial K) f).eval u =
      principalSpecialization t u f := by
  refine DFunLike.congr_fun (f := (Polynomial.aeval u).comp
    (principalSpecialization t (Polynomial.X : Polynomial K)))
    (MvPolynomial.algHom_ext fun m => ?_) f
  simp [principalSpecialization, Polynomial.eval_prod]

/-- The 0-framed unknot: without pairs the invariant is the value of Macdonald's evaluation map at
the Macdonald function, the product over the cells `(i, j)` of
`(t^i - u q^j) / (1 - q^arm t^(leg + 1))`. -/
theorem isHallInvariant_nil_iff (h : AlgebraicIndependent ℚ ![q, t]) (μ : YoungDiagram) (J : K) :
    IsHallInvariant q t u [] μ J ↔ J = ∏ b ∈ μ.cells, (t ^ b.1 - u * q ^ b.2) /
      (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t ^ (μ.colLen b.2 - b.1)) := by
  have key : ∀ J, IsHallInvariant q t u [] μ J → J = ∏ b ∈ μ.cells, (t ^ b.1 - u * q ^ b.2) /
      (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t ^ (μ.colLen b.2 - b.1)) := by
    rintro _ ⟨-, ρ, ys, P, g, -, hys, hP, hg, rfl⟩
    obtain rfl := List.map_eq_nil_iff.1 hys
    obtain rfl := hg
    have e := congrArg (Polynomial.eval u) (FurtherTheory.principalSpecialization_macdonald h hP)
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_principalSpecialization,
      Polynomial.eval_prod] at e
    rw [Finset.prod_div_distrib]
    refine (eq_div_iff (FurtherTheory.integralFormFactor_ne_zero h μ)).2 ?_
    rw [mul_comm]
    refine e.trans (Finset.prod_congr rfl fun b _ => ?_)
    simp [mul_comm]
  refine ⟨key J, ?_⟩
  rintro rfl
  obtain ⟨J, hJ, -⟩ := existsUnique_isHallInvariant u h (xs := []) (by simp) μ
  rwa [← key J hJ]

/-- The cabling of one cell along one pair `x` is `(q - 1) u_x · 1`, for the algebra at the inverse
parameters. -/
theorem isHallInvariant_singleton_iff (h : AlgebraicIndependent ℚ ![q, t]) {μ : YoungDiagram}
    (hμ : μ.cells = {(0, 0)})
    {ρ : nonnegative q⁻¹ t⁻¹ →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation q⁻¹ t⁻¹ ρ) (x : Index) (hx : 0 < (x : ℤ × ℤ).1)
    (hx' : IsCoprime (x : ℤ × ℤ).1 (x : ℤ × ℤ).2) (J : K) :
    IsHallInvariant q t u [(x : ℤ × ℤ)] μ J ↔
      J = principalSpecialization t u ((q - 1) • ρ (nonnegativeU q⁻¹ t⁻¹ x hx.le) 1) := by
  have key : ∀ J, IsHallInvariant q t u [(x : ℤ × ℤ)] μ J →
      J = principalSpecialization t u ((q - 1) • ρ (nonnegativeU q⁻¹ t⁻¹ x hx.le) 1) := by
    rintro _ ⟨-, _, ys, P, g, -, hys, hP, hg, rfl⟩
    obtain rfl : ys = [x] := List.map_injective_iff.2 Subtype.val_injective hys
    obtain ⟨-, -, ρ', φ, _, hρ', hφ, rfl, rfl⟩ := hg
    obtain rfl := (FurtherTheory.existsUnique_isMacdonaldRepresentation
      (algebraicIndependent_inv h)).unique hρ hρ'
    simp only [inv_inv] at hφ
    have e : φ (powerSum K 1) = (q - 1) • nonnegativeU q⁻¹ t⁻¹ x hx.le := by
      refine Subtype.ext ((hφ 1 one_pos).trans ?_)
      rw [Subalgebra.coe_smul, coe_nonnegativeU hρ.not_root]
      simp [scale]
    rw [FixedPoint.isMacdonaldFunction_box_eq hμ hP, e, map_smul, LinearMap.smul_apply]
  refine ⟨key J, ?_⟩
  rintro rfl
  obtain ⟨J, hJ, -⟩ := existsUnique_isHallInvariant u h (xs := [x]) (by simp [hx, hx']) μ
  rwa [← key J hJ]

/-- The sequences of one pair `(n + 1, 1)` and `(n + 1, -1)` are unknots with other framings: for
one cell the invariants are `(u / t)^n` and `q^(-n)` times that of the 0-framed unknot,
`(1 - u) / (1 - t)`. -/
theorem isHallInvariant_unknot (h : AlgebraicIndependent ℚ ![q, t]) {μ : YoungDiagram}
    (hμ : μ.cells = {(0, 0)}) (n : ℕ) (J : K) :
    (IsHallInvariant q t u [((n : ℤ) + 1, 1)] μ J ↔ J = (u / t) ^ n * ((1 - u) / (1 - t))) ∧
      (IsHallInvariant q t u [((n : ℤ) + 1, -1)] μ J ↔ J = q⁻¹ ^ n * ((1 - u) / (1 - t))) := by
  obtain ⟨ρ, hρ, -⟩ := FurtherTheory.existsUnique_isMacdonaldRepresentation
    (algebraicIndependent_inv h)
  have h0 : ∀ e : ℤ, e ≠ 0 → ((n : ℤ) + 1, e) ≠ 0 := fun e he h => he (congrArg Prod.snd h)
  obtain ⟨h1, h2⟩ := FurtherTheory.principalSpecialization_apply_unknot
    (FurtherTheory.algebraicIndependent_inv_right h) hρ n (x := ⟨_, h0 1 one_ne_zero⟩)
    (y := ⟨_, h0 (-1) (by decide)⟩) (by positivity) (by positivity) rfl rfl
  have e1 := congrArg (Polynomial.eval u) h1
  have e2 := congrArg (Polynomial.eval u) h2
  rw [inv_inv, eval_principalSpecialization] at e1 e2
  have key := isHallInvariant_singleton_iff u h hμ hρ
  refine ⟨(key ⟨_, h0 1 one_ne_zero⟩ (by positivity) isCoprime_one_right J).trans ?_,
    (key ⟨_, h0 (-1) (by decide)⟩ (by positivity) isCoprime_one_right.neg_right J).trans ?_⟩
  · rw [e1]
    simp [div_eq_inv_mul]
  · rw [e2]
    simp [div_eq_inv_mul]

/-- The last pair acts first.  For one cell the pairs `(2, 1), (1, 1)`, an unknot, have the
invariant of `(2, 1)` alone; in the other order they are the trefoil, whose invariant is that of the
0-framed unknot times a sum of three terms. -/
theorem isHallInvariant_pairs (h : AlgebraicIndependent ℚ ![q, t]) {μ : YoungDiagram}
    (hμ : μ.cells = {(0, 0)}) (J : K) :
    (IsHallInvariant q t u [(2, 1), (1, 1)] μ J ↔ J = u / t * ((1 - u) / (1 - t))) ∧
      (IsHallInvariant q t u [(1, 1), (2, 1)] μ J ↔
        J = (u * (1 + q * t) - t) / t ^ 2 * ((1 - u) / (1 - t))) := by
  have hqt := FurtherTheory.algebraicIndependent_inv_right h
  have key1 : ∀ J, IsHallInvariant q t u [(2, 1), (1, 1)] μ J →
      J = u / t * ((1 - u) / (1 - t)) := by
    rintro J ⟨-, ρ, ys, _, g, hρ, hys, hP, hg, rfl⟩
    obtain ⟨x, _, rfl, hx, hys⟩ := List.map_eq_cons_iff.1 hys
    obtain ⟨y, rfl, hy⟩ := List.map_eq_singleton_iff.1 hys
    obtain ⟨hx0, hd, ρ, φ, _, hρ, hφ, ⟨hy0, -, ρ', ψ, P, hρ', hψ, rfl, rfl⟩, rfl⟩ := hg
    have hs : scale y 1 one_pos = y := Subtype.ext (one_smul ℤ _)
    have p1 := SkeinStructure.rayMap_powerSum hρ'.not_root hψ one_pos (by rw [hs]; exact hy0.le)
    simp only [hs, pow_one, inv_inv] at p1
    have e : ρ' (ψ P) 1 = P := by
      rw [FixedPoint.isMacdonaldFunction_box_eq hμ hP, p1, map_smul, LinearMap.smul_apply,
        apply_diagonal hqt hρ' hy0.le hy]
    have h1 := ((isHallInvariant_unknot u h hμ 1 _).1).1 ⟨by simp [isCoprime_one_right], ρ, [x], P,
      _, hρ, List.map_eq_singleton_iff.2 ⟨x, rfl, hx⟩, hP,
      ⟨hx0, hd, ρ, φ, P, hρ, hφ, rfl, rfl⟩, rfl⟩
    rwa [pow_one, ← e] at h1
  have key2 : ∀ J, IsHallInvariant q t u [(1, 1), (2, 1)] μ J →
      J = (u * (1 + q * t) - t) / t ^ 2 * ((1 - u) / (1 - t)) := by
    rintro J ⟨-, ρ, ys, P, g, hρ, hys, hP, hg, rfl⟩
    obtain ⟨x, _, rfl, hx, hys⟩ := List.map_eq_cons_iff.1 hys
    obtain ⟨y, rfl, hy⟩ := List.map_eq_singleton_iff.1 hys
    rw [FixedPoint.isMacdonaldFunction_box_eq hμ hP] at hg
    have ht0 : t ≠ 0 := h.ne_zero 1
    have ht : ∀ k : ℕ, 1 - t ^ (k + 1) ≠ 0 := fun k => by
      simpa using FurtherTheory.one_sub_inv_pow_ne_zero hqt (k + 1) k.succ_pos
    have e := congrArg (principalSpecialization t u) (cableValue_trefoil hqt hx hy hg)
    have hp : ∀ k, principalSpecialization t u (powerSum K (k + 1)) =
        (1 - u ^ (k + 1)) / (1 - t ^ (k + 1)) := fun k => (eq_div_iff (ht k)).2
      (principalSpecialization_powerSum (fun k => (sub_ne_zero.1 (ht k)).symm) u k)
    have ht1 := ht 0
    have ht2 := ht 1
    rw [zero_add, pow_one] at ht1
    simp only [map_add, map_smul, map_pow, hp 0, hp 1, smul_eq_mul, zero_add, pow_one,
      Nat.reduceAdd] at e ht2
    refine mul_left_cancel₀ two_ne_zero (e.trans ?_)
    field_simp
    ring
  refine ⟨⟨key1 J, ?_⟩, key2 J, ?_⟩
  · rintro rfl
    obtain ⟨J, hJ⟩ := (exists_isHallInvariant_iff u h [(2, 1), (1, 1)] μ).2
      (by simp [isCoprime_one_right])
    rwa [← key1 J hJ]
  · rintro rfl
    obtain ⟨J, hJ⟩ := (exists_isHallInvariant_iff u h [(1, 1), (2, 1)] μ).2
      (by simp [isCoprime_one_right])
    rwa [← key2 J hJ]

omit [CharZero K] in
/-- Where `q` is a root of unity, as at `q = 1`, there is no invariant. -/
theorem not_isHallInvariant_of_pow_eq_one {k : ℕ} (hk : 0 < k) (hq : q ^ k = 1)
    (xs : List (ℤ × ℤ)) (μ : YoungDiagram) (J : K) : ¬ IsHallInvariant q t u xs μ J := by
  rintro ⟨-, ρ, -, -, -, hρ, -⟩
  exact hρ.not_root k hk (by rw [inv_pow, hq, inv_one])

end FurtherTheorems.MortonSamuelson

end
