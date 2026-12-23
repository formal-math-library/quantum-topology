/-
The superpolynomials of torus knots at t = q are their coloured HOMFLYPT invariants.
-/
import Canon.Lemmas.DAHA.TypeA.SuperpolynomialCable
import Canon.Lemmas.EllipticHall.FixedPoint.Modified
import Canon.Lemmas.FurtherTheory.EllipticHall.CableValue
import Canon.Lemmas.Homfly.FramedSkein.UnknotEvaluation
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.IteratedCable
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.MacdonaldCable
import Canon.Lemmas.SkeinStructure.Deformation.DiagonalSpecialisation

/-!
# Superpolynomials at `t = q` and HOMFLYPT invariants

The superpolynomial of a coloured torus knot is the quotient of the principal specialisations of a
cabling of the Macdonald function of the colour and of this function.  Where `q` and `t` take one
value these become the coloured HOMFLYPT invariants of the torus knot and of the unknot.

## Main results

* `DAHA.TypeA.exists_superpolynomial_homflypt`: the superpolynomial at `t = q` and `-a` is the
  quotient of the coloured HOMFLYPT invariants of the torus knot and of the unknot, up to a
  monomial.
-/

noncomputable section

namespace DAHA.TypeA

open MvPolynomial SymmetricFunction SkeinStructure SkeinStructure.Deformation
open EllipticHall EllipticHall.HallAlgebra Homfly Homfly.FramedAnnulus FurtherTheorems.MortonSamuelson

section Values

variable {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (r v : Aˣ)

/-- The values of elements of `ℤ[q][t, t⁻¹]` are natural. -/
theorem map_laurentValue (p : LaurentPolynomial (Polynomial ℤ)) :
    θ (laurentValue r v p) = laurentValue (Units.map θ r) (Units.map θ v) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
  | C_mul_T n a =>
    rw [laurentValue, laurentValue, LaurentPolynomial.eval₂_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    congr 1
    · congr 1
      · exact RingHom.ext_int _ _
      · simp
    · rw [← MonoidHom.coe_coe, ← Units.coe_map, map_zpow, map_pow]

/-- The values of polynomials in `a` over `ℤ[q][t, t⁻¹]` are natural. -/
theorem map_eval₂_laurentValue (x : A) (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) :
    θ (HD.eval₂ (laurentValue r v) x) =
      HD.eval₂ (laurentValue (Units.map θ r) (Units.map θ v)) (θ x) := by
  rw [Polynomial.hom_eval₂]
  exact congrArg (fun σ => Polynomial.eval₂ σ (θ x) HD) (RingHom.ext (map_laurentValue θ r v))

end Values

section Specialisation

variable {A R L : Type*} [CommRing A] [Field R] [Field L] [_root_.Algebra A L] [IsFractionRing A L]
  {g : A →+* R} {r t w : Lˣ} {s l : Rˣ}

/-- Powers of regular units. -/
theorem specializesTo_zpow (h : SpecializesTo g (r : L) s) (n : ℤ) :
    SpecializesTo g ((r ^ n : Lˣ) : L) ((s ^ n : Rˣ) : R) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.pow n
  · simpa using (h.pow n).inv (pow_ne_zero n s.ne_zero)

/-- Where the parameters are regular, the value of a superpolynomial is. -/
theorem specializesTo_eval₂_laurentValue {x : L} {x' : R} (hr : SpecializesTo g (r : L) s)
    (ht : SpecializesTo g (t : L) l) (hx : SpecializesTo g x x')
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) :
    SpecializesTo g (HD.eval₂ (laurentValue r t) x) (HD.eval₂ (laurentValue s l) x') := by
  have hunit : ∀ {u : Lˣ} {u' : Rˣ}, SpecializesTo g (u : L) u' →
      ∃ w : (regularSubring (L := L) g)ˣ, Units.map (regularSubring (L := L) g).subtype w = u ∧
        Units.map (specializeHom (L := L) g) w = u' := fun {u u'} h => by
    obtain ⟨h1, h1'⟩ := h
    obtain ⟨h2, -⟩ := SpecializesTo.inv ⟨h1, h1'⟩ u'.ne_zero
    exact ⟨⟨⟨u, h1⟩, ⟨_, h2⟩, Subtype.ext u.mul_inv', Subtype.ext u.inv_mul'⟩, Units.ext rfl,
      Units.ext h1'⟩
  obtain ⟨w, rfl, rfl⟩ := hunit hr
  obtain ⟨z, rfl, rfl⟩ := hunit ht
  obtain ⟨hx, rfl⟩ := hx
  have h := map_eval₂_laurentValue (regularSubring (L := L) g).subtype w z ⟨x, hx⟩ HD
  exact ⟨h ▸ Subtype.property _, (congrArg _ (Subtype.ext h.symm)).trans
    (map_eval₂_laurentValue (specializeHom (L := L) g) w z ⟨x, hx⟩ HD)⟩

/-- The principal specialisation at `t⁻¹` and `w²` in terms of that at `t` and a variable. -/
theorem principalSpecialization_inv_sq (hgen : IndependentParameters (r ^ 2) t)
    {F : MvPolynomial ℕ L} {D : ℕ} (hF : IsWeightedHomogeneous partWeight F D) (w : Lˣ) :
    principalSpecialization ((t ^ 2 : Lˣ) : L)⁻¹ ((w : L) ^ 2) F =
      (((w * t) ^ (2 * D : ℤ) : Lˣ) : L) * (principalSpecialization ((t : L) ^ 2)
        (Polynomial.X : Polynomial L) F).eval ((w : L) ^ 2)⁻¹ := by
  rw [EllipticHall.FixedPoint.principalSpecialization_inv (Units.ne_zero _)
    (pow_ne_zero _ w.ne_zero) (fun j => by
      simpa [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← pow_mul] using
        (Macdonald.pow_ne_one_of_independent hgen (j + 1) j.succ_pos).2) hF,
    principalSpecialization_eq_aeval, Polynomial.coe_aeval_eq_eval, zpow_mul]
  simp [mul_pow]

/-- Where `q` and `t` take one value, the principal specialisation of a Macdonald function does not
vanish. -/
theorem specialized_macdonald_ne_zero [CharZero L] (hgen : IndependentParameters (r ^ 2) t)
    (hr : SpecializesTo g (r : L) s) (ht : SpecializesTo g (t : L) s)
    (hw : SpecializesTo g (w : L) l) (hsl : ∀ a b : ℤ, s ^ a * l ^ b = 1 → a = 0 ∧ b = 0)
    {μ : YoungDiagram} {P : MvPolynomial ℕ L}
    (hP : IsMacdonaldFunction ((r ^ 2 : Lˣ) : L) ((t ^ 2 : Lˣ) : L) μ P) {z : R}
    (hz : SpecializesTo g (principalSpecialization ((t ^ 2 : Lˣ) : L)⁻¹ ((w : L) ^ 2) P) z) :
    z ≠ 0 := by
  have hden : ∀ b ∈ μ.cells, 1 - ((s : R) ^ 2) ^ (μ.rowLen b.1 - b.2 - 1) *
      ((s : R) ^ 2) ^ (μ.colLen b.2 - b.1) ≠ 0 := fun b hb h => by
    have hb' := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have h' : s ^ (2 * (μ.rowLen b.1 - b.2 - 1 + (μ.colLen b.2 - b.1))) = 1 := Units.ext (by
      rw [Units.val_one, sub_eq_zero.1 h, ← pow_add, ← pow_mul, Units.val_pow_eq_pow_val])
    have := (hsl ((2 * (μ.rowLen b.1 - b.2 - 1 + (μ.colLen b.2 - b.1)) : ℕ) : ℤ) 0 (by
      rw [zpow_zero, mul_one, zpow_natCast, h'])).1
    omega
  have hnum : ∀ b ∈ μ.cells, ((s : R) ^ 2) ^ b.1 - ((s : R) ^ 2) ^ b.2 * ((l : R) ^ 2)⁻¹ ≠ 0 :=
    fun b _ h => by
      have h' : s ^ (2 * b.1) * l ^ 2 = s ^ (2 * b.2) := Units.ext (by
        push_cast
        rw [pow_mul, sub_eq_zero.1 h, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 l.ne_zero),
          mul_one, pow_mul])
      refine two_ne_zero (hsl ((2 * b.1 : ℕ) - (2 * b.2 : ℕ)) (2 : ℕ) ?_).2
      rw [zpow_sub, mul_right_comm, mul_inv_eq_one, zpow_natCast, zpow_natCast, zpow_natCast, h']
  have hP₀ : principalSpecialization ((t ^ 2 : Lˣ) : L)⁻¹ ((w : L) ^ 2) P =
      (((w * t) ^ (2 * μ.card : ℤ) : Lˣ) : L) *
        ((∏ b ∈ μ.cells, (1 - ((r : L) ^ 2) ^ (μ.rowLen b.1 - b.2 - 1) *
            ((t : L) ^ 2) ^ (μ.colLen b.2 - b.1)))⁻¹ *
          ∏ b ∈ μ.cells, (((t : L) ^ 2) ^ b.1 - ((r : L) ^ 2) ^ b.2 * ((w : L) ^ 2)⁻¹)) := by
    rw [principalSpecialization_inv_sq hgen (isWeightedHomogeneous_of_isMacdonaldFunction hP) w,
      EllipticHall.FixedPoint.principalSpecialization_macdonald hgen
        (by simpa only [Units.val_pow_eq_pow_val] using hP)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
  have h := (specializesTo_zpow (r := w * t) (s := l * s) (by simpa using hw.mul ht)
    (2 * μ.card)).mul (((SpecializesTo.prod fun b (_ : b ∈ μ.cells) => SpecializesTo.one.sub
      (((hr.pow 2).pow (μ.rowLen b.1 - b.2 - 1)).mul ((ht.pow 2).pow (μ.colLen b.2 - b.1)))).inv
        (Finset.prod_ne_zero_iff.2 hden)).mul (SpecializesTo.prod fun b (_ : b ∈ μ.cells) =>
          ((ht.pow 2).pow b.1).sub (((hr.pow 2).pow b.2).mul
            ((hw.pow 2).inv (pow_ne_zero 2 l.ne_zero)))))
  rw [← hP₀] at h
  rw [SpecializesTo.unique hz h]
  exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.2 hden))
    (Finset.prod_ne_zero_iff.2 hnum))

end Specialisation

/-- **The superpolynomial at `t = q` and `-a`** is the quotient of the coloured HOMFLYPT invariants
of the torus knot and of the unknot, up to a monomial: here `q = s²` and `a = v⁻²`, as `K(m, k)` is
the mirror image of the algebraic knot. -/
theorem exists_superpolynomial_homflypt
    {r₀ v₀ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr₀ : (r₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
    (hv₀ : (v₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : m.Coprime k) (μ : YoungDiagram) :
    ∃ (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (J : ℕ → MvPolynomial (Fin 2) ℤ),
      (∀ n, μ.colLen 0 ≤ n + 1 →
        HD.eval (-LaurentPolynomial.T ((n : ℤ) + 1)) = qtToLaurent (J n) ∧
        ∃ F, IsWeightJonesPolynomial n r₀ v₀ m k μ F ∧
          IsTildeNormalization r₀ v₀ (2 * (n + 1)) F (J n)) ∧
      ∀ {R : Type} [Field R] [_root_.Algebra (MvPolynomial (Fin 2) ℚ) R]
        [IsFractionRing (MvPolynomial (Fin 2) ℚ) R] (s v : Rˣ),
        (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0) →
        (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1) →
        ∃ H H₀ : R, (∀ J, IsHomflyptInvariant v s [((m : ℤ), (k : ℤ))] μ J ↔ J = H) ∧
          (∀ J, IsHomflyptInvariant v s [] μ J ↔ J = H₀) ∧ H₀ ≠ 0 ∧ ∃ i j : ℤ,
            HD.eval₂ (laurentValue s s) (-((v : R) ^ 2)⁻¹) * H₀ =
              ((s ^ i * v ^ j : Rˣ) : R) * H := by
  obtain ⟨HD, J, c, d, hJ, hcable⟩ := exists_superpolynomial_cable hr₀ hv₀ hm hk hcop μ
  refine ⟨HD, J, hJ, fun {R} _ _ _ s v hs hv => ?_⟩
  have : CharZero R := charZero_of_algebra_mvPolynomial R
  -- the generic parameters
  let L := FractionRing (MvPolynomial (Fin 3) ℚ)
  have hX : ∀ i, algebraMap (MvPolynomial (Fin 3) ℚ) L (X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) L)).2 (X_ne_zero i)
  let r : Lˣ := Units.mk0 _ (hX 0)
  let t : Lˣ := Units.mk0 _ (hX 1)
  let w : Lˣ := Units.mk0 _ (hX 2)
  obtain ⟨hr, ht, hw⟩ := specializesTo_diagonalEval s v r t w hs hv rfl rfl rfl
  obtain ⟨f, hfr, hft⟩ := Macdonald.exists_ringHom_of_three (L := L)
  have hgen := Macdonald.independentParameters_of_ringHom (r := r) (v := t) f hfr hft
  have hα : ∀ i, 0 < i → alpha ((r ^ 2 : Lˣ) : L) ((t ^ 2 : Lˣ) : L) i ≠ 0 := fun i hi => by
    simpa only [Units.val_pow_eq_pow_val] using alpha_ne_zero (r := r) (v := t) f hfr hft hi
  obtain ⟨ρ, hρ⟩ : ∃ ρ, IsMacdonaldRepresentation ((r ^ 2 : Lˣ) : L) ((t ^ 2 : Lˣ) : L) ρ := by
    simpa only [Units.val_pow_eq_pow_val] using
      exists_isMacdonaldRepresentation (r := r) (v := t) f hfr hft
  obtain ⟨P, hP⟩ : ∃ P, IsMacdonaldFunction ((r ^ 2 : Lˣ) : L) ((t ^ 2 : Lˣ) : L) μ P := by
    obtain ⟨P, hP, -⟩ := Macdonald.exists_macdonaldFamily hgen
    exact ⟨P μ, by simpa only [Units.val_pow_eq_pow_val] using (hP μ _).2 rfl⟩
  let x : Index := ⟨((m : ℤ), (k : ℤ)), fun h => by simp [Prod.ext_iff, hm.ne'] at h⟩
  have hx : ∀ y ∈ [x], 0 < (y : ℤ × ℤ).1 ∧ deg (y : ℤ × ℤ) = 1 := by
    simpa [x, deg, hm] using hcop
  obtain ⟨φ, hφ⟩ := FurtherTheory.exists_isRayMap hρ fun j => ((r ^ 2 : Lˣ) : L)⁻¹ ^ j - 1
  replace hφ := hφ x (hx x (by simp)).1.le
  -- the values at `q = t`
  have hs2 : (s : R) ^ 2 ≠ 1 := fun h => zpow_parameter_ne_one hs (n := 2) two_ne_zero
    (Units.ext (by rw [zpow_ofNat, Units.val_pow_eq_pow_val, h, Units.val_one]))
  obtain ⟨ev, hev, -⟩ := Homfly.FramedAnnulus.existsUnique_isUnknotEvaluation (v := v) hs2
  have key := exists_monomial_eval_macdonald s v hs hv
    (by simpa only [Units.val_pow_eq_pow_val] using hr.pow 2)
    (by simpa only [Units.val_pow_eq_pow_val] using ht.pow 2) (hw.pow 2) hα hρ
    (c := fun j => ((r ^ 2 : Lˣ) : L)⁻¹ ^ j - 1) (e := -1) (fun j _ => by
      have e : ((s ^ (-1 : ℤ) : Rˣ) : R) ^ j * qDiff s (-(j : ℤ)) = ((s : R) ^ 2)⁻¹ ^ j - 1 := by
        simp only [qDiff, neg_neg, zpow_neg, zpow_natCast, zpow_one, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, inv_pow, pow_right_comm _ 2 j]
        field_simp
      rw [e, Units.val_pow_eq_pow_val]
      exact (((hr.pow 2).inv (pow_ne_zero _ s.ne_zero)).pow j).sub .one) hev
  obtain ⟨a, b, hab⟩ := key [x] hx μ.card
  obtain ⟨a₀, b₀, hab₀⟩ := key [] (by simp) μ.card
  obtain ⟨z, hz, hval⟩ := hab (fun _ => φ x) (by simpa using hφ) μ rfl P hP
  obtain ⟨z₀, hz₀, hval₀⟩ := hab₀ (fun _ => φ x) (by simp) μ rfl P hP
  -- the two values
  have hhom : IsWeightedHomogeneous partWeight P μ.card :=
    isWeightedHomogeneous_of_isMacdonaldFunction hP
  have hhom' : IsWeightedHomogeneous partWeight (ρ (φ x P) 1) (m * μ.card) := by
    simpa [x] using isWeightedHomogeneous_cabling hα (fun e =>
      (zpow_sq_ne_one (r := r) (v := t) f hfr hft one_ne_zero).1 (Units.ext (by
        rw [zpow_one]; exact inv_eq_one.1 (sub_eq_zero.1 e))))
      (by simpa only [Units.val_pow_eq_pow_val] using Macdonald.span_isMacdonaldFunction hgen) hρ
      (xs := [x]) (by simp [x]) (φ := fun _ => φ x) (by simpa using hφ) hhom
  set N : ℤ := 2 * ((m * μ.card : ℕ) : ℤ) - 2 * μ.card with hN
  have hrel : principalSpecialization ((t ^ 2 : Lˣ) : L)⁻¹ ((w : L) ^ 2) (ρ (φ x P) 1) =
      (((w * t) ^ N : Lˣ) : L) * (((r ^ c : Lˣ) : L) * ((t ^ d : Lˣ) : L)) *
        HD.eval₂ (laurentValue r t) (-((w : L) ^ 2)⁻¹) *
          principalSpecialization ((t ^ 2 : Lˣ) : L)⁻¹ ((w : L) ^ 2) P := by
    rw [principalSpecialization_inv_sq hgen hhom, principalSpecialization_inv_sq hgen hhom',
      hcable f (hr₀ ▸ hfr) (hv₀ ▸ hft) hρ hP x rfl hφ, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, eval_comp_neg, ← sub_add_cancel (2 * ((m * μ.card : ℕ) : ℤ)) (2 * μ.card),
      zpow_add, ← hN]
    push_cast
    ring
  have hzz : z = (((v * s) ^ N : Rˣ) : R) * (((s ^ c : Rˣ) : R) * ((s ^ d : Rˣ) : R)) *
      HD.eval₂ (laurentValue s s) (-((v : R) ^ 2)⁻¹) * z₀ := by
    refine SpecializesTo.unique hz ?_
    rw [List.foldr_cons, List.foldr_nil, hrel]
    exact (((specializesTo_zpow (by simpa using hw.mul ht) N).mul
      ((specializesTo_zpow hr c).mul (specializesTo_zpow ht d))).mul
      (specializesTo_eval₂_laurentValue hr ht
        ((hw.pow 2).inv (pow_ne_zero 2 v.ne_zero)).neg HD)).mul hz₀
  -- the invariants
  have hs1 : (s : R) - ↑s⁻¹ ≠ 0 := fun h => hs2 (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 h]
    exact s.mul_inv)
  obtain ⟨Q, hQ⟩ := exists_isIdempotentClosure (v := v) (fun n hn => zpow_parameter_ne_one hs hn) μ
  obtain ⟨H, hH⟩ := exists_isHomflyptInvariant hs1 (xs := [((m : ℤ), (k : ℤ))])
    (by simpa using Nat.isCoprime_iff_coprime.2 hcop) hQ
  obtain ⟨H₀, hH₀⟩ := exists_isHomflyptInvariant hs1 (xs := []) (by simp) hQ
  have hu : ∀ J, IsHomflyptInvariant v s [((m : ℤ), (k : ℤ))] μ J →
      J = ((s ^ a * v ^ b : Rˣ) : R) * z := fun J hJ => by
    obtain ⟨γs, Q, hγs, hQ, rfl⟩ := hJ.exists_eq hev
    exact (hval Q hQ γs hγs).symm
  have hu₀ : ∀ J, IsHomflyptInvariant v s [] μ J → J = ((s ^ a₀ * v ^ b₀ : Rˣ) : R) * z₀ :=
    fun J hJ => by
      obtain ⟨γs, Q, hγs, hQ, rfl⟩ := hJ.exists_eq hev
      exact (hval₀ Q hQ γs hγs).symm
  refine ⟨_, _, fun J => ⟨hu J, fun h => h ▸ hu H hH ▸ hH⟩,
    fun J => ⟨hu₀ J, fun h => h ▸ hu₀ H₀ hH₀ ▸ hH₀⟩, mul_ne_zero (Units.ne_zero _)
      (specialized_macdonald_ne_zero hgen hr ht hw
        (fun _ _ => (zpow_mul_zpow_eq_one_iff hs hv).1) hP hz₀),
    a₀ - a - (N + (c + d)), b₀ - b - N, ?_⟩
  have hmon : s ^ (a₀ - a - (N + (c + d))) * v ^ (b₀ - b - N) *
      (s ^ a * v ^ b * ((v * s) ^ N * (s ^ c * s ^ d))) = s ^ a₀ * v ^ b₀ := by
    rw [mul_comm v s, mul_zpow, ← zpow_add s c, mul_right_comm (s ^ N), ← zpow_add,
      mul_mul_mul_comm (s ^ a), ← zpow_add, ← zpow_add, mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    congr 2 <;> ring
  have hmon' := congrArg (fun y : Rˣ => (y : R)) hmon
  rw [hzz]
  push_cast at hmon' ⊢
  linear_combination (-HD.eval₂ (laurentValue s s) (-((v : R) ^ 2)⁻¹) * z₀) * hmon'

end DAHA.TypeA

end
